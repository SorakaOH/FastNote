package com.fastnote.pad

import android.content.Context
import android.content.Intent
import android.net.Uri
import android.provider.DocumentsContract
import org.json.JSONArray
import org.json.JSONObject
import java.io.BufferedInputStream
import java.io.BufferedOutputStream
import java.io.File
import java.io.FileInputStream
import java.io.FileOutputStream
import java.io.InputStream
import java.io.OutputStream
import java.security.MessageDigest
import java.util.Locale
import java.util.zip.ZipEntry
import java.util.zip.ZipInputStream
import java.util.zip.ZipOutputStream

class FastNoteLibrary(private val context: Context) {

    data class SessionState(
        val pathOrUri: String = "",
        val title: String = "Study Note",
        val isPdf: Boolean = false,
        val pageIndex: Int = 0,
        val zoomScale: Float = 1.0f,
        val reopenOnLaunch: Boolean = true
    )

    data class RecentEntry(
        val pathOrUri: String,
        val title: String,
        val isPdf: Boolean
    )

    data class SafEntry(
        val documentId: String,
        val uri: Uri,
        val name: String,
        val mimeType: String,
        val isDir: Boolean,
        val sizeBytes: Long,
        val lastModified: Long
    )

    private val prefs = context.getSharedPreferences("fastnote_library_prefs", Context.MODE_PRIVATE)

    fun rootDir(): File = File(context.filesDir, "my_files").apply { if (!exists()) mkdirs() }
    fun trashDir(): File = File(context.filesDir, "trash").apply { if (!exists()) mkdirs() }
    fun fontsDir(): File = File(context.filesDir, "custom_fonts").apply { if (!exists()) mkdirs() }
    fun sidecarsDir(): File = File(context.filesDir, "pdf_sidecars").apply { if (!exists()) mkdirs() }

    /** Run once on startup: migrates legacy saved_notes/, seeds starter folders, cleans old Trash. */
    fun ensureSetup() {
        val root = rootDir()
        if (!prefs.getBoolean("seeded_v1", false)) {
            File(root, "Courses").mkdirs()
            File(root, "Inbox").mkdirs()
            val legacy = File(context.filesDir, "saved_notes")
            if (legacy.exists()) {
                legacy.listFiles { f -> f.extension == "json" && f.nameWithoutExtension != "autosave" }
                    ?.forEach { src ->
                        val dst = File(root, src.name)
                        if (!dst.exists()) src.copyTo(dst)
                    }
            }
            prefs.edit().putBoolean("seeded_v1", true).apply()
        }
        purgeExpiredTrash(maxAgeDays = 30)
    }

    // ==================== IN-APP FOLDERS, SEARCH & SORT ====================

    fun listItems(dir: File, query: String = "", sortByDate: Boolean = true): List<File> {
        val q = query.trim().lowercase(Locale.ROOT)
        val raw = if (q.isNotEmpty()) {
            rootDir().walkTopDown()
                .filter { it != rootDir() && it.name.lowercase(Locale.ROOT).contains(q) }
                .toList()
        } else {
            dir.listFiles()?.toList().orEmpty()
        }
        return raw.sortedWith(
            compareByDescending<File> { it.isDirectory }.thenBy {
                if (sortByDate) -it.lastModified() else 0L
            }.thenBy { it.name.lowercase(Locale.ROOT) }
        )
    }

    fun createFolder(parent: File, rawName: String): File? {
        val clean = sanitizeName(rawName)
        if (clean.isEmpty()) return null
        val target = uniqueFile(parent, clean, "")
        return if (target.mkdirs()) target else null
    }

    fun renameItem(item: File, rawNewName: String): File? {
        val clean = sanitizeName(rawNewName)
        if (clean.isEmpty() || !item.exists()) return null
        val targetName = if (item.isDirectory || item.extension.isEmpty()) {
            clean
        } else {
            val base = clean.removeSuffix(".${item.extension}")
            "$base.${item.extension}"
        }
        val dst = File(item.parentFile ?: rootDir(), targetName)
        return if (dst != item && !dst.exists() && item.renameTo(dst)) dst else null
    }

    fun moveItem(item: File, targetDir: File): File? {
        if (!item.exists() || !targetDir.isDirectory) return null
        if (item.isDirectory && targetDir.canonicalPath.startsWith(item.canonicalPath)) return null
        val dst = File(targetDir, item.name)
        if (dst.exists()) return null
        return if (item.renameTo(dst)) dst else null
    }

    fun relativeLabel(dir: File): String {
        val rootPath = rootDir().canonicalPath
        val curPath = dir.canonicalPath
        if (curPath == rootPath) return "My Files"
        val rel = curPath.removePrefix(rootPath).trimStart(File.separatorChar)
        return "My Files › " + rel.replace(File.separator, " › ")
    }

    // ==================== 30-DAY TRASH & RESTORE ====================

    fun moveToTrash(item: File): Boolean {
        if (!item.exists()) return false
        val rootPath = rootDir().canonicalPath
        val relPath = item.canonicalPath.removePrefix(rootPath).trimStart(File.separatorChar)
        val stamp = "${System.currentTimeMillis()}_${item.name}"
        val dst = File(trashDir(), stamp)
        if (!item.renameTo(dst)) return false
        File(trashDir(), "$stamp.trashmeta").writeText(relPath, Charsets.UTF_8)
        return true
    }

    fun listTrash(): List<File> =
        trashDir().listFiles { f -> f.extension != "trashmeta" }
            ?.sortedByDescending { it.lastModified() }
            .orEmpty()

    fun restoreFromTrash(trashItem: File): File? {
        if (!trashItem.exists()) return null
        val meta = File(trashDir(), "${trashItem.name}.trashmeta")
        val origName = trashItem.name.substringAfter("_", trashItem.name)
        val targetRel = if (meta.exists()) meta.readText(Charsets.UTF_8).trim() else origName
        val desired = File(rootDir(), targetRel)
        desired.parentFile?.mkdirs()
        val finalDst = if (desired.exists()) {
            uniqueFile(desired.parentFile ?: rootDir(), desired.nameWithoutExtension, desired.extension)
        } else {
            desired
        }
        return if (trashItem.renameTo(finalDst)) {
            meta.delete()
            finalDst
        } else null
    }

    fun emptyTrash() {
        trashDir().listFiles()?.forEach { it.deleteRecursively() }
    }

    private fun purgeExpiredTrash(maxAgeDays: Int) {
        val cutoff = System.currentTimeMillis() - maxAgeDays * 86_400_000L
        trashDir().listFiles { f -> f.extension != "trashmeta" }?.forEach { item ->
            if (item.lastModified() < cutoff) {
                item.deleteRecursively()
                File(trashDir(), "${item.name}.trashmeta").delete()
            }
        }
    }

    // ==================== IMPORT FILES, FONTS & PDF SIDECARS ====================

    fun importFileIntoDir(uri: Uri, targetDir: File, displayName: String): File? {
        targetDir.mkdirs()
        val safe = sanitizeName(displayName).ifEmpty { "imported_${System.currentTimeMillis()}" }
        val base = safe.substringBeforeLast('.', safe)
        val ext = safe.substringAfterLast('.', "")
        val outFile = uniqueFile(targetDir, base, ext)
        return try {
            context.contentResolver.openInputStream(uri)?.use { input ->
                FileOutputStream(outFile).use { output -> input.copyTo(output) }
            } ?: return null
            outFile
        } catch (_: Exception) {
            outFile.delete()
            null
        }
    }

    fun importFontFile(uri: Uri, displayName: String): File? {
        val ext = displayName.substringAfterLast('.', "").lowercase(Locale.ROOT)
        if (ext != "ttf" && ext != "otf") return null
        return importFileIntoDir(uri, fontsDir(), displayName)
    }

    fun setDefaultFontName(fileName: String?) {
        prefs.edit().putString("default_custom_font", fileName).apply()
    }

    fun getDefaultFontName(): String? = prefs.getString("default_custom_font", null)

    fun getPdfSidecarFile(pdfKey: String): File {
        val hash = sha256Short(pdfKey)
        return File(sidecarsDir(), "pdf_$hash.json")
    }

    // ==================== REOPEN SESSION & RECENTS ====================

    fun saveSession(state: SessionState) {
        prefs.edit()
            .putString("last_path", state.pathOrUri)
            .putString("last_title", state.title)
            .putBoolean("last_is_pdf", state.isPdf)
            .putInt("last_page", state.pageIndex)
            .putFloat("last_zoom", state.zoomScale)
            .putBoolean("reopen_on_launch", state.reopenOnLaunch)
            .apply()
    }

    fun loadSession(): SessionState = SessionState(
        pathOrUri = prefs.getString("last_path", "").orEmpty(),
        title = prefs.getString("last_title", "Study Note").orEmpty(),
        isPdf = prefs.getBoolean("last_is_pdf", false),
        pageIndex = prefs.getInt("last_page", 0),
        zoomScale = prefs.getFloat("last_zoom", 1.0f),
        reopenOnLaunch = prefs.getBoolean("reopen_on_launch", true)
    )

    fun setReopenOnLaunch(enabled: Boolean) {
        prefs.edit().putBoolean("reopen_on_launch", enabled).apply()
    }

    fun addRecent(pathOrUri: String, title: String, isPdf: Boolean) {
        if (pathOrUri.isBlank()) return
        val existing = getRecents().filterNot { it.pathOrUri == pathOrUri }.toMutableList()
        existing.add(0, RecentEntry(pathOrUri, title, isPdf))
        val arr = JSONArray()
        existing.take(10).forEach { e ->
            arr.put(JSONObject().apply {
                put("p", e.pathOrUri); put("t", e.title); put("pdf", e.isPdf)
            })
        }
        prefs.edit().putString("recent_list", arr.toString()).apply()
    }

    fun getRecents(): List<RecentEntry> {
        val raw = prefs.getString("recent_list", null) ?: return emptyList()
        return try {
            val arr = JSONArray(raw)
            (0 until arr.length()).mapNotNull { i ->
                val o = arr.optJSONObject(i) ?: return@mapNotNull null
                val p = o.optString("p", "")
                if (p.isBlank()) null else RecentEntry(p, o.optString("t", "Note"), o.optBoolean("pdf", false))
            }
        } catch (_: Exception) {
            emptyList()
        }
    }

    // ==================== LINKED VISIBLE FOLDER (PURE SAF / DOCUMENTSCONTRACT) ====================

    fun saveLinkedTreeUri(uri: Uri) {
        try {
            val flags = Intent.FLAG_GRANT_READ_URI_PERMISSION or Intent.FLAG_GRANT_WRITE_URI_PERMISSION
            context.contentResolver.takePersistableUriPermission(uri, flags)
        } catch (_: SecurityException) {
        }
        prefs.edit().putString("linked_tree_uri", uri.toString()).apply()
    }

    fun getLinkedTreeUri(): Uri? =
        prefs.getString("linked_tree_uri", null)?.let { Uri.parse(it) }

    fun listSafFolder(
        treeUri: Uri,
        parentDocId: String = DocumentsContract.getTreeDocumentId(treeUri)
    ): List<SafEntry> {
        val childrenUri = DocumentsContract.buildChildDocumentsUriUsingTree(treeUri, parentDocId)
        val projection = arrayOf(
            DocumentsContract.Document.COLUMN_DOCUMENT_ID,
            DocumentsContract.Document.COLUMN_DISPLAY_NAME,
            DocumentsContract.Document.COLUMN_MIME_TYPE,
            DocumentsContract.Document.COLUMN_SIZE,
            DocumentsContract.Document.COLUMN_LAST_MODIFIED
        )
        val out = mutableListOf<SafEntry>()
        context.contentResolver.query(childrenUri, projection, null, null, null)?.use { c ->
            while (c.moveToNext()) {
                val id = c.getString(0) ?: continue
                val name = c.getString(1) ?: id
                val mime = c.getString(2) ?: "application/octet-stream"
                val size = if (c.isNull(3)) 0L else c.getLong(3)
                val mod = if (c.isNull(4)) 0L else c.getLong(4)
                val docUri = DocumentsContract.buildDocumentUriUsingTree(treeUri, id)
                out.add(
                    SafEntry(id, docUri, name, mime, mime == DocumentsContract.Document.MIME_TYPE_DIR, size, mod)
                )
            }
        }
        return out.sortedWith(compareByDescending<SafEntry> { it.isDir }.thenBy { it.name.lowercase(Locale.ROOT) })
    }

    fun createSafFolder(
        treeUri: Uri,
        folderName: String,
        parentDocId: String = DocumentsContract.getTreeDocumentId(treeUri)
    ): Uri? {
        val parentUri = DocumentsContract.buildDocumentUriUsingTree(treeUri, parentDocId)
        return try {
            DocumentsContract.createDocument(
                context.contentResolver,
                parentUri,
                DocumentsContract.Document.MIME_TYPE_DIR,
                sanitizeName(folderName).ifEmpty { "New Folder" }
            )
        } catch (_: Exception) {
            null
        }
    }

    // ==================== ONE-TAP .ZIP BACKUP & RESTORE ====================

    fun exportZipBackup(outStream: OutputStream) {
        ZipOutputStream(BufferedOutputStream(outStream)).use { zos ->
            listOf(
                "my_files" to rootDir(),
                "custom_fonts" to fontsDir(),
                "pdf_sidecars" to sidecarsDir()
            ).forEach { (prefix, dir) ->
                dir.walkTopDown().filter { it.isFile }.forEach { file ->
                    val rel = file.relativeTo(dir).path.replace(File.separatorChar, '/')
                    zos.putNextEntry(ZipEntry("$prefix/$rel"))
                    BufferedInputStream(FileInputStream(file)).use { it.copyTo(zos) }
                    zos.closeEntry()
                }
            }
        }
    }

    fun restoreZipBackup(inStream: InputStream): Int {
        var restored = 0
        val allowedRoots = mapOf(
            "my_files" to rootDir(),
            "custom_fonts" to fontsDir(),
            "pdf_sidecars" to sidecarsDir()
        )
        ZipInputStream(BufferedInputStream(inStream)).use { zis ->
            var entry = zis.nextEntry
            while (entry != null) {
                if (!entry.isDirectory) {
                    val top = entry.name.substringBefore('/', "")
                    val sub = entry.name.substringAfter('/', "")
                    val targetRoot = allowedRoots[top]
                    if (targetRoot != null && sub.isNotBlank()) {
                        val outFile = File(targetRoot, sub)
                        val rootPrefix = targetRoot.canonicalPath + File.separator
                        if (outFile.canonicalPath.startsWith(rootPrefix)) {
                            outFile.parentFile?.mkdirs()
                            FileOutputStream(outFile).use { fos -> zis.copyTo(fos) }
                            restored++
                        }
                    }
                }
                zis.closeEntry()
                entry = zis.nextEntry
            }
        }
        return restored
    }

    // ==================== HELPERS ====================

    private fun sanitizeName(raw: String): String =
        raw.trim().replace(Regex("[\\\\/:*?\"<>|\\r\\n\\t]+"), "_").trim(' ', '.')

    private fun uniqueFile(dir: File, base: String, ext: String): File {
        fun build(suffix: String): File =
            File(dir, if (ext.isEmpty()) "$base$suffix" else "$base$suffix.$ext")
        var candidate = build("")
        var idx = 2
        while (candidate.exists()) {
            candidate = build(" ($idx)")
            idx++
        }
        return candidate
    }

    private fun sha256Short(input: String): String {
        val digest = MessageDigest.getInstance("SHA-256").digest(input.toByteArray(Charsets.UTF_8))
        return digest.take(10).joinToString("") { "%02x".format(it) }
    }
}
