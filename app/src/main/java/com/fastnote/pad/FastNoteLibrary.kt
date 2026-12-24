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
import java.security.DigestInputStream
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
        val reopenOnLaunch: Boolean = true,
        val pdfHash: String = ""
    )

    data class RecentEntry(
        val pathOrUri: String,
        val title: String,
        val isPdf: Boolean,
        val lastOpenedMs: Long = 0L,
        val pdfHash: String = ""
    )

    data class PdfImportResult(
        val file: File,
        val contentHash: String,
        val newlyImported: Boolean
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
    fun inboxDir(): File = File(rootDir(), "Inbox").apply { if (!exists()) mkdirs() }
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

    fun listAllFolders(excludeDir: File? = null): List<File> {
        val root = rootDir()
        val excludePath = excludeDir?.canonicalPath
        val result = mutableListOf<File>()
        root.walkTopDown()
            .filter { it.isDirectory }
            .forEach { folder ->
                val p = folder.canonicalPath
                val excluded = excludePath != null &&
                    (p == excludePath || p.startsWith(excludePath + File.separator))
                if (!excluded) result.add(folder)
            }
        return result.sortedWith(
            compareBy<File> { if (it.canonicalPath == root.canonicalPath) 0 else 1 }
                .thenBy { relativeLabel(it).lowercase(Locale.ROOT) }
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
        val oldCanonical = item.canonicalPath
        val targetName = if (item.isDirectory || item.extension.isEmpty()) {
            clean
        } else {
            val base = clean.removeSuffix(".${item.extension}")
            "$base.${item.extension}"
        }
        val dst = File(item.parentFile ?: rootDir(), targetName)
        if (dst == item || dst.exists()) return null
        if (!item.renameTo(dst)) return null
        remapPathsAfterChange(
            oldCanonical = oldCanonical,
            newCanonical = dst.canonicalPath,
            isDirectory = dst.isDirectory,
            newSingleTitle = if (dst.isDirectory) null else dst.nameWithoutExtension
        )
        return dst
    }

    fun moveItem(item: File, targetDir: File): File? {
        if (!item.exists() || !targetDir.isDirectory) return null
        val oldCanonical = item.canonicalPath
        val targetCanonical = targetDir.canonicalPath
        if (item.parentFile?.canonicalPath == targetCanonical) return item
        if (item.isDirectory && (targetCanonical == oldCanonical || targetCanonical.startsWith(oldCanonical + File.separator))) {
            return null
        }
        val desired = File(targetDir, item.name)
        val dst = if (desired.exists()) {
            if (item.isDirectory) uniqueFile(targetDir, item.name, "")
            else uniqueFile(targetDir, item.nameWithoutExtension, item.extension)
        } else {
            desired
        }
        if (!item.renameTo(dst)) return null
        remapPathsAfterChange(
            oldCanonical = oldCanonical,
            newCanonical = dst.canonicalPath,
            isDirectory = dst.isDirectory,
            newSingleTitle = null
        )
        return dst
    }

    fun relativeLabel(dir: File): String {
        val rootPath = rootDir().canonicalPath
        val curPath = dir.canonicalPath
        if (curPath == rootPath) return "My Files"
        val rel = curPath.removePrefix(rootPath).trimStart(File.separatorChar)
        return "My Files › " + rel.replace(File.separator, " › ")
    }

    fun folderLabelForFile(file: File): String {
        val parent = file.parentFile ?: return "My Files"
        val rootPath = rootDir().canonicalPath
        val parentPath = parent.canonicalPath
        return if (parentPath == rootPath || parentPath.startsWith(rootPath + File.separator)) {
            relativeLabel(parent)
        } else {
            "Device Storage"
        }
    }

    fun isInsideLibrary(file: File): Boolean {
        val rootPath = rootDir().canonicalPath
        val filePath = file.canonicalPath
        return filePath.startsWith(rootPath + File.separator)
    }

    // ==================== SMART PDF IMPORT, DEDUP & SIDECARS ====================

    /**
     * Copies any external PDF (e.g., opened from Telegram or Files) into My Files/Inbox so it stays
     * accessible forever, shows up in the directory & Recent PDFs, and can be renamed or moved into
     * folders without losing highlights/drawings.
     * Deduplicates by SHA-256 content hash so opening the same PDF from Telegram twice reuses your
     * organized file and all existing annotations.
     */
    fun importOrLocatePdf(uri: Uri, rawDisplayName: String, targetDir: File = inboxDir()): PdfImportResult {
        if (uri.scheme == "file" && !uri.path.isNullOrBlank()) {
            val local = File(uri.path!!)
            if (local.exists() && isInsideLibrary(local)) {
                val hash = sha256File(local)
                registerPdfHashPath(hash, local.absolutePath)
                return PdfImportResult(local, hash, newlyImported = false)
            }
        }

        val tempDir = File(context.cacheDir, "pdf_stage").apply { if (!exists()) mkdirs() }
        val tempFile = File(tempDir, "stage_${System.nanoTime()}.pdf")
        val contentHash: String
        try {
            val stream: InputStream = if (uri.scheme == "file" && !uri.path.isNullOrBlank()) {
                FileInputStream(File(uri.path!!))
            } else {
                context.contentResolver.openInputStream(uri)
                    ?: throw IllegalStateException("Unable to read PDF")
            }
            val md = MessageDigest.getInstance("SHA-256")
            DigestInputStream(stream, md).use { dis ->
                FileOutputStream(tempFile).use { fos ->
                    dis.copyTo(fos)
                }
            }
            contentHash = md.digest().take(12).joinToString("") { "%02x".format(it) }
        } catch (e: Exception) {
            tempFile.delete()
            throw e
        }

        // 1. Check indexed hash -> existing library file
        val existing = findExistingPdfByHash(contentHash, tempFile.length())
        if (existing != null && existing.exists()) {
            tempFile.delete()
            registerPdfHashPath(contentHash, existing.absolutePath)
            return PdfImportResult(existing, contentHash, newlyImported = false)
        }

        // 2. Save permanently into targetDir (My Files/Inbox by default)
        targetDir.mkdirs()
        val cleanName = sanitizeName(rawDisplayName).ifEmpty { "Document" }
        val base = cleanName.removeSuffix(".pdf").removeSuffix(".PDF").ifBlank { "Document" }
        val destFile = uniqueFile(targetDir, base, "pdf")
        if (!tempFile.renameTo(destFile)) {
            tempFile.copyTo(destFile, overwrite = true)
            tempFile.delete()
        }
        registerPdfHashPath(contentHash, destFile.absolutePath)
        return PdfImportResult(destFile, contentHash, newlyImported = true)
    }

    fun getPdfSidecarFileByHash(contentHash: String): File =
        File(sidecarsDir(), "pdf_h_$contentHash.json")

    fun getPdfSidecarFile(pdfKey: String): File {
        val hash = sha256Short(pdfKey)
        return File(sidecarsDir(), "pdf_$hash.json")
    }

    private fun loadPdfHashMap(): MutableMap<String, String> {
        val raw = prefs.getString("pdf_hash_index", null) ?: return mutableMapOf()
        val out = mutableMapOf<String, String>()
        try {
            val obj = JSONObject(raw)
            val keys = obj.keys()
            while (keys.hasNext()) {
                val k = keys.next()
                val v = obj.optString(k, "")
                if (v.isNotBlank()) out[k] = v
            }
        } catch (_: Exception) {
        }
        return out
    }

    private fun savePdfHashMap(map: Map<String, String>) {
        val obj = JSONObject()
        for ((k, v) in map) obj.put(k, v)
        prefs.edit().putString("pdf_hash_index", obj.toString()).apply()
    }

    private fun registerPdfHashPath(hash: String, path: String) {
        if (hash.isBlank() || path.isBlank()) return
        val map = loadPdfHashMap()
        if (map[hash] != path) {
            map[hash] = path
            savePdfHashMap(map)
        }
    }

    private fun findExistingPdfByHash(hash: String, expectedSize: Long): File? {
        val map = loadPdfHashMap()
        val mapped = map[hash]?.let { File(it) }
        if (mapped != null && mapped.exists() && isInsideLibrary(mapped)) {
            return mapped
        }
        // Fallback scan by exact file size + hash (covers restored backups)
        rootDir().walkTopDown()
            .filter { it.isFile && it.extension.equals("pdf", true) && it.length() == expectedSize }
            .forEach { candidate ->
                if (sha256File(candidate) == hash) {
                    return candidate
                }
            }
        return null
    }

    // ==================== 30-DAY TRASH & RESTORE ====================

    fun moveToTrash(item: File): Boolean {
        if (!item.exists()) return false
        val rootPath = rootDir().canonicalPath
        val oldCanonical = item.canonicalPath
        val relPath = oldCanonical.removePrefix(rootPath).trimStart(File.separatorChar)
        val stamp = "${System.currentTimeMillis()}_${item.name}"
        val dst = File(trashDir(), stamp)
        if (!item.renameTo(dst)) return false
        File(trashDir(), "$stamp.trashmeta").writeText(relPath, Charsets.UTF_8)
        removeRecentByPrefix(oldCanonical)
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

    // ==================== IMPORT FILES & FONTS ====================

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
            if (outFile.extension.equals("pdf", true)) {
                registerPdfHashPath(sha256File(outFile), outFile.absolutePath)
            }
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

    // ==================== REOPEN SESSION & RECENTS ====================

    fun saveSession(state: SessionState) {
        prefs.edit()
            .putString("last_path", state.pathOrUri)
            .putString("last_title", state.title)
            .putBoolean("last_is_pdf", state.isPdf)
            .putInt("last_page", state.pageIndex)
            .putFloat("last_zoom", state.zoomScale)
            .putBoolean("reopen_on_launch", state.reopenOnLaunch)
            .putString("last_pdf_hash", state.pdfHash)
            .apply()
    }

    fun loadSession(): SessionState = SessionState(
        pathOrUri = prefs.getString("last_path", "").orEmpty(),
        title = prefs.getString("last_title", "Study Note").orEmpty(),
        isPdf = prefs.getBoolean("last_is_pdf", false),
        pageIndex = prefs.getInt("last_page", 0),
        zoomScale = prefs.getFloat("last_zoom", 1.0f),
        reopenOnLaunch = prefs.getBoolean("reopen_on_launch", true),
        pdfHash = prefs.getString("last_pdf_hash", "").orEmpty()
    )

    fun setReopenOnLaunch(enabled: Boolean) {
        prefs.edit().putBoolean("reopen_on_launch", enabled).apply()
    }

    private fun normalizeRecentKey(pathOrUri: String): String {
        val trimmed = pathOrUri.trim()
        if (trimmed.isEmpty()) return ""
        if (trimmed.startsWith("content://", ignoreCase = true)) {
            return try { Uri.decode(trimmed) } catch (_: Exception) { trimmed }
        }
        val rawPath = if (trimmed.startsWith("file://", ignoreCase = true)) {
            Uri.parse(trimmed).path ?: trimmed
        } else {
            trimmed
        }
        return if (rawPath.startsWith("/")) {
            try { File(rawPath).canonicalPath } catch (_: Exception) { rawPath }
        } else {
            rawPath
        }
    }

    private fun normalizeRecentTitle(title: String): String =
        title.trim().lowercase(Locale.ROOT).removeSuffix(".json").removeSuffix(".pdf")

    private fun isAutosavePath(normKey: String): Boolean =
        normKey.endsWith("/autosave.json", ignoreCase = true) ||
            normKey.endsWith("\\autosave.json", ignoreCase = true)

    fun addRecent(pathOrUri: String, title: String, isPdf: Boolean, pdfHash: String = "") {
        if (pathOrUri.isBlank()) return
        val normKey = normalizeRecentKey(pathOrUri)
        if (normKey.isEmpty() || isAutosavePath(normKey)) return
        val cleanTitle = title.trim().ifEmpty { if (isPdf) "PDF Document" else "Note" }
        val normTitle = normalizeRecentTitle(cleanTitle)
        val storedPath = if (pathOrUri.trim().startsWith("content://", ignoreCase = true)) {
            pathOrUri.trim()
        } else {
            normKey
        }
        val existing = getRecents().filterNot { entry ->
            val eKey = normalizeRecentKey(entry.pathOrUri)
            eKey == normKey ||
                (pdfHash.isNotBlank() && entry.pdfHash.isNotBlank() && entry.pdfHash == pdfHash) ||
                (entry.isPdf == isPdf && normTitle.isNotEmpty() && normalizeRecentTitle(entry.title) == normTitle)
        }.toMutableList()
        existing.add(
            0,
            RecentEntry(
                pathOrUri = storedPath,
                title = cleanTitle,
                isPdf = isPdf,
                lastOpenedMs = System.currentTimeMillis(),
                pdfHash = pdfHash
            )
        )
        saveRecents(existing.take(40))
    }

    fun getRecents(): List<RecentEntry> {
        val raw = prefs.getString("recent_list", null) ?: return emptyList()
        val out = mutableListOf<RecentEntry>()
        val seenKeys = hashSetOf<String>()
        val seenHashes = hashSetOf<String>()
        val seenTitles = hashSetOf<String>()
        var dirty = false
        try {
            val arr = JSONArray(raw)
            for (i in 0 until arr.length()) {
                val o = arr.optJSONObject(i) ?: continue
                val p = o.optString("p", "").trim()
                if (p.isBlank()) {
                    dirty = true
                    continue
                }
                val normKey = normalizeRecentKey(p)
                if (isAutosavePath(normKey)) {
                    dirty = true
                    continue
                }
                val isPdf = o.optBoolean("pdf", false)
                if (normKey.startsWith("/") && !File(normKey).exists()) {
                    dirty = true
                    continue
                }
                val hash = o.optString("h", "").trim()
                val title = o.optString("t", if (isPdf) "PDF Document" else "Note").trim()
                    .ifEmpty { if (isPdf) "PDF Document" else "Note" }
                val prefix = if (isPdf) "P" else "N"
                val titleSig = "$prefix:${normalizeRecentTitle(title)}"
                if (!seenKeys.add(normKey)) {
                    dirty = true
                    continue
                }
                if (hash.isNotBlank() && !seenHashes.add(hash)) {
                    dirty = true
                    continue
                }
                if (!seenTitles.add(titleSig)) {
                    dirty = true
                    continue
                }
                val storedPath = if (p.startsWith("content://", ignoreCase = true)) p else normKey
                if (storedPath != p) dirty = true
                out.add(
                    RecentEntry(
                        pathOrUri = storedPath,
                        title = title,
                        isPdf = isPdf,
                        lastOpenedMs = o.optLong("ts", 0L),
                        pdfHash = hash
                    )
                )
            }
        } catch (_: Exception) {
            return emptyList()
        }
        if (dirty) saveRecents(out)
        return out
    }

    fun getRecentPdfs(): List<RecentEntry> = getRecents().filter { it.isPdf }

    fun removeRecent(pathOrUri: String) {
        val target = normalizeRecentKey(pathOrUri)
        val filtered = getRecents().filterNot { e ->
            e.pathOrUri == pathOrUri || normalizeRecentKey(e.pathOrUri) == target
        }
        saveRecents(filtered)
    }

    private fun saveRecents(list: List<RecentEntry>) {
        val arr = JSONArray()
        list.forEach { e ->
            arr.put(JSONObject().apply {
                put("p", e.pathOrUri)
                put("t", e.title)
                put("pdf", e.isPdf)
                put("ts", e.lastOpenedMs)
                if (e.pdfHash.isNotBlank()) put("h", e.pdfHash)
            })
        }
        prefs.edit().putString("recent_list", arr.toString()).apply()
    }

    private fun removeRecentByPrefix(canonicalPrefix: String) {
        val updated = getRecents().filterNot { e ->
            e.pathOrUri == canonicalPrefix || e.pathOrUri.startsWith(canonicalPrefix + File.separator)
        }
        saveRecents(updated)
    }

    private fun remapPathsAfterChange(
        oldCanonical: String,
        newCanonical: String,
        isDirectory: Boolean,
        newSingleTitle: String?
    ) {
        fun remap(path: String): String {
            return when {
                path == oldCanonical -> newCanonical
                isDirectory && path.startsWith(oldCanonical + File.separator) ->
                    newCanonical + path.removePrefix(oldCanonical)
                else -> path
            }
        }

        // 1. Update recent entries
        val recents = getRecents().map { e ->
            val remapped = remap(e.pathOrUri)
            if (remapped != e.pathOrUri) {
                val updatedTitle = if (!isDirectory && newSingleTitle != null) newSingleTitle else e.title
                e.copy(pathOrUri = remapped, title = updatedTitle)
            } else {
                e
            }
        }
        saveRecents(recents)

        // 2. Update PDF hash index
        val hashMap = loadPdfHashMap()
        var hashChanged = false
        for ((k, v) in hashMap.toList()) {
            val remapped = remap(v)
            if (remapped != v) {
                hashMap[k] = remapped
                hashChanged = true
            }
        }
        if (hashChanged) savePdfHashMap(hashMap)

        // 3. Update last session
        val sess = loadSession()
        val remappedSess = remap(sess.pathOrUri)
        if (remappedSess != sess.pathOrUri) {
            saveSession(
                sess.copy(
                    pathOrUri = remappedSess,
                    title = if (!isDirectory && newSingleTitle != null) newSingleTitle else sess.title
                )
            )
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
                            if (top == "my_files" && outFile.extension.equals("pdf", true)) {
                                registerPdfHashPath(sha256File(outFile), outFile.absolutePath)
                            }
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

    fun sha256File(file: File): String {
        val md = MessageDigest.getInstance("SHA-256")
        val buf = ByteArray(16 * 1024)
        FileInputStream(file).use { fis ->
            var r = fis.read(buf)
            while (r > 0) {
                md.update(buf, 0, r)
                r = fis.read(buf)
            }
        }
        return md.digest().take(12).joinToString("") { "%02x".format(it) }
    }
}
