package com.fastnote.pad

import kotlin.math.abs
import android.view.Window
import android.graphics.drawable.ColorDrawable
import android.app.Dialog
import android.content.ClipData
import android.content.ClipboardManager
import android.content.ContentValues
import android.content.Context
import android.content.Intent
import android.graphics.Bitmap
import android.graphics.BlendMode
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RectF
import android.graphics.drawable.GradientDrawable
import android.graphics.pdf.PdfDocument
import android.graphics.pdf.PdfRenderer
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Environment
import android.os.Handler
import android.os.Looper
import android.os.ParcelFileDescriptor
import android.provider.DocumentsContract
import android.provider.MediaStore
import android.provider.OpenableColumns
import android.text.InputType
import android.view.Gravity
import android.view.MotionEvent
import android.view.View
import android.view.ViewGroup
import android.widget.Button
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.HorizontalScrollView
import android.widget.ImageView
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.SeekBar
import android.widget.TextView
import android.widget.Toast
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AlertDialog
import androidx.appcompat.app.AppCompatActivity
import androidx.core.content.FileProvider
import com.google.mlkit.common.model.DownloadConditions
import com.google.mlkit.common.model.RemoteModelManager
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognition
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognitionModel
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognitionModelIdentifier
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognizer
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognizerOptions
import java.io.File
import java.io.FileOutputStream
import java.io.OutputStream
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import java.util.concurrent.Executors
import kotlin.math.max
import kotlin.math.min
import kotlin.math.roundToInt

class MainActivity : AppCompatActivity() {

    private enum class Popover {
        NONE, PAGES, PEN, HIGHLIGHTER, ERASER, SHAPE, STAMP, TAPE, ARABIC, PDF
    }

    private enum class ExportFormat(val label: String, val ext: String, val mime: String) {
        PDF("PDF (All Pages)", "pdf", "application/pdf"),
        PNG("PNG (This Page)", "png", "image/png"),
        TXT("TXT (Arabic Text)", "txt", "text/plain")
    }

    private enum class ExportDestination {
        DOWNLOADS, CHOOSE_FOLDER, TELEGRAM
    }

    private data class PendingExport(
        val fileName: String,
        val format: ExportFormat,
        val shareToTelegram: Boolean = false
    )

    private data class ExportResult(
        val displayPath: String,
        val uri: Uri? = null,
        val file: File? = null
    )

    // Pastel Coquette Jnotes-inspired Palette
    private val colorBgBlush = Color.parseColor("#FFF4F8")
    private val colorBarWhite = Color.parseColor("#FFF9FB")
    private val colorCardBg = Color.parseColor("#FFFFFF")
    private val colorRoseAccent = Color.parseColor("#E91E63")
    private val colorRoseSoft = Color.parseColor("#F48FB1")
    private val colorTelegramBlue = Color.parseColor("#229ED9")
    private val colorPillBorder = Color.parseColor("#F8BBD0")
    private val colorPlumText = Color.parseColor("#542740")
    private val colorMutedText = Color.parseColor("#9C6F86")

    private val colorDarkBg = Color.parseColor("#18181F")
    private val colorDarkCard = Color.parseColor("#24242E")
    private val colorDarkBorder = Color.parseColor("#3B3B4A")
    private val colorDarkText = Color.parseColor("#F1E9F0")

    private val penPalette = listOf(
        Color.parseColor("#3D1E32"),
        Color.parseColor("#1A1A2E"),
        Color.parseColor("#D81B60"),
        Color.parseColor("#F06292"),
        Color.parseColor("#9C27B0"),
        Color.parseColor("#7E57C2"),
        Color.parseColor("#3F51B5"),
        Color.parseColor("#0288D1"),
        Color.parseColor("#00897B"),
        Color.parseColor("#43A047"),
        Color.parseColor("#F4511E"),
        Color.parseColor("#F9A825")
    )

    private val highlighterPalette = listOf(
        Color.parseColor("#FFE066"),
        Color.parseColor("#FF9EBC"),
        Color.parseColor("#B8F2C6"),
        Color.parseColor("#9ADCF9"),
        Color.parseColor("#CEB6FF"),
        Color.parseColor("#FFC199"),
        Color.parseColor("#F48FB1"),
        Color.parseColor("#D7E8A7")
    )

    private val tapePalette = listOf(
        Color.parseColor("#F8BBD0"),
        Color.parseColor("#FFE082"),
        Color.parseColor("#B2DFDB"),
        Color.parseColor("#C5CAE9"),
        Color.parseColor("#E1BEE7"),
        Color.parseColor("#FFCCBC")
    )

    private val stampOptions = listOf("★", "♥", "✿", "✓", "🎀", "✨", "🌸", "🦋", "☁️", "📌", "☾", "♡")
    private val alignLabels = listOf("Right", "Center", "Left")

    // Core Services
    private lateinit var library: FastNoteLibrary
    private val workerExecutor = Executors.newSingleThreadExecutor()
    private val mainHandler = Handler(Looper.getMainLooper())
    private val pdfLock = Any()
    private var pdfDescriptor: ParcelFileDescriptor? = null
    private var pdfRenderer: PdfRenderer? = null
    private var digitalInkRecognizer: DigitalInkRecognizer? = null
    private var digitalInkModel: DigitalInkRecognitionModel? = null

    // Document State
    private var currentNoteTitle = "Study Note"
    private var currentNoteFilePath: String? = null
    private var currentLibraryDir: File? = null
    private var isPdfOpen = false
    private var currentPdfKey: String? = null       // SHA-256 content hash of the open PDF
    private var currentPdfFilePath: String? = null  // Persistent local file path inside My Files
    private var pendingExport: PendingExport? = null
    private var lastRecognizedText = ""
    private var darkChrome = false

    // Text Style State
    private var textFontIndex = 0
    private var textColor = Color.parseColor("#3D1E32")
    private var textSizeSp = 22f
    private var textBold = false
    private var textItalic = false
    private var textUnderline = false
    private var textAlign = 0

    // Views
    private lateinit var rootFrame: FrameLayout
    private lateinit var topBar: LinearLayout
    private lateinit var dockContainer: HorizontalScrollView
    private lateinit var dockInner: LinearLayout
    private lateinit var titleTextView: TextView
    private lateinit var pageIndicatorBtn: Button
    private lateinit var filesTopBtn: Button
    private lateinit var whisperPill: TextView
    private lateinit var popoverScrim: View
    private lateinit var popoverCard: LinearLayout
    private lateinit var inkCanvas: InkCanvasView
    private lateinit var slideRail: PageSlideRailView
    private lateinit var palmShield: PalmRestShieldView

    private lateinit var iconPen: ToolIconView
    private lateinit var iconHighlighter: ToolIconView
    private lateinit var iconEraser: ToolIconView
    private lateinit var iconShape: ToolIconView
    private lateinit var iconStamp: ToolIconView
    private lateinit var iconTape: ToolIconView
    private lateinit var iconText: ToolIconView
    private lateinit var iconSlide: ToolIconView
    private lateinit var iconArabic: ToolIconView
    private lateinit var iconPdf: ToolIconView

    private var activePopover: Popover = Popover.NONE
    private val hideWhisperRunnable = Runnable {
        if (::whisperPill.isInitialized) whisperPill.visibility = View.GONE
    }

    // ==================== ACTIVITY RESULT LAUNCHERS ====================

    private val openPdfLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        if (uri != null) {
            try {
                contentResolver.takePersistableUriPermission(
                    uri,
                    Intent.FLAG_GRANT_READ_URI_PERMISSION
                )
            } catch (_: Exception) {
            }
            openPdf(uri)
        }
    }

    private val createExportLauncher = registerForActivityResult(
        ActivityResultContracts.CreateDocument("*/*")
    ) { uri: Uri? ->
        val pending = pendingExport
        pendingExport = null
        if (uri == null || pending == null) return@registerForActivityResult
        performExport(pending.fileName, pending.format, ExportDestination.CHOOSE_FOLDER, uri)
    }

    private val openFolderTreeLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocumentTree()
    ) { uri: Uri? ->
        if (uri != null) {
            library.saveLinkedTreeUri(uri)
            showSafFolderDialog(uri, DocumentsContract.getTreeDocumentId(uri), ArrayList())
        }
    }

    private val importFileLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        val target = currentLibraryDir ?: library.rootDir()
        if (uri != null) {
            val name = getDisplayNameFromUri(uri) ?: "file_${System.currentTimeMillis()}"
            val saved = library.importFileIntoDir(uri, target, name)
            showWhisper(if (saved != null) "Imported \"${saved.name}\" ✨" else "Import failed")
            if (saved != null && saved.extension.lowercase(Locale.ROOT) in listOf("ttf", "otf")) {
                library.importFontFile(uri, saved.name)
                InkCanvasView.registerImportedFonts(library.fontsDir())
            }
            showMyFilesDialog(target)
        }
    }

    private val importFontLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        if (uri != null) {
            val name = getDisplayNameFromUri(uri) ?: "custom.ttf"
            val copied = library.importFontFile(uri, name)
            if (copied != null) {
                InkCanvasView.registerImportedFonts(library.fontsDir())
                library.setDefaultFontName(copied.name)
                textFontIndex = InkCanvasView.findFontIndexByName(copied.name)
                showWhisper("Default font set to ${copied.nameWithoutExtension} ✨")
                if (activePopover == Popover.ARABIC) showPopover(Popover.ARABIC)
            } else {
                showWhisper("Pick a .ttf or .otf font file")
            }
        }
    }

    private val backupCreateLauncher = registerForActivityResult(
        ActivityResultContracts.CreateDocument("application/zip")
    ) { uri: Uri? ->
        if (uri == null) return@registerForActivityResult
        showWhisper("Creating backup ZIP…")
        workerExecutor.execute {
            try {
                contentResolver.openOutputStream(uri)?.use { out ->
                    library.exportZipBackup(out)
                } ?: throw IllegalStateException("Could not open target file")
                runOnUiThread { showWhisper("Backup saved (.zip) ✅") }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("Backup failed: ${e.localizedMessage}") }
            }
        }
    }

    private val backupRestoreLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        if (uri == null) return@registerForActivityResult
        showWhisper("Restoring backup…")
        workerExecutor.execute {
            try {
                val count = contentResolver.openInputStream(uri)?.use { inp ->
                    library.restoreZipBackup(inp)
                } ?: 0
                InkCanvasView.registerImportedFonts(library.fontsDir())
                runOnUiThread { showWhisper("Restored $count files from backup ✨") }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("Restore failed: ${e.localizedMessage}") }
            }
        }
    }

    // ==================== LIFECYCLE & EXTERNAL PDF INTENTS ====================

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        library = FastNoteLibrary(this).apply { ensureSetup() }
        currentLibraryDir = library.rootDir()
        InkCanvasView.initCustomFonts(this)
        InkCanvasView.registerImportedFonts(library.fontsDir())
        textFontIndex = InkCanvasView.findFontIndexByName(library.getDefaultFontName())
            .coerceIn(0, max(0, InkCanvasView.fontStyles.lastIndex))

        setupUi()

        val incomingPdfUri = extractPdfUriFromIntent(intent)
        if (incomingPdfUri != null) {
            openPdf(incomingPdfUri)
        } else {
            val session = library.loadSession()
            if (session.reopenOnLaunch && session.pathOrUri.isNotBlank()) {
                reopenSession(session, quietIfMissing = true)
            } else if (InkCanvasView.isFarahLoaded()) {
                showWhisper("Farah font ready ✨")
            } else {
                showWhisper("Tip: import farah.ttf via عربي → Font (.ttf)")
            }
        }
    }

    override fun onNewIntent(intent: Intent) {
        super.onNewIntent(intent)
        setIntent(intent)
        val incomingPdfUri = extractPdfUriFromIntent(intent)
        if (incomingPdfUri != null) {
            closePopover()
            openPdf(incomingPdfUri)
        }
    }

    private fun extractPdfUriFromIntent(intent: Intent?): Uri? {
        if (intent == null) return null
        return when (intent.action) {
            Intent.ACTION_VIEW -> {
                intent.data ?: intent.clipData?.takeIf { it.itemCount > 0 }?.getItemAt(0)?.uri
            }
            Intent.ACTION_SEND -> {
                val streamUri = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
                    intent.getParcelableExtra(Intent.EXTRA_STREAM, Uri::class.java)
                } else {
                    @Suppress("DEPRECATION")
                    intent.getParcelableExtra(Intent.EXTRA_STREAM)
                }
                streamUri ?: intent.clipData?.takeIf { it.itemCount > 0 }?.getItemAt(0)?.uri
            }
            else -> null
        }
    }

    override fun onPause() {
        super.onPause()
        saveCurrentSessionState()
    }

    override fun onDestroy() {
        super.onDestroy()
        mainHandler.removeCallbacks(hideWhisperRunnable)
        closePdfResources()
        try {
            digitalInkRecognizer?.close()
        } catch (_: Exception) {
        }
        workerExecutor.shutdownNow()
    }

    private fun saveCurrentSessionState() {
        val page = inkCanvas.getCurrentVisiblePage()
        val zoom = inkCanvas.getZoomScale()
        val reopenEnabled = library.loadSession().reopenOnLaunch
        if (isPdfOpen && !currentPdfKey.isNullOrBlank()) {
            val hash = currentPdfKey!!
            val sidecar = library.getPdfSidecarFileByHash(hash)
            if (inkCanvas.isDirty() || !sidecar.exists()) {
                saveNoteToFile(sidecar, currentNoteTitle, quiet = true)
                inkCanvas.markClean()
            }
            val savedPath = currentPdfFilePath ?: hash
            library.saveSession(
                FastNoteLibrary.SessionState(
                    pathOrUri = savedPath,
                    title = currentNoteTitle,
                    isPdf = true,
                    pageIndex = page,
                    zoomScale = zoom,
                    reopenOnLaunch = reopenEnabled,
                    pdfHash = hash
                )
            )
            library.addRecent(savedPath, currentNoteTitle, isPdf = true, pdfHash = hash)
        } else if (inkCanvas.hasAnyContent() || currentNoteFilePath != null) {
            val target = currentNoteFilePath?.let { File(it) } ?: autosaveFile()
            if (inkCanvas.isDirty() || !target.exists()) {
                saveNoteToFile(target, currentNoteTitle, quiet = true)
                inkCanvas.markClean()
            }
            library.saveSession(
                FastNoteLibrary.SessionState(
                    pathOrUri = target.absolutePath,
                    title = currentNoteTitle,
                    isPdf = false,
                    pageIndex = page,
                    zoomScale = zoom,
                    reopenOnLaunch = reopenEnabled
                )
            )
            if (target != autosaveFile()) {
                library.addRecent(target.absolutePath, currentNoteTitle, isPdf = false)
            }
        }
    }

    private fun autosaveFile(): File {
        val dir = File(filesDir, "saved_notes").apply { if (!exists()) mkdirs() }
        return File(dir, "autosave.json")
    }

    private fun reopenSession(session: FastNoteLibrary.SessionState, quietIfMissing: Boolean = false) {
        if (session.pathOrUri.isBlank()) return
        if (session.isPdf) {
            try {
                if (session.pathOrUri.startsWith("/")) {
                    val f = File(session.pathOrUri)
                    if (f.exists()) {
                        openPdf(Uri.fromFile(f), restorePage = session.pageIndex, restoreZoom = session.zoomScale)
                    } else if (!quietIfMissing) {
                        showWhisper("PDF file not found")
                    }
                } else {
                    openPdf(Uri.parse(session.pathOrUri), restorePage = session.pageIndex, restoreZoom = session.zoomScale)
                }
            } catch (_: Exception) {
                if (!quietIfMissing) showWhisper("Could not reopen PDF")
            }
        } else {
            val f = File(session.pathOrUri)
            if (f.exists()) {
                loadNoteFromFile(f, restorePage = session.pageIndex, restoreZoom = session.zoomScale)
            } else if (!quietIfMissing) {
                showWhisper("File not found")
            }
        }
    }

    // ==================== UI SETUP ====================

    private fun setupUi() {
        rootFrame = FrameLayout(this)
        rootFrame.setBackgroundColor(colorBgBlush)

        val mainCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
        }

        // Top Bar
        topBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(10), dp(6), dp(10), dp(6))
            elevation = dp(4).toFloat()
            background = makeCardBg(colorBarWhite, colorPillBorder, 0f)
        }

        titleTextView = TextView(this).apply {
            text = currentNoteTitle
            textSize = 15f
            setTextColor(colorPlumText)
            paint.isFakeBoldText = true
            setPadding(dp(6), dp(6), dp(8), dp(6))
            maxLines = 1
            setOnClickListener { showRenameDialog() }
        }
        topBar.addView(titleTextView, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))

        pageIndicatorBtn = makeSmallBarButton("1 / 1") { togglePopover(Popover.PAGES) }
        topBar.addView(pageIndicatorBtn, LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, dp(34)).apply {
            marginEnd = dp(5)
        })

        topBar.addView(makeSmallBarButton("↶") { inkCanvas.undo() }, LinearLayout.LayoutParams(dp(38), dp(34)).apply {
            marginEnd = dp(4)
        })
        topBar.addView(makeSmallBarButton("↷") { inkCanvas.redo() }, LinearLayout.LayoutParams(dp(38), dp(34)).apply {
            marginEnd = dp(5)
        })

        filesTopBtn = makeSmallBarButton("📂 Files") { showMyFilesDialog(currentLibraryDir ?: library.rootDir()) }
        topBar.addView(filesTopBtn, LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, dp(34)))

        mainCol.addView(topBar, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))

        // Canvas + Right Slide Rail
        val canvasHost = FrameLayout(this)
        inkCanvas = InkCanvasView(this)
        inkCanvas.onCanvasInteractionStarted = {
            if (activePopover != Popover.NONE) closePopover()
        }
        inkCanvas.onPageChanged = { pageIdx, total ->
            pageIndicatorBtn.text = "${pageIdx + 1} / $total"
            slideRail.setPageInfo(pageIdx, total)
        }
        inkCanvas.onTextTapEmpty = { pageIdx, lx, ly ->
            showTextStickerDialog(pageIdx, null, lx, ly)
        }
        inkCanvas.onStickerDoubleTap = { pageIdx, sticker ->
            showTextStickerDialog(pageIdx, sticker, sticker.x, sticker.y)
        }
        canvasHost.addView(inkCanvas, FrameLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))
        palmShield = PalmRestShieldView(this).apply {
            visibility = View.GONE
        }
        canvasHost.addView(
            palmShield,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                dp(116),
                Gravity.BOTTOM
            )
        )
        inkCanvas.onGestureUndoRedo = { isRedo, ok ->
            if (isRedo) {
                showWhisper(if (ok) "↪ Redo (3-finger tap)" else "Nothing to redo")
            } else {
                showWhisper(if (ok) "↩ Undo (2-finger tap)" else "Nothing to undo")
            }
        }

        slideRail = PageSlideRailView(this)
        slideRail.onScrubToPage = { idx -> inkCanvas.scrollToPage(idx) }
        canvasHost.addView(
            slideRail,
            FrameLayout.LayoutParams(dp(26), ViewGroup.LayoutParams.MATCH_PARENT, Gravity.END).apply {
                topMargin = dp(24)
                bottomMargin = dp(24)
                marginEnd = dp(4)
            }
        )

        mainCol.addView(canvasHost, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f))

        // Bottom Floating Tool Dock
        dockContainer = HorizontalScrollView(this).apply {
            isHorizontalScrollBarEnabled = false
            setPadding(dp(8), dp(6), dp(8), dp(8))
            elevation = dp(6).toFloat()
            setBackgroundColor(colorBarWhite)
        }
        dockInner = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }

        iconPen = makeDockIcon(ToolIconView.IconKind.PEN, "Pen") {
            if (inkCanvas.getMode() in listOf(
                    InkCanvasView.ToolMode.PEN,
                    InkCanvasView.ToolMode.PENCIL,
                    InkCanvasView.ToolMode.FOUNTAIN,
                    InkCanvasView.ToolMode.GLOW,
                    InkCanvasView.ToolMode.DASHED
                )
            ) {
                togglePopover(Popover.PEN)
            } else {
                inkCanvas.setMode(InkCanvasView.ToolMode.PEN)
                closePopover()
            }
            refreshToolbarVisuals()
        }
        iconHighlighter = makeDockIcon(ToolIconView.IconKind.HIGHLIGHTER, "Hi") {
            if (inkCanvas.getMode() == InkCanvasView.ToolMode.HIGHLIGHTER) togglePopover(Popover.HIGHLIGHTER)
            else { inkCanvas.setMode(InkCanvasView.ToolMode.HIGHLIGHTER); closePopover() }
            refreshToolbarVisuals()
        }
        iconEraser = makeDockIcon(ToolIconView.IconKind.ERASER, "Erase") {
            if (inkCanvas.getMode() == InkCanvasView.ToolMode.ERASER) togglePopover(Popover.ERASER)
            else { inkCanvas.setMode(InkCanvasView.ToolMode.ERASER); closePopover() }
            refreshToolbarVisuals()
        }
        iconShape = makeDockIcon(ToolIconView.IconKind.SHAPE, "Shape") {
            if (inkCanvas.getMode() == InkCanvasView.ToolMode.SHAPE) togglePopover(Popover.SHAPE)
            else { inkCanvas.setMode(InkCanvasView.ToolMode.SHAPE); closePopover() }
            refreshToolbarVisuals()
        }
        iconStamp = makeDockIcon(ToolIconView.IconKind.STAMP, "Stamp") {
            if (inkCanvas.getMode() == InkCanvasView.ToolMode.STAMP) togglePopover(Popover.STAMP)
            else { inkCanvas.setMode(InkCanvasView.ToolMode.STAMP); closePopover() }
            refreshToolbarVisuals()
        }
        iconTape = makeDockIcon(ToolIconView.IconKind.TAPE, "Tape") {
            if (inkCanvas.getMode() == InkCanvasView.ToolMode.TAPE) togglePopover(Popover.TAPE)
            else { inkCanvas.setMode(InkCanvasView.ToolMode.TAPE); closePopover() }
            refreshToolbarVisuals()
        }
        iconText = makeDockIcon(ToolIconView.IconKind.TEXT, "Text") {
            inkCanvas.setMode(InkCanvasView.ToolMode.TEXT)
            closePopover()
            showWhisper("Tap page to add text · double-tap to edit")
            refreshToolbarVisuals()
        }
        iconSlide = makeDockIcon(ToolIconView.IconKind.SLIDE, "Scroll") {
            if (inkCanvas.getMode() == InkCanvasView.ToolMode.READ_SCROLL) {
                inkCanvas.setMode(inkCanvas.getLastWritingMode())
            } else {
                inkCanvas.setMode(InkCanvasView.ToolMode.READ_SCROLL)
                showWhisper("Scroll mode · tap Study Tape to peek")
            }
            closePopover()
            refreshToolbarVisuals()
        }
        iconArabic = makeDockIcon(ToolIconView.IconKind.ARABIC, "عربي") {
            togglePopover(Popover.ARABIC)
        }
        iconPdf = makeDockIcon(ToolIconView.IconKind.PDF, "PDF") {
            togglePopover(Popover.PDF)
        }

        val allIcons = listOf(
            iconPen, iconHighlighter, iconEraser, iconShape,
            iconStamp, iconTape, iconText, iconSlide, iconArabic, iconPdf
        )
        for (ic in allIcons) {
            dockInner.addView(ic, LinearLayout.LayoutParams(dp(48), dp(48)).apply {
                marginEnd = dp(6)
            })
        }
        dockContainer.addView(dockInner)
        mainCol.addView(dockContainer, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))

        rootFrame.addView(mainCol, FrameLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))

        // Popover overlay scrim & card
        popoverScrim = View(this).apply {
            setBackgroundColor(Color.argb(60, 40, 18, 32))
            visibility = View.GONE
            setOnClickListener { closePopover() }
        }
        rootFrame.addView(popoverScrim, FrameLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT))

        val cardScroll = ScrollView(this)
        popoverCard = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(14), dp(12), dp(14), dp(14))
            background = makeCardBg(colorCardBg, colorPillBorder, dp(18).toFloat())
            elevation = dp(10).toFloat()
            visibility = View.GONE
        }
        cardScroll.addView(popoverCard)
        rootFrame.addView(
            cardScroll,
            FrameLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.BOTTOM).apply {
                leftMargin = dp(14)
                rightMargin = dp(14)
                bottomMargin = dp(70)
            }
        )

        // Status Whisper Toast Pill
        whisperPill = TextView(this).apply {
            visibility = View.GONE
            textSize = 13f
            setTextColor(Color.WHITE)
            setPadding(dp(14), dp(7), dp(14), dp(7))
            background = makeCardBg(Color.argb(225, 84, 39, 64), colorRoseSoft, dp(20).toFloat())
            elevation = dp(12).toFloat()
        }
        rootFrame.addView(
            whisperPill,
            FrameLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT, Gravity.TOP or Gravity.CENTER_HORIZONTAL).apply {
                topMargin = dp(56)
            }
        )

        setContentView(rootFrame)
        refreshToolbarVisuals()
    }

    private fun makeDockIcon(kind: ToolIconView.IconKind, desc: String, onClick: () -> Unit): ToolIconView =
        ToolIconView(this, kind).apply {
            contentDescription = desc
            setOnClickListener { onClick() }
        }

    private fun makeSmallBarButton(label: String, onClick: () -> Unit): Button = Button(this).apply {
        text = label
        isAllCaps = false
        textSize = 12f
        setTextColor(if (darkChrome) colorDarkText else colorPlumText)
        setPadding(dp(8), 0, dp(8), 0)
        background = makeCardBg(
            if (darkChrome) colorDarkCard else Color.WHITE,
            if (darkChrome) colorDarkBorder else colorPillBorder,
            dp(12).toFloat()
        )
        setOnClickListener { onClick() }
    }

    private fun refreshToolbarVisuals() {
        val m = inkCanvas.getMode()
        val penActive = m in listOf(
            InkCanvasView.ToolMode.PEN, InkCanvasView.ToolMode.PENCIL,
            InkCanvasView.ToolMode.FOUNTAIN, InkCanvasView.ToolMode.GLOW,
            InkCanvasView.ToolMode.DASHED
        )
        iconPen.setSelectedState(penActive, inkCanvas.getColor(), darkChrome)
        iconHighlighter.setSelectedState(m == InkCanvasView.ToolMode.HIGHLIGHTER, inkCanvas.getHighlighterColor(), darkChrome)
        iconEraser.setSelectedState(m == InkCanvasView.ToolMode.ERASER, colorRoseAccent, darkChrome)
        iconShape.setSelectedState(m == InkCanvasView.ToolMode.SHAPE, inkCanvas.getColor(), darkChrome)
        iconStamp.setSelectedState(m == InkCanvasView.ToolMode.STAMP, colorRoseAccent, darkChrome)
        iconTape.setSelectedState(m == InkCanvasView.ToolMode.TAPE, inkCanvas.getTapeColor(), darkChrome)
        iconText.setSelectedState(m == InkCanvasView.ToolMode.TEXT, colorRoseAccent, darkChrome)
        iconSlide.setSelectedState(m == InkCanvasView.ToolMode.READ_SCROLL, colorRoseAccent, darkChrome)
        iconArabic.setSelectedState(activePopover == Popover.ARABIC, colorRoseAccent, darkChrome)
        iconPdf.setSelectedState(activePopover == Popover.PDF, colorTelegramBlue, darkChrome)

        topBar.background = makeCardBg(
            if (darkChrome) colorDarkCard else colorBarWhite,
            if (darkChrome) colorDarkBorder else colorPillBorder,
            0f
        )
        dockContainer.setBackgroundColor(if (darkChrome) colorDarkCard else colorBarWhite)
        titleTextView.setTextColor(if (darkChrome) colorDarkText else colorPlumText)
        slideRail.setDarkMode(darkChrome)
        pageIndicatorBtn.setTextColor(if (darkChrome) colorDarkText else colorPlumText)
        filesTopBtn.setTextColor(if (darkChrome) colorDarkText else colorPlumText)
    }

    private fun applyNightChrome(enabled: Boolean) {
        darkChrome = enabled
        if (enabled && !isPdfOpen) {
            inkCanvas.setPaperStyle(InkCanvasView.PaperStyle.DARK)
        } else if (!enabled && inkCanvas.getPaperStyle() == InkCanvasView.PaperStyle.DARK && !isPdfOpen) {
            inkCanvas.setPaperStyle(InkCanvasView.PaperStyle.PINK_LINED)
        }
        refreshToolbarVisuals()
    }

    private fun showWhisper(msg: String) {
        mainHandler.removeCallbacks(hideWhisperRunnable)
        whisperPill.text = msg
        whisperPill.visibility = View.VISIBLE
        mainHandler.postDelayed(hideWhisperRunnable, 2600L)
    }

    // ==================== POPOVERS ====================

    private fun togglePopover(target: Popover) {
        if (activePopover == target) closePopover() else showPopover(target)
    }

    private fun closePopover() {
        activePopover = Popover.NONE
        popoverScrim.visibility = View.GONE
        popoverCard.visibility = View.GONE
        refreshToolbarVisuals()
    }

    private fun showPopover(target: Popover) {
        activePopover = target
        popoverCard.removeAllViews()
        popoverCard.background = makeCardBg(
            if (darkChrome) colorDarkCard else colorCardBg,
            if (darkChrome) colorDarkBorder else colorPillBorder,
            dp(18).toFloat()
        )
        when (target) {
            Popover.PAGES -> buildPagesPopover(popoverCard)
            Popover.PEN -> buildPenPopover(popoverCard)
            Popover.HIGHLIGHTER -> buildHighlighterPopover(popoverCard)
            Popover.ERASER -> buildEraserPopover(popoverCard)
            Popover.SHAPE -> buildShapePopover(popoverCard)
            Popover.STAMP -> buildStampPopover(popoverCard)
            Popover.TAPE -> buildTapePopover(popoverCard)
            Popover.ARABIC -> buildArabicPopover(popoverCard)
            Popover.PDF -> buildPdfPopover(popoverCard)
            Popover.NONE -> {}
        }
        popoverScrim.visibility = View.VISIBLE
        popoverCard.visibility = View.VISIBLE
        refreshToolbarVisuals()
    }

    private fun buildPagesPopover(card: LinearLayout) {
        val cur = inkCanvas.getCurrentVisiblePage()
        card.addView(makeSectionLabel("Pages & Notebook (${cur + 1}/${inkCanvas.getPageCount()})"))

        val r1 = makeChipRow()
        r1.addView(makeChip("🗂 Page Grid") { closePopover(); showPageGridDialog() })
        r1.addView(makeChip(if (inkCanvas.isPageBookmarked(cur)) "★ Unstar" else "☆ Star") {
            val starred = inkCanvas.toggleBookmark(cur)
            showWhisper(if (starred) "Page ${cur + 1} bookmarked ★" else "Bookmark removed")
            showPopover(Popover.PAGES)
        })
        r1.addView(makeChip(if (darkChrome) "☀ Light" else "🌙 Dark") {
            applyNightChrome(!darkChrome)
            showPopover(Popover.PAGES)
        })
        card.addView(wrapHorizontal(r1))

        val r2 = makeChipRow()
        if (!isPdfOpen) {
            r2.addView(makeChip("+ Blank Page") { inkCanvas.addBlankPage(); closePopover() })
            r2.addView(makeChip("Duplicate") { inkCanvas.duplicatePage(cur); closePopover() })
            r2.addView(makeChip("Insert After") { inkCanvas.insertBlankPageAt(cur + 1); closePopover() })
        }
        r2.addView(makeChip("Rename") { closePopover(); showRenameDialog() })
        r2.addView(makeChip("New Note") {
            saveCurrentSessionState()
            closePdfResources()
            isPdfOpen = false
            currentPdfKey = null
            currentPdfFilePath = null
            currentNoteFilePath = null
            currentNoteTitle = "Study Note"
            titleTextView.text = currentNoteTitle
            inkCanvas.startBlankNotebook(if (darkChrome) InkCanvasView.PaperStyle.DARK else InkCanvasView.PaperStyle.PINK_LINED)
            closePopover()
        })
        card.addView(wrapHorizontal(r2))

        if (!isPdfOpen) {
            card.addView(makeSectionLabel("Paper Style"))
            val pRow = makeChipRow()
            for (st in InkCanvasView.PaperStyle.values()) {
                val active = inkCanvas.getPaperStyle() == st
                pRow.addView(makeChip(st.label, active) {
                    inkCanvas.setPaperStyle(st)
                    darkChrome = (st == InkCanvasView.PaperStyle.DARK)
                    refreshToolbarVisuals()
                    showPopover(Popover.PAGES)
                })
            }
            card.addView(wrapHorizontal(pRow))
        }

        val r3 = makeChipRow()
        r3.addView(makeChip("💾 Save Note") { closePopover(); showSaveNoteDialog() })
        r3.addView(makeChip("📂 My Files") { closePopover(); showMyFilesDialog(currentLibraryDir ?: library.rootDir()) })
        r3.addView(makeChip("🕒 Recent PDFs") { closePopover(); showMyFilesDialog(library.rootDir(), showRecentPdfsTab = true) })
        r3.addView(makeChip("↩ Reopen Last") { closePopover(); reopenSession(library.loadSession()) })
        card.addView(wrapHorizontal(r3))
    }

    private fun buildPenPopover(card: LinearLayout) {
        card.addView(makeSectionLabel("Pen Style"))
        val row = makeChipRow()
        val modes = listOf(
            "Pen" to InkCanvasView.ToolMode.PEN,
            "Pencil" to InkCanvasView.ToolMode.PENCIL,
            "Fountain" to InkCanvasView.ToolMode.FOUNTAIN,
            "Glow" to InkCanvasView.ToolMode.GLOW,
            "Dashed" to InkCanvasView.ToolMode.DASHED
        )
        for ((lbl, mode) in modes) {
            row.addView(makeChip(lbl, inkCanvas.getMode() == mode) {
                inkCanvas.setMode(mode)
                showPopover(Popover.PEN)
            })
        }
        card.addView(wrapHorizontal(row))

        card.addView(makeSectionLabel("Ink Color"))
        card.addView(makeColorRow(penPalette, inkCanvas.getColor()) {
            inkCanvas.setColor(it); refreshToolbarVisuals()
        })

        card.addView(makeSliderRow("Width", 2, 24, inkCanvas.getPenWidth().roundToInt()) {
            inkCanvas.setPenWidth(it.toFloat())
        })
        card.addView(makeSliderRow("Neatness (Smoothing)", 0, 3, inkCanvas.getNeatnessPasses()) {
            inkCanvas.setNeatnessPasses(it)
        })

        val extra = makeChipRow()
        extra.addView(makeChip("🎯 Stabilizer: ${inkCanvas.getStabilizerLevel().label}", inkCanvas.getStabilizerLevel() != InkCanvasView.StabilizerLevel.OFF) {
            val all = InkCanvasView.StabilizerLevel.values()
            inkCanvas.setStabilizerLevel(all[(inkCanvas.getStabilizerLevel().ordinal + 1) % all.size])
            showPopover(Popover.PEN)
        })
        extra.addView(makeChip("📏 Hold Line: ${if (inkCanvas.isHoldStraightenEnabled()) "ON" else "OFF"}", inkCanvas.isHoldStraightenEnabled()) {
            inkCanvas.setHoldStraightenEnabled(!inkCanvas.isHoldStraightenEnabled())
            showPopover(Popover.PEN)
        })
        extra.addView(makeChip(if (inkCanvas.isStylusOnlyMode()) "Stylus Only: ON" else "Stylus Only: OFF", inkCanvas.isStylusOnlyMode()) {
            inkCanvas.setStylusOnlyMode(!inkCanvas.isStylusOnlyMode())
            showPopover(Popover.PEN)
        })
        card.addView(wrapHorizontal(extra))
    }

    private fun buildHighlighterPopover(card: LinearLayout) {
        card.addView(makeSectionLabel("Highlighter"))
        card.addView(makeColorRow(highlighterPalette, inkCanvas.getHighlighterColor()) {
            inkCanvas.setHighlighterColor(it); refreshToolbarVisuals()
        })
        card.addView(makeSliderRow("Width", 12, 60, inkCanvas.getHighlighterWidth().roundToInt()) {
            inkCanvas.setHighlighterWidth(it.toFloat())
        })
        card.addView(makeSliderRow("Opacity", 50, 200, inkCanvas.getHighlighterAlpha()) {
            inkCanvas.setHighlighterAlpha(it)
        })
        val r = makeChipRow()
        r.addView(makeChip(if (inkCanvas.isStraightHighlighter()) "Straight Line: ON" else "Freehand", inkCanvas.isStraightHighlighter()) {
            inkCanvas.setStraightHighlighter(!inkCanvas.isStraightHighlighter())
            showPopover(Popover.HIGHLIGHTER)
        })
        card.addView(wrapHorizontal(r))
    }

    private fun buildEraserPopover(card: LinearLayout) {
        card.addView(makeSectionLabel("Eraser"))
        val r = makeChipRow()
        r.addView(makeChip("Spot Eraser", !inkCanvas.isStrokeEraserEnabled()) {
            inkCanvas.setStrokeEraserEnabled(false); showPopover(Popover.ERASER)
        })
        r.addView(makeChip("Whole Stroke", inkCanvas.isStrokeEraserEnabled()) {
            inkCanvas.setStrokeEraserEnabled(true); showPopover(Popover.ERASER)
        })
        r.addView(makeChip("Clear Page") {
            inkCanvas.clearPage()
            closePopover()
            showWhisper("Page cleared (Undo available)")
        })
        card.addView(wrapHorizontal(r))
        card.addView(makeSliderRow("Eraser Size", 12, 85, inkCanvas.getEraserWidth().roundToInt()) {
            inkCanvas.setEraserWidth(it.toFloat())
        })
    }

    private fun buildShapePopover(card: LinearLayout) {
        card.addView(makeSectionLabel("Direct Shapes"))
        val r = makeChipRow()
        for (k in InkCanvasView.ShapeKind.values()) {
            r.addView(makeChip(k.label, inkCanvas.getShapeKind() == k) {
                inkCanvas.setShapeKind(k); inkCanvas.setMode(InkCanvasView.ToolMode.SHAPE); closePopover()
            })
        }
        card.addView(wrapHorizontal(r))
        card.addView(makeColorRow(penPalette, inkCanvas.getColor()) { inkCanvas.setColor(it) })
        card.addView(makeSliderRow("Line Width", 2, 18, inkCanvas.getPenWidth().roundToInt()) {
            inkCanvas.setPenWidth(it.toFloat())
        })
    }

    private fun buildStampPopover(card: LinearLayout) {
        card.addView(makeSectionLabel("Cute Stamps"))
        val r = makeChipRow()
        for (sym in stampOptions) {
            r.addView(makeChip(sym, inkCanvas.getStamp() == sym) {
                inkCanvas.setStamp(sym); inkCanvas.setMode(InkCanvasView.ToolMode.STAMP); closePopover()
            })
        }
        card.addView(wrapHorizontal(r))
        card.addView(makeSliderRow("Stamp Size", 26, 110, inkCanvas.getStampSize().roundToInt()) {
            inkCanvas.setStampSize(it.toFloat())
        })
    }

    private fun buildTapePopover(card: LinearLayout) {
        card.addView(makeSectionLabel("Study Tape (Active Recall)"))
        card.addView(makeColorRow(tapePalette, inkCanvas.getTapeColor()) {
            inkCanvas.setTapeColor(it); refreshToolbarVisuals()
        })
        val r = makeChipRow()
        r.addView(makeChip("Reveal Page") {
            inkCanvas.revealAllTapesOnPage(inkCanvas.getCurrentVisiblePage())
            closePopover()
        })
        r.addView(makeChip("Hide Page") {
            inkCanvas.hideAllTapesOnPage(inkCanvas.getCurrentVisiblePage())
            closePopover()
        })
        card.addView(wrapHorizontal(r))
    }

    private fun buildArabicPopover(card: LinearLayout) {
        card.addView(makeSectionLabel("عربي Auto — Offline Arabic Handwriting & Fonts"))

        val rTop = makeChipRow()
        rTop.addView(makeChip("✨ Convert Page to Arabic", active = true) { recognizeCurrentPageArabic() })
        rTop.addView(makeChip("➕ Font (.ttf/.otf)") { importFontLauncher.launch(arrayOf("*/*")) })
        rTop.addView(makeChip("Fonts") { closePopover(); showFontManagerDialog() })
        card.addView(wrapHorizontal(rTop))

        val fontName = InkCanvasView.fontStyles.getOrNull(textFontIndex)?.label ?: "Farah (فرح)"
        val rFont = makeChipRow()
        rFont.addView(makeChip("Font: $fontName") {
            if (InkCanvasView.fontStyles.isNotEmpty()) {
                textFontIndex = (textFontIndex + 1) % InkCanvasView.fontStyles.size
                showPopover(Popover.ARABIC)
            }
        })
        rFont.addView(makeChip("B", textBold) { textBold = !textBold; showPopover(Popover.ARABIC) })
        rFont.addView(makeChip("I", textItalic) { textItalic = !textItalic; showPopover(Popover.ARABIC) })
        rFont.addView(makeChip("U", textUnderline) { textUnderline = !textUnderline; showPopover(Popover.ARABIC) })
        rFont.addView(makeChip(alignLabels[textAlign % alignLabels.size]) {
            textAlign = (textAlign + 1) % alignLabels.size; showPopover(Popover.ARABIC)
        })
        card.addView(wrapHorizontal(rFont))

        if (lastRecognizedText.isNotBlank()) {
            val preview = TextView(this).apply {
                text = lastRecognizedText
                textSize = 18f
                textDirection = View.TEXT_DIRECTION_ANY_RTL
                setTextColor(if (darkChrome) colorDarkText else colorPlumText)
                typeface = InkCanvasView.resolveTypeface(textFontIndex, textBold, textItalic)
                if (InkCanvasView.isCustomFont(textFontIndex)) {
                    paint.isFakeBoldText = textBold
                    paint.textSkewX = if (textItalic) -0.22f else 0f
                }
                setPadding(dp(10), dp(8), dp(10), dp(8))
                background = makeCardBg(if (darkChrome) colorDarkBg else colorBgBlush, colorPillBorder, dp(10).toFloat())
            }
            card.addView(preview, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT).apply {
                topMargin = dp(8)
            })

            val rAct = makeChipRow()
            rAct.addView(makeChip("Copy") { copyToClipboard(lastRecognizedText); showWhisper("Copied Arabic text") })
            rAct.addView(makeChip("Place on Page", active = true) {
                val pIdx = inkCanvas.getCurrentVisiblePage()
                inkCanvas.addOrUpdateSticker(
                    pIdx,
                    InkCanvasView.TextSticker(
                        id = 0L,
                        text = lastRecognizedText,
                        x = 120f,
                        y = 140f,
                        color = if (darkChrome) colorDarkText else textColor,
                        sizeSp = textSizeSp,
                        fontIndex = textFontIndex,
                        bold = textBold,
                        italic = textItalic,
                        underline = textUnderline,
                        align = textAlign
                    ),
                    isNew = true
                )
                closePopover()
            })
            card.addView(wrapHorizontal(rAct))
        }
    }

    private fun buildPdfPopover(card: LinearLayout) {
        card.addView(makeSectionLabel("PDF, Save & Share"))
        val r1 = makeChipRow()
        r1.addView(makeChip("📄 Open PDF", active = true) {
            closePopover()
            openPdfLauncher.launch(arrayOf("application/pdf"))
        })
        r1.addView(makeChip("🕒 Recent PDFs") {
            closePopover()
            showMyFilesDialog(library.rootDir(), showRecentPdfsTab = true)
        })
        if (isPdfOpen && !currentPdfFilePath.isNullOrBlank()) {
            val f = File(currentPdfFilePath!!)
            if (f.exists()) {
                r1.addView(makeChip("📁 Move to Folder") {
                    closePopover()
                    showMoveToFolderDialog(f, f.parentFile ?: library.rootDir(), returnToDialog = false)
                })
            }
        }
        r1.addView(makeChip("Telegram", active = true, activeColor = colorTelegramBlue) {
            closePopover()
            showSaveExportDialog(ExportFormat.PDF, shareToTelegram = true)
        })
        card.addView(wrapHorizontal(r1))

        val r2 = makeChipRow()
        r2.addView(makeChip("Save As…") {
            closePopover()
            showSaveExportDialog(ExportFormat.PDF, shareToTelegram = false)
        })
        r2.addView(makeChip("Export PNG") {
            closePopover()
            showSaveExportDialog(ExportFormat.PNG, shareToTelegram = false)
        })
        r2.addView(makeChip("Export TXT") {
            closePopover()
            showSaveExportDialog(ExportFormat.TXT, shareToTelegram = false)
        })
        r2.addView(makeChip("Backup ZIP") {
            closePopover()
            showBackupDialog()
        })
        r2.addView(makeChip("Rename") {
            closePopover()
            showRenameDialog()
        })
        r2.addView(makeChip("🖐️ Palm Shield", active = (palmShield.visibility == View.VISIBLE)) {
            palmShield.visibility = if (palmShield.visibility == View.VISIBLE) View.GONE else View.VISIBLE
            showPopover(Popover.PDF)
            showWhisper(
                if (palmShield.visibility == View.VISIBLE) "Palm rest active — drag top bar to resize!"
                else "Palm shield hidden"
            )
        })
        card.addView(wrapHorizontal(r2))
    }

    // ==================== TEXT STICKER EDITOR ====================

    private fun showTextStickerDialog(pageIdx: Int, existing: InkCanvasView.TextSticker?, x: Float, y: Float) {
        val box = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(16), dp(10), dp(16), dp(6))
        }
        val input = EditText(this).apply {
            hint = "Type Arabic or English…"
            setText(existing?.text.orEmpty())
            textDirection = View.TEXT_DIRECTION_ANY_RTL
            minLines = 2
            textSize = 18f
            typeface = InkCanvasView.resolveTypeface(existing?.fontIndex ?: textFontIndex, existing?.bold ?: textBold, existing?.italic ?: textItalic)
        }
        box.addView(input)

        val builder = AlertDialog.Builder(this)
            .setTitle(if (existing == null) "Add Text" else "Edit Text")
            .setView(box)
            .setPositiveButton("Place") { _, _ ->
                val txt = input.text.toString().trim()
                if (txt.isNotEmpty()) {
                    val sticker = (existing ?: InkCanvasView.TextSticker(
                        id = 0L,
                        text = txt,
                        x = x,
                        y = y,
                        color = if (darkChrome) colorDarkText else textColor,
                        sizeSp = textSizeSp,
                        fontIndex = textFontIndex,
                        bold = textBold,
                        italic = textItalic,
                        underline = textUnderline,
                        align = textAlign
                    )).copy(text = txt)
                    inkCanvas.addOrUpdateSticker(pageIdx, sticker, isNew = existing == null)
                }
            }
            .setNegativeButton("Cancel", null)
        if (existing != null) {
            builder.setNeutralButton("Delete") { _, _ ->
                inkCanvas.deleteSelectedSticker()
            }
        }
        builder.show()
    }

    // ==================== OFFLINE ARABIC RECOGNITION (ML KIT 19.0.0) ====================

    private fun recognizeCurrentPageArabic() {
        val pIdx = inkCanvas.getCurrentVisiblePage()
        val ink = inkCanvas.exportInkForRecognition(pIdx)
        if (ink.strokes.isEmpty()) {
            showWhisper("Write some Arabic ink on the page first")
            return
        }
        showWhisper("Preparing offline Arabic model…")
        val modelId = DigitalInkRecognitionModelIdentifier.fromLanguageTag("ar")
        if (modelId == null) {
            showWhisper("Arabic model unavailable")
            return
        }
        val model = digitalInkModel ?: DigitalInkRecognitionModel.builder(modelId).build().also {
            digitalInkModel = it
        }
        val remoteMgr = RemoteModelManager.getInstance()
        remoteMgr.isModelDownloaded(model)
            .addOnSuccessListener { downloaded ->
                if (downloaded) {
                    runRecognition(model, ink)
                } else {
                    showWhisper("Downloading Arabic model (~20 MB once)…")
                    remoteMgr.download(model, DownloadConditions.Builder().build())
                        .addOnSuccessListener { runRecognition(model, ink) }
                        .addOnFailureListener { e -> showWhisper("Model download failed: ${e.localizedMessage}") }
                }
            }
            .addOnFailureListener { e -> showWhisper("Recognition check failed: ${e.localizedMessage}") }
    }

    private fun runRecognition(model: DigitalInkRecognitionModel, ink: com.google.mlkit.vision.digitalink.recognition.Ink) {
        val recognizer = digitalInkRecognizer ?: DigitalInkRecognition.getClient(
            DigitalInkRecognizerOptions.builder(model).build()
        ).also { digitalInkRecognizer = it }
        recognizer.recognize(ink)
            .addOnSuccessListener { result ->
                val text = result.candidates.firstOrNull()?.text.orEmpty().trim()
                if (text.isEmpty()) {
                    showWhisper("Could not read text — try writing larger")
                } else {
                    lastRecognizedText = text
                    showPopover(Popover.ARABIC)
                }
            }
            .addOnFailureListener { e -> showWhisper("Arabic error: ${e.localizedMessage}") }
    }

    // ==================== FONT MANAGER ====================

    private fun showFontManagerDialog() {
        InkCanvasView.registerImportedFonts(library.fontsDir())
        val labels = InkCanvasView.fontStyles.map { it.label }.toMutableList()
        labels.add(0, "➕ Import Font (.ttf / .otf)")
        labels.add("Reset to Farah (Default)")

        AlertDialog.Builder(this)
            .setTitle("Arabic & Custom Fonts")
            .setItems(labels.toTypedArray()) { _, which ->
                when (which) {
                    0 -> importFontLauncher.launch(arrayOf("*/*"))
                    labels.lastIndex -> {
                        library.setDefaultFontName(null)
                        textFontIndex = 0
                        showWhisper(
                            if (InkCanvasView.isFarahLoaded()) "Default set to Farah (فرح)"
                            else "Farah asset not bundled — import farah.ttf here"
                        )
                    }
                    else -> {
                        val idx = which - 1
                        textFontIndex = idx.coerceIn(0, max(0, InkCanvasView.fontStyles.lastIndex))
                        val spec = InkCanvasView.fontStyles.getOrNull(textFontIndex)
                        if (spec?.filePath != null) {
                            library.setDefaultFontName(File(spec.filePath).name)
                        }
                        showWhisper("Font selected: ${spec?.label ?: "Normal"}")
                    }
                }
            }
            .setNegativeButton("Close", null)
            .show()
    }

    // ==================== PDF OPEN & RENDER ====================

    private fun openPdf(uri: Uri, restorePage: Int = 0, restoreZoom: Float = 1.0f) {
        saveCurrentSessionState()
        val rawName = getDisplayNameFromUri(uri) ?: "Document.pdf"
        val legacyUriKey = uri.toString()
        showWhisper("Opening PDF…")
        workerExecutor.execute {
            try {
                // Copies external PDFs (like from Telegram) into My Files/Inbox & deduplicates by SHA-256
                val imported = library.importOrLocatePdf(uri, rawName)
                val localFile = imported.file
                val contentHash = imported.contentHash
                val displayTitle = localFile.nameWithoutExtension.ifBlank { "Document" }

                val pfd = ParcelFileDescriptor.open(localFile, ParcelFileDescriptor.MODE_READ_ONLY)
                val renderer = PdfRenderer(pfd)
                val count = max(1, renderer.pageCount)

                synchronized(pdfLock) {
                    closePdfResourcesLocked()
                    pdfDescriptor = pfd
                    pdfRenderer = renderer
                }

                runOnUiThread {
                    isPdfOpen = true
                    currentPdfKey = contentHash
                    currentPdfFilePath = localFile.absolutePath
                    currentNoteFilePath = null
                    currentNoteTitle = displayTitle
                    titleTextView.text = currentNoteTitle
                    inkCanvas.setPdfPageCount(count)
                    inkCanvas.setPdfPageProvider { idx, targetW -> renderPdfPage(idx, targetW) }

                    // Load annotations by content hash (survives renames & folder moves!), fallback to legacy URI key
                    val hashSidecar = library.getPdfSidecarFileByHash(contentHash)
                    val legacySidecar = library.getPdfSidecarFile(legacyUriKey)
                    val sidecarToLoad = when {
                        hashSidecar.exists() -> hashSidecar
                        legacySidecar.exists() -> legacySidecar
                        else -> null
                    }
                    if (sidecarToLoad != null) {
                        try {
                            inkCanvas.loadFromJsonString(sidecarToLoad.readText(Charsets.UTF_8), annotationsOnly = true)
                        } catch (_: Exception) {
                        }
                    }

                    inkCanvas.post {
                        inkCanvas.scrollToPage(restorePage)
                        inkCanvas.setZoomCentered(restoreZoom)
                    }
                    pageIndicatorBtn.text = "${restorePage + 1} / $count"
                    library.addRecent(localFile.absolutePath, displayTitle, isPdf = true, pdfHash = contentHash)
                    library.saveSession(
                        FastNoteLibrary.SessionState(
                            pathOrUri = localFile.absolutePath,
                            title = displayTitle,
                            isPdf = true,
                            pageIndex = restorePage,
                            zoomScale = restoreZoom,
                            reopenOnLaunch = library.loadSession().reopenOnLaunch,
                            pdfHash = contentHash
                        )
                    )
                    val suffix = if (imported.newlyImported) " · Saved to Inbox" else ""
                    showWhisper("Opened \"$displayTitle\" ($count pages)$suffix")
                }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("Could not open PDF: ${e.localizedMessage}") }
            }
        }
    }

    private fun renderPdfPage(pageIndex: Int, targetWidth: Int): Bitmap? = synchronized(pdfLock) {
        val r = pdfRenderer ?: return null
        if (pageIndex < 0 || pageIndex >= r.pageCount) return null
        var page: PdfRenderer.Page? = null
        return try {
            page = r.openPage(pageIndex)
            val w = targetWidth.coerceAtLeast(120)
            val ratio = page.height.toFloat() / max(1, page.width).toFloat()
            val h = (w * ratio).roundToInt().coerceAtLeast(120)
            val bmp = Bitmap.createBitmap(w, h, Bitmap.Config.RGB_565)
            bmp.eraseColor(Color.WHITE)
            page.render(bmp, null, null, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY)
            bmp
        } catch (_: Throwable) {
            null
        } finally {
            try {
                page?.close()
            } catch (_: Exception) {
            }
        }
    }

    private fun closePdfResources() = synchronized(pdfLock) {
        closePdfResourcesLocked()
    }

    private fun closePdfResourcesLocked() {
        try { pdfRenderer?.close() } catch (_: Exception) {}
        try { pdfDescriptor?.close() } catch (_: Exception) {}
        pdfRenderer = null
        pdfDescriptor = null
    }

    // ==================== SAVE / LOAD NOTES & MY FILES DIRECTORY ====================

    private fun showRenameDialog() {
        val input = EditText(this).apply {
            setText(currentNoteTitle)
            setSelection(text.length)
        }
        AlertDialog.Builder(this)
            .setTitle(if (isPdfOpen) "Rename PDF" else "Rename Note")
            .setView(input)
            .setPositiveButton("Save") { _, _ ->
                val n = input.text.toString().trim()
                if (n.isNotEmpty()) {
                    if (isPdfOpen && !currentPdfFilePath.isNullOrBlank()) {
                        val f = File(currentPdfFilePath!!)
                        val renamed = library.renameItem(f, n)
                        if (renamed != null) {
                            currentPdfFilePath = renamed.absolutePath
                            currentNoteTitle = renamed.nameWithoutExtension
                            titleTextView.text = currentNoteTitle
                            showWhisper("Renamed PDF to \"$currentNoteTitle\"")
                        } else {
                            showWhisper("Name already exists or invalid")
                        }
                    } else if (!isPdfOpen && !currentNoteFilePath.isNullOrBlank()) {
                        val f = File(currentNoteFilePath!!)
                        val renamed = library.renameItem(f, n)
                        if (renamed != null) {
                            currentNoteFilePath = renamed.absolutePath
                            currentNoteTitle = renamed.nameWithoutExtension
                            titleTextView.text = currentNoteTitle
                            showWhisper("Renamed note to \"$currentNoteTitle\"")
                        } else {
                            currentNoteTitle = n
                            titleTextView.text = currentNoteTitle
                        }
                    } else {
                        currentNoteTitle = n
                        titleTextView.text = currentNoteTitle
                    }
                }
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun showSaveNoteDialog() {
        val input = EditText(this).apply {
            setText(currentNoteTitle)
            setSelection(text.length)
        }
        AlertDialog.Builder(this)
            .setTitle("Save Note to My Files")
            .setView(input)
            .setPositiveButton("Save") { _, _ ->
                val clean = sanitizeFileName(input.text.toString()).ifBlank { "Study Note" }
                val targetDir = currentLibraryDir ?: library.rootDir()
                val outFile = File(targetDir, "$clean.json")
                currentNoteTitle = clean
                titleTextView.text = currentNoteTitle
                currentNoteFilePath = outFile.absolutePath
                saveNoteToFile(outFile, clean, quiet = false)
                library.addRecent(outFile.absolutePath, clean, isPdf = false)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun saveNoteToFile(file: File, displayTitle: String, quiet: Boolean) {
        try {
            file.parentFile?.mkdirs()
            val json = inkCanvas.toJsonString(displayTitle)
            file.writeText(json, Charsets.UTF_8)
            if (!quiet) showWhisper("Saved \"$displayTitle\" ✅")
        } catch (e: Exception) {
            if (!quiet) showWhisper("Save failed: ${e.localizedMessage}")
        }
    }

    private fun loadNoteFromFile(file: File, restorePage: Int = 0, restoreZoom: Float = 1.0f) {
        try {
            val raw = file.readText(Charsets.UTF_8)
            closePdfResources()
            isPdfOpen = false
            currentPdfKey = null
            currentPdfFilePath = null
            currentNoteFilePath = file.absolutePath
            val title = inkCanvas.loadFromJsonString(raw, annotationsOnly = false)
            currentNoteTitle = title.ifBlank { file.nameWithoutExtension }
            titleTextView.text = currentNoteTitle
            darkChrome = inkCanvas.getPaperStyle() == InkCanvasView.PaperStyle.DARK
            refreshToolbarVisuals()
            inkCanvas.post {
                inkCanvas.scrollToPage(restorePage)
                inkCanvas.setZoomCentered(restoreZoom)
            }
            library.addRecent(file.absolutePath, currentNoteTitle, isPdf = false)
            showWhisper("Opened \"$currentNoteTitle\"")
        } catch (e: Exception) {
            showWhisper("Load failed: ${e.localizedMessage}")
        }
    }

    private fun showMyFilesDialog(
        dir: File,
        query: String = "",
        sortByDate: Boolean = true,
        showRecentPdfsTab: Boolean = false
    ) {
        currentLibraryDir = dir
        val items = library.listItems(dir, query, sortByDate)
        val recentPdfs = library.getRecentPdfs()

        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(16), dp(14), dp(16), dp(14))
            background = GradientDrawable().apply {
                setColor(Color.parseColor("#FFF8FB"))
                cornerRadius = dp(22).toFloat()
                setStroke(dp(1), colorPillBorder)
            }
        }
        val titleRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(2), 0, dp(2), dp(8))
        }
        titleRow.addView(TextView(this).apply {
            text = if (showRecentPdfsTab) "🕒 Recent PDFs" else "📂 My Files"
            textSize = 16.5f
            setTextColor(colorPlumText)
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        })
        titleRow.addView(makeChip("✕") { dialogRef?.dismiss() })
        root.addView(titleRow)

        var dialogRef: Dialog? = null

        // Top 2-Tab Switcher: Folders & Files  |  Recent PDFs
        val tabRow = makeChipRow()
        tabRow.addView(makeChip("📁 Folders & Files", active = !showRecentPdfsTab) {
            if (showRecentPdfsTab) {
                dialogRef?.dismiss()
                showMyFilesDialog(dir, query, sortByDate, showRecentPdfsTab = false)
            }
        })
        tabRow.addView(makeChip("🕒 Recent PDFs (${recentPdfs.size})", active = showRecentPdfsTab) {
            if (!showRecentPdfsTab) {
                dialogRef?.dismiss()
                showMyFilesDialog(dir, "", sortByDate, showRecentPdfsTab = true)
            }
        })
        root.addView(wrapHorizontal(tabRow))

        if (showRecentPdfsTab) {
            val pdfActions = makeChipRow()
            pdfActions.addView(makeChip("📄 Open PDF", active = true) {
                dialogRef?.dismiss()
                openPdfLauncher.launch(arrayOf("application/pdf"))
            })
            pdfActions.addView(makeChip("+ New Folder") {
                dialogRef?.dismiss()
                showCreateFolderDialog(library.rootDir(), returnToRecentPdfs = false)
            })
            root.addView(wrapHorizontal(pdfActions))

            val scroll = ScrollView(this)
            val listLayout = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL }
            val dateFmt = SimpleDateFormat("MMM d, HH:mm", Locale.getDefault())

            if (recentPdfs.isEmpty()) {
                listLayout.addView(TextView(this).apply {
                    text = "No PDFs opened yet.\nTap any PDF in Telegram (choose FastNote) or tap \"Open PDF\" above — every PDF you open appears here."
                    setTextColor(colorMutedText)
                    textSize = 13f
                    setPadding(dp(6), dp(18), dp(6), dp(18))
                })
            } else {
                for (rec in recentPdfs) {
                    val fileObj = if (rec.pathOrUri.startsWith("/")) File(rec.pathOrUri) else null
                    val folderLabel = if (fileObj != null && fileObj.exists()) library.folderLabelForFile(fileObj) else "External PDF"
                    val timeLabel = if (rec.lastOpenedMs > 0L) " · ${dateFmt.format(Date(rec.lastOpenedMs))}" else ""

                    val row = LinearLayout(this).apply {
                        orientation = LinearLayout.HORIZONTAL
                        gravity = Gravity.CENTER_VERTICAL
                        setPadding(dp(10), dp(10), dp(6), dp(10))
                        background = makeCardBg(Color.WHITE, colorPillBorder, dp(10).toFloat())
                    }
                    val textCol = LinearLayout(this).apply {
                        orientation = LinearLayout.VERTICAL
                        setOnClickListener {
                            dialogRef?.dismiss()
                            if (fileObj != null && fileObj.exists()) openPdf(Uri.fromFile(fileObj))
                            else openPdf(Uri.parse(rec.pathOrUri))
                        }
                    }
                    textCol.addView(TextView(this).apply {
                        text = "📄  ${rec.title}"
                        textSize = 14f
                        paint.isFakeBoldText = true
                        setTextColor(colorPlumText)
                    })
                    textCol.addView(TextView(this).apply {
                        text = "$folderLabel$timeLabel"
                        textSize = 11f
                        setTextColor(colorMutedText)
                        setPadding(0, dp(2), 0, 0)
                    })
                    row.addView(textCol, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))

                    if (fileObj != null && fileObj.exists()) {
                        row.addView(makeChip("⋮") {
                            dialogRef?.dismiss()
                            showItemOptionsDialog(fileObj, fileObj.parentFile ?: library.rootDir(), returnToRecentPdfs = true)
                        })
                    }
                    listLayout.addView(row, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT).apply {
                        bottomMargin = dp(6)
                    })
                }
            }
            scroll.addView(listLayout)
            root.addView(scroll, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f))
        } else {
            val pathText = TextView(this).apply {
                text = if (query.isNotBlank()) "Search: \"$query\"" else library.relativeLabel(dir)
                textSize = 13f
                paint.isFakeBoldText = true
                setTextColor(colorPlumText)
                setPadding(dp(2), dp(4), dp(2), dp(4))
            }
            root.addView(pathText)

            val actionRow = makeChipRow()
            if (dir != library.rootDir() && query.isBlank()) {
                actionRow.addView(makeChip("⬅ Up") {
                    dialogRef?.dismiss()
                    showMyFilesDialog(dir.parentFile ?: library.rootDir(), "", sortByDate)
                })
            }
            actionRow.addView(makeChip("+ Folder") {
                dialogRef?.dismiss()
                showCreateFolderDialog(dir)
            })
            actionRow.addView(makeChip("+ Import") {
                dialogRef?.dismiss()
                importFileLauncher.launch(arrayOf("*/*"))
            })
            actionRow.addView(makeChip("Linked SAF") {
                dialogRef?.dismiss()
                val linked = library.getLinkedTreeUri()
                if (linked != null) {
                    showSafFolderDialog(linked, DocumentsContract.getTreeDocumentId(linked), ArrayList())
                } else {
                    openFolderTreeLauncher.launch(null)
                }
            })
            actionRow.addView(makeChip("🗑 Trash") {
                dialogRef?.dismiss()
                showTrashDialog()
            })
            actionRow.addView(makeChip("Backup ZIP") {
                dialogRef?.dismiss()
                showBackupDialog()
            })
            actionRow.addView(makeChip(if (sortByDate) "Sort: Date" else "Sort: Name") {
                dialogRef?.dismiss()
                showMyFilesDialog(dir, query, !sortByDate)
            })
            val reopenOn = library.loadSession().reopenOnLaunch
            actionRow.addView(makeChip(if (reopenOn) "Auto-Reopen: ON" else "Auto-Reopen: OFF", reopenOn) {
                library.setReopenOnLaunch(!reopenOn)
                dialogRef?.dismiss()
                showMyFilesDialog(dir, query, sortByDate)
            })
            root.addView(wrapHorizontal(actionRow))

            // Search box
            val searchRow = LinearLayout(this).apply {
                orientation = LinearLayout.HORIZONTAL
                gravity = Gravity.CENTER_VERTICAL
                setPadding(0, dp(4), 0, dp(6))
            }
            val searchInput = EditText(this).apply {
                hint = "Search folders, notes & PDFs…"
                setText(query)
                setSingleLine(true)
                inputType = InputType.TYPE_CLASS_TEXT
                textSize = 13f
            }
            searchRow.addView(searchInput, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))
            searchRow.addView(makeChip("Find") {
                dialogRef?.dismiss()
                showMyFilesDialog(dir, searchInput.text.toString(), sortByDate)
            })
            root.addView(searchRow)

            val scroll = ScrollView(this)
            val listLayout = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL }

            if (items.isEmpty()) {
                listLayout.addView(TextView(this).apply {
                    text = "Folder is empty — tap + Folder or + Import"
                    setTextColor(colorMutedText)
                    setPadding(dp(4), dp(14), dp(4), dp(14))
                })
            } else {
                for (f in items) {
                    val row = LinearLayout(this).apply {
                        orientation = LinearLayout.HORIZONTAL
                        gravity = Gravity.CENTER_VERTICAL
                        setPadding(dp(8), dp(10), dp(4), dp(10))
                        background = makeCardBg(Color.WHITE, colorPillBorder, dp(10).toFloat())
                    }
                    val icon = when {
                        f.isDirectory -> "📁"
                        f.extension.equals("pdf", true) -> "📄"
                        f.extension.lowercase(Locale.ROOT) in listOf("ttf", "otf") -> "🔤"
                        f.extension.equals("json", true) -> "📝"
                        else -> "📎"
                    }
                    val countSuffix = if (f.isDirectory) {
                        val c = f.listFiles()?.size ?: 0
                        "  ($c)"
                    } else ""
                    val label = TextView(this).apply {
                        text = "$icon  ${f.name}$countSuffix"
                        textSize = 14f
                        setTextColor(colorPlumText)
                        setOnClickListener {
                            dialogRef?.dismiss()
                            handleOpenLibraryItem(f)
                        }
                    }
                    row.addView(label, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f))
                    row.addView(makeChip("⋮") {
                        dialogRef?.dismiss()
                        showItemOptionsDialog(f, dir, returnToRecentPdfs = false)
                    })
                    listLayout.addView(row, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT).apply {
                        bottomMargin = dp(5)
                    })
                }
            }
            scroll.addView(listLayout)
            root.addView(scroll, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f))
        }

        val footerRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.END or Gravity.CENTER_VERTICAL
            setPadding(0, dp(10), 0, 0)
        }
        footerRow.addView(makeChip("Close") { dialogRef?.dismiss() })
        root.addView(footerRow)

        val floatingDlg = Dialog(this).apply {
            requestWindowFeature(Window.FEATURE_NO_TITLE)
            setContentView(root)
            setCanceledOnTouchOutside(true)
        }
        dialogRef = floatingDlg
        floatingDlg.show()
        floatingDlg.window?.let { win ->
            win.setBackgroundDrawable(ColorDrawable(Color.TRANSPARENT))
            win.setDimAmount(0.35f)
            val dm = resources.displayMetrics
            val w = (dm.widthPixels * 0.88f).toInt().coerceAtMost(dp(640))
            val h = (dm.heightPixels * 0.82f).toInt().coerceAtMost(dp(680))
            win.setLayout(w, h)
            win.setGravity(Gravity.CENTER)
        }
    }

    private fun handleOpenLibraryItem(f: File) {
        when {
            f.isDirectory -> showMyFilesDialog(f)
            f.extension.equals("json", true) -> loadNoteFromFile(f)
            f.extension.equals("pdf", true) -> openPdf(Uri.fromFile(f))
            f.extension.lowercase(Locale.ROOT) in listOf("ttf", "otf") -> {
                val copied = library.importFontFile(Uri.fromFile(f), f.name)
                if (copied != null) {
                    InkCanvasView.registerImportedFonts(library.fontsDir())
                    library.setDefaultFontName(copied.name)
                    textFontIndex = InkCanvasView.findFontIndexByName(copied.name)
                    showWhisper("Default font set to ${copied.nameWithoutExtension} ✨")
                }
            }
            else -> showWhisper("Imported file: ${f.name}")
        }
    }

    private fun showCreateFolderDialog(parent: File, returnToRecentPdfs: Boolean = false) {
        val input = EditText(this).apply { hint = "Folder name (e.g. Biology, Arabic Unit 2)" }
        AlertDialog.Builder(this)
            .setTitle("New Folder")
            .setView(input)
            .setPositiveButton("Create") { _, _ ->
                val created = library.createFolder(parent, input.text.toString())
                showWhisper(if (created != null) "Created \"${created.name}\"" else "Could not create folder")
                showMyFilesDialog(parent, showRecentPdfsTab = returnToRecentPdfs)
            }
            .setNegativeButton("Cancel") { _, _ -> showMyFilesDialog(parent, showRecentPdfsTab = returnToRecentPdfs) }
            .show()
    }

    private fun showItemOptionsDialog(item: File, currentDir: File, returnToRecentPdfs: Boolean = false) {
        val opts = arrayOf("Open", "Rename", "Move to Folder…", "Move to Trash (30d)")
        AlertDialog.Builder(this)
            .setTitle(item.name)
            .setItems(opts) { _, which ->
                when (which) {
                    0 -> handleOpenLibraryItem(item)
                    1 -> {
                        val inp = EditText(this).apply {
                            setText(if (item.isDirectory) item.name else item.nameWithoutExtension)
                            setSelection(text.length)
                        }
                        AlertDialog.Builder(this)
                            .setTitle("Rename")
                            .setView(inp)
                            .setPositiveButton("Save") { _, _ ->
                                val oldPath = item.absolutePath
                                val renamed = library.renameItem(item, inp.text.toString())
                                if (renamed != null) {
                                    updateOpenPathsAfterMoveOrRename(oldPath, renamed)
                                    showWhisper("Renamed to \"${renamed.name}\"")
                                } else {
                                    showWhisper("Could not rename (name may already exist)")
                                }
                                showMyFilesDialog(currentDir, showRecentPdfsTab = returnToRecentPdfs)
                            }
                            .setNegativeButton("Cancel") { _, _ ->
                                showMyFilesDialog(currentDir, showRecentPdfsTab = returnToRecentPdfs)
                            }
                            .show()
                    }
                    2 -> {
                        showMoveToFolderDialog(
                            item = item,
                            returnDir = currentDir,
                            returnToDialog = true,
                            returnToRecentPdfs = returnToRecentPdfs
                        )
                    }
                    3 -> {
                        val ok = library.moveToTrash(item)
                        showWhisper(if (ok) "Moved to 30-day Trash" else "Could not delete")
                        showMyFilesDialog(currentDir, showRecentPdfsTab = returnToRecentPdfs)
                    }
                }
            }
            .setNegativeButton("Back") { _, _ ->
                showMyFilesDialog(currentDir, showRecentPdfsTab = returnToRecentPdfs)
            }
            .show()
    }

    private fun showMoveToFolderDialog(
        item: File,
        returnDir: File,
        returnToDialog: Boolean = true,
        returnToRecentPdfs: Boolean = false
    ) {
        val folders = library.listAllFolders(excludeDir = if (item.isDirectory) item else null)
        val labels = mutableListOf("➕ Create New Folder & Move Here…")
        for (folder in folders) {
            labels.add("📁  ${library.relativeLabel(folder)}")
        }

        AlertDialog.Builder(this)
            .setTitle("Move \"${item.name}\" to…")
            .setItems(labels.toTypedArray()) { _, which ->
                if (which == 0) {
                    val inp = EditText(this).apply { hint = "New folder name" }
                    AlertDialog.Builder(this)
                        .setTitle("New Folder")
                        .setView(inp)
                        .setPositiveButton("Create & Move") { _, _ ->
                            val created = library.createFolder(library.rootDir(), inp.text.toString())
                            if (created != null) {
                                val oldPath = item.absolutePath
                                val moved = library.moveItem(item, created)
                                if (moved != null) {
                                    updateOpenPathsAfterMoveOrRename(oldPath, moved)
                                    showWhisper("Moved to ${library.relativeLabel(created)}")
                                }
                            } else {
                                showWhisper("Could not create folder")
                            }
                            if (returnToDialog) {
                                showMyFilesDialog(returnDir, showRecentPdfsTab = returnToRecentPdfs)
                            }
                        }
                        .setNegativeButton("Cancel") { _, _ ->
                            if (returnToDialog) showMyFilesDialog(returnDir, showRecentPdfsTab = returnToRecentPdfs)
                        }
                        .show()
                } else {
                    val target = folders.getOrNull(which - 1) ?: return@setItems
                    val oldPath = item.absolutePath
                    val moved = library.moveItem(item, target)
                    if (moved != null) {
                        updateOpenPathsAfterMoveOrRename(oldPath, moved)
                        showWhisper("Moved to ${library.relativeLabel(target)}")
                    } else {
                        showWhisper("Could not move item")
                    }
                    if (returnToDialog) {
                        showMyFilesDialog(returnDir, showRecentPdfsTab = returnToRecentPdfs)
                    }
                }
            }
            .setNegativeButton("Cancel") { _, _ ->
                if (returnToDialog) showMyFilesDialog(returnDir, showRecentPdfsTab = returnToRecentPdfs)
            }
            .show()
    }

    private fun updateOpenPathsAfterMoveOrRename(oldPath: String, newItem: File) {
        val newPath = newItem.absolutePath
        if (currentPdfFilePath == oldPath) {
            currentPdfFilePath = newPath
            if (!newItem.isDirectory) {
                currentNoteTitle = newItem.nameWithoutExtension
                titleTextView.text = currentNoteTitle
            }
        } else if (newItem.isDirectory && currentPdfFilePath?.startsWith(oldPath + File.separator) == true) {
            currentPdfFilePath = newPath + currentPdfFilePath!!.removePrefix(oldPath)
        }
        if (currentNoteFilePath == oldPath) {
            currentNoteFilePath = newPath
            if (!newItem.isDirectory) {
                currentNoteTitle = newItem.nameWithoutExtension
                titleTextView.text = currentNoteTitle
            }
        } else if (newItem.isDirectory && currentNoteFilePath?.startsWith(oldPath + File.separator) == true) {
            currentNoteFilePath = newPath + currentNoteFilePath!!.removePrefix(oldPath)
        }
    }

    private fun showTrashDialog() {
        val items = library.listTrash()
        if (items.isEmpty()) {
            AlertDialog.Builder(this)
                .setTitle("Trash (30-Day Recovery)")
                .setMessage("Trash is empty.")
                .setPositiveButton("OK") { _, _ -> showMyFilesDialog(currentLibraryDir ?: library.rootDir()) }
                .show()
            return
        }
        val names = items.map { it.name.substringAfter("_", it.name) }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("Trash — Tap to Restore")
            .setItems(names) { _, idx ->
                val restored = library.restoreFromTrash(items[idx])
                showWhisper(if (restored != null) "Restored \"${restored.name}\"" else "Restore failed")
                showTrashDialog()
            }
            .setNeutralButton("Empty Trash") { _, _ ->
                library.emptyTrash()
                showWhisper("Trash emptied")
                showMyFilesDialog(library.rootDir())
            }
            .setNegativeButton("Back") { _, _ -> showMyFilesDialog(currentLibraryDir ?: library.rootDir()) }
            .show()
    }

    private fun showSafFolderDialog(treeUri: Uri, parentDocId: String, stack: ArrayList<Pair<String, String>>) {
        val entries = try {
            library.listSafFolder(treeUri, parentDocId)
        } catch (e: Exception) {
            AlertDialog.Builder(this)
                .setTitle("Linked Folder")
                .setMessage("Folder permission expired. Pick the folder again?")
                .setPositiveButton("Relink") { _, _ -> openFolderTreeLauncher.launch(null) }
                .setNegativeButton("Cancel", null)
                .show()
            return
        }

        val labels = mutableListOf<String>()
        if (stack.isNotEmpty()) labels.add("⬅ Back")
        labels.add("+ New Folder")
        labels.add("Change Linked Folder…")
        for (e in entries) {
            val icon = if (e.isDir) "📁" else if (e.name.lowercase(Locale.ROOT).endsWith(".pdf")) "📄" else "📎"
            labels.add("$icon  ${e.name}")
        }

        val headerOffset = (if (stack.isNotEmpty()) 1 else 0) + 2
        AlertDialog.Builder(this)
            .setTitle(stack.lastOrNull()?.second ?: "Linked Tablet Folder")
            .setItems(labels.toTypedArray()) { _, which ->
                var cursor = which
                if (stack.isNotEmpty()) {
                    if (cursor == 0) {
                        val prev = stack.removeAt(stack.lastIndex)
                        showSafFolderDialog(treeUri, prev.first, stack)
                        return@setItems
                    }
                    cursor--
                }
                when (cursor) {
                    0 -> {
                        val inp = EditText(this).apply { hint = "Folder name" }
                        AlertDialog.Builder(this)
                            .setTitle("Create Folder")
                            .setView(inp)
                            .setPositiveButton("Create") { _, _ ->
                                library.createSafFolder(treeUri, inp.text.toString(), parentDocId)
                                showSafFolderDialog(treeUri, parentDocId, stack)
                            }
                            .setNegativeButton("Cancel") { _, _ -> showSafFolderDialog(treeUri, parentDocId, stack) }
                            .show()
                    }
                    1 -> openFolderTreeLauncher.launch(null)
                    else -> {
                        val eIdx = which - headerOffset
                        val entry = entries.getOrNull(eIdx) ?: return@setItems
                        if (entry.isDir) {
                            stack.add(parentDocId to entry.name)
                            showSafFolderDialog(treeUri, entry.documentId, stack)
                        } else if (entry.name.lowercase(Locale.ROOT).endsWith(".pdf")) {
                            openPdf(entry.uri)
                        } else if (entry.name.lowercase(Locale.ROOT).endsWith(".ttf") || entry.name.lowercase(Locale.ROOT).endsWith(".otf")) {
                            val copied = library.importFontFile(entry.uri, entry.name)
                            if (copied != null) {
                                InkCanvasView.registerImportedFonts(library.fontsDir())
                                library.setDefaultFontName(copied.name)
                                textFontIndex = InkCanvasView.findFontIndexByName(copied.name)
                                showWhisper("Font installed: ${copied.nameWithoutExtension} ✨")
                            }
                        } else {
                            val imported = library.importFileIntoDir(entry.uri, library.rootDir(), entry.name)
                            if (imported != null && imported.extension.equals("json", true)) {
                                loadNoteFromFile(imported)
                            } else {
                                showWhisper("Copied \"${entry.name}\" to My Files")
                            }
                        }
                    }
                }
            }
            .setNegativeButton("Close", null)
            .show()
    }

    // ==================== BACKUP & RESTORE ZIP ====================

    private fun showBackupDialog() {
        val stamp = SimpleDateFormat("yyyyMMdd_HHmm", Locale.US).format(Date())
        val defaultName = "FastNote_Backup_$stamp.zip"
        val options = arrayOf(
            "Choose Folder to Save Backup (.zip)…",
            "Quick Backup ZIP → Downloads/FastNote/",
            "Restore From Backup (.zip)…"
        )
        AlertDialog.Builder(this)
            .setTitle("Backup & Restore (.zip)")
            .setItems(options) { _, which ->
                when (which) {
                    0 -> backupCreateLauncher.launch(defaultName)
                    1 -> {
                        showWhisper("Saving backup to Downloads/FastNote/…")
                        workerExecutor.execute {
                            try {
                                val res = writeBytesToDestination(
                                    defaultName,
                                    "application/zip",
                                    ExportDestination.DOWNLOADS,
                                    null
                                ) { out ->
                                    library.exportZipBackup(out)
                                }
                                runOnUiThread {
                                    showWhisper("Backup saved: ${res.displayPath} ✨")
                                }
                            } catch (e: Exception) {
                                runOnUiThread {
                                    showWhisper("Backup failed: ${e.localizedMessage}")
                                }
                            }
                        }
                    }
                    2 -> backupRestoreLauncher.launch(arrayOf("application/zip", "*/*"))
                }
            }
            .setNegativeButton("Close", null)
            .show()
    }

    // ==================== PAGE GRID & BOOKMARKS ====================

    private fun showPageGridDialog(onlyStarred: Boolean = false) {
        val total = inkCanvas.getPageCount()
        val pages = if (onlyStarred) inkCanvas.getBookmarkedPages() else (0 until total).toList()

        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(12), dp(8), dp(12), dp(8))
        }
        var dialogRef: AlertDialog? = null

        val topRow = makeChipRow()
        topRow.addView(makeChip("All ($total)", !onlyStarred) {
            dialogRef?.dismiss(); showPageGridDialog(false)
        })
        topRow.addView(makeChip("★ Starred (${inkCanvas.getBookmarkedPages().size})", onlyStarred) {
            dialogRef?.dismiss(); showPageGridDialog(true)
        })
        if (!isPdfOpen) {
            topRow.addView(makeChip("+ Page") {
                inkCanvas.addBlankPage()
                dialogRef?.dismiss()
                showPageGridDialog(false)
            })
        }
        root.addView(wrapHorizontal(topRow))

        val scroll = ScrollView(this)
        val grid = LinearLayout(this).apply { orientation = LinearLayout.VERTICAL }

        if (pages.isEmpty()) {
            grid.addView(TextView(this).apply {
                text = "No starred pages yet."
                setTextColor(colorMutedText)
                setPadding(dp(6), dp(16), dp(6), dp(16))
            })
        } else {
            val cols = 3
            var row: LinearLayout? = null
            for ((i, pIdx) in pages.withIndex()) {
                if (i % cols == 0) {
                    row = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
                    grid.addView(row, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT).apply {
                        topMargin = dp(8)
                    })
                }
                val tile = LinearLayout(this).apply {
                    orientation = LinearLayout.VERTICAL
                    gravity = Gravity.CENTER_HORIZONTAL
                    setPadding(dp(4), dp(4), dp(4), dp(4))
                    background = makeCardBg(Color.WHITE, colorPillBorder, dp(10).toFloat())
                    setOnClickListener {
                        inkCanvas.scrollToPage(pIdx)
                        dialogRef?.dismiss()
                    }
                }
                val img = ImageView(this).apply {
                    scaleType = ImageView.ScaleType.FIT_CENTER
                    setBackgroundColor(Color.parseColor("#F7F3F5"))
                }
                tile.addView(img, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(115)))

                val starMark = if (inkCanvas.isPageBookmarked(pIdx)) " ★" else ""
                tile.addView(TextView(this).apply {
                    text = "Page ${pIdx + 1}$starMark"
                    textSize = 11f
                    setTextColor(colorPlumText)
                    setPadding(0, dp(3), 0, 0)
                })
                row?.addView(tile, LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply {
                    marginEnd = if (i % cols < cols - 1) dp(6) else 0
                })

                workerExecutor.execute {
                    val bg = if (isPdfOpen) renderPdfPage(pIdx, 200) else null
                    val thumb = try {
                        inkCanvas.renderPageThumbnail(pIdx, 200, bg)
                    } catch (_: Throwable) {
                        null
                    }
                    if (thumb != null) {
                        runOnUiThread { img.setImageBitmap(thumb) }
                    }
                }
            }
        }
        scroll.addView(grid)
        root.addView(scroll, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(360)))

        dialogRef = AlertDialog.Builder(this)
            .setTitle("Pages Overview")
            .setView(root)
            .setNegativeButton("Close", null)
            .create()
        dialogRef.show()
    }

    // ==================== SAVE AS / EXPORT / TELEGRAM ====================

    private fun showSaveExportDialog(initialFormat: ExportFormat, shareToTelegram: Boolean) {
        var selectedFormat = initialFormat
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(16), dp(10), dp(16), dp(6))
        }
        val nameInput = EditText(this).apply {
            setText(currentNoteTitle)
            hint = "File name (Arabic or English)"
            setSelection(text.length)
        }
        root.addView(makeSectionLabel("File Name"))
        root.addView(nameInput)

        val preview = TextView(this).apply {
            textSize = 12f
            setTextColor(colorMutedText)
            setPadding(0, dp(4), 0, dp(8))
        }
        fun updatePreview() {
            val base = sanitizeFileName(nameInput.text.toString()).ifBlank { "FastNote" }
            preview.text = "Output: $base.${selectedFormat.ext}"
        }
        root.addView(preview)

        root.addView(makeSectionLabel("Format"))
        val fmtRow = makeChipRow()
        val fmtButtons = mutableListOf<Pair<ExportFormat, Button>>()
        for (f in ExportFormat.values()) {
            val b = makeChip(f.label, f == selectedFormat) {}
            b.setOnClickListener {
                selectedFormat = f
                for ((ff, bb) in fmtButtons) styleChip(bb, ff == selectedFormat, colorRoseAccent)
                updatePreview()
            }
            fmtButtons.add(f to b)
            fmtRow.addView(b)
        }
        root.addView(wrapHorizontal(fmtRow))
        updatePreview()

        val builder = AlertDialog.Builder(this)
            .setTitle(if (shareToTelegram) "Share to Telegram" else "Save & Export")
            .setView(root)
            .setPositiveButton(if (shareToTelegram) "Send to Telegram" else "Downloads/FastNote") { _, _ ->
                val base = sanitizeFileName(nameInput.text.toString()).ifBlank { "FastNote" }
                val dest = if (shareToTelegram) ExportDestination.TELEGRAM else ExportDestination.DOWNLOADS
                performExport("$base.${selectedFormat.ext}", selectedFormat, dest, null)
            }
            .setNeutralButton("Choose Folder…") { _, _ ->
                val base = sanitizeFileName(nameInput.text.toString()).ifBlank { "FastNote" }
                val fn = "$base.${selectedFormat.ext}"
                pendingExport = PendingExport(fn, selectedFormat, shareToTelegram)
                createExportLauncher.launch(fn)
            }
            .setNegativeButton("Cancel", null)
        builder.show()
    }

    private fun performExport(
        fileName: String,
        format: ExportFormat,
        destination: ExportDestination,
        pickedUri: Uri?
    ) {
        showWhisper("Exporting $fileName…")
        workerExecutor.execute {
            try {
                val res = writeBytesToDestination(fileName, format.mime, destination, pickedUri) { out ->
                    when (format) {
                        ExportFormat.PDF -> writeFlattenedPdf(out)
                        ExportFormat.PNG -> writeFlattenedPng(inkCanvas.getCurrentVisiblePage(), out)
                        ExportFormat.TXT -> writeArabicText(out)
                    }
                }
                runOnUiThread { onExportCompleted(res, format, destination) }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("Export failed: ${e.localizedMessage}") }
            }
        }
    }

    private fun writeFlattenedPdf(out: OutputStream) {
        val doc = PdfDocument()
        try {
            val total = inkCanvas.getPageCount()
            for (pIdx in 0 until total) {
                val bmp = renderFlattenedPageBitmap(pIdx, inkCanvas.getPageWidthPx())
                val info = PdfDocument.PageInfo.Builder(bmp.width, bmp.height, pIdx + 1).create()
                val page = doc.startPage(info)
                page.canvas.drawBitmap(bmp, 0f, 0f, null)
                doc.finishPage(page)
                bmp.recycle()
            }
            doc.writeTo(out)
        } finally {
            doc.close()
        }
    }

    private fun writeFlattenedPng(pageIdx: Int, out: OutputStream) {
        val bmp = renderFlattenedPageBitmap(pageIdx, inkCanvas.getPageWidthPx())
        try {
            bmp.compress(Bitmap.CompressFormat.PNG, 96, out)
        } finally {
            bmp.recycle()
        }
    }

    private fun writeArabicText(out: OutputStream) {
        val sb = StringBuilder()
        for (pIdx in 0 until inkCanvas.getPageCount()) {
            val stickers = inkCanvas.getStickersSnapshot(pIdx)
            if (stickers.isNotEmpty()) {
                sb.append("--- Page ").append(pIdx + 1).append(" ---\n")
                for (s in stickers) sb.append(s.text).append("\n\n")
            }
        }
        if (sb.isEmpty() && lastRecognizedText.isNotBlank()) sb.append(lastRecognizedText)
        out.write(sb.toString().toByteArray(Charsets.UTF_8))
    }

    private fun renderFlattenedPageBitmap(pageIdx: Int, outW: Int): Bitmap {
        val baseW = inkCanvas.getPageWidthPx()
        val baseH = inkCanvas.getPageHeightPx()
        val scale = outW.toFloat() / baseW.toFloat()
        val outH = (baseH * scale).roundToInt()
        val out = Bitmap.createBitmap(outW, outH, Bitmap.Config.ARGB_8888)
        val c = Canvas(out)

        // 1. Paper or PDF background
        if (isPdfOpen) {
            c.drawColor(Color.WHITE)
            val pdfBmp = renderPdfPage(pageIdx, outW)
            if (pdfBmp != null) {
                c.drawBitmap(pdfBmp, null, RectF(0f, 0f, outW.toFloat(), outH.toFloat()), null)
                pdfBmp.recycle()
            }
        } else {
            c.save(); c.scale(scale, scale)
            InkCanvasView.drawPaperBackground(c, baseW.toFloat(), baseH.toFloat(), inkCanvas.getPaperStyle())
            c.restore()
        }

        // 2. Separate Highlighter (Multiply!) + Ink layers preserving chronological eraser order
        val strokes = inkCanvas.getStrokesSnapshot(pageIdx)
        if (strokes.isNotEmpty()) {
            val hasHi = strokes.any { it.mode == InkCanvasView.ToolMode.HIGHLIGHTER }
            val hasInk = strokes.any {
                it.mode != InkCanvasView.ToolMode.HIGHLIGHTER && it.mode != InkCanvasView.ToolMode.ERASER
            }
            val hiBmp = if (hasHi) Bitmap.createBitmap(outW, outH, Bitmap.Config.ARGB_8888) else null
            val inkBmp = if (hasInk) Bitmap.createBitmap(outW, outH, Bitmap.Config.ARGB_8888) else null
            try {
                val hiCanvas = hiBmp?.let { Canvas(it).apply { scale(scale, scale) } }
                val inkCanvasLayer = inkBmp?.let { Canvas(it).apply { scale(scale, scale) } }
                val useMultiply = Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q

                for (rec in strokes) {
                    when (rec.mode) {
                        InkCanvasView.ToolMode.HIGHLIGHTER -> {
                            if (hiCanvas != null) {
                                val baseAlpha = if (rec.alpha >= 245) 128 else rec.alpha
                                val adjustedAlpha = if (useMultiply) {
                                    (baseAlpha * 1.38f).roundToInt().coerceIn(82, 225)
                                } else {
                                    baseAlpha.coerceIn(72, 190)
                                }
                                InkCanvasView.drawStrokeRecord(hiCanvas, rec.copy(alpha = adjustedAlpha))
                            }
                        }
                        InkCanvasView.ToolMode.ERASER -> {
                            if (hiCanvas != null) InkCanvasView.drawStrokeRecord(hiCanvas, rec)
                            if (inkCanvasLayer != null) InkCanvasView.drawStrokeRecord(inkCanvasLayer, rec)
                        }
                        else -> {
                            if (inkCanvasLayer != null) InkCanvasView.drawStrokeRecord(inkCanvasLayer, rec)
                        }
                    }
                }
                if (hiBmp != null) {
                    val hiPaint = Paint(Paint.ANTI_ALIAS_FLAG or Paint.FILTER_BITMAP_FLAG)
                    if (useMultiply) hiPaint.blendMode = BlendMode.MULTIPLY
                    c.drawBitmap(hiBmp, 0f, 0f, hiPaint)
                }
                if (inkBmp != null) c.drawBitmap(inkBmp, 0f, 0f, null)
            } finally {
                hiBmp?.recycle()
                inkBmp?.recycle()
            }
        }

        // 3. RTL Arabic Text Stickers on top
        c.save(); c.scale(scale, scale)
        InkCanvasView.drawTextStickers(c, inkCanvas.getStickersSnapshot(pageIdx), baseW, resources.displayMetrics)
        c.restore()
        return out
    }

    private fun writeBytesToDestination(
        fileName: String,
        mimeType: String,
        destination: ExportDestination,
        pickedUri: Uri?,
        writer: (OutputStream) -> Unit
    ): ExportResult {
        return when (destination) {
            ExportDestination.CHOOSE_FOLDER -> {
                val u = pickedUri ?: throw IllegalStateException("No destination chosen")
                contentResolver.openOutputStream(u)?.use { out -> writer(out) }
                    ?: throw IllegalStateException("Cannot write to selected file")
                ExportResult(displayPath = fileName, uri = u)
            }
            ExportDestination.TELEGRAM -> {
                val sharedDir = File(cacheDir, "shared").apply { if (!exists()) mkdirs() }
                val outFile = File(sharedDir, sanitizeFileName(fileName))
                FileOutputStream(outFile).use { out -> writer(out) }
                val uri = FileProvider.getUriForFile(this, "$packageName.fileprovider", outFile)
                ExportResult(displayPath = outFile.name, uri = uri, file = outFile)
            }
            ExportDestination.DOWNLOADS -> {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                    val vals = ContentValues().apply {
                        put(MediaStore.MediaColumns.DISPLAY_NAME, fileName)
                        put(MediaStore.MediaColumns.MIME_TYPE, mimeType)
                        put(MediaStore.MediaColumns.RELATIVE_PATH, Environment.DIRECTORY_DOWNLOADS + "/FastNote")
                        put(MediaStore.MediaColumns.IS_PENDING, 1)
                    }
                    val colUri = MediaStore.Downloads.EXTERNAL_CONTENT_URI
                    val itemUri = contentResolver.insert(colUri, vals)
                        ?: throw IllegalStateException("Could not create file in Downloads")
                    contentResolver.openOutputStream(itemUri)?.use { out -> writer(out) }
                        ?: throw IllegalStateException("Could not open Downloads stream")
                    vals.clear()
                    vals.put(MediaStore.MediaColumns.IS_PENDING, 0)
                    contentResolver.update(itemUri, vals, null, null)
                    ExportResult(displayPath = "Downloads/FastNote/$fileName", uri = itemUri)
                } else {
                    @Suppress("DEPRECATION")
                    val pubDir = File(Environment.getExternalStoragePublicDirectory(Environment.DIRECTORY_DOWNLOADS), "FastNote")
                    val targetDir = try {
                        if (!pubDir.exists()) pubDir.mkdirs()
                        if (pubDir.canWrite()) pubDir else getExternalFilesDir(Environment.DIRECTORY_DOWNLOADS) ?: filesDir
                    } catch (_: Exception) {
                        getExternalFilesDir(Environment.DIRECTORY_DOWNLOADS) ?: filesDir
                    }
                    targetDir.mkdirs()
                    val outFile = File(targetDir, fileName)
                    FileOutputStream(outFile).use { out -> writer(out) }
                    ExportResult(displayPath = outFile.absolutePath, file = outFile)
                }
            }
        }
    }

    private fun onExportCompleted(res: ExportResult, format: ExportFormat, destination: ExportDestination) {
        if (destination == ExportDestination.TELEGRAM && res.uri != null) {
            shareUriToTelegram(res.uri, format.mime, res.displayPath)
            return
        }
        AlertDialog.Builder(this)
            .setTitle("Export Saved ✅")
            .setMessage("Saved to:\n${res.displayPath}")
            .setPositiveButton("Send to Telegram") { _, _ ->
                if (res.uri != null) shareUriToTelegram(res.uri, format.mime, res.displayPath)
                else if (res.file != null) {
                    val sharedDir = File(cacheDir, "shared").apply { if (!exists()) mkdirs() }
                    val copy = File(sharedDir, res.file.name)
                    res.file.copyTo(copy, overwrite = true)
                    val uri = FileProvider.getUriForFile(this, "$packageName.fileprovider", copy)
                    shareUriToTelegram(uri, format.mime, copy.name)
                }
            }
            .setNegativeButton("Done", null)
            .show()
    }

    private fun shareUriToTelegram(uri: Uri, mimeType: String, title: String) {
        val baseIntent = Intent(Intent.ACTION_SEND).apply {
            type = mimeType
            putExtra(Intent.EXTRA_STREAM, uri)
            putExtra(Intent.EXTRA_SUBJECT, title)
            addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        }
        val telegramPkgs = listOf(
            "org.telegram.messenger",
            "org.telegram.messenger.web",
            "org.thunderdog.challegram"
        )
        for (pkg in telegramPkgs) {
            val targeted = Intent(baseIntent).setPackage(pkg)
            if (targeted.resolveActivity(packageManager) != null) {
                startActivity(targeted)
                return
            }
        }
        startActivity(Intent.createChooser(baseIntent, "Share $title"))
    }

    // ==================== SMALL UI HELPERS ====================

    private fun dp(value: Int): Int = (value * resources.displayMetrics.density).roundToInt()

    private fun makeCardBg(fillColor: Int, borderColor: Int, radiusPx: Float): GradientDrawable =
        GradientDrawable().apply {
            setColor(fillColor)
            cornerRadius = radiusPx
            setStroke(dp(1), borderColor)
        }

    private fun makeChip(label: String, active: Boolean = false, activeColor: Int = colorRoseAccent, onClick: () -> Unit): Button =
        Button(this).apply {
            text = label
            isAllCaps = false
            textSize = 12f
            minHeight = 0
            minimumHeight = 0
            setPadding(dp(10), dp(6), dp(10), dp(6))
            styleChip(this, active, activeColor)
            setOnClickListener { onClick() }
        }

    private fun styleChip(btn: Button, active: Boolean, activeColor: Int) {
        if (active) {
            btn.setTextColor(Color.WHITE)
            btn.background = makeCardBg(activeColor, activeColor, dp(14).toFloat())
        } else {
            btn.setTextColor(if (darkChrome) colorDarkText else colorPlumText)
            btn.background = makeCardBg(
                if (darkChrome) colorDarkBg else colorBgBlush,
                if (darkChrome) colorDarkBorder else colorPillBorder,
                dp(14).toFloat()
            )
        }
    }

    private fun makeChipRow(): LinearLayout = LinearLayout(this).apply {
        orientation = LinearLayout.HORIZONTAL
        gravity = Gravity.CENTER_VERTICAL
        setPadding(0, dp(4), 0, dp(4))
    }

    private fun wrapHorizontal(inner: LinearLayout): HorizontalScrollView {
        for (i in 0 until inner.childCount) {
            val child = inner.getChildAt(i)
            val lp = LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT
            ).apply { marginEnd = dp(6) }
            child.layoutParams = lp
        }
        return HorizontalScrollView(this).apply {
            isHorizontalScrollBarEnabled = false
            addView(inner)
        }
    }

    private fun makeSectionLabel(text: String): TextView = TextView(this).apply {
        this.text = text
        textSize = 12f
        paint.isFakeBoldText = true
        setTextColor(if (darkChrome) colorDarkText else colorMutedText)
        setPadding(dp(2), dp(6), dp(2), dp(2))
    }

    private fun makeColorRow(colors: List<Int>, selected: Int, onPick: (Int) -> Unit): HorizontalScrollView {
        val row = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(0, dp(4), 0, dp(4))
        }
        val swatches = mutableListOf<Pair<Int, View>>()
        for (c in colors) {
            val v = View(this)
            fun paintSwatch(isSel: Boolean) {
                v.background = GradientDrawable().apply {
                    shape = GradientDrawable.OVAL
                    setColor(c)
                    setStroke(if (isSel) dp(3) else dp(1), if (isSel) colorRoseAccent else colorPillBorder)
                }
            }
            paintSwatch(c == selected)
            v.setOnClickListener {
                for ((sc, sv) in swatches) {
                    sv.background = GradientDrawable().apply {
                        shape = GradientDrawable.OVAL
                        setColor(sc)
                        setStroke(if (sc == c) dp(3) else dp(1), if (sc == c) colorRoseAccent else colorPillBorder)
                    }
                }
                onPick(c)
            }
            swatches.add(c to v)
            row.addView(v, LinearLayout.LayoutParams(dp(28), dp(28)).apply { marginEnd = dp(8) })
        }
        return HorizontalScrollView(this).apply {
            isHorizontalScrollBarEnabled = false
            addView(row)
        }
    }

    private fun makeSliderRow(label: String, minVal: Int, maxVal: Int, initial: Int, onChange: (Int) -> Unit): LinearLayout {
        val box = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(0, dp(4), 0, dp(2))
        }
        val tv = TextView(this).apply {
            text = "$label: $initial"
            textSize = 12f
            setTextColor(if (darkChrome) colorDarkText else colorPlumText)
        }
        val sb = SeekBar(this).apply {
            max = max(1, maxVal - minVal)
            progress = (initial - minVal).coerceIn(0, max)
            setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(s: SeekBar?, p: Int, fromUser: Boolean) {
                    val v = minVal + p
                    tv.text = "$label: $v"
                    if (fromUser) onChange(v)
                }
                override fun onStartTrackingTouch(s: SeekBar?) {}
                override fun onStopTrackingTouch(s: SeekBar?) {}
            })
        }
        box.addView(tv)
        box.addView(sb)
        return box
    }

    private fun getDisplayNameFromUri(uri: Uri): String? {
        if (uri.scheme == "file") return uri.path?.let { File(it).name }
        return try {
            contentResolver.query(uri, arrayOf(OpenableColumns.DISPLAY_NAME), null, null, null)?.use { c ->
                if (c.moveToFirst()) c.getString(0) else null
            }
        } catch (_: Exception) {
            null
        }
    }

    private fun sanitizeFileName(raw: String): String =
        raw.trim().replace(Regex("[\\\\/:*?\"<>|\\r\\n\\t]+"), "_").trim(' ', '.')

    private fun copyToClipboard(text: String) {
        val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
        cm.setPrimaryClip(ClipData.newPlainText("FastNote", text))
        Toast.makeText(this, "Copied", Toast.LENGTH_SHORT).show()
    }
}

// ==================== CUSTOM VECTOR TOOL ICONS ====================

class ToolIconView(context: Context, private val kind: IconKind) : View(context) {

    enum class IconKind {
        PEN, HIGHLIGHTER, ERASER, SHAPE, STAMP, TAPE, TEXT, SLIDE, ARABIC, PDF
    }

    private var isSelectedTool = false
    private var accentColor = Color.parseColor("#E91E63")
    private var darkMode = false

    private val bgPaint = Paint(Paint.ANTI_ALIAS_FLAG)
    private val strokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.STROKE
        strokeCap = Paint.Cap.ROUND
        strokeJoin = Paint.Join.ROUND
    }
    private val fillPaint = Paint(Paint.ANTI_ALIAS_FLAG)
    private val textPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        textAlign = Paint.Align.CENTER
    }

    fun setSelectedState(selected: Boolean, accent: Int, dark: Boolean) {
        isSelectedTool = selected
        accentColor = accent
        darkMode = dark
        invalidate()
    }

    override fun onDraw(canvas: Canvas) {
        val w = width.toFloat()
        val h = height.toFloat()
        val pad = min(w, h) * 0.08f
        val rect = RectF(pad, pad, w - pad, h - pad)

        bgPaint.color = when {
            isSelectedTool -> Color.argb(46, Color.red(accentColor), Color.green(accentColor), Color.blue(accentColor))
            darkMode -> Color.parseColor("#2E2E3B")
            else -> Color.parseColor("#FFF2F7")
        }
        canvas.drawRoundRect(rect, w * 0.28f, w * 0.28f, bgPaint)

        strokePaint.color = if (isSelectedTool) Color.parseColor("#E91E63") else if (darkMode) Color.parseColor("#4A4A5C") else Color.parseColor("#F8BBD0")
        strokePaint.strokeWidth = if (isSelectedTool) 4f else 2f
        canvas.drawRoundRect(rect, w * 0.28f, w * 0.28f, strokePaint)

        val fg = if (darkMode) Color.parseColor("#F2EAF0") else Color.parseColor("#542740")
        strokePaint.color = fg
        strokePaint.strokeWidth = max(3f, w * 0.055f)
        fillPaint.color = accentColor

        val cx = w * 0.5f
        val cy = h * 0.5f

        when (kind) {
            IconKind.PEN -> {
                val p = Path().apply {
                    moveTo(cx - w * 0.18f, cy + h * 0.18f)
                    lineTo(cx + w * 0.14f, cy - h * 0.14f)
                    lineTo(cx + w * 0.22f, cy - h * 0.06f)
                    lineTo(cx - w * 0.10f, cy + h * 0.24f)
                    close()
                }
                canvas.drawPath(p, fillPaint)
                canvas.drawPath(p, strokePaint)
            }
            IconKind.HIGHLIGHTER -> {
                canvas.drawRoundRect(RectF(cx - w * 0.22f, cy - h * 0.10f, cx + w * 0.22f, cy + h * 0.12f), 8f, 8f, fillPaint)
                strokePaint.strokeWidth = 3f
                canvas.drawRoundRect(RectF(cx - w * 0.22f, cy - h * 0.10f, cx + w * 0.22f, cy + h * 0.12f), 8f, 8f, strokePaint)
            }
            IconKind.ERASER -> {
                fillPaint.color = Color.parseColor("#F48FB1")
                canvas.drawRoundRect(RectF(cx - w * 0.20f, cy - h * 0.14f, cx + w * 0.20f, cy + h * 0.14f), 10f, 10f, fillPaint)
                canvas.drawRoundRect(RectF(cx - w * 0.20f, cy - h * 0.14f, cx + w * 0.20f, cy + h * 0.14f), 10f, 10f, strokePaint)
            }
            IconKind.SHAPE -> {
                canvas.drawCircle(cx - w * 0.08f, cy - h * 0.06f, w * 0.13f, strokePaint)
                canvas.drawRect(RectF(cx - w * 0.02f, cy - h * 0.02f, cx + w * 0.20f, cy + h * 0.20f), strokePaint)
            }
            IconKind.STAMP -> {
                textPaint.color = Color.parseColor("#E91E63")
                textPaint.textSize = w * 0.46f
                val ty = cy - (textPaint.descent() + textPaint.ascent()) * 0.5f
                canvas.drawText("★", cx, ty, textPaint)
            }
            IconKind.TAPE -> {
                fillPaint.color = accentColor
                canvas.drawRoundRect(RectF(cx - w * 0.26f, cy - h * 0.12f, cx + w * 0.26f, cy + h * 0.12f), 6f, 6f, fillPaint)
                strokePaint.strokeWidth = 2.5f
                canvas.drawRoundRect(RectF(cx - w * 0.26f, cy - h * 0.12f, cx + w * 0.26f, cy + h * 0.12f), 6f, 6f, strokePaint)
            }
            IconKind.TEXT -> {
                textPaint.color = fg
                textPaint.textSize = w * 0.42f
                textPaint.isFakeBoldText = true
                val ty = cy - (textPaint.descent() + textPaint.ascent()) * 0.5f
                canvas.drawText("T", cx, ty, textPaint)
                textPaint.isFakeBoldText = false
            }
            IconKind.SLIDE -> {
                textPaint.color = fg
                textPaint.textSize = w * 0.40f
                val ty = cy - (textPaint.descent() + textPaint.ascent()) * 0.5f
                canvas.drawText("⇅", cx, ty, textPaint)
            }
            IconKind.ARABIC -> {
                textPaint.color = Color.parseColor("#D81B60")
                textPaint.textSize = w * 0.36f
                textPaint.isFakeBoldText = true
                val ty = cy - (textPaint.descent() + textPaint.ascent()) * 0.5f
                canvas.drawText("ع", cx, ty, textPaint)
                textPaint.isFakeBoldText = false
            }
            IconKind.PDF -> {
                textPaint.color = Color.parseColor("#229ED9")
                textPaint.textSize = w * 0.25f
                textPaint.isFakeBoldText = true
                val ty = cy - (textPaint.descent() + textPaint.ascent()) * 0.5f
                canvas.drawText("PDF", cx, ty, textPaint)
                textPaint.isFakeBoldText = false
            }
        }
    }
}

// ==================== RIGHT-EDGE PAGE SLIDE RAIL ====================

class PageSlideRailView(context: Context) : View(context) {

    var onScrubToPage: ((Int) -> Unit)? = null

    private var currentPage = 0
    private var totalPages = 1
    private var darkMode = false
    private val trackPaint = Paint(Paint.ANTI_ALIAS_FLAG)
    private val thumbPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#E91E63")
    }

    fun setPageInfo(pageIdx: Int, total: Int) {
        currentPage = pageIdx
        totalPages = max(1, total)
        invalidate()
    }

    fun setDarkMode(dark: Boolean) {
        darkMode = dark
        invalidate()
    }

    override fun onDraw(canvas: Canvas) {
        if (totalPages <= 1) return
        val cx = width * 0.5f
        trackPaint.color = if (darkMode) Color.argb(90, 200, 180, 200) else Color.argb(80, 233, 30, 99)
        canvas.drawRoundRect(RectF(cx - 4f, 16f, cx + 4f, height - 16f), 4f, 4f, trackPaint)

        val usable = max(1f, height - 60f)
        val frac = currentPage.toFloat() / max(1, totalPages - 1).toFloat()
        val ty = 30f + frac * usable
        canvas.drawRoundRect(RectF(cx - 9f, ty - 18f, cx + 9f, ty + 18f), 9f, 9f, thumbPaint)
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        if (totalPages <= 1) return false
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN, MotionEvent.ACTION_MOVE -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                val usable = max(1f, height - 60f)
                val frac = ((event.y - 30f) / usable).coerceIn(0f, 1f)
                val target = (frac * (totalPages - 1)).roundToInt().coerceIn(0, totalPages - 1)
                if (target != currentPage) {
                    currentPage = target
                    onScrubToPage?.invoke(target)
                    invalidate()
                }
                return true
            }
        }
        return super.onTouchEvent(event)
    }
}


// ==================== MOVABLE PALM-REST SHIELD BAR ====================

class PalmRestShieldView(context: Context) : View(context) {

    private var dragStartRawY = 0f
    private var startHeight = 0
    private var draggingHandle = false
    private val d = resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val handleZonePx = 30f * d

    override fun onDraw(canvas: Canvas) {
        val w = width.toFloat()
        val h = height.toFloat()
        p.style = Paint.Style.FILL
        p.color = Color.argb(175, 255, 240, 246)
        canvas.drawRoundRect(0f, 0f, w, h + 18f * d, 18f * d, 18f * d, p)

        p.color = Color.argb(215, 244, 143, 177)
        canvas.drawRect(0f, 0f, w, 2.5f * d, p)

        val pillW = 68f * d
        val pillH = 5f * d
        p.color = Color.parseColor("#E91E63")
        canvas.drawRoundRect(
            (w - pillW) / 2f,
            8f * d,
            (w + pillW) / 2f,
            8f * d + pillH,
            pillH / 2f,
            pillH / 2f,
            p
        )

        p.color = Color.parseColor("#880E4F")
        p.textSize = 11f * d
        p.textAlign = Paint.Align.CENTER
        canvas.drawText("🖐️ Palm Rest Area — drag top edge to resize", w / 2f, 26f * d, p)
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        val lp = layoutParams as? FrameLayout.LayoutParams ?: return true
        val parentH = (parent as? View)?.height ?: return true
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                draggingHandle = event.y <= handleZonePx
                if (draggingHandle) {
                    dragStartRawY = event.rawY
                    startHeight = lp.height.takeIf { it > 0 } ?: height
                }
                return true
            }
            MotionEvent.ACTION_MOVE -> {
                if (draggingHandle) {
                    val dy = (dragStartRawY - event.rawY).toInt()
                    val minH = (48f * d).toInt()
                    val maxH = (parentH * 0.52f).toInt().coerceAtLeast(minH)
                    lp.height = (startHeight + dy).coerceIn(minH, maxH)
                    layoutParams = lp
                }
                return true
            }
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                draggingHandle = false
                return true
            }
        }
        return true
    }
}
