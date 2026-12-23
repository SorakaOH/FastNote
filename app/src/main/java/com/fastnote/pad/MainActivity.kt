package com.fastnote.pad

import android.app.Activity
import android.content.ClipData
import android.content.ClipboardManager
import android.content.ContentValues
import android.content.Context
import android.content.Intent
import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.RectF
import android.graphics.Typeface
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
import android.text.Layout
import android.util.DisplayMetrics
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.widget.Button
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.HorizontalScrollView
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.SeekBar
import android.widget.TextView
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
import com.google.mlkit.vision.digitalink.recognition.Ink
import java.io.File
import java.io.FileOutputStream
import java.io.OutputStream
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import java.util.concurrent.Executors
import kotlin.math.min

class MainActivity : AppCompatActivity() {

    private enum class PanelMode { NONE, PEN, HIGHLIGHTER, ERASER, SHAPE, ARABIC }
    private enum class ExportFormat(val label: String, val ext: String, val mimeType: String) {
        PDF("PDF (All Pages)", "pdf", "application/pdf"),
        PNG("PNG (Current Page)", "png", "image/png"),
        TXT("TXT (Arabic Text)", "txt", "text/plain")
    }
    private enum class ExportDestination { DOWNLOADS, PICK_FOLDER, TELEGRAM, SHARE_SHEET }

    private data class PendingExport(val format: ExportFormat, val fileName: String)
    private data class ExportResult(val displayPath: String, val uri: Uri? = null, val file: File? = null)

    // Pastel JNotes-inspired palette
    private val colorBgBlush = Color.parseColor("#FFF1F6")
    private val colorBarWhite = Color.parseColor("#FFFFFFFF")
    private val colorRoseAccent = Color.parseColor("#E91E63")
    private val colorRoseSoft = Color.parseColor("#F48FB1")
    private val colorPillBg = Color.parseColor("#FFF4F8")
    private val colorPillBorder = Color.parseColor("#F3C4D6")
    private val colorTextDark = Color.parseColor("#3B2430")

    private val penPalette = listOf(
        Color.parseColor("#2B2330"),
        Color.parseColor("#E91E63"),
        Color.parseColor("#1E88E5"),
        Color.parseColor("#43A047"),
        Color.parseColor("#8E24AA"),
        Color.parseColor("#F4511E"),
        Color.parseColor("#FDD835"),
        Color.parseColor("#FFFFFF")
    )

    private val highlighterPalette = listOf(
        Color.parseColor("#FFF176"),
        Color.parseColor("#F48FB1"),
        Color.parseColor("#80DEEA"),
        Color.parseColor("#A5D6A7"),
        Color.parseColor("#CE93D8"),
        Color.parseColor("#FFCC80")
    )

    // Core services
    private lateinit var library: FastNoteLibrary
    private val uiHandler = Handler(Looper.getMainLooper())
    private val workerExecutor = Executors.newSingleThreadExecutor()
    private val pdfLock = Any()

    // Document state
    private var currentLibraryDir: File? = null
    private var currentNoteFilePath: String? = null
    private var currentPdfUriString: String? = null
    private var currentDocTitle: String = "Study Note"
    private var isPdfOpen = false
    private var pdfPfd: ParcelFileDescriptor? = null
    private var pdfRenderer: PdfRenderer? = null
    private var currentSearchQuery = ""
    private var sortByDate = true

    // Text / Arabic state
    private var textFontIndex = 0
    private var textSizeSp = 22f
    private var textColorIndex = 0
    private var textBold = false
    private var textItalic = false
    private var textUnderline = false
    private var textAlign = Layout.Alignment.ALIGN_NORMAL
    private var autoArabicEnabled = false
    private var arabicRecognizer: DigitalInkRecognizer? = null
    private var arabicModel: DigitalInkRecognitionModel? = null
    private val autoArabicRunnable = Runnable { convertArabicInk(usePendingOnly = true) }

    // UI references
    private lateinit var inkCanvas: InkCanvasView
    private lateinit var panelHost: LinearLayout
    private lateinit var pageLabel: TextView
    private lateinit var docTitleLabel: TextView
    private lateinit var whisperView: TextView
    private lateinit var outputEditText: EditText
    private var activePanel = PanelMode.NONE
    private var activeMyFilesDialog: AlertDialog? = null
    private var activeSafDialog: AlertDialog? = null
    private val toolButtons = HashMap<String, Button>()
    private var pendingFolderExport: PendingExport? = null

    private val hideWhisperRunnable = Runnable { whisperView.visibility = View.GONE }

    // Activity result launchers
    private val openPdfLauncher = registerForActivityResult(ActivityResultContracts.OpenDocument()) { uri ->
        if (uri != null) {
            try {
                contentResolver.takePersistableUriPermission(uri, Intent.FLAG_GRANT_READ_URI_PERMISSION)
            } catch (_: SecurityException) {
            }
            openPdf(uri)
        }
    }

    private val openFolderTreeLauncher = registerForActivityResult(ActivityResultContracts.OpenDocumentTree()) { uri ->
        if (uri != null) {
            library.saveLinkedTreeUri(uri)
            showSafFolderDialog(uri, DocumentsContract.getTreeDocumentId(uri), mutableListOf())
        }
    }

    private val importFileLauncher = registerForActivityResult(ActivityResultContracts.OpenDocument()) { uri ->
        if (uri == null) return@registerForActivityResult
        val target = currentLibraryDir ?: library.rootDir()
        val name = getDisplayNameFromUri(uri) ?: "imported_${System.currentTimeMillis()}"
        val saved = library.importFileIntoDir(uri, target, name)
        if (saved != null) {
            val ext = saved.extension.lowercase(Locale.ROOT)
            if (ext == "ttf" || ext == "otf") {
                library.importFontFile(uri, saved.name)
                InkCanvasView.registerImportedFonts(library.fontsDir())
                textFontIndex = InkCanvasView.findFontIndexByName(saved.name)
                showWhisper("Imported font: ${saved.nameWithoutExtension}")
            } else {
                showWhisper("Imported \"${saved.name}\"")
            }
            showMyFilesDialog(target)
        } else {
            showWhisper("Import failed")
        }
    }

    private val importFontLauncher = registerForActivityResult(ActivityResultContracts.OpenDocument()) { uri ->
        if (uri == null) return@registerForActivityResult
        val name = getDisplayNameFromUri(uri) ?: "custom.ttf"
        val copied = library.importFontFile(uri, name)
        if (copied != null) {
            InkCanvasView.registerImportedFonts(library.fontsDir())
            library.setDefaultFontName(copied.name)
            textFontIndex = InkCanvasView.findFontIndexByName(copied.name)
            applyTextStyleLive()
            showWhisper("Default font set: ${copied.nameWithoutExtension}")
        } else {
            showWhisper("Pick a .ttf or .otf font file")
        }
    }

    private val createDocumentLauncher = registerForActivityResult(ActivityResultContracts.StartActivityForResult()) { res ->
        val pending = pendingFolderExport
        pendingFolderExport = null
        if (res.resultCode == Activity.RESULT_OK && pending != null) {
            val uri = res.data?.data
            if (uri != null) runExport(pending, ExportDestination.PICK_FOLDER, uri)
        }
    }

    private val backupCreateLauncher = registerForActivityResult(ActivityResultContracts.CreateDocument("application/zip")) { uri ->
        if (uri == null) return@registerForActivityResult
        workerExecutor.execute {
            try {
                contentResolver.openOutputStream(uri)?.use { library.exportZipBackup(it) }
                runOnUiThread { showWhisper("Backup saved (.zip)") }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("Backup failed: ${e.localizedMessage}") }
            }
        }
    }

    private val backupRestoreLauncher = registerForActivityResult(ActivityResultContracts.OpenDocument()) { uri ->
        if (uri == null) return@registerForActivityResult
        workerExecutor.execute {
            try {
                val count = contentResolver.openInputStream(uri)?.use { library.restoreZipBackup(it) } ?: 0
                InkCanvasView.registerImportedFonts(library.fontsDir())
                textFontIndex = textFontIndex.coerceIn(0, (InkCanvasView.fontStyles.size - 1).coerceAtLeast(0))
                runOnUiThread { showWhisper("Restored $count files from backup") }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("Restore failed: ${e.localizedMessage}") }
            }
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        library = FastNoteLibrary(this).apply { ensureSetup() }
        currentLibraryDir = library.rootDir()
        InkCanvasView.registerImportedFonts(library.fontsDir())
        textFontIndex = InkCanvasView.findFontIndexByName(library.getDefaultFontName())

        setupUi()

        val session = library.loadSession()
        if (session.reopenOnLaunch && session.pathOrUri.isNotBlank()) {
            reopenSession(session)
        } else {
            val autosave = File(filesDir, "autosave.json")
            if (autosave.exists()) {
                inkCanvas.loadFromJson(autosave.readText(Charsets.UTF_8))
                updatePageLabel()
            }
        }
    }

    override fun onPause() {
        super.onPause()
        saveCurrentStateNow(quiet = true)
    }

    override fun onDestroy() {
        super.onDestroy()
        uiHandler.removeCallbacks(hideWhisperRunnable)
        uiHandler.removeCallbacks(autoArabicRunnable)
        arabicRecognizer?.close()
        inkCanvas.releaseBitmaps()
        workerExecutor.execute { closePdfResources() }
        workerExecutor.shutdown()
    }

    // ==================== UI SETUP (ZERO LAYOUT XMLs) ====================

    private fun dp(v: Int): Int = (v * resources.displayMetrics.density).toInt()

    private fun makeCardBg(fill: Int, stroke: Int, radiusDp: Int): GradientDrawable =
        GradientDrawable().apply {
            setColor(fill)
            cornerRadius = dp(radiusDp).toFloat()
            setStroke(dp(1), stroke)
        }

    private fun makeChip(label: String, onClick: () -> Unit): Button = Button(this).apply {
        text = label
        isAllCaps = false
        textSize = 12f
        setTextColor(colorTextDark)
        typeface = Typeface.create("sans-serif-medium", Typeface.NORMAL)
        background = makeCardBg(colorPillBg, colorPillBorder, 10)
        setPadding(dp(10), dp(4), dp(10), dp(4))
        minWidth = 0
        minimumWidth = 0
        minHeight = dp(34)
        minimumHeight = dp(34)
        layoutParams = LinearLayout.LayoutParams(
            ViewGroup.LayoutParams.WRAP_CONTENT,
            ViewGroup.LayoutParams.WRAP_CONTENT
        ).apply { marginEnd = dp(5) }
        setOnClickListener { onClick() }
    }

    private fun styleChip(btn: Button, active: Boolean) {
        btn.background = if (active) {
            makeCardBg(colorRoseAccent, colorRoseAccent, 10)
        } else {
            makeCardBg(colorPillBg, colorPillBorder, 10)
        }
        btn.setTextColor(if (active) Color.WHITE else colorTextDark)
    }

    private fun setupUi() {
        val rootFrame = FrameLayout(this).apply {
            setBackgroundColor(colorBgBlush)
            fitsSystemWindows = true
        }

        val mainCol = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            layoutParams = FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        }

        // Top toolbar (horizontally scrollable so nothing overflows on compact tablets)
        val topBarScroll = HorizontalScrollView(this).apply {
            isHorizontalScrollBarEnabled = false
            setBackgroundColor(colorBarWhite)
            elevation = dp(3).toFloat()
        }
        val topBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(8), dp(6), dp(8), dp(6))
        }

        topBar.addView(makeChip("Files") { showMyFilesDialog(currentLibraryDir ?: library.rootDir()) })
        topBar.addView(makeChip("Undo") {
            if (!inkCanvas.undo()) showWhisper("Nothing to undo")
        })
        topBar.addView(makeChip("Redo") {
            if (!inkCanvas.redo()) showWhisper("Nothing to redo")
        })

        fun addToolBtn(key: String, label: String, onClick: () -> Unit) {
            val btn = makeChip(label, onClick)
            toolButtons[key] = btn
            topBar.addView(btn)
        }

        addToolBtn("PEN", "Pen") {
            inkCanvas.currentMode = InkCanvasView.ToolMode.PEN
            togglePanel(PanelMode.PEN)
            refreshToolHighlights()
        }
        addToolBtn("HL", "Highlight") {
            inkCanvas.currentMode = InkCanvasView.ToolMode.HIGHLIGHTER
            inkCanvas.currentColor = highlighterPalette.first()
            togglePanel(PanelMode.HIGHLIGHTER)
            refreshToolHighlights()
        }
        addToolBtn("ERASE", "Eraser") {
            inkCanvas.currentMode = InkCanvasView.ToolMode.ERASER
            togglePanel(PanelMode.ERASER)
            refreshToolHighlights()
        }
        addToolBtn("SHAPE", "Shape") {
            inkCanvas.currentMode = InkCanvasView.ToolMode.SHAPE
            togglePanel(PanelMode.SHAPE)
            refreshToolHighlights()
        }
        addToolBtn("TEXT", "Text") {
            inkCanvas.currentMode = InkCanvasView.ToolMode.TEXT
            togglePanel(PanelMode.ARABIC)
            refreshToolHighlights()
        }
        addToolBtn("SCROLL", "Scroll") {
            inkCanvas.currentMode = InkCanvasView.ToolMode.READ_SCROLL
            activePanel = PanelMode.NONE
            panelHost.visibility = View.GONE
            refreshToolHighlights()
        }

        topBar.addView(makeChip("عربي") {
            togglePanel(PanelMode.ARABIC)
        })
        topBar.addView(makeChip("Paper") { cyclePaperStyle() })
        topBar.addView(makeChip("Export") { showSaveExportDialog() })
        topBar.addView(makeChip("More") { showMoreMenu() })

        topBarScroll.addView(topBar)
        mainCol.addView(topBarScroll)

        // Expandable tool options panel
        panelHost = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#FFF8FB"))
            setPadding(dp(10), dp(6), dp(10), dp(6))
            visibility = View.GONE
            elevation = dp(2).toFloat()
        }
        mainCol.addView(panelHost)

        outputEditText = EditText(this).apply {
            hint = "اكتب أو حوّل خطك هنا..."
            setHintTextColor(colorRoseSoft)
            textDirection = View.TEXT_DIRECTION_RTL
            minLines = 1
            maxLines = 3
            background = makeCardBg(Color.WHITE, colorPillBorder, 10)
            setPadding(dp(10), dp(6), dp(10), dp(6))
        }

        // Ink canvas
        inkCanvas = InkCanvasView(this).apply {
            layoutParams = LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                0,
                1f
            )
            onPageChanged = { idx, total ->
                updatePageLabel(idx, total)
                if (isPdfOpen) requestPdfPageRender(idx)
            }
            onStrokeAddedForArabic = {
                if (autoArabicEnabled) {
                    uiHandler.removeCallbacks(autoArabicRunnable)
                    uiHandler.postDelayed(autoArabicRunnable, 1200L)
                }
            }
            onStickerSelected = { sticker ->
                if (sticker != null) {
                    textFontIndex = sticker.fontIndex.coerceIn(0, (InkCanvasView.fontStyles.size - 1).coerceAtLeast(0))
                    textSizeSp = sticker.sizeSp
                    textBold = sticker.bold
                    textItalic = sticker.italic
                    textUnderline = sticker.underline
                    textAlign = sticker.align
                    val idx = penPalette.indexOf(sticker.color)
                    if (idx >= 0) textColorIndex = idx
                    syncOutputEditTextStyle()
                }
            }
            onEmptyTextTap = { px, py ->
                val txt = outputEditText.text.toString().trim()
                if (txt.isNotEmpty()) {
                    inkCanvas.addTextStickerOnVisiblePage(
                        text = txt,
                        fontIndex = textFontIndex,
                        sizeSp = textSizeSp,
                        color = penPalette[textColorIndex],
                        bold = textBold,
                        italic = textItalic,
                        underline = textUnderline,
                        align = textAlign,
                        pageX = px,
                        pageY = py
                    )
                    outputEditText.setText("")
                } else {
                    promptNewTextSticker(px, py)
                }
            }
        }
        mainCol.addView(inkCanvas)

        // Bottom compact status / page nav bar
        val bottomBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setBackgroundColor(colorBarWhite)
            setPadding(dp(8), dp(4), dp(8), dp(4))
            elevation = dp(3).toFloat()
        }

        docTitleLabel = TextView(this).apply {
            text = currentDocTitle
            textSize = 12f
            setTextColor(colorTextDark)
            maxLines = 1
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            setOnClickListener { promptRenameCurrentNote() }
        }
        bottomBar.addView(docTitleLabel)

        bottomBar.addView(makeChip("◀") { inkCanvas.goToPage(inkCanvas.getCurrentVisiblePage() - 1) })
        pageLabel = TextView(this).apply {
            text = "1 / 1"
            textSize = 12f
            setTextColor(colorTextDark)
            setPadding(dp(6), 0, dp(6), 0)
            setOnClickListener { promptJumpToPage() }
        }
        bottomBar.addView(pageLabel)
        bottomBar.addView(makeChip("▶") { inkCanvas.goToPage(inkCanvas.getCurrentVisiblePage() + 1) })
        if (!isPdfOpen) {
            bottomBar.addView(makeChip("+ Page") {
                if (isPdfOpen) showWhisper("Page count comes from open PDF") else inkCanvas.addBlankPage()
            })
        }
        bottomBar.addView(makeChip("Fit") { inkCanvas.fitWidthToView() })
        mainCol.addView(bottomBar)

        rootFrame.addView(mainCol)

        // Floating toast-style pill
        whisperView = TextView(this).apply {
            textSize = 13f
            setTextColor(Color.WHITE)
            background = makeCardBg(Color.parseColor("#DD3B2430"), colorRoseSoft, 18)
            setPadding(dp(16), dp(8), dp(16), dp(8))
            visibility = View.GONE
            layoutParams = FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            ).apply { bottomMargin = dp(58) }
        }
        rootFrame.addView(whisperView)

        setContentView(rootFrame)
        refreshToolHighlights()
    }

    private fun refreshToolHighlights() {
        val m = inkCanvas.currentMode
        val penActive = m in listOf(
            InkCanvasView.ToolMode.PEN,
            InkCanvasView.ToolMode.PENCIL,
            InkCanvasView.ToolMode.FOUNTAIN,
            InkCanvasView.ToolMode.GLOW,
            InkCanvasView.ToolMode.DASHED
        )
        toolButtons["PEN"]?.let { styleChip(it, penActive) }
        toolButtons["HL"]?.let { styleChip(it, m == InkCanvasView.ToolMode.HIGHLIGHTER) }
        toolButtons["ERASE"]?.let { styleChip(it, m == InkCanvasView.ToolMode.ERASER) }
        toolButtons["SHAPE"]?.let { styleChip(it, m == InkCanvasView.ToolMode.SHAPE) }
        toolButtons["TEXT"]?.let { styleChip(it, m == InkCanvasView.ToolMode.TEXT) }
        toolButtons["SCROLL"]?.let { styleChip(it, m == InkCanvasView.ToolMode.READ_SCROLL) }
    }

    private fun updatePageLabel(idx: Int = inkCanvas.getCurrentVisiblePage(), total: Int = inkCanvas.getPageCount()) {
        pageLabel.text = "${idx + 1} / $total"
    }

    private fun showWhisper(msg: String) {
        whisperView.text = msg
        whisperView.visibility = View.VISIBLE
        uiHandler.removeCallbacks(hideWhisperRunnable)
        uiHandler.postDelayed(hideWhisperRunnable, 2600L)
    }

    // ==================== EXPANDABLE TOOL PANELS ====================

    private fun togglePanel(mode: PanelMode) {
        if (activePanel == mode && panelHost.visibility == View.VISIBLE) {
            activePanel = PanelMode.NONE
            panelHost.visibility = View.GONE
            return
        }
        activePanel = mode
        rebuildPanel()
        panelHost.visibility = View.VISIBLE
    }

    private fun rebuildPanel() {
        (outputEditText.parent as? ViewGroup)?.removeView(outputEditText)
        panelHost.removeAllViews()
        when (activePanel) {
            PanelMode.PEN -> buildPenPanel()
            PanelMode.HIGHLIGHTER -> buildHighlighterPanel()
            PanelMode.ERASER -> buildEraserPanel()
            PanelMode.SHAPE -> buildShapePanel()
            PanelMode.ARABIC -> buildArabicPanel()
            PanelMode.NONE -> panelHost.visibility = View.GONE
        }
    }

    private fun buildColorRow(colors: List<Int>, selected: Int, onPick: (Int, Int) -> Unit): View {
        val scroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val row = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dp(4), 0, dp(4))
        }
        colors.forEachIndexed { idx, c ->
            val dot = View(this).apply {
                val active = c == selected
                background = makeCardBg(c, if (active) colorRoseAccent else colorPillBorder, 14)
                layoutParams = LinearLayout.LayoutParams(dp(if (active) 30 else 26), dp(if (active) 30 else 26)).apply {
                    marginEnd = dp(8)
                }
                setOnClickListener { onPick(idx, c) }
            }
            row.addView(dot)
        }
        scroll.addView(row)
        return scroll
    }

    private fun buildSliderRow(label: String, minVal: Int, maxVal: Int, currentVal: Int, onChange: (Int) -> Unit): LinearLayout {
        return LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            val tv = TextView(this@MainActivity).apply {
                text = "$label: $currentVal"
                textSize = 12f
                setTextColor(colorTextDark)
                setPadding(0, 0, dp(8), 0)
            }
            val sb = SeekBar(this@MainActivity).apply {
                max = (maxVal - minVal).coerceAtLeast(1)
                progress = (currentVal - minVal).coerceIn(0, max)
                layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
                setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                    override fun onProgressChanged(s: SeekBar?, p: Int, fromUser: Boolean) {
                        val v = minVal + p
                        tv.text = "$label: $v"
                        onChange(v)
                    }
                    override fun onStartTrackingTouch(s: SeekBar?) {}
                    override fun onStopTrackingTouch(s: SeekBar?) {}
                })
            }
            addView(tv)
            addView(sb)
        }
    }

    private fun buildPenPanel() {
        val brushScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val brushRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        listOf(
            "Pen" to InkCanvasView.ToolMode.PEN,
            "Pencil" to InkCanvasView.ToolMode.PENCIL,
            "Fountain" to InkCanvasView.ToolMode.FOUNTAIN,
            "Glow" to InkCanvasView.ToolMode.GLOW,
            "Dashed" to InkCanvasView.ToolMode.DASHED
        ).forEach { (name, mode) ->
            val btn = makeChip(name) {
                inkCanvas.currentMode = mode
                rebuildPanel()
                refreshToolHighlights()
            }
            styleChip(btn, inkCanvas.currentMode == mode)
            brushRow.addView(btn)
        }
        brushScroll.addView(brushRow)
        panelHost.addView(brushScroll)
        panelHost.addView(buildColorRow(penPalette, inkCanvas.currentColor) { _, c ->
            inkCanvas.currentColor = c
            rebuildPanel()
        })
        panelHost.addView(buildSliderRow("Size", 2, 24, inkCanvas.currentPenWidth.toInt()) {
            inkCanvas.currentPenWidth = it.toFloat()
        })
    }

    private fun buildHighlighterPanel() {
        panelHost.addView(buildColorRow(highlighterPalette, inkCanvas.currentColor) { _, c ->
            inkCanvas.currentColor = c
            rebuildPanel()
        })
        panelHost.addView(buildSliderRow("Width", 12, 60, inkCanvas.currentHighlighterWidth.toInt()) {
            inkCanvas.currentHighlighterWidth = it.toFloat()
        })
    }

    private fun buildEraserPanel() {
        val row = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        row.addView(makeChip("Clear This Page") {
            AlertDialog.Builder(this)
                .setTitle("Clear Page?")
                .setMessage("Remove all ink and text from page ${inkCanvas.getCurrentVisiblePage() + 1}?")
                .setPositiveButton("Clear") { _, _ -> inkCanvas.clearCurrentPage() }
                .setNegativeButton("Cancel", null)
                .show()
        })
        panelHost.addView(row)
        panelHost.addView(buildSliderRow("Radius", 10, 64, inkCanvas.currentEraserRadius.toInt()) {
            inkCanvas.currentEraserRadius = it.toFloat()
        })
    }

    private fun buildShapePanel() {
        val row = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        listOf(
            "Line" to InkCanvasView.ShapeKind.LINE,
            "Rect" to InkCanvasView.ShapeKind.RECT,
            "Circle" to InkCanvasView.ShapeKind.CIRCLE,
            "Arrow" to InkCanvasView.ShapeKind.ARROW
        ).forEach { (name, kind) ->
            val btn = makeChip(name) {
                inkCanvas.currentShapeKind = kind
                rebuildPanel()
            }
            styleChip(btn, inkCanvas.currentShapeKind == kind)
            row.addView(btn)
        }
        panelHost.addView(row)
        panelHost.addView(buildColorRow(penPalette, inkCanvas.currentColor) { _, c ->
            inkCanvas.currentColor = c
            rebuildPanel()
        })
        panelHost.addView(buildSliderRow("Thickness", 2, 18, inkCanvas.currentPenWidth.toInt()) {
            inkCanvas.currentPenWidth = it.toFloat()
        })
    }

    private fun buildArabicPanel() {
        val row1 = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val r1 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        r1.addView(makeChip("Convert Ink") { convertArabicInk(usePendingOnly = true) })
        r1.addView(makeChip("Convert All") { convertArabicInk(usePendingOnly = false) })
        val autoBtn = makeChip(if (autoArabicEnabled) "Auto: ON" else "Auto: OFF") {
            autoArabicEnabled = !autoArabicEnabled
            rebuildPanel()
            showWhisper(if (autoArabicEnabled) "Auto Arabic conversion enabled" else "Auto conversion off")
        }
        styleChip(autoBtn, autoArabicEnabled)
        r1.addView(autoBtn)
        r1.addView(makeChip("Place Text") { placeBoxTextOnCanvas() })
        r1.addView(makeChip("Copy") { copyRecognizedText() })
        r1.addView(makeChip("Delete Sel.") {
            if (!inkCanvas.deleteSelectedSticker()) showWhisper("Tap a text sticker first")
        })
        row1.addView(r1)
        panelHost.addView(row1)

        val row2 = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val r2 = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(0, dp(4), 0, dp(4))
        }
        val bBtn = makeChip("B") { textBold = !textBold; applyTextStyleLive(); rebuildPanel() }
        styleChip(bBtn, textBold); r2.addView(bBtn)
        val iBtn = makeChip("I") { textItalic = !textItalic; applyTextStyleLive(); rebuildPanel() }
        styleChip(iBtn, textItalic); r2.addView(iBtn)
        val uBtn = makeChip("U") { textUnderline = !textUnderline; applyTextStyleLive(); rebuildPanel() }
        styleChip(uBtn, textUnderline); r2.addView(uBtn)
        r2.addView(makeChip("Font: ${InkCanvasView.fontStyles.getOrNull(textFontIndex)?.label ?: "Normal"}") {
            textFontIndex = (textFontIndex + 1) % InkCanvasView.fontStyles.size.coerceAtLeast(1)
            applyTextStyleLive()
            rebuildPanel()
        })
        r2.addView(makeChip("A-") {
            textSizeSp = (textSizeSp - 2f).coerceAtLeast(12f)
            applyTextStyleLive()
        })
        r2.addView(makeChip("A+") {
            textSizeSp = (textSizeSp + 2f).coerceAtMost(56f)
            applyTextStyleLive()
        })
        r2.addView(makeChip("Align") {
            textAlign = when (textAlign) {
                Layout.Alignment.ALIGN_NORMAL -> Layout.Alignment.ALIGN_CENTER
                Layout.Alignment.ALIGN_CENTER -> Layout.Alignment.ALIGN_OPPOSITE
                else -> Layout.Alignment.ALIGN_NORMAL
            }
            applyTextStyleLive()
            showWhisper("Align: ${textAlign.name.removePrefix("ALIGN_")}")
        })
        row2.addView(r2)
        panelHost.addView(row2)

        panelHost.addView(buildColorRow(penPalette, penPalette[textColorIndex]) { idx, _ ->
            textColorIndex = idx
            applyTextStyleLive()
            rebuildPanel()
        })
        syncOutputEditTextStyle()
        panelHost.addView(outputEditText)
    }

    private fun syncOutputEditTextStyle() {
        outputEditText.typeface = InkCanvasView.resolveTypeface(textFontIndex, textBold, textItalic)
        outputEditText.textSize = textSizeSp.coerceIn(13f, 22f)
    }

    private fun applyTextStyleLive() {
        syncOutputEditTextStyle()
        inkCanvas.updateSelectedSticker(
            fontIndex = textFontIndex,
            sizeSp = textSizeSp,
            color = penPalette[textColorIndex],
            bold = textBold,
            italic = textItalic,
            underline = textUnderline,
            align = textAlign
        )
    }

    private fun placeBoxTextOnCanvas() {
        val txt = outputEditText.text.toString().trim()
        if (txt.isEmpty()) {
            showWhisper("Type something first")
            return
        }
        inkCanvas.addTextStickerOnVisiblePage(
            text = txt,
            fontIndex = textFontIndex,
            sizeSp = textSizeSp,
            color = penPalette[textColorIndex],
            bold = textBold,
            italic = textItalic,
            underline = textUnderline,
            align = textAlign
        )
        outputEditText.setText("")
    }

    private fun promptNewTextSticker(px: Float, py: Float) {
        val input = EditText(this).apply {
            hint = "Enter Arabic or English text"
            textDirection = View.TEXT_DIRECTION_ANY_RTL
        }
        AlertDialog.Builder(this)
            .setTitle("Add Text")
            .setView(input)
            .setPositiveButton("Place") { _, _ ->
                val txt = input.text.toString().trim()
                if (txt.isNotEmpty()) {
                    inkCanvas.addTextStickerOnVisiblePage(
                        text = txt,
                        fontIndex = textFontIndex,
                        sizeSp = textSizeSp,
                        color = penPalette[textColorIndex],
                        bold = textBold,
                        italic = textItalic,
                        underline = textUnderline,
                        align = textAlign,
                        pageX = px,
                        pageY = py
                    )
                }
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun copyRecognizedText() {
        val text = outputEditText.text.toString().ifBlank { collectArabicText() }
        if (text.isBlank()) {
            showWhisper("No text to copy")
            return
        }
        val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
        cm.setPrimaryClip(ClipData.newPlainText("FastNote Arabic Text", text))
        showWhisper("Copied to clipboard")
    }

    // ==================== OFFLINE ARABIC DIGITAL INK RECOGNITION ====================

    private fun convertArabicInk(usePendingOnly: Boolean) {
        val batch = inkCanvas.buildArabicInkBatch(usePendingOnly)
        if (batch == null) {
            showWhisper("Write something with Pen first")
            return
        }
        val model = arabicModel ?: try {
            val id = DigitalInkRecognitionModelIdentifier.fromLanguageTag("ar")
                ?: run { showWhisper("Arabic model unavailable"); return }
            DigitalInkRecognitionModel.builder(id).build().also { arabicModel = it }
        } catch (e: Exception) {
            showWhisper("Model init error: ${e.localizedMessage}")
            return
        }

        val rm = RemoteModelManager.getInstance()
        rm.isModelDownloaded(model)
            .addOnSuccessListener { downloaded ->
                if (downloaded) {
                    runArabicRecognizer(model, batch)
                } else {
                    showWhisper("Downloading Arabic model (1-time)...")
                    rm.download(model, DownloadConditions.Builder().build())
                        .addOnSuccessListener { runArabicRecognizer(model, batch) }
                        .addOnFailureListener { e ->
                            showWhisper("Download failed (check Wi-Fi): ${e.localizedMessage}")
                        }
                }
            }
            .addOnFailureListener { e -> showWhisper("Model check failed: ${e.localizedMessage}") }
    }

    private fun runArabicRecognizer(model: DigitalInkRecognitionModel, batch: InkCanvasView.InkBatch) {
        val recognizer = arabicRecognizer ?: DigitalInkRecognition.getClient(
            DigitalInkRecognizerOptions.builder(model).build()
        ).also { arabicRecognizer = it }

        recognizer.recognize(batch.ink)
            .addOnSuccessListener { result ->
                val text = result.candidates.firstOrNull()?.text?.trim().orEmpty()
                if (text.isNotEmpty()) {
                    inkCanvas.replaceStrokesWithText(
                        pageIndex = batch.pageIndex,
                        strokeIds = batch.strokeIds,
                        text = text,
                        bounds = batch.bounds,
                        fontIndex = textFontIndex,
                        sizeSp = textSizeSp,
                        color = penPalette[textColorIndex],
                        bold = textBold,
                        italic = textItalic,
                        underline = textUnderline,
                        align = textAlign
                    )
                    outputEditText.setText(text)
                    outputEditText.setSelection(text.length)
                    showWhisper("Converted! Tap عربي to adjust style")
                } else {
                    showWhisper("Couldn't read that — strokes kept")
                }
            }
            .addOnFailureListener { e -> showWhisper("Recognition failed: ${e.localizedMessage}") }
    }

    // ==================== MORE MENU, PAPER & BACKUP ====================

    private fun cyclePaperStyle() {
        val all = InkCanvasView.PaperStyle.values()
        val next = all[(inkCanvas.getPaperStyle().ordinal + 1) % all.size]
        inkCanvas.setPaperStyle(next)
        showWhisper("Paper: ${next.name.lowercase(Locale.ROOT).replaceFirstChar { it.uppercase() }}")
    }

    private fun showMoreMenu() {
        val items = arrayOf(
            "New Blank Note",
            "Open PDF...",
            "Save Note Now",
            "Import Custom Font (.ttf / .otf)",
            "Backup All (.zip)",
            "Restore Backup (.zip)",
            "Linked Storage Folder (SAF)",
            "Toggle Auto-Reopen Last File",
            "Recent Files"
        )
        AlertDialog.Builder(this)
            .setTitle("FastNote Menu")
            .setItems(items) { _, which ->
                when (which) {
                    0 -> startNewBlankNote()
                    1 -> openPdfLauncher.launch(arrayOf("application/pdf"))
                    2 -> promptSaveNote()
                    3 -> importFontLauncher.launch(arrayOf("*/*"))
                    4 -> showBackupDialog()
                    5 -> backupRestoreLauncher.launch(arrayOf("application/zip", "application/octet-stream", "*/*"))
                    6 -> {
                        val linked = library.getLinkedTreeUri()
                        if (linked != null) {
                            showSafFolderDialog(linked, DocumentsContract.getTreeDocumentId(linked), mutableListOf())
                        } else {
                            openFolderTreeLauncher.launch(null)
                        }
                    }
                    7 -> {
                        val next = !library.loadSession().reopenOnLaunch
                        library.setReopenOnLaunch(next)
                        showWhisper("Auto-reopen on launch: ${if (next) "ON" else "OFF"}")
                    }
                    8 -> showRecentsDialog()
                }
            }
            .show()
    }

    private fun showBackupDialog() {
        val stamp = SimpleDateFormat("yyyy-MM-dd", Locale.US).format(Date())
        val defaultName = "FastNote-Backup-$stamp.zip"
        AlertDialog.Builder(this)
            .setTitle("Backup All Files (.zip)")
            .setItems(arrayOf("Choose Save Location...", "Save to Downloads/FastNote/")) { _, which ->
                when (which) {
                    0 -> backupCreateLauncher.launch(defaultName)
                    1 -> {
                        showWhisper("Saving backup to Downloads/FastNote/...")
                        workerExecutor.execute {
                            try {
                                val res = writeBytesToDestination(defaultName, "application/zip", ExportDestination.DOWNLOADS, null) { out ->
                                    library.exportZipBackup(out)
                                }
                                runOnUiThread { showWhisper("Backup saved: ${res.displayPath}") }
                            } catch (e: Exception) {
                                runOnUiThread { showWhisper("Backup failed: ${e.localizedMessage}") }
                            }
                        }
                    }
                }
            }
            .show()
    }

    // ==================== MY FILES, FOLDERS, TRASH & SAF ====================

    private fun showMyFilesDialog(dir: File) {
        activeMyFilesDialog?.dismiss()
        currentLibraryDir = dir
        val items = library.listItems(dir, currentSearchQuery, sortByDate)
        val labels = mutableListOf<String>()
        val actions = mutableListOf<() -> Unit>()

        if (dir.canonicalPath != library.rootDir().canonicalPath) {
            labels.add("⬆ Up One Folder")
            actions.add { showMyFilesDialog(dir.parentFile ?: library.rootDir()) }
        }
        for (f in items) {
            val prefix = if (f.isDirectory) "📁 " else when (f.extension.lowercase(Locale.ROOT)) {
                "pdf" -> "📄 "
                "ttf", "otf" -> "🔤 "
                else -> "📝 "
            }
            labels.add(prefix + f.name)
            actions.add {
                if (f.isDirectory) showMyFilesDialog(f) else showFileOptionsDialog(f, dir)
            }
        }
        labels.add("＋ New Folder")
        actions.add { promptNewFolder(dir) }
        labels.add("📥 Import PDF / Font / Note")
        actions.add { importFileLauncher.launch(arrayOf("*/*")) }
        labels.add("🔍 Search: ${if (currentSearchQuery.isBlank()) "None" else currentSearchQuery}")
        actions.add { promptSearchFiles(dir) }
        labels.add("🗑 Trash (${library.listTrash().size})")
        actions.add { showTrashDialog() }

        activeMyFilesDialog = AlertDialog.Builder(this)
            .setTitle(library.relativeLabel(dir))
            .setItems(labels.toTypedArray()) { _, which -> actions[which]() }
            .setNeutralButton(if (sortByDate) "Sort: Date" else "Sort: Name") { _, _ ->
                sortByDate = !sortByDate
                showMyFilesDialog(dir)
            }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun showFileOptionsDialog(file: File, currentDir: File) {
        val opts = arrayOf("Open", "Rename", "Move to Trash")
        AlertDialog.Builder(this)
            .setTitle(file.name)
            .setItems(opts) { _, which ->
                when (which) {
                    0 -> openLibraryFile(file)
                    1 -> {
                        val input = EditText(this).apply { setText(file.nameWithoutExtension) }
                        AlertDialog.Builder(this)
                            .setTitle("Rename")
                            .setView(input)
                            .setPositiveButton("Save") { _, _ ->
                                val renamed = library.renameItem(file, input.text.toString())
                                if (renamed != null && currentNoteFilePath == file.absolutePath) {
                                    currentNoteFilePath = renamed.absolutePath
                                    currentDocTitle = renamed.nameWithoutExtension
                                    docTitleLabel.text = currentDocTitle
                                }
                                showMyFilesDialog(currentDir)
                            }
                            .setNegativeButton("Cancel", null)
                            .show()
                    }
                    2 -> {
                        library.moveToTrash(file)
                        showWhisper("Moved to Trash (30-day restore)")
                        showMyFilesDialog(currentDir)
                    }
                }
            }
            .show()
    }

    private fun openLibraryFile(file: File) {
        saveCurrentStateNow(quiet = true)
        when (file.extension.lowercase(Locale.ROOT)) {
            "pdf" -> openPdf(Uri.fromFile(file))
            "ttf", "otf" -> {
                val dst = File(library.fontsDir(), file.name)
                if (!dst.exists()) file.copyTo(dst)
                InkCanvasView.registerImportedFonts(library.fontsDir())
                library.setDefaultFontName(file.name)
                textFontIndex = InkCanvasView.findFontIndexByName(file.name)
                showWhisper("Loaded font: ${file.nameWithoutExtension}")
            }
            else -> {
                workerExecutor.execute { closePdfResources() }
                isPdfOpen = false
                currentPdfUriString = null
                currentNoteFilePath = file.absolutePath
                currentDocTitle = file.nameWithoutExtension
                docTitleLabel.text = currentDocTitle
                inkCanvas.resetBlankDocument()
                inkCanvas.loadFromJson(file.readText(Charsets.UTF_8))
                updatePageLabel()
                library.addRecent(file.absolutePath, currentDocTitle, false)
                showWhisper("Opened \"$currentDocTitle\"")
            }
        }
    }

    private fun promptNewFolder(parent: File) {
        val input = EditText(this).apply { hint = "Folder name" }
        AlertDialog.Builder(this)
            .setTitle("New Folder")
            .setView(input)
            .setPositiveButton("Create") { _, _ ->
                if (library.createFolder(parent, input.text.toString()) == null) {
                    showWhisper("Could not create folder")
                }
                showMyFilesDialog(parent)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun promptSearchFiles(dir: File) {
        val input = EditText(this).apply {
            hint = "Leave blank to clear search"
            setText(currentSearchQuery)
        }
        AlertDialog.Builder(this)
            .setTitle("Search My Files")
            .setView(input)
            .setPositiveButton("Search") { _, _ ->
                currentSearchQuery = input.text.toString().trim()
                showMyFilesDialog(dir)
            }
            .setNegativeButton("Clear") { _, _ ->
                currentSearchQuery = ""
                showMyFilesDialog(dir)
            }
            .show()
    }

    private fun showTrashDialog() {
        val items = library.listTrash()
        if (items.isEmpty()) {
            showWhisper("Trash is empty")
            return
        }
        val names = items.map { it.name.substringAfter("_", it.name) }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("Trash (Tap to Restore)")
            .setItems(names) { _, which ->
                val restored = library.restoreFromTrash(items[which])
                showWhisper(if (restored != null) "Restored \"${restored.name}\"" else "Restore failed")
                showTrashDialog()
            }
            .setNeutralButton("Empty Trash") { _, _ ->
                library.emptyTrash()
                showWhisper("Trash emptied")
            }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun showSafFolderDialog(treeUri: Uri, parentDocId: String, history: MutableList<String>) {
        activeSafDialog?.dismiss()
        val entries = library.listSafFolder(treeUri, parentDocId)
        val labels = mutableListOf<String>()
        val actions = mutableListOf<() -> Unit>()
        if (history.isNotEmpty()) {
            labels.add("⬆ Back")
            actions.add {
                val prev = history.removeAt(history.size - 1)
                showSafFolderDialog(treeUri, prev, history)
            }
        }
        for (e in entries) {
            labels.add((if (e.isDir) "📁 " else "📄 ") + e.name)
            actions.add {
                if (e.isDir) {
                    history.add(parentDocId)
                    showSafFolderDialog(treeUri, e.documentId, history)
                } else if (e.name.lowercase(Locale.ROOT).endsWith(".pdf")) {
                    openPdf(e.uri)
                } else {
                    showWhisper("File: ${e.name}")
                }
            }
        }
        labels.add("＋ New Folder")
        actions.add {
            val input = EditText(this).apply { hint = "Folder name" }
            AlertDialog.Builder(this)
                .setTitle("New SAF Folder")
                .setView(input)
                .setPositiveButton("Create") { _, _ ->
                    library.createSafFolder(treeUri, input.text.toString(), parentDocId)
                    showSafFolderDialog(treeUri, parentDocId, history)
                }
                .setNegativeButton("Cancel", null)
                .show()
        }
        activeSafDialog = AlertDialog.Builder(this)
            .setTitle("Linked Storage Folder")
            .setItems(labels.toTypedArray()) { _, i -> actions[i]() }
            .setNeutralButton("Change Folder") { _, _ -> openFolderTreeLauncher.launch(null) }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun showRecentsDialog() {
        val recents = library.getRecents()
        if (recents.isEmpty()) {
            showWhisper("No recent files yet")
            return
        }
        val names = recents.map { (if (it.isPdf) "📄 " else "📝 ") + it.title }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("Recent Files")
            .setItems(names) { _, which ->
                val e = recents[which]
                reopenSession(FastNoteLibrary.SessionState(e.pathOrUri, e.title, e.isPdf, 0, 1f, true))
            }
            .show()
    }

    // ==================== SAVE, REOPEN & PDF ====================

    private fun startNewBlankNote() {
        saveCurrentStateNow(quiet = true)
        workerExecutor.execute { closePdfResources() }
        isPdfOpen = false
        currentPdfUriString = null
        currentNoteFilePath = null
        currentDocTitle = "Study Note"
        docTitleLabel.text = currentDocTitle
        inkCanvas.resetBlankDocument()
        showWhisper("New note ready")
    }

    private fun promptRenameCurrentNote() {
        val input = EditText(this).apply { setText(currentDocTitle) }
        AlertDialog.Builder(this)
            .setTitle("Note Title")
            .setView(input)
            .setPositiveButton("Save") { _, _ ->
                val name = input.text.toString().trim()
                if (name.isNotEmpty()) {
                    currentDocTitle = name
                    docTitleLabel.text = name
                }
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun promptSaveNote() {
        val input = EditText(this).apply { setText(currentDocTitle) }
        AlertDialog.Builder(this)
            .setTitle("Save Note to My Files")
            .setView(input)
            .setPositiveButton("Save") { _, _ ->
                val name = input.text.toString().trim().ifEmpty { "Study Note" }
                currentDocTitle = name
                docTitleLabel.text = name
                if (isPdfOpen) {
                    saveCurrentStateNow(quiet = false)
                } else {
                    val safe = name.replace(Regex("[\\\\/:*?\"<>|]+"), "_")
                    val target = File(currentLibraryDir ?: library.rootDir(), "$safe.json")
                    currentNoteFilePath = target.absolutePath
                    saveCurrentStateNow(quiet = false)
                }
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun saveCurrentStateNow(quiet: Boolean) {
        val json = inkCanvas.toJson()
        val hasContent = inkCanvas.hasAnyContent()
        val pageIdx = inkCanvas.getCurrentVisiblePage()
        val zoom = inkCanvas.getZoomScale()
        val notePath = currentNoteFilePath
        val pdfUri = currentPdfUriString
        val title = currentDocTitle
        val pdfFlag = isPdfOpen

        workerExecutor.execute {
            try {
                if (pdfFlag && !pdfUri.isNullOrBlank()) {
                    library.getPdfSidecarFile(pdfUri).writeText(json, Charsets.UTF_8)
                    library.saveSession(FastNoteLibrary.SessionState(pdfUri, title, true, pageIdx, zoom, library.loadSession().reopenOnLaunch))
                } else if (!notePath.isNullOrBlank()) {
                    File(notePath).writeText(json, Charsets.UTF_8)
                    library.addRecent(notePath, title, false)
                    library.saveSession(FastNoteLibrary.SessionState(notePath, title, false, pageIdx, zoom, library.loadSession().reopenOnLaunch))
                } else if (hasContent) {
                    File(filesDir, "autosave.json").writeText(json, Charsets.UTF_8)
                }
                if (!quiet) runOnUiThread { showWhisper("Saved \"$title\"") }
            } catch (e: Exception) {
                if (!quiet) runOnUiThread { showWhisper("Save failed: ${e.localizedMessage}") }
            }
        }
    }

    private fun reopenSession(session: FastNoteLibrary.SessionState) {
        if (session.isPdf) {
            openPdf(Uri.parse(session.pathOrUri), restorePage = session.pageIndex, restoreZoom = session.zoomScale)
        } else {
            val f = File(session.pathOrUri)
            if (f.exists()) {
                currentNoteFilePath = f.absolutePath
                currentDocTitle = session.title.ifBlank { f.nameWithoutExtension }
                docTitleLabel.text = currentDocTitle
                inkCanvas.loadFromJson(f.readText(Charsets.UTF_8))
                inkCanvas.goToPage(session.pageIndex)
                inkCanvas.setZoomValue(session.zoomScale)
                updatePageLabel()
            }
        }
    }

    private fun openPdf(uri: Uri, restorePage: Int = 0, restoreZoom: Float? = null) {
        saveCurrentStateNow(quiet = true)
        showWhisper("Opening PDF...")
        workerExecutor.execute {
            try {
                val pfd = if (uri.scheme == "file") {
                    ParcelFileDescriptor.open(File(uri.path!!), ParcelFileDescriptor.MODE_READ_ONLY)
                } else {
                    contentResolver.openFileDescriptor(uri, "r")
                        ?: throw IllegalStateException("Cannot open PDF")
                }
                val renderer = PdfRenderer(pfd)
                if (renderer.pageCount <= 0) {
                    renderer.close()
                    pfd.close()
                    runOnUiThread { showWhisper("PDF has no pages") }
                    return@execute
                }
                val firstPage = renderer.openPage(0)
                val aspect = firstPage.height.toFloat() / firstPage.width.coerceAtLeast(1).toFloat()
                val total = renderer.pageCount
                firstPage.close()

                synchronized(pdfLock) {
                    closePdfResourcesLocked()
                    pdfPfd = pfd
                    pdfRenderer = renderer
                }
                val uriStr = uri.toString()
                val title = getDisplayNameFromUri(uri)?.substringBeforeLast('.') ?: "PDF Document"
                val sidecar = library.getPdfSidecarFile(uriStr)
                val sidecarJson = if (sidecar.exists()) sidecar.readText(Charsets.UTF_8) else null

                runOnUiThread {
                    isPdfOpen = true
                    currentPdfUriString = uriStr
                    currentNoteFilePath = null
                    currentDocTitle = title
                    docTitleLabel.text = title
                    inkCanvas.setDocumentPages(total, isPdf = true, aspectRatio = aspect)
                    if (sidecarJson != null) {
                        inkCanvas.loadFromJson(sidecarJson, keepPdfDimensions = true)
                    }
                    inkCanvas.goToPage(restorePage.coerceIn(0, total - 1))
                    if (restoreZoom != null) inkCanvas.setZoomValue(restoreZoom)
                    library.addRecent(uriStr, title, true)
                    requestPdfPageRender(inkCanvas.getCurrentVisiblePage())
                    showWhisper("Opened PDF ($total pages)")
                }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("PDF error: ${e.localizedMessage}") }
            }
        }
    }

    private fun requestPdfPageRender(pageIdx: Int) {
        val targetW = inkCanvas.getPageWidthPx()
        val targetH = inkCanvas.getPageHeightPx()
        workerExecutor.execute {
            val bmp = synchronized(pdfLock) {
                val r = pdfRenderer ?: return@execute
                if (pageIdx !in 0 until r.pageCount) return@execute
                val page = r.openPage(pageIdx)
                try {
                    val out = Bitmap.createBitmap(targetW, targetH, Bitmap.Config.ARGB_8888)
                    out.eraseColor(Color.WHITE)
                    page.render(out, null, null, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY)
                    out
                } finally {
                    page.close()
                }
            }
            runOnUiThread {
                if (!isFinishing && !isDestroyed) {
                    inkCanvas.setPdfBackgroundBitmap(pageIdx, bmp)
                }
            }
        }
    }

    private fun closePdfResources() {
        synchronized(pdfLock) { closePdfResourcesLocked() }
    }

    private fun closePdfResourcesLocked() {
        try { pdfRenderer?.close() } catch (_: Exception) {}
        try { pdfPfd?.close() } catch (_: Exception) {}
        pdfRenderer = null
        pdfPfd = null
    }

    private fun promptJumpToPage() {
        val input = EditText(this).apply {
            inputType = InputType.TYPE_CLASS_NUMBER
            hint = "1..${inkCanvas.getPageCount()}"
        }
        AlertDialog.Builder(this)
            .setTitle("Go to Page")
            .setView(input)
            .setPositiveButton("Go") { _, _ ->
                val num = input.text.toString().toIntOrNull()
                if (num != null) inkCanvas.goToPage(num - 1)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    // ==================== EXPORT, SHARE & TELEGRAM ====================

    private fun showSaveExportDialog() {
        val formats = ExportFormat.values()
        var chosenFmt = ExportFormat.PDF
        val nameInput = EditText(this).apply {
            setText(currentDocTitle.replace(Regex("[\\\\/:*?\"<>|]+"), "_"))
        }
        val box = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(18), dp(10), dp(18), dp(4))
            addView(TextView(this@MainActivity).apply { text = "File name:"; textSize = 13f })
            addView(nameInput)
            addView(TextView(this@MainActivity).apply {
                text = "Format:"
                textSize = 13f
                setPadding(0, dp(8), 0, dp(4))
            })
            val row = LinearLayout(this@MainActivity).apply { orientation = LinearLayout.HORIZONTAL }
            val btns = mutableListOf<Button>()
            formats.forEach { fmt ->
                val b = makeChip(fmt.ext.uppercase(Locale.ROOT)) {
                    chosenFmt = fmt
                    btns.forEachIndexed { idx, bt -> styleChip(bt, formats[idx] == chosenFmt) }
                }
                styleChip(b, fmt == chosenFmt)
                btns.add(b)
                row.addView(b)
            }
            addView(row)
        }
        AlertDialog.Builder(this)
            .setTitle("Export & Share")
            .setView(box)
            .setPositiveButton("Downloads") { _, _ ->
                val base = nameInput.text.toString().trim().ifEmpty { "FastNote" }
                runExport(PendingExport(chosenFmt, "$base.${chosenFmt.ext}"), ExportDestination.DOWNLOADS)
            }
            .setNeutralButton("Telegram") { _, _ ->
                val base = nameInput.text.toString().trim().ifEmpty { "FastNote" }
                runExport(PendingExport(chosenFmt, "$base.${chosenFmt.ext}"), ExportDestination.TELEGRAM)
            }
            .setNegativeButton("More...") { _, _ ->
                val base = nameInput.text.toString().trim().ifEmpty { "FastNote" }
                val pending = PendingExport(chosenFmt, "$base.${chosenFmt.ext}")
                AlertDialog.Builder(this)
                    .setItems(arrayOf("Pick Folder...", "Share Sheet...")) { _, idx ->
                        if (idx == 0) launchSystemSavePicker(pending)
                        else runExport(pending, ExportDestination.SHARE_SHEET)
                    }
                    .show()
            }
            .show()
    }

    private fun launchSystemSavePicker(pending: PendingExport) {
        pendingFolderExport = pending
        val intent = Intent(Intent.ACTION_CREATE_DOCUMENT).apply {
            addCategory(Intent.CATEGORY_OPENABLE)
            type = pending.format.mimeType
            putExtra(Intent.EXTRA_TITLE, pending.fileName)
        }
        try {
            createDocumentLauncher.launch(intent)
        } catch (_: Exception) {
            pendingFolderExport = null
            runExport(pending, ExportDestination.DOWNLOADS)
        }
    }

    private fun sharedTempDir(): File {
        val dir = File(cacheDir, "shared")
        if (!dir.exists()) dir.mkdirs()
        val cutoff = System.currentTimeMillis() - 3600_000L
        dir.listFiles()?.forEach { if (it.lastModified() < cutoff) it.delete() }
        return dir
    }

    private fun collectArabicText(): String {
        val allTexts = inkCanvas.getAllTextsSnapshot()
        return buildString {
            for (p in allTexts.keys.sorted()) {
                val stickers = allTexts[p].orEmpty()
                if (stickers.isNotEmpty()) {
                    stickers.forEach { appendLine(it.text) }
                    appendLine()
                }
            }
            val box = outputEditText.text.toString().trim()
            if (isBlank() && box.isNotEmpty()) append(box)
        }.trim()
    }

    private fun runExport(pending: PendingExport, dest: ExportDestination, targetUri: Uri? = null) {
        val format = pending.format
        val fileName = pending.fileName

        if (format == ExportFormat.TXT) {
            val content = collectArabicText()
            if (content.isBlank()) {
                showWhisper("No Arabic text to export yet")
                return
            }
            workerExecutor.execute {
                try {
                    val res = writeBytesToDestination(fileName, format.mimeType, dest, targetUri) { out ->
                        out.write(content.toByteArray(Charsets.UTF_8))
                    }
                    runOnUiThread { onExportCompleted(pending, dest, res) }
                } catch (e: Exception) {
                    runOnUiThread { showWhisper("Export failed: ${e.localizedMessage}") }
                }
            }
            return
        }

        val allStrokes = inkCanvas.getAllStrokesSnapshot()
        val allTexts = inkCanvas.getAllTextsSnapshot()
        val baseW = inkCanvas.getPageWidthPx().coerceAtLeast(720)
        val baseH = inkCanvas.getPageHeightPx().coerceAtLeast(950)
        val totalPages = inkCanvas.getPageCount()
        val currentPage = inkCanvas.getCurrentVisiblePage()
        val paper = inkCanvas.getPaperStyle()
        val pdfOpenNow = isPdfOpen
        val dm = resources.displayMetrics
        val scale = (1280f / baseW.toFloat()).coerceIn(1.0f, 1.6f)

        showWhisper("Exporting $fileName...")
        workerExecutor.execute {
            try {
                if (format == ExportFormat.PNG) {
                    val bmp = renderFlattenedBitmap(currentPage, baseW, baseH, scale, allStrokes[currentPage].orEmpty(), allTexts[currentPage].orEmpty(), paper, pdfOpenNow, dm)
                    try {
                        val res = writeBytesToDestination(fileName, format.mimeType, dest, targetUri) { out ->
                            bmp.compress(Bitmap.CompressFormat.PNG, 100, out)
                        }
                        runOnUiThread { onExportCompleted(pending, dest, res) }
                    } finally {
                        bmp.recycle()
                    }
                } else {
                    val pdfDoc = PdfDocument()
                    try {
                        for (i in 0 until totalPages) {
                            val bmp = renderFlattenedBitmap(i, baseW, baseH, scale, allStrokes[i].orEmpty(), allTexts[i].orEmpty(), paper, pdfOpenNow, dm)
                            try {
                                val info = PdfDocument.PageInfo.Builder(baseW, baseH, i + 1).create()
                                val page = pdfDoc.startPage(info)
                                page.canvas.drawBitmap(bmp, null, RectF(0f, 0f, baseW.toFloat(), baseH.toFloat()), Paint(Paint.FILTER_BITMAP_FLAG))
                                pdfDoc.finishPage(page)
                            } finally {
                                bmp.recycle()
                            }
                        }
                        val res = writeBytesToDestination(fileName, format.mimeType, dest, targetUri) { out ->
                            pdfDoc.writeTo(out)
                        }
                        runOnUiThread { onExportCompleted(pending, dest, res) }
                    } finally {
                        pdfDoc.close()
                    }
                }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("Export failed: ${e.localizedMessage}") }
            }
        }
    }

    private fun renderFlattenedBitmap(
        pageIdx: Int,
        baseW: Int,
        baseH: Int,
        scale: Float,
        strokes: List<InkCanvasView.StrokeRecord>,
        texts: List<InkCanvasView.TextSticker>,
        paper: InkCanvasView.PaperStyle,
        pdfActive: Boolean,
        dm: DisplayMetrics
    ): Bitmap {
        val outW = (baseW * scale).toInt().coerceAtLeast(baseW)
        val outH = (baseH * scale).toInt().coerceAtLeast(baseH)
        val bmp = Bitmap.createBitmap(outW, outH, Bitmap.Config.ARGB_8888)
        val c = Canvas(bmp)
        c.scale(scale, scale)
        InkCanvasView.renderPageToCanvas(c, baseW, baseH, paper, pdfActive, strokes, texts, dm) { canvas, w, h ->
            drawPdfPageCentered(canvas, w, h, pageIdx)
        }
        return bmp
    }

    private fun drawPdfPageCentered(canvas: Canvas, targetW: Int, targetH: Int, pageIdx: Int) {
        synchronized(pdfLock) {
            val renderer = pdfRenderer ?: return
            if (pageIdx !in 0 until renderer.pageCount) return
            val page = renderer.openPage(pageIdx)
            var bmp: Bitmap? = null
            try {
                val scale = min(targetW.toFloat() / page.width, targetH.toFloat() / page.height)
                val dw = (page.width * scale).toInt().coerceAtLeast(1)
                val dh = (page.height * scale).toInt().coerceAtLeast(1)
                bmp = Bitmap.createBitmap(dw, dh, Bitmap.Config.ARGB_8888)
                bmp.eraseColor(Color.WHITE)
                page.render(bmp, null, null, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY)
                val left = (targetW - dw) / 2f
                val top = (targetH - dh) / 2f
                canvas.drawBitmap(bmp, null, RectF(left, top, left + dw, top + dh), null)
            } finally {
                page.close()
                bmp?.recycle()
            }
        }
    }

    private fun writeBytesToDestination(
        fileName: String,
        mimeType: String,
        dest: ExportDestination,
        targetUri: Uri?,
        writer: (OutputStream) -> Unit
    ): ExportResult {
        return when (dest) {
            ExportDestination.TELEGRAM, ExportDestination.SHARE_SHEET -> {
                val outFile = File(sharedTempDir(), fileName)
                FileOutputStream(outFile).use(writer)
                ExportResult(outFile.name, file = outFile)
            }
            ExportDestination.PICK_FOLDER -> {
                val uri = targetUri ?: throw IllegalStateException("No destination URI selected")
                contentResolver.openOutputStream(uri)?.use(writer)
                    ?: throw IllegalStateException("Cannot write selected file")
                ExportResult(getDisplayNameFromUri(uri) ?: fileName, uri = uri)
            }
            ExportDestination.DOWNLOADS -> {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                    val values = ContentValues().apply {
                        put(MediaStore.Downloads.DISPLAY_NAME, fileName)
                        put(MediaStore.Downloads.MIME_TYPE, mimeType)
                        put(MediaStore.Downloads.RELATIVE_PATH, Environment.DIRECTORY_DOWNLOADS + "/FastNote")
                    }
                    val uri = contentResolver.insert(MediaStore.Downloads.EXTERNAL_CONTENT_URI, values)
                        ?: throw IllegalStateException("Could not create Downloads file")
                    contentResolver.openOutputStream(uri)?.use(writer)
                        ?: throw IllegalStateException("Could not open Downloads stream")
                    ExportResult("Downloads/FastNote/$fileName", uri = uri)
                } else {
                    val base = getExternalFilesDir(Environment.DIRECTORY_DOWNLOADS) ?: filesDir
                    val dir = File(base, "FastNote").apply { if (!exists()) mkdirs() }
                    val outFile = File(dir, fileName)
                    FileOutputStream(outFile).use(writer)
                    ExportResult(outFile.absolutePath, file = outFile)
                }
            }
        }
    }

    private fun onExportCompleted(pending: PendingExport, dest: ExportDestination, res: ExportResult) {
        when (dest) {
            ExportDestination.TELEGRAM -> res.file?.let { shareFile(it, pending.format.mimeType, preferTelegram = true) }
            ExportDestination.SHARE_SHEET -> res.file?.let { shareFile(it, pending.format.mimeType, preferTelegram = false) }
            ExportDestination.PICK_FOLDER, ExportDestination.DOWNLOADS -> {
                val msg = "Saved to ${res.displayPath}"
                showWhisper(msg)
                AlertDialog.Builder(this)
                    .setTitle("File Saved")
                    .setMessage(msg)
                    .setPositiveButton("Send to Telegram") { _, _ ->
                        copySavedAndShare(pending, res, preferTelegram = true)
                    }
                    .setNeutralButton("Share") { _, _ ->
                        copySavedAndShare(pending, res, preferTelegram = false)
                    }
                    .setNegativeButton("Done", null)
                    .show()
            }
        }
    }

    private fun copySavedAndShare(pending: PendingExport, res: ExportResult, preferTelegram: Boolean) {
        if (res.file != null && res.file.exists()) {
            shareFile(res.file, pending.format.mimeType, preferTelegram)
            return
        }
        val uri = res.uri ?: run {
            runExport(pending, if (preferTelegram) ExportDestination.TELEGRAM else ExportDestination.SHARE_SHEET)
            return
        }
        workerExecutor.execute {
            try {
                val outFile = File(sharedTempDir(), pending.fileName)
                contentResolver.openInputStream(uri)?.use { input ->
                    FileOutputStream(outFile).use { output -> input.copyTo(output) }
                } ?: throw IllegalStateException("Cannot read saved file")
                runOnUiThread { shareFile(outFile, pending.format.mimeType, preferTelegram) }
            } catch (_: Exception) {
                runOnUiThread {
                    runExport(pending, if (preferTelegram) ExportDestination.TELEGRAM else ExportDestination.SHARE_SHEET)
                }
            }
        }
    }

    private fun shareFile(file: File, mimeType: String, preferTelegram: Boolean) {
        val uri = try {
            FileProvider.getUriForFile(this, "$packageName.fileprovider", file)
        } catch (e: Exception) {
            showWhisper("Share error: ${e.localizedMessage}")
            return
        }
        val intent = Intent(Intent.ACTION_SEND).apply {
            type = mimeType
            putExtra(Intent.EXTRA_STREAM, uri)
            putExtra(Intent.EXTRA_TITLE, file.name)
            clipData = ClipData.newRawUri(file.name, uri)
            addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        }
        if (preferTelegram) {
            for (pkg in listOf("org.telegram.messenger", "org.telegram.messenger.web", "org.thunderdog.challegram")) {
                val tg = Intent(intent).apply { setPackage(pkg) }
                if (tg.resolveActivity(packageManager) != null) {
                    try {
                        startActivity(tg)
                        return
                    } catch (_: Exception) {}
                }
            }
            showWhisper("Telegram not found — choose from Share sheet")
        }
        try {
            startActivity(Intent.createChooser(intent, "Share ${file.name}"))
        } catch (e: Exception) {
            showWhisper("Share failed: ${e.localizedMessage}")
        }
    }

    private fun getDisplayNameFromUri(uri: Uri): String? {
        if (uri.scheme == "file") return uri.lastPathSegment
        return try {
            contentResolver.query(uri, arrayOf(OpenableColumns.DISPLAY_NAME), null, null, null)?.use { c ->
                if (c.moveToFirst()) c.getString(0) else null
            }
        } catch (_: Exception) {
            null
        }
    }
}
