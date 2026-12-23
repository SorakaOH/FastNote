package com.fastnote.pad
import kotlin.math.min
import android.content.ClipData
import android.content.ClipboardManager
import android.content.ContentValues
import android.content.Context
import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.RectF
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.graphics.pdf.PdfDocument
import android.graphics.pdf.PdfRenderer
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Environment
import android.os.ParcelFileDescriptor
import android.provider.MediaStore
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.widget.Button
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.HorizontalScrollView
import android.widget.ImageView
import android.widget.LinearLayout
import android.widget.TextView
import android.widget.Toast
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AlertDialog
import androidx.appcompat.app.AppCompatActivity
import com.google.mlkit.common.model.DownloadConditions
import com.google.mlkit.common.model.RemoteModelManager
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognition
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognitionModel
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognitionModelIdentifier
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognizer
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognizerOptions
import org.json.JSONArray
import org.json.JSONObject
import java.io.File
import java.io.FileOutputStream
import java.io.OutputStream
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import java.util.concurrent.Executors

class MainActivity : AppCompatActivity() {

    private enum class ActiveTab { DRAW, PDF_ARABIC, EXPORT }

    // Pastel Coquette Palette
    private val colorBgBlush = Color.parseColor("#FFF5F8")
    private val colorHeaderPink = Color.parseColor("#FFDCE9")
    private val colorTabBar = Color.parseColor("#FFEBF2")
    private val colorRoseAccent = Color.parseColor("#E91E63")
    private val colorRoseSoft = Color.parseColor("#F48FB1")
    private val colorPlumText = Color.parseColor("#5C2D46")
    private val colorPillBg = Color.parseColor("#FFFFFF")
    private val colorPillBorder = Color.parseColor("#F8BBD0")

    private val inkPalette = listOf(
        Color.parseColor("#3D1E32"), // Berry Espresso
        Color.parseColor("#D81B60"), // Rose Berry
        Color.parseColor("#F06292"), // Blush Pink
        Color.parseColor("#9575CD"), // Lavender
        Color.parseColor("#4FC3F7"), // Sky Pastel
        Color.parseColor("#4DB6AC"), // Mint Sage
        Color.parseColor("#FF8A65"), // Peach Coral
        Color.parseColor("#FBC02D")  // Honey Gold
    )
    private val stampOptions = listOf("★", "♥", "✿", "✓", "🎀", "✨")
    private val sizeOptions = listOf("S" to 3.5f, "M" to 6.5f, "L" to 11.5f)

    private lateinit var inkCanvas: InkCanvasView
    private lateinit var pdfImageView: ImageView
    private lateinit var outputEditText: EditText
    private lateinit var statusText: TextView
    private lateinit var titleText: TextView
    private lateinit var bottomPanel: LinearLayout

    // Tab buttons & containers
    private lateinit var tabDrawBtn: Button
    private lateinit var tabPdfBtn: Button
    private lateinit var tabExportBtn: Button
    private lateinit var drawTabPanel: LinearLayout
    private lateinit var pdfTabPanel: HorizontalScrollView
    private lateinit var exportTabPanel: HorizontalScrollView

    // Dynamic toolbar buttons
    private val toolButtons = mutableMapOf<InkCanvasView.ToolMode, Button>()
    private val colorSwatchViews = mutableListOf<View>()
    private val sizeButtons = mutableListOf<Button>()
    private lateinit var snapBtn: Button
    private lateinit var paperBtn: Button
    private lateinit var stampCycleBtn: Button
    private lateinit var pageLabel: TextView
    private lateinit var closePdfBtn: Button
    private lateinit var addPageBtn: Button

    private var activeTab = ActiveTab.DRAW
    private var selectedColorIndex = 0
    private var selectedSizeIndex = 1
    private var selectedStampIndex = 0
    private var shapeSnapOn = false
    private var currentNoteTitle = "My Study Note"

    // Multi-page & PDF state (single executor prevents PdfRenderer concurrency issues)
    private val workerExecutor = Executors.newSingleThreadExecutor()
    private var pdfFileDescriptor: ParcelFileDescriptor? = null
    private var pdfRenderer: PdfRenderer? = null
    private var currentPdfBitmap: Bitmap? = null
    private var isPdfOpen = false
    private var currentPageIndex = 0
    private var pageCount = 1
    private val pageStrokes = mutableMapOf<Int, List<InkCanvasView.StrokeRecord>>()

    // ML Kit Offline Arabic
    private var arabicModel: DigitalInkRecognitionModel? = null
    private var arabicRecognizer: DigitalInkRecognizer? = null
    private val remoteModelManager = RemoteModelManager.getInstance()

    private val openPdfLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        if (uri != null) openPdf(uri)
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        setupUi()
        initArabicRecognizer()
        applySelectionStyles()
    }

    private fun dp(value: Int): Int = (value * resources.displayMetrics.density).toInt()

    private fun makePillBg(fillColor: Int, strokeColor: Int, radiusDp: Int = 18): GradientDrawable {
        return GradientDrawable().apply {
            shape = GradientDrawable.RECTANGLE
            cornerRadius = dp(radiusDp).toFloat()
            setColor(fillColor)
            setStroke(dp(1), strokeColor)
        }
    }

    private fun makePillButton(
        label: String,
        active: Boolean = false,
        onClick: () -> Unit
    ): Button {
        return Button(this).apply {
            text = label
            isAllCaps = false
            textSize = 12.5f
            minHeight = 0
            minimumHeight = 0
            minWidth = 0
            minimumWidth = 0
            setPadding(dp(12), dp(6), dp(12), dp(6))
            typeface = Typeface.create("sans-serif-medium", Typeface.NORMAL)
            styleButton(this, active)
            val lp = LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT
            )
            lp.setMargins(dp(3), dp(2), dp(3), dp(2))
            layoutParams = lp
            setOnClickListener { onClick() }
        }
    }

    private fun styleButton(btn: Button, active: Boolean) {
        if (active) {
            btn.background = makePillBg(colorRoseAccent, colorRoseAccent)
            btn.setTextColor(Color.WHITE)
        } else {
            btn.background = makePillBg(colorPillBg, colorPillBorder)
            btn.setTextColor(colorPlumText)
        }
    }

    private fun setupUi() {
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(colorBgBlush)
        }

        // 1. Cute Top Header Bar
        val header = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setBackgroundColor(colorHeaderPink)
            setPadding(dp(12), dp(8), dp(10), dp(8))
        }
        titleText = TextView(this).apply {
            text = "🎀 FastNote • $currentNoteTitle"
            textSize = 15f
            setTextColor(colorPlumText)
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        }
        header.addView(titleText)
        header.addView(makePillButton("↩") {
            if (!inkCanvas.undo()) setStatus("Nothing to undo")
        })
        header.addView(makePillButton("↪") {
            if (!inkCanvas.redo()) setStatus("Nothing to redo")
        })
        header.addView(makePillButton("🗑️") {
            inkCanvas.clearAll()
            pageStrokes[currentPageIndex] = emptyList()
            setStatus("Page cleared ✨")
        })
        header.addView(makePillButton("ع") {
            bottomPanel.visibility =
                if (bottomPanel.visibility == View.VISIBLE) View.GONE else View.VISIBLE
        })
        root.addView(
            header,
            LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT
            )
        )

        // 2. Main Tab Strip (Draw | PDF & Arabic | Save & Export)
        val tabBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER
            setBackgroundColor(colorTabBar)
            setPadding(dp(8), dp(4), dp(8), dp(4))
        }
        tabDrawBtn = makePillButton("🎀 Draw") { switchTab(ActiveTab.DRAW) }
        tabPdfBtn = makePillButton("📄 PDF & عربي") { switchTab(ActiveTab.PDF_ARABIC) }
        tabExportBtn = makePillButton("📤 Save & Export") { switchTab(ActiveTab.EXPORT) }

        listOf(tabDrawBtn, tabPdfBtn, tabExportBtn).forEach { btn ->
            val lp = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            lp.setMargins(dp(4), dp(2), dp(4), dp(2))
            btn.layoutParams = lp
            tabBar.addView(btn)
        }
        root.addView(tabBar)

        // 3A. Draw Tab Panel (2 slim rows: Pens + Colors/Sizes)
        drawTabPanel = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(colorBgBlush)
            setPadding(dp(6), dp(4), dp(6), dp(4))
        }

        val penScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val penRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }

        val penSpecs = listOf(
            InkCanvasView.ToolMode.PEN to "✒️ Pen",
            InkCanvasView.ToolMode.FOUNTAIN to "🖋️ Fountain",
            InkCanvasView.ToolMode.GLOW to "✨ Glow",
            InkCanvasView.ToolMode.DASHED to "⋯ Dashed",
            InkCanvasView.ToolMode.HIGHLIGHTER to "🖍️ Highlight",
            InkCanvasView.ToolMode.STAMP to "🌸 Stamp",
            InkCanvasView.ToolMode.ERASER to "🧽 Eraser"
        )
        for ((mode, label) in penSpecs) {
            val btn = makePillButton(label) {
                inkCanvas.setMode(mode)
                applySelectionStyles()
                setStatus("$label selected")
            }
            toolButtons[mode] = btn
            penRow.addView(btn)
        }

        stampCycleBtn = makePillButton("★") {
            selectedStampIndex = (selectedStampIndex + 1) % stampOptions.size
            val sym = stampOptions[selectedStampIndex]
            stampCycleBtn.text = sym
            inkCanvas.setStamp(sym)
            inkCanvas.setMode(InkCanvasView.ToolMode.STAMP)
            applySelectionStyles()
            setStatus("Tap canvas to place $sym")
        }
        penRow.addView(stampCycleBtn)

        snapBtn = makePillButton("📐 Snap: Off") {
            shapeSnapOn = !shapeSnapOn
            inkCanvas.setShapeSnap(shapeSnapOn)
            snapBtn.text = if (shapeSnapOn) "📐 Snap: On" else "📐 Snap: Off"
            styleButton(snapBtn, shapeSnapOn)
            setStatus(if (shapeSnapOn) "Auto-snap lines & circles ON" else "Shape snap OFF")
        }
        penRow.addView(snapBtn)

        paperBtn = makePillButton("🗒️ Pink Lined") {
            val all = InkCanvasView.PaperStyle.values()
            val next = all[(inkCanvas.getPaperStyle().ordinal + 1) % all.size]
            inkCanvas.setPaperStyle(next)
            paperBtn.text = "🗒️ ${next.label}"
            setStatus("Paper: ${next.label}")
        }
        penRow.addView(paperBtn)

        penScroll.addView(penRow)
        drawTabPanel.addView(penScroll)

        // Row 2: Color Swatches + Sizes
        val colorScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val colorRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(4), dp(4), dp(4), dp(2))
        }

        inkPalette.forEachIndexed { idx, col ->
            val dot = View(this).apply {
                val lp = LinearLayout.LayoutParams(dp(26), dp(26))
                lp.setMargins(dp(5), dp(2), dp(5), dp(2))
                layoutParams = lp
                setOnClickListener {
                    selectedColorIndex = idx
                    inkCanvas.setInkColor(col)
                    if (inkCanvas.getMode() == InkCanvasView.ToolMode.ERASER) {
                        inkCanvas.setMode(InkCanvasView.ToolMode.PEN)
                    }
                    applySelectionStyles()
                }
            }
            colorSwatchViews.add(dot)
            colorRow.addView(dot)
        }

        val divider = View(this).apply {
            setBackgroundColor(colorPillBorder)
            val lp = LinearLayout.LayoutParams(dp(1), dp(22))
            lp.setMargins(dp(8), 0, dp(8), 0)
            layoutParams = lp
        }
        colorRow.addView(divider)

        sizeOptions.forEachIndexed { idx, (label, widthVal) ->
            val btn = makePillButton(label) {
                selectedSizeIndex = idx
                inkCanvas.setStrokeSize(widthVal)
                applySelectionStyles()
            }
            sizeButtons.add(btn)
            colorRow.addView(btn)
        }

        colorScroll.addView(colorRow)
        drawTabPanel.addView(colorScroll)
        root.addView(drawTabPanel)

        // 3B. PDF & Arabic Tab Panel
        pdfTabPanel = HorizontalScrollView(this).apply {
            isHorizontalScrollBarEnabled = false
            setBackgroundColor(colorBgBlush)
            visibility = View.GONE
        }
        val pdfRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(8), dp(6), dp(8), dp(6))
        }
        pdfRow.addView(makePillButton("📂 Open PDF") {
            openPdfLauncher.launch(arrayOf("application/pdf"))
        })
        pdfRow.addView(makePillButton("◀") { changePage(-1) })
        pageLabel = TextView(this).apply {
            text = "1 / 1"
            textSize = 13f
            setTextColor(colorPlumText)
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            setPadding(dp(8), 0, dp(8), 0)
        }
        pdfRow.addView(pageLabel)
        pdfRow.addView(makePillButton("▶") { changePage(1) })
        addPageBtn = makePillButton("+ Page") { addBlankPage() }
        pdfRow.addView(addPageBtn)
        closePdfBtn = makePillButton("✕ Close PDF") { closePdfToBlank() }.apply {
            visibility = View.GONE
        }
        pdfRow.addView(closePdfBtn)
        pdfRow.addView(makePillButton("✨ → عربي", active = true) { recognizeArabic() })
        pdfRow.addView(makePillButton("📋 Copy") { copyRecognizedText() })
        pdfRow.addView(makePillButton("🧹 Clear Text") { outputEditText.setText("") })

        pdfTabPanel.addView(pdfRow)
        root.addView(pdfTabPanel)

        // 3C. Save & Export Tab Panel
        exportTabPanel = HorizontalScrollView(this).apply {
            isHorizontalScrollBarEnabled = false
            setBackgroundColor(colorBgBlush)
            visibility = View.GONE
        }
        val exportRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(8), dp(6), dp(8), dp(6))
        }
        exportRow.addView(makePillButton("💾 Save Note", active = true) { showSaveNoteDialog() })
        exportRow.addView(makePillButton("📚 My Notes") { showLoadNotesDialog() })
        exportRow.addView(makePillButton("➕ New Note") { startNewNote() })
        exportRow.addView(makePillButton("🖼️ Export PNG") { exportCurrentPagePng() })
        exportRow.addView(makePillButton("📑 Export PDF") { exportAllPagesPdf() })
        exportRow.addView(makePillButton("📝 Export عربي (.txt)") { exportArabicTxt() })

        exportTabPanel.addView(exportRow)
        root.addView(exportTabPanel)

        // 4. Canvas + PDF Workspace
        val workspaceFrame = FrameLayout(this).apply {
            setBackgroundColor(Color.parseColor("#FCE4EC"))
            setPadding(dp(4), dp(4), dp(4), dp(4))
        }
        val innerCanvasContainer = FrameLayout(this).apply {
            setBackgroundColor(Color.WHITE)
        }
        pdfImageView = ImageView(this).apply {
            scaleType = ImageView.ScaleType.FIT_CENTER
            setBackgroundColor(Color.WHITE)
        }
        inkCanvas = InkCanvasView(this).apply {
            setInkColor(inkPalette[selectedColorIndex])
            setStrokeSize(sizeOptions[selectedSizeIndex].second)
        }
        innerCanvasContainer.addView(
            pdfImageView,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )
        innerCanvasContainer.addView(
            inkCanvas,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )
        workspaceFrame.addView(
            innerCanvasContainer,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )
        root.addView(
            workspaceFrame,
            LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                0,
                1f
            )
        )

        // 5. Bottom Collapsible RTL Arabic Box
        bottomPanel = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(colorBgBlush)
            setPadding(dp(12), dp(6), dp(12), dp(10))
        }
        statusText = TextView(this).apply {
            text = "Ready ✨ Tap Draw, PDF & عربي, or Save & Export"
            textSize = 12f
            setTextColor(colorPlumText)
            setPadding(dp(2), 0, dp(2), dp(4))
        }
        outputEditText = EditText(this).apply {
            hint = "✨ النص العربي المحوّل يظهر هنا..."
            setHintTextColor(colorRoseSoft)
            textDirection = View.TEXT_DIRECTION_RTL
            gravity = Gravity.START or Gravity.TOP
            minLines = 2
            maxLines = 4
            textSize = 16.5f
            setTextColor(colorPlumText)
            background = makePillBg(Color.WHITE, colorPillBorder, radiusDp = 12)
            setPadding(dp(12), dp(8), dp(12), dp(8))
        }
        bottomPanel.addView(statusText)
        bottomPanel.addView(
            outputEditText,
            LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT
            )
        )
        root.addView(
            bottomPanel,
            LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT
            )
        )

        setContentView(root)
    }

    private fun switchTab(tab: ActiveTab) {
        activeTab = tab
        drawTabPanel.visibility = if (tab == ActiveTab.DRAW) View.VISIBLE else View.GONE
        pdfTabPanel.visibility = if (tab == ActiveTab.PDF_ARABIC) View.VISIBLE else View.GONE
        exportTabPanel.visibility = if (tab == ActiveTab.EXPORT) View.VISIBLE else View.GONE
        applySelectionStyles()
    }

    private fun applySelectionStyles() {
        styleButton(tabDrawBtn, activeTab == ActiveTab.DRAW)
        styleButton(tabPdfBtn, activeTab == ActiveTab.PDF_ARABIC)
        styleButton(tabExportBtn, activeTab == ActiveTab.EXPORT)

        val currentMode = inkCanvas.getMode()
        for ((mode, btn) in toolButtons) {
            styleButton(btn, mode == currentMode)
        }

        colorSwatchViews.forEachIndexed { idx, v ->
            val circle = GradientDrawable().apply {
                shape = GradientDrawable.OVAL
                setColor(inkPalette[idx])
                if (idx == selectedColorIndex) {
                    setStroke(dp(3), colorRoseAccent)
                } else {
                    setStroke(dp(1), Color.WHITE)
                }
            }
            v.background = circle
        }

        sizeButtons.forEachIndexed { idx, btn ->
            styleButton(btn, idx == selectedSizeIndex)
        }

        titleText.text = "🎀 FastNote • $currentNoteTitle"
        pageLabel.text = "${currentPageIndex + 1} / $pageCount"
    }

    // ==================== SAVE & LOAD NOTES ====================

    private fun notesDir(): File {
        val dir = File(filesDir, "saved_notes")
        if (!dir.exists()) dir.mkdirs()
        return dir
    }

    private fun showSaveNoteDialog() {
        val input = EditText(this).apply {
            setText(currentNoteTitle)
            setSelection(text.length)
            setPadding(dp(16), dp(12), dp(16), dp(12))
        }
        AlertDialog.Builder(this)
            .setTitle("💾 Save Notebook")
            .setMessage("Give your note a cute name:")
            .setView(input)
            .setPositiveButton("Save") { _, _ ->
                val rawTitle = input.text.toString().trim().ifEmpty { "My Study Note" }
                saveNoteToStorage(rawTitle)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun saveNoteToStorage(title: String) {
        pageStrokes[currentPageIndex] = inkCanvas.getStrokesSnapshot()
        currentNoteTitle = title
        applySelectionStyles()

        val pagesCopy = HashMap<Int, List<InkCanvasView.StrokeRecord>>(pageStrokes)
        val totalPages = pageCount
        val paper = inkCanvas.getPaperStyle().name
        val arabic = outputEditText.text.toString()

        workerExecutor.execute {
            try {
                val rootObj = JSONObject()
                rootObj.put("title", title)
                rootObj.put("updatedAt", System.currentTimeMillis())
                rootObj.put("paperStyle", paper)
                rootObj.put("arabicText", arabic)
                rootObj.put("pageCount", totalPages)

                val pagesObj = JSONObject()
                for ((idx, list) in pagesCopy) {
                    pagesObj.put(idx.toString(), InkCanvasView.strokesToJson(list))
                }
                rootObj.put("pages", pagesObj)

                val safeName = title.replace(Regex("[^a-zA-Z0-9\\u0600-\\u06FF _-]"), "_")
                    .ifBlank { "note" }
                val file = File(notesDir(), "$safeName.json")
                file.writeText(rootObj.toString(), Charsets.UTF_8)

                runOnUiThread {
                    setStatus("Saved \"$title\" ✨")
                    Toast.makeText(this, "Saved \"$title\" 💾", Toast.LENGTH_SHORT).show()
                }
            } catch (e: Exception) {
                runOnUiThread {
                    setStatus("Save failed: ${e.localizedMessage}")
                }
            }
        }
    }

    private fun showLoadNotesDialog() {
        val files = notesDir().listFiles { f -> f.extension == "json" }
            ?.sortedByDescending { it.lastModified() }
            .orEmpty()

        if (files.isEmpty()) {
            Toast.makeText(this, "No saved notes yet — tap 💾 Save Note first!", Toast.LENGTH_SHORT)
                .show()
            return
        }

        val names = files.map { it.nameWithoutExtension }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("📚 My Saved Notes")
            .setItems(names) { _, which ->
                val chosen = files[which]
                AlertDialog.Builder(this)
                    .setTitle(chosen.nameWithoutExtension)
                    .setPositiveButton("Open") { _, _ -> loadNoteFromFile(chosen) }
                    .setNeutralButton("Delete") { _, _ ->
                        chosen.delete()
                        setStatus("Deleted ${chosen.nameWithoutExtension}")
                    }
                    .setNegativeButton("Cancel", null)
                    .show()
            }
            .setNegativeButton("Close", null)
            .show()
    }

    private fun loadNoteFromFile(file: File) {
        workerExecutor.execute {
            try {
                val rootObj = JSONObject(file.readText(Charsets.UTF_8))
                val title = rootObj.optString("title", file.nameWithoutExtension)
                val paperName = rootObj.optString("paperStyle", InkCanvasView.PaperStyle.PINK_LINED.name)
                val paper = try {
                    InkCanvasView.PaperStyle.valueOf(paperName)
                } catch (_: Exception) {
                    InkCanvasView.PaperStyle.PINK_LINED
                }
                val arabic = rootObj.optString("arabicText", "")
                val loadedPageCount = rootObj.optInt("pageCount", 1).coerceAtLeast(1)
                val pagesObj = rootObj.optJSONObject("pages") ?: JSONObject()
                val loadedMap = mutableMapOf<Int, List<InkCanvasView.StrokeRecord>>()
                val keys = pagesObj.keys()
                while (keys.hasNext()) {
                    val k = keys.next()
                    val idx = k.toIntOrNull() ?: continue
                    val arr = pagesObj.optJSONArray(k) ?: JSONArray()
                    loadedMap[idx] = InkCanvasView.strokesFromJson(arr)
                }

                closePdfResources()
                runOnUiThread {
                    isPdfOpen = false
                    pdfImageView.setImageDrawable(null)
                    currentPdfBitmap?.recycle()
                    currentPdfBitmap = null
                    closePdfBtn.visibility = View.GONE
                    addPageBtn.visibility = View.VISIBLE

                    currentNoteTitle = title
                    pageCount = loadedPageCount
                    currentPageIndex = 0
                    pageStrokes.clear()
                    pageStrokes.putAll(loadedMap)

                    inkCanvas.setShowPaperBackground(true)
                    inkCanvas.setPaperStyle(paper)
                    paperBtn.text = "🗒️ ${paper.label}"
                    inkCanvas.loadStrokes(pageStrokes[0].orEmpty())
                    outputEditText.setText(arabic)
                    applySelectionStyles()
                    setStatus("Opened \"$title\" ✨")
                }
            } catch (e: Exception) {
                runOnUiThread {
                    setStatus("Could not open note: ${e.localizedMessage}")
                }
            }
        }
    }

    private fun startNewNote() {
        closePdfToBlank()
        currentNoteTitle = "Note ${SimpleDateFormat("HHmm", Locale.US).format(Date())}"
        pageCount = 1
        currentPageIndex = 0
        pageStrokes.clear()
        inkCanvas.clearAll()
        outputEditText.setText("")
        applySelectionStyles()
        setStatus("Started a fresh notebook ✨")
    }

    // ==================== EXPORT PNG / PDF / TXT ====================

    private fun safeFilePrefix(): String {
        val base = currentNoteTitle.replace(Regex("[^a-zA-Z0-9_-]"), "_").ifBlank { "FastNote" }
        val stamp = SimpleDateFormat("yyyyMMdd_HHmm", Locale.US).format(Date())
        return "${base}_$stamp"
    }

    private fun writeExportFile(
        fileName: String,
        mimeType: String,
        writer: (OutputStream) -> Unit
    ): String {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            val values = ContentValues().apply {
                put(MediaStore.MediaColumns.DISPLAY_NAME, fileName)
                put(MediaStore.MediaColumns.MIME_TYPE, mimeType)
                put(
                    MediaStore.MediaColumns.RELATIVE_PATH,
                    "${Environment.DIRECTORY_DOWNLOADS}/FastNote"
                )
            }
            val uri = contentResolver.insert(MediaStore.Downloads.EXTERNAL_CONTENT_URI, values)
                ?: throw IllegalStateException("Could not create file in Downloads")
            contentResolver.openOutputStream(uri)?.use { out ->
                writer(out)
            } ?: throw IllegalStateException("Could not open output stream")
            return "Downloads/FastNote/$fileName"
        } else {
            val dir = File(getExternalFilesDir(Environment.DIRECTORY_DOCUMENTS), "FastNote")
            if (!dir.exists()) dir.mkdirs()
            val outFile = File(dir, fileName)
            FileOutputStream(outFile).use { out -> writer(out) }
            return outFile.absolutePath
        }
    }

    private fun exportCurrentPagePng() {
        val w = inkCanvas.width.coerceAtLeast(720)
        val h = inkCanvas.height.coerceAtLeast(960)
        val strokesSnapshot = inkCanvas.getStrokesSnapshot()
        val paper = inkCanvas.getPaperStyle()
        val pdfOpenNow = isPdfOpen
        val pageIdx = currentPageIndex
        val fileName = "${safeFilePrefix()}_p${pageIdx + 1}.png"

        setStatus("Exporting PNG...")
        workerExecutor.execute {
            val outBmp = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
            val inkLayer = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
            try {
                val outCanvas = Canvas(outBmp)
                if (pdfOpenNow && pdfRenderer != null) {
                    outCanvas.drawColor(Color.WHITE)
                    drawPdfPageCentered(outCanvas, w, h, pageIdx)
                } else {
                    InkCanvasView.drawPaperBackground(outCanvas, w, h, paper)
                }

                val inkCanvasTemp = Canvas(inkLayer)
                for (rec in strokesSnapshot) {
                    InkCanvasView.drawStrokeRecord(inkCanvasTemp, rec)
                }
                outCanvas.drawBitmap(inkLayer, 0f, 0f, null)

                val savedPath = writeExportFile(fileName, "image/png") { stream ->
                    outBmp.compress(Bitmap.CompressFormat.PNG, 100, stream)
                }
                runOnUiThread {
                    setStatus("Exported PNG → $savedPath ✨")
                    Toast.makeText(this, "Saved to $savedPath 🖼️", Toast.LENGTH_LONG).show()
                }
            } catch (e: Exception) {
                runOnUiThread {
                    setStatus("PNG export failed: ${e.localizedMessage}")
                }
            } finally {
                inkLayer.recycle()
                outBmp.recycle()
            }
        }
    }

    private fun exportAllPagesPdf() {
        pageStrokes[currentPageIndex] = inkCanvas.getStrokesSnapshot()
        val allPagesCopy = HashMap<Int, List<InkCanvasView.StrokeRecord>>(pageStrokes)
        val w = inkCanvas.width.coerceAtLeast(720)
        val h = inkCanvas.height.coerceAtLeast(960)
        val total = pageCount
        val paper = inkCanvas.getPaperStyle()
        val pdfOpenNow = isPdfOpen
        val fileName = "${safeFilePrefix()}.pdf"

        setStatus("Exporting $total-page PDF...")
        workerExecutor.execute {
            val pdfDoc = PdfDocument()
            try {
                for (i in 0 until total) {
                    val pageInfo = PdfDocument.PageInfo.Builder(w, h, i + 1).create()
                    val pdfPage = pdfDoc.startPage(pageInfo)
                    val cvs = pdfPage.canvas

                    if (pdfOpenNow && pdfRenderer != null) {
                        cvs.drawColor(Color.WHITE)
                        drawPdfPageCentered(cvs, w, h, i)
                    } else {
                        InkCanvasView.drawPaperBackground(cvs, w, h, paper)
                    }

                    val strokesForPage = allPagesCopy[i].orEmpty()
                    if (strokesForPage.isNotEmpty()) {
                        val inkLayer = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
                        try {
                            val inkCvs = Canvas(inkLayer)
                            for (rec in strokesForPage) {
                                InkCanvasView.drawStrokeRecord(inkCvs, rec)
                            }
                            cvs.drawBitmap(inkLayer, 0f, 0f, null)
                        } finally {
                            inkLayer.recycle()
                        }
                    }
                    pdfDoc.finishPage(pdfPage)
                }

                val savedPath = writeExportFile(fileName, "application/pdf") { stream ->
                    pdfDoc.writeTo(stream)
                }
                runOnUiThread {
                    setStatus("Exported PDF → $savedPath ✨")
                    Toast.makeText(this, "Saved PDF to $savedPath 📑", Toast.LENGTH_LONG).show()
                }
            } catch (e: Exception) {
                runOnUiThread {
                    setStatus("PDF export failed: ${e.localizedMessage}")
                }
            } finally {
                pdfDoc.close()
            }
        }
    }

    private fun exportArabicTxt() {
        val text = outputEditText.text.toString()
        if (text.isBlank()) {
            Toast.makeText(this, "No Arabic text to export yet", Toast.LENGTH_SHORT).show()
            return
        }
        val fileName = "${safeFilePrefix()}.txt"
        workerExecutor.execute {
            try {
                val savedPath = writeExportFile(fileName, "text/plain") { stream ->
                    stream.write(text.toByteArray(Charsets.UTF_8))
                }
                runOnUiThread {
                    setStatus("Exported text → $savedPath ✨")
                    Toast.makeText(this, "Saved to $savedPath 📝", Toast.LENGTH_LONG).show()
                }
            } catch (e: Exception) {
                runOnUiThread {
                    setStatus("Text export failed: ${e.localizedMessage}")
                }
            }
        }
    }

    private fun drawPdfPageCentered(canvas: Canvas, targetW: Int, targetH: Int, pageIdx: Int) {
        val renderer = pdfRenderer ?: return
        if (pageIdx < 0 || pageIdx >= renderer.pageCount) return
        val page = renderer.openPage(pageIdx)
        var bmp: Bitmap? = null
        try {
            val scale = min(targetW.toFloat() / page.width, targetH.toFloat() / page.height)
            val drawW = (page.width * scale).toInt().coerceAtLeast(1)
            val drawH = (page.height * scale).toInt().coerceAtLeast(1)
            bmp = Bitmap.createBitmap(drawW, drawH, Bitmap.Config.ARGB_8888)
            bmp.eraseColor(Color.WHITE)
            page.render(bmp, null, null, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY)
            val left = (targetW - drawW) / 2f
            val top = (targetH - drawH) / 2f
            canvas.drawBitmap(bmp, null, RectF(left, top, left + drawW, top + drawH), null)
        } finally {
            page.close()
            bmp?.recycle()
        }
    }

    // ==================== MULTI-PAGE & PDF VIEWER ====================

    private fun addBlankPage() {
        if (isPdfOpen) return
        pageStrokes[currentPageIndex] = inkCanvas.getStrokesSnapshot()
        pageCount += 1
        currentPageIndex = pageCount - 1
        inkCanvas.loadStrokes(emptyList())
        applySelectionStyles()
        setStatus("Added page $pageCount ✨")
    }

    private fun changePage(delta: Int) {
        if (pageCount <= 1) return
        val next = (currentPageIndex + delta).coerceIn(0, pageCount - 1)
        if (next == currentPageIndex) return

        pageStrokes[currentPageIndex] = inkCanvas.getStrokesSnapshot()
        currentPageIndex = next
        inkCanvas.loadStrokes(pageStrokes[currentPageIndex].orEmpty())
        applySelectionStyles()
        if (isPdfOpen) {
            renderCurrentPdfPage()
        } else {
            setStatus("Page ${currentPageIndex + 1} of $pageCount")
        }
    }

    private fun openPdf(uri: Uri) {
        setStatus("Opening PDF...")
        pageStrokes.clear()
        workerExecutor.execute {
            try {
                closePdfResources()
                val fd = contentResolver.openFileDescriptor(uri, "r") ?: return@execute
                val renderer = PdfRenderer(fd)
                pdfFileDescriptor = fd
                pdfRenderer = renderer
                val count = renderer.pageCount.coerceAtLeast(1)
                runOnUiThread {
                    isPdfOpen = true
                    pageCount = count
                    currentPageIndex = 0
                    closePdfBtn.visibility = View.VISIBLE
                    addPageBtn.visibility = View.GONE
                    inkCanvas.setShowPaperBackground(false)
                    inkCanvas.clearAll()
                    applySelectionStyles()
                    renderCurrentPdfPage()
                }
            } catch (e: Exception) {
                runOnUiThread {
                    setStatus("Could not open PDF: ${e.localizedMessage}")
                }
            }
        }
    }

    private fun closePdfToBlank() {
        workerExecutor.execute { closePdfResources() }
        isPdfOpen = false
        pdfImageView.setImageDrawable(null)
        currentPdfBitmap?.recycle()
        currentPdfBitmap = null
        closePdfBtn.visibility = View.GONE
        addPageBtn.visibility = View.VISIBLE
        pageCount = 1
        currentPageIndex = 0
        pageStrokes.clear()
        inkCanvas.setShowPaperBackground(true)
        inkCanvas.clearAll()
        applySelectionStyles()
        setStatus("Back to notebook paper ✨")
    }

    private fun renderCurrentPdfPage() {
        val pageIdx = currentPageIndex
        val total = pageCount
        val targetWidth = resources.displayMetrics.widthPixels.coerceIn(720, 1440)

        workerExecutor.execute {
            val renderer = pdfRenderer ?: return@execute
            if (pageIdx < 0 || pageIdx >= renderer.pageCount) return@execute

            val page = renderer.openPage(pageIdx)
            val bitmap: Bitmap
            try {
                val targetHeight = (targetWidth.toFloat() * page.height / page.width)
                    .toInt().coerceAtLeast(1)
                bitmap = Bitmap.createBitmap(targetWidth, targetHeight, Bitmap.Config.ARGB_8888)
                bitmap.eraseColor(Color.WHITE)
                page.render(bitmap, null, null, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY)
            } finally {
                page.close()
            }

            runOnUiThread {
                if (isFinishing || isDestroyed) {
                    bitmap.recycle()
                    return@runOnUiThread
                }
                val old = currentPdfBitmap
                currentPdfBitmap = bitmap
                pdfImageView.setImageBitmap(bitmap)
                old?.recycle()
                applySelectionStyles()
                setStatus("PDF page ${pageIdx + 1} of $total")
            }
        }
    }

    private fun closePdfResources() {
        try { pdfRenderer?.close() } catch (_: Exception) {}
        try { pdfFileDescriptor?.close() } catch (_: Exception) {}
        pdfRenderer = null
        pdfFileDescriptor = null
    }

    // ==================== OFFLINE ARABIC RECOGNITION ====================

    private fun initArabicRecognizer() {
        val identifier = try {
            DigitalInkRecognitionModelIdentifier.fromLanguageTag("ar")
        } catch (_: Exception) {
            null
        } ?: return
        val model = DigitalInkRecognitionModel.builder(identifier).build()
        arabicModel = model
        val options = DigitalInkRecognizerOptions.builder(model).build()
        arabicRecognizer = DigitalInkRecognition.getClient(options)
    }

    private fun recognizeArabic() {
        bottomPanel.visibility = View.VISIBLE
        val ink = inkCanvas.exportInk()
        if (ink == null) {
            Toast.makeText(this, "Write something with a pen first ✒️", Toast.LENGTH_SHORT).show()
            return
        }
        val model = arabicModel ?: return
        val recognizer = arabicRecognizer ?: return

        setStatus("Checking offline Arabic model...")
        remoteModelManager.isModelDownloaded(model)
            .addOnSuccessListener { isDownloaded ->
                if (isDownloaded) {
                    runRecognition(recognizer, ink)
                } else {
                    setStatus("Downloading Arabic model (~20 MB, one-time)...")
                    remoteModelManager.download(model, DownloadConditions.Builder().build())
                        .addOnSuccessListener {
                            setStatus("Arabic model ready (offline) ✨")
                            runRecognition(recognizer, ink)
                        }
                        .addOnFailureListener { e ->
                            setStatus("Model download failed: ${e.localizedMessage}")
                        }
                }
            }
            .addOnFailureListener { e ->
                setStatus("Model check failed: ${e.localizedMessage}")
            }
    }

    private fun runRecognition(
        recognizer: DigitalInkRecognizer,
        ink: com.google.mlkit.vision.digitalink.recognition.Ink
    ) {
        setStatus("Recognizing Arabic...")
        recognizer.recognize(ink)
            .addOnSuccessListener { result ->
                val text = result.candidates.firstOrNull()?.text.orEmpty()
                if (text.isNotEmpty()) {
                    val existing = outputEditText.text.toString()
                    val combined = if (existing.isBlank()) text else "$existing $text"
                    outputEditText.setText(combined)
                    outputEditText.setSelection(combined.length)
                    setStatus("Converted to Arabic text ✨")
                } else {
                    setStatus("No text recognized — try slightly larger strokes")
                }
            }
            .addOnFailureListener { e ->
                setStatus("Recognition failed: ${e.localizedMessage}")
            }
    }

    private fun copyRecognizedText() {
        val text = outputEditText.text.toString()
        if (text.isBlank()) return
        val clipboard = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
        clipboard.setPrimaryClip(ClipData.newPlainText("Arabic Note", text))
        Toast.makeText(this, "Copied 📋", Toast.LENGTH_SHORT).show()
    }

    private fun setStatus(msg: String) {
        statusText.text = msg
    }

    override fun onDestroy() {
        super.onDestroy()
        arabicRecognizer?.close()
        workerExecutor.execute { closePdfResources() }
        workerExecutor.shutdown()
        pdfImageView.setImageDrawable(null)
        currentPdfBitmap?.recycle()
        currentPdfBitmap = null
    }
}
