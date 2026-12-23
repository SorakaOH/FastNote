package com.fastnote.pad

import android.content.ClipData
import android.content.ClipboardManager
import android.content.ContentValues
import android.content.Context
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
import android.os.ParcelFileDescriptor
import android.provider.MediaStore
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.widget.Button
import android.widget.EditText
import android.widget.HorizontalScrollView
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
import kotlin.math.min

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
    private val sizeOptions = listOf("S" to 3.5f, "M" to 6.0f, "L" to 11.0f)
    private val alignLabels = listOf("Right", "Center", "Left")

    private lateinit var inkCanvas: InkCanvasView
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

    // Dynamic toolbar controls
    private val toolButtons = mutableMapOf<InkCanvasView.ToolMode, Button>()
    private val colorSwatchViews = mutableListOf<View>()
    private val sizeButtons = mutableListOf<Button>()
    private lateinit var autoArabicBtn: Button
    private lateinit var snapBtn: Button
    private lateinit var neatBtn: Button
    private lateinit var paperBtn: Button
    private lateinit var stampCycleBtn: Button
    private lateinit var pageLabel: TextView
    private lateinit var closePdfBtn: Button
    private lateinit var headerAddPageBtn: Button
    private lateinit var tabAddPageBtn: Button

    // Text style controls (Size + B / I / U + Color + Font + Align)
    private lateinit var fontCycleBtn: Button
    private lateinit var fontSizeLabel: TextView
    private lateinit var boldBtn: Button
    private lateinit var italicBtn: Button
    private lateinit var underlineBtn: Button
    private lateinit var alignBtn: Button

    private var activeTab = ActiveTab.DRAW
    private var selectedColorIndex = 0
    private var selectedSizeIndex = 1
    private var selectedStampIndex = 0
    private var shapeSnapOn = false
    private var currentNoteTitle = "My Study Note"

    // Text style state
    private var textFontIndex = 0
    private var textSizeSp = 22f
    private var textBold = false
    private var textItalic = false
    private var textUnderline = false
    private var textAlign = 0 // 0 = Right, 1 = Center, 2 = Left

    // PDF background worker & compact LRU bitmap cache (UI thread owned)
    private val workerExecutor = Executors.newSingleThreadExecutor()
    private var pdfFileDescriptor: ParcelFileDescriptor? = null
    private var pdfRenderer: PdfRenderer? = null
    private var isPdfOpen = false
    private val pdfPageCache = LinkedHashMap<Int, Bitmap>(5, 0.75f, true)
    private val pdfRenderingPages = mutableSetOf<Int>()

    // ML Kit Offline Arabic
    private var arabicModel: DigitalInkRecognitionModel? = null
    private var arabicRecognizer: DigitalInkRecognizer? = null
    private val remoteModelManager = RemoteModelManager.getInstance()
    private var isArabicModelReady = false
    private var isDownloadingArabicModel = false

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
        applyTextStyleToBoxAndSelection(updateCanvasSticker = false)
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
            textSize = 12f
            minHeight = 0
            minimumHeight = 0
            minWidth = 0
            minimumWidth = 0
            setPadding(dp(10), dp(5), dp(10), dp(5))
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

        // 1. Header Bar
        val header = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setBackgroundColor(colorHeaderPink)
            setPadding(dp(10), dp(6), dp(8), dp(6))
        }
        titleText = TextView(this).apply {
            text = "🎀 FastNote • $currentNoteTitle"
            textSize = 14.5f
            setTextColor(colorPlumText)
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        }
        header.addView(titleText)

        headerAddPageBtn = makePillButton("+ Page") { addVerticalPage() }
        header.addView(headerAddPageBtn)

        header.addView(makePillButton("↩") {
            if (!inkCanvas.undo()) setStatus("Nothing to undo")
        })
        header.addView(makePillButton("↪") {
            if (!inkCanvas.redo()) setStatus("Nothing to redo")
        })
        header.addView(makePillButton("🗑️") {
            inkCanvas.clearCurrentPage()
            setStatus("Cleared page ${inkCanvas.getCurrentVisiblePage() + 1} ✨")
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

        // 2. Main Tab Strip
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

        // 3A. Draw Tab Panel
        drawTabPanel = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(colorBgBlush)
            setPadding(dp(6), dp(3), dp(6), dp(3))
        }

        val penScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val penRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }

        autoArabicBtn = makePillButton("✨ Auto عربي: ON", active = true) {
            val next = !inkCanvas.isAutoArabic()
            inkCanvas.setAutoArabic(next)
            autoArabicBtn.text = if (next) "✨ Auto عربي: ON" else "✨ Auto عربي: OFF"
            styleButton(autoArabicBtn, next)
            setStatus(
                if (next) {
                    "Auto-Arabic ON ✨ Write & pause 1s to turn into text"
                } else {
                    "Auto-Arabic OFF — freehand drawing mode"
                }
            )
        }
        penRow.addView(autoArabicBtn)

        val penSpecs = listOf(
            InkCanvasView.ToolMode.PEN to "✒️ Pen",
            InkCanvasView.ToolMode.FOUNTAIN to "🖋️ Fountain",
            InkCanvasView.ToolMode.GLOW to "✨ Glow",
            InkCanvasView.ToolMode.DASHED to "⋯ Dashed",
            InkCanvasView.ToolMode.HIGHLIGHTER to "🖍️ Highlight",
            InkCanvasView.ToolMode.STAMP to "🌸 Stamp",
            InkCanvasView.ToolMode.ERASER to "🧽 Eraser",
            InkCanvasView.ToolMode.TEXT to "✋ Move Text",
            InkCanvasView.ToolMode.SCROLL to "👆 Slide"
        )
        for ((mode, label) in penSpecs) {
            val btn = makePillButton(label) {
                inkCanvas.setMode(mode)
                applySelectionStyles()
                val hint = when (mode) {
                    InkCanvasView.ToolMode.TEXT -> "Drag text anywhere or tap to restyle ✨"
                    InkCanvasView.ToolMode.SCROLL -> "Slide vertically with 1 finger (or 2 fingers anytime)"
                    else -> "$label selected (2 fingers slide pages vertically)"
                }
                setStatus(hint)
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
            setStatus("Tap any page to place $sym")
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

        penScroll.addView(penRow)
        drawTabPanel.addView(penScroll)

        // Row 2: Color Swatches + Sizes + Neatness + Paper
        val styleScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val styleRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(4), dp(3), dp(4), dp(2))
        }

        inkPalette.forEachIndexed { idx, col ->
            val dot = View(this).apply {
                val lp = LinearLayout.LayoutParams(dp(25), dp(25))
                lp.setMargins(dp(4), dp(2), dp(4), dp(2))
                layoutParams = lp
                setOnClickListener {
                    selectedColorIndex = idx
                    inkCanvas.setInkColor(col)
                    if (inkCanvas.getMode() == InkCanvasView.ToolMode.ERASER) {
                        inkCanvas.setMode(InkCanvasView.ToolMode.PEN)
                    }
                    applySelectionStyles()
                    applyTextStyleToBoxAndSelection(updateCanvasSticker = true)
                }
            }
            colorSwatchViews.add(dot)
            styleRow.addView(dot)
        }

        styleRow.addView(makeDivider())

        sizeOptions.forEachIndexed { idx, (label, widthVal) ->
            val btn = makePillButton(label) {
                selectedSizeIndex = idx
                inkCanvas.setStrokeSize(widthVal)
                applySelectionStyles()
            }
            sizeButtons.add(btn)
            styleRow.addView(btn)
        }

        styleRow.addView(makeDivider())

        neatBtn = makePillButton("〰️ Neat: Neat") {
            val levels = InkCanvasView.NeatLevel.values()
            val next = levels[(inkCanvas.getNeatLevel().ordinal + 1) % levels.size]
            inkCanvas.setNeatLevel(next)
            neatBtn.text = "〰️ Neat: ${next.label}"
            styleButton(neatBtn, next != InkCanvasView.NeatLevel.OFF)
            setStatus("Ink smoothing: ${next.label}")
        }
        styleButton(neatBtn, true)
        styleRow.addView(neatBtn)

        styleRow.addView(makePillButton("✨ Neatify") {
            val n = inkCanvas.neatifyCurrentPage()
            setStatus(if (n > 0) "Smoothed $n strokes ✨" else "Draw strokes first")
        })

        styleRow.addView(makePillButton("🎨 Recolor Ink") {
            val n = inkCanvas.recolorCurrentPage(inkPalette[selectedColorIndex])
            setStatus(if (n > 0) "Recolored $n strokes ✨" else "No ink on this page")
        })

        styleRow.addView(makePillButton("Ink −") {
            inkCanvas.scaleCurrentPageStrokeWidths(0.84f)
            setStatus("Thinner ink")
        })

        styleRow.addView(makePillButton("Ink +") {
            inkCanvas.scaleCurrentPageStrokeWidths(1.18f)
            setStatus("Bolder ink")
        })

        paperBtn = makePillButton("🗒️ Pink Lined") {
            val all = InkCanvasView.PaperStyle.values()
            val next = all[(inkCanvas.getPaperStyle().ordinal + 1) % all.size]
            inkCanvas.setPaperStyle(next)
            paperBtn.text = "🗒️ ${next.label}"
            setStatus("Paper: ${next.label}")
        }
        styleRow.addView(paperBtn)

        styleScroll.addView(styleRow)
        drawTabPanel.addView(styleScroll)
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
            setPadding(dp(8), dp(5), dp(8), dp(5))
        }
        pdfRow.addView(makePillButton("📂 Open PDF") {
            openPdfLauncher.launch(arrayOf("application/pdf"))
        })
        pdfRow.addView(makePillButton("▲") {
            inkCanvas.scrollToPage(inkCanvas.getCurrentVisiblePage() - 1)
        })
        pageLabel = TextView(this).apply {
            text = "1 / 1"
            textSize = 13f
            setTextColor(colorPlumText)
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            setPadding(dp(8), 0, dp(8), 0)
        }
        pdfRow.addView(pageLabel)
        pdfRow.addView(makePillButton("▼") {
            inkCanvas.scrollToPage(inkCanvas.getCurrentVisiblePage() + 1)
        })
        tabAddPageBtn = makePillButton("+ Page") { addVerticalPage() }
        pdfRow.addView(tabAddPageBtn)
        closePdfBtn = makePillButton("✕ Close PDF") { closePdfToBlank() }.apply {
            visibility = View.GONE
        }
        pdfRow.addView(closePdfBtn)
        pdfRow.addView(makePillButton("✨ Convert Page → عربي", active = true) {
            convertCurrentPageManually()
        })
        pdfRow.addView(makePillButton("📋 Copy") { copyRecognizedText() })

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
            setPadding(dp(8), dp(5), dp(8), dp(5))
        }
        exportRow.addView(makePillButton("💾 Save Note", active = true) { showSaveNoteDialog() })
        exportRow.addView(makePillButton("📚 My Notes") { showLoadNotesDialog() })
        exportRow.addView(makePillButton("➕ New Note") { startNewNote() })
        exportRow.addView(makePillButton("🖼️ Export PNG") { exportCurrentPagePng() })
        exportRow.addView(makePillButton("📑 Export PDF") { exportAllPagesPdf() })
        exportRow.addView(makePillButton("📝 Export عربي (.txt)") { exportArabicTxt() })

        exportTabPanel.addView(exportRow)
        root.addView(exportTabPanel)

        // 4. Vertical Sliding Notebook Canvas
        inkCanvas = InkCanvasView(this).apply {
            setInkColor(inkPalette[selectedColorIndex])
            setStrokeSize(sizeOptions[selectedSizeIndex].second)

            onAutoInkReady = { batch ->
                recognizeBatchAndReplace(batch)
            }
            onVisiblePageChanged = { visPage, total ->
                pageLabel.text = "${visPage + 1} / $total"
            }
            onStickerSelected = { _, s ->
                textFontIndex = s.fontIndex
                textSizeSp = s.sizeSp
                textBold = s.bold
                textItalic = s.italic
                textUnderline = s.underline
                textAlign = s.align
                val foundColor = inkPalette.indexOf(s.color)
                if (foundColor >= 0) selectedColorIndex = foundColor
                outputEditText.setText(s.text)
                outputEditText.setSelection(s.text.length)
                applySelectionStyles()
                applyTextStyleToBoxAndSelection(updateCanvasSticker = false)
                setStatus("Selected text — change Size, B/I/U, or Color ✨")
            }
            pdfBitmapProvider = { pageIdx ->
                pdfPageCache[pageIdx]
            }
            onRequestPdfPage = { pageIdx ->
                requestPdfPageRender(pageIdx)
            }
        }
        root.addView(
            inkCanvas,
            LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                0,
                1f
            )
        )

        // 5. Bottom Collapsible Text Style Bar (Size + B / I / U + Color + Edit)
        bottomPanel = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(colorBgBlush)
            setPadding(dp(10), dp(4), dp(10), dp(8))
        }
        statusText = TextView(this).apply {
            text = "✨ Auto-Arabic ON — write with Pen & pause 1s • 2 fingers slide pages"
            textSize = 11.5f
            setTextColor(colorPlumText)
            setPadding(dp(2), 0, dp(2), dp(2))
        }
        bottomPanel.addView(statusText)

        val textCtrlScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val textCtrlRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dp(2), 0, dp(4))
        }

        textCtrlRow.addView(makePillButton("A−") {
            textSizeSp = (textSizeSp - 3f).coerceAtLeast(12f)
            applyTextStyleToBoxAndSelection(updateCanvasSticker = true)
        })
        fontSizeLabel = TextView(this).apply {
            text = "${textSizeSp.toInt()}pt"
            textSize = 12f
            setTextColor(colorPlumText)
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            setPadding(dp(4), 0, dp(4), 0)
        }
        textCtrlRow.addView(fontSizeLabel)
        textCtrlRow.addView(makePillButton("A+") {
            textSizeSp = (textSizeSp + 3f).coerceAtMost(54f)
            applyTextStyleToBoxAndSelection(updateCanvasSticker = true)
        })

        boldBtn = makePillButton("B") {
            textBold = !textBold
            applyTextStyleToBoxAndSelection(updateCanvasSticker = true)
        }.apply { typeface = Typeface.DEFAULT_BOLD }
        textCtrlRow.addView(boldBtn)

        italicBtn = makePillButton("I") {
            textItalic = !textItalic
            applyTextStyleToBoxAndSelection(updateCanvasSticker = true)
        }.apply { typeface = Typeface.create(Typeface.SERIF, Typeface.ITALIC) }
        textCtrlRow.addView(italicBtn)

        underlineBtn = makePillButton("U") {
            textUnderline = !textUnderline
            applyTextStyleToBoxAndSelection(updateCanvasSticker = true)
        }.apply { paintFlags = paintFlags or Paint.UNDERLINE_TEXT_FLAG }
        textCtrlRow.addView(underlineBtn)

        textCtrlRow.addView(makePillButton("🎨 Color") {
            selectedColorIndex = (selectedColorIndex + 1) % inkPalette.size
            inkCanvas.setInkColor(inkPalette[selectedColorIndex])
            applySelectionStyles()
            applyTextStyleToBoxAndSelection(updateCanvasSticker = true)
        })

        fontCycleBtn = makePillButton(InkCanvasView.fontStyles[textFontIndex].label) {
            textFontIndex = (textFontIndex + 1) % InkCanvasView.fontStyles.size
            applyTextStyleToBoxAndSelection(updateCanvasSticker = true)
        }
        textCtrlRow.addView(fontCycleBtn)

        alignBtn = makePillButton(alignLabels[textAlign]) {
            textAlign = (textAlign + 1) % alignLabels.size
            applyTextStyleToBoxAndSelection(updateCanvasSticker = true)
        }
        textCtrlRow.addView(alignBtn)

        textCtrlRow.addView(makePillButton("✏️ Apply") {
            val txt = outputEditText.text.toString().trim()
            if (txt.isEmpty()) return@makePillButton
            if (inkCanvas.updateSelectedStickerText(txt)) {
                setStatus("Updated text on page ✨")
            } else {
                placeBoxTextOnCanvas()
            }
        })

        textCtrlRow.addView(makePillButton("📌 Place", active = true) {
            placeBoxTextOnCanvas()
        })

        textCtrlRow.addView(makePillButton("✕ Del") {
            if (inkCanvas.deleteSelectedSticker()) {
                setStatus("Deleted text")
            } else {
                setStatus("No text selected")
            }
        })

        textCtrlScroll.addView(textCtrlRow)
        bottomPanel.addView(textCtrlScroll)

        outputEditText = EditText(this).apply {
            hint = "✨ النص العربي يظهر هنا للتعديل أو التنسيق..."
            setHintTextColor(colorRoseSoft)
            textDirection = View.TEXT_DIRECTION_RTL
            minLines = 1
            maxLines = 2
            background = makePillBg(Color.WHITE, colorPillBorder, radiusDp = 12)
            setPadding(dp(12), dp(7), dp(12), dp(7))
        }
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

    private fun makeDivider(): View = View(this).apply {
        setBackgroundColor(colorPillBorder)
        val lp = LinearLayout.LayoutParams(dp(1), dp(20))
        lp.setMargins(dp(6), 0, dp(6), 0)
        layoutParams = lp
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
        pageLabel.text = "${inkCanvas.getCurrentVisiblePage() + 1} / ${inkCanvas.getPageCount()}"
    }

    private fun applyTextStyleToBoxAndSelection(updateCanvasSticker: Boolean) {
        val currentCol = inkPalette[selectedColorIndex]
        val tf = InkCanvasView.resolveTypeface(textFontIndex, textBold, textItalic)
        fontCycleBtn.text = InkCanvasView.fontStyles[textFontIndex].label
        fontSizeLabel.text = "${textSizeSp.toInt()}pt"
        styleButton(boldBtn, textBold)
        styleButton(italicBtn, textItalic)
        styleButton(underlineBtn, textUnderline)
        alignBtn.text = alignLabels[textAlign]

        outputEditText.typeface = tf
        outputEditText.setTextColor(currentCol)
        outputEditText.textSize = textSizeSp.coerceAtMost(28f)
        outputEditText.paintFlags = if (textUnderline) {
            outputEditText.paintFlags or Paint.UNDERLINE_TEXT_FLAG
        } else {
            outputEditText.paintFlags and Paint.UNDERLINE_TEXT_FLAG.inv()
        }
        outputEditText.gravity = when (textAlign) {
            1 -> Gravity.CENTER_HORIZONTAL or Gravity.TOP
            2 -> Gravity.LEFT or Gravity.TOP
            else -> Gravity.RIGHT or Gravity.TOP
        }

        if (updateCanvasSticker) {
            inkCanvas.updateSelectedStickerStyle(
                fontIndex = textFontIndex,
                sizeSp = textSizeSp,
                color = currentCol,
                bold = textBold,
                italic = textItalic,
                underline = textUnderline,
                align = textAlign
            )
        }
    }

    private fun placeBoxTextOnCanvas() {
        val txt = outputEditText.text.toString().trim()
        if (txt.isEmpty()) {
            Toast.makeText(this, "Type or write Arabic first ✨", Toast.LENGTH_SHORT).show()
            return
        }
        inkCanvas.addTextStickerOnVisiblePage(
            text = txt,
            fontIndex = textFontIndex,
            sizeSp = textSizeSp,
            color = inkPalette[selectedColorIndex],
            bold = textBold,
            italic = textItalic,
            underline = textUnderline,
            align = textAlign
        )
        setStatus("Placed! Restyle with Size, B/I/U, Color or use ✋ Move Text ✨")
    }

    private fun addVerticalPage() {
        if (isPdfOpen) return
        val total = inkCanvas.addBlankPage()
        applySelectionStyles()
        setStatus("Added page $total — slide vertically anytime ✨")
    }

    // ==================== AUTO-ARABIC RECOGNITION ====================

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

        // Pre-check if model is already cached offline
        remoteModelManager.isModelDownloaded(model)
            .addOnSuccessListener { downloaded ->
                isArabicModelReady = downloaded
            }
    }

    private fun convertCurrentPageManually() {
        val batch = inkCanvas.exportCurrentPageInk()
        if (batch == null) {
            Toast.makeText(this, "Write something with a pen first ✒️", Toast.LENGTH_SHORT).show()
            return
        }
        recognizeBatchAndReplace(batch)
    }

    private fun recognizeBatchAndReplace(batch: InkCanvasView.InkBatch) {
        val model = arabicModel ?: return
        val recognizer = arabicRecognizer ?: return

        if (isArabicModelReady) {
            runRecognitionForBatch(recognizer, batch)
            return
        }

        if (isDownloadingArabicModel) {
            setStatus("Downloading Arabic model (~20 MB)... keep Wi-Fi on")
            return
        }

        setStatus("Checking offline Arabic model...")
        remoteModelManager.isModelDownloaded(model)
            .addOnSuccessListener { downloaded ->
                if (downloaded) {
                    isArabicModelReady = true
                    runRecognitionForBatch(recognizer, batch)
                } else {
                    isDownloadingArabicModel = true
                    setStatus("Downloading offline Arabic model (~20 MB, one-time)...")
                    remoteModelManager.download(model, DownloadConditions.Builder().build())
                        .addOnSuccessListener {
                            isDownloadingArabicModel = false
                            isArabicModelReady = true
                            setStatus("Arabic model ready (offline) ✨")
                            runRecognitionForBatch(recognizer, batch)
                        }
                        .addOnFailureListener { e ->
                            isDownloadingArabicModel = false
                            setStatus("Arabic model download failed: ${e.localizedMessage}")
                        }
                }
            }
            .addOnFailureListener { e ->
                setStatus("Model check failed: ${e.localizedMessage}")
            }
    }

    private fun runRecognitionForBatch(
        recognizer: DigitalInkRecognizer,
        batch: InkCanvasView.InkBatch
    ) {
        setStatus("Converting handwriting to Arabic...")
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
                        color = inkPalette[selectedColorIndex],
                        bold = textBold,
                        italic = textItalic,
                        underline = textUnderline,
                        align = textAlign
                    )
                    outputEditText.setText(text)
                    outputEditText.setSelection(text.length)
                    setStatus("✨ Converted! Tap B / I / U, A− / A+, or a color to style it")
                } else {
                    setStatus("Couldn't read that — strokes kept on page")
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

    // ==================== VERTICAL PDF VIEWER ====================

    private fun openPdf(uri: Uri) {
        setStatus("Opening PDF...")
        workerExecutor.execute {
            try {
                closePdfResources()
                val fd = contentResolver.openFileDescriptor(uri, "r") ?: return@execute
                val renderer = PdfRenderer(fd)
                val count = renderer.pageCount.coerceAtLeast(1)
                var aspect = 1.32f
                val firstPage = renderer.openPage(0)
                try {
                    if (firstPage.width > 0) {
                        aspect = firstPage.height.toFloat() / firstPage.width.toFloat()
                    }
                } finally {
                    firstPage.close()
                }
                pdfFileDescriptor = fd
                pdfRenderer = renderer

                runOnUiThread {
                    clearPdfBitmapCache()
                    isPdfOpen = true
                    closePdfBtn.visibility = View.VISIBLE
                    headerAddPageBtn.visibility = View.GONE
                    tabAddPageBtn.visibility = View.GONE
                    inkCanvas.setDocumentPages(count, pdfMode = true, aspectRatio = aspect)
                    applySelectionStyles()
                    setStatus("Opened $count-page PDF — slide vertically with 2 fingers or 👆 Slide ✨")
                }
            } catch (e: Exception) {
                runOnUiThread { setStatus("Could not open PDF: ${e.localizedMessage}") }
            }
        }
    }

    private fun closePdfToBlank() {
        isPdfOpen = false
        clearPdfBitmapCache()
        workerExecutor.execute { closePdfResources() }
        closePdfBtn.visibility = View.GONE
        headerAddPageBtn.visibility = View.VISIBLE
        tabAddPageBtn.visibility = View.VISIBLE
        inkCanvas.setDocumentPages(1, pdfMode = false, aspectRatio = 1.32f)
        applySelectionStyles()
        setStatus("Back to vertical notebook paper ✨")
    }

    private fun requestPdfPageRender(pageIdx: Int) {
        if (!isPdfOpen || pdfPageCache.containsKey(pageIdx) || pdfRenderingPages.contains(pageIdx)) return
        pdfRenderingPages.add(pageIdx)
        val targetWidth = inkCanvas.getPageWidthPx().coerceIn(540, 960)

        workerExecutor.execute {
            val renderer = pdfRenderer
            if (renderer == null || pageIdx < 0 || pageIdx >= renderer.pageCount) {
                runOnUiThread { pdfRenderingPages.remove(pageIdx) }
                return@execute
            }

            var bmp: Bitmap? = null
            try {
                val page = renderer.openPage(pageIdx)
                try {
                    val targetHeight = (targetWidth.toFloat() * page.height / page.width)
                        .toInt().coerceAtLeast(1)
                    bmp = Bitmap.createBitmap(targetWidth, targetHeight, Bitmap.Config.ARGB_8888)
                    bmp.eraseColor(Color.WHITE)
                    page.render(bmp, null, null, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY)
                } finally {
                    page.close()
                }
            } catch (_: Exception) {
                bmp?.recycle()
                bmp = null
            }

            val finishedBmp = bmp
            runOnUiThread {
                pdfRenderingPages.remove(pageIdx)
                if (finishedBmp == null) return@runOnUiThread
                if (!isPdfOpen || isFinishing || isDestroyed) {
                    finishedBmp.recycle()
                    return@runOnUiThread
                }
                pdfPageCache[pageIdx] = finishedBmp
                while (pdfPageCache.size > 4) {
                    val it = pdfPageCache.entries.iterator()
                    val oldest = it.next()
                    it.remove()
                    oldest.value.recycle()
                }
                inkCanvas.invalidate()
            }
        }
    }

    private fun clearPdfBitmapCache() {
        pdfRenderingPages.clear()
        for (bmp in pdfPageCache.values) {
            bmp.recycle()
        }
        pdfPageCache.clear()
    }

    private fun closePdfResources() {
        try { pdfRenderer?.close() } catch (_: Exception) {}
        try { pdfFileDescriptor?.close() } catch (_: Exception) {}
        pdfRenderer = null
        pdfFileDescriptor = null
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
        currentNoteTitle = title
        applySelectionStyles()

        val strokesCopy = inkCanvas.getAllStrokesSnapshot()
        val textsCopy = inkCanvas.getAllTextsSnapshot()
        val totalPages = inkCanvas.getPageCount()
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
                for ((idx, list) in strokesCopy) {
                    pagesObj.put(idx.toString(), InkCanvasView.strokesToJson(list))
                }
                rootObj.put("pages", pagesObj)

                val textsObj = JSONObject()
                for ((idx, list) in textsCopy) {
                    textsObj.put(idx.toString(), InkCanvasView.stickersToJson(list))
                }
                rootObj.put("pageTexts", textsObj)

                val safeName = title.replace(Regex("[^a-zA-Z0-9\\u0600-\\u06FF _-]"), "_")
                    .ifBlank { "note" }
                File(notesDir(), "$safeName.json").writeText(rootObj.toString(), Charsets.UTF_8)

                runOnUiThread {
                    setStatus("Saved \"$title\" ✨")
                    Toast.makeText(this, "Saved \"$title\" 💾", Toast.LENGTH_SHORT).show()
                }
            } catch (e: Exception) {
                runOnUiThread { setStatus("Save failed: ${e.localizedMessage}") }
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
                val loadedStrokes = mutableMapOf<Int, List<InkCanvasView.StrokeRecord>>()
                val keys = pagesObj.keys()
                while (keys.hasNext()) {
                    val k = keys.next()
                    val idx = k.toIntOrNull() ?: continue
                    loadedStrokes[idx] = InkCanvasView.strokesFromJson(pagesObj.optJSONArray(k) ?: JSONArray())
                }

                val textsObj = rootObj.optJSONObject("pageTexts") ?: JSONObject()
                val loadedTexts = mutableMapOf<Int, List<InkCanvasView.TextSticker>>()
                val tKeys = textsObj.keys()
                while (tKeys.hasNext()) {
                    val k = tKeys.next()
                    val idx = k.toIntOrNull() ?: continue
                    loadedTexts[idx] = InkCanvasView.stickersFromJson(textsObj.optJSONArray(k) ?: JSONArray())
                }

                closePdfResources()
                runOnUiThread {
                    isPdfOpen = false
                    clearPdfBitmapCache()
                    closePdfBtn.visibility = View.GONE
                    headerAddPageBtn.visibility = View.VISIBLE
                    tabAddPageBtn.visibility = View.VISIBLE

                    currentNoteTitle = title
                    inkCanvas.setPaperStyle(paper)
                    paperBtn.text = "🗒️ ${paper.label}"
                    inkCanvas.loadAllPages(loadedPageCount, loadedStrokes, loadedTexts)
                    outputEditText.setText(arabic)
                    applySelectionStyles()
                    setStatus("Opened \"$title\" ✨")
                }
            } catch (e: Exception) {
                runOnUiThread { setStatus("Could not open note: ${e.localizedMessage}") }
            }
        }
    }

    private fun startNewNote() {
        closePdfToBlank()
        currentNoteTitle = "Note ${SimpleDateFormat("HHmm", Locale.US).format(Date())}"
        outputEditText.setText("")
        applySelectionStyles()
        setStatus("Started a fresh vertical notebook ✨")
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
        val pageIdx = inkCanvas.getCurrentVisiblePage()
        val w = inkCanvas.getPageWidthPx().coerceAtLeast(720)
        val h = inkCanvas.getPageHeightPx().coerceAtLeast(950)
        val strokesSnapshot = inkCanvas.getAllStrokesSnapshot()[pageIdx].orEmpty()
        val textsSnapshot = inkCanvas.getAllTextsSnapshot()[pageIdx].orEmpty()
        val paper = inkCanvas.getPaperStyle()
        val pdfOpenNow = isPdfOpen
        val dm = resources.displayMetrics
        val fileName = "${safeFilePrefix()}_p${pageIdx + 1}.png"

        setStatus("Exporting page ${pageIdx + 1} as PNG...")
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
                InkCanvasView.drawTextStickers(outCanvas, w, textsSnapshot, dm, -1L)

                val savedPath = writeExportFile(fileName, "image/png") { stream ->
                    outBmp.compress(Bitmap.CompressFormat.PNG, 100, stream)
                }
                runOnUiThread {
                    setStatus("Exported PNG → $savedPath ✨")
                    Toast.makeText(this, "Saved to $savedPath 🖼️", Toast.LENGTH_LONG).show()
                }
            } catch (e: Exception) {
                runOnUiThread { setStatus("PNG export failed: ${e.localizedMessage}") }
            } finally {
                inkLayer.recycle()
                outBmp.recycle()
            }
        }
    }

    private fun exportAllPagesPdf() {
        val allStrokes = inkCanvas.getAllStrokesSnapshot()
        val allTexts = inkCanvas.getAllTextsSnapshot()
        val w = inkCanvas.getPageWidthPx().coerceAtLeast(720)
        val h = inkCanvas.getPageHeightPx().coerceAtLeast(950)
        val total = inkCanvas.getPageCount()
        val paper = inkCanvas.getPaperStyle()
        val pdfOpenNow = isPdfOpen
        val dm = resources.displayMetrics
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

                    val strokesForPage = allStrokes[i].orEmpty()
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

                    val textsForPage = allTexts[i].orEmpty()
                    if (textsForPage.isNotEmpty()) {
                        InkCanvasView.drawTextStickers(cvs, w, textsForPage, dm, -1L)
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
                runOnUiThread { setStatus("PDF export failed: ${e.localizedMessage}") }
            } finally {
                pdfDoc.close()
            }
        }
    }

    private fun exportArabicTxt() {
        val allTexts = inkCanvas.getAllTextsSnapshot()
        val combined = buildString {
            val sortedPages = allTexts.keys.sorted()
            for (p in sortedPages) {
                val stickers = allTexts[p].orEmpty()
                if (stickers.isNotEmpty()) {
                    for (s in stickers) {
                        appendLine(s.text)
                    }
                    appendLine()
                }
            }
            val boxText = outputEditText.text.toString().trim()
            if (isBlank() && boxText.isNotEmpty()) {
                append(boxText)
            }
        }.trim()

        if (combined.isBlank()) {
            Toast.makeText(this, "No Arabic text to export yet", Toast.LENGTH_SHORT).show()
            return
        }
        val fileName = "${safeFilePrefix()}.txt"
        workerExecutor.execute {
            try {
                val savedPath = writeExportFile(fileName, "text/plain") { stream ->
                    stream.write(combined.toByteArray(Charsets.UTF_8))
                }
                runOnUiThread {
                    setStatus("Exported text → $savedPath ✨")
                    Toast.makeText(this, "Saved to $savedPath 📝", Toast.LENGTH_LONG).show()
                }
            } catch (e: Exception) {
                runOnUiThread { setStatus("Text export failed: ${e.localizedMessage}") }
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

    private fun setStatus(msg: String) {
        statusText.text = msg
    }

    override fun onDestroy() {
        super.onDestroy()
        arabicRecognizer?.close()
        clearPdfBitmapCache()
        inkCanvas.releaseBitmaps()
        workerExecutor.execute { closePdfResources() }
        workerExecutor.shutdown()
    }
}
