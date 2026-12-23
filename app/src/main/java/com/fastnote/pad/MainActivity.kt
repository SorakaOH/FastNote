package com.fastnote.pad

import android.content.ClipData
import android.content.ClipboardManager
import android.content.ContentValues
import android.content.Context
import android.content.Intent
import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.LinearGradient
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RectF
import android.graphics.Shader
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.graphics.pdf.PdfDocument
import android.graphics.pdf.PdfRenderer
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.CountDownTimer
import android.os.Environment
import android.os.Handler
import android.os.Looper
import android.os.ParcelFileDescriptor
import android.provider.MediaStore
import android.view.Gravity
import android.view.MotionEvent
import android.view.View
import android.view.ViewGroup
import android.widget.Button
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.HorizontalScrollView
import android.widget.LinearLayout
import android.widget.SeekBar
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
import kotlin.math.abs
import kotlin.math.min
import kotlin.math.roundToInt

class MainActivity : AppCompatActivity() {

    private enum class Popover {
        NONE, PAGES, PEN, HIGHLIGHTER, ERASER, SHAPE, STAMP, ARABIC, PDF
    }

    private data class ExportResult(val uri: Uri?, val displayPath: String)

    // Pastel Coquette Jnotes-inspired Palette
    private val colorBgBlush = Color.parseColor("#FFF4F8")
    private val colorBarWhite = Color.parseColor("#FFF9FB")
    private val colorCardBg = Color.parseColor("#FFFFFF")
    private val colorRoseAccent = Color.parseColor("#E91E63")
    private val colorRoseSoft = Color.parseColor("#F48FB1")
    private val colorPillBorder = Color.parseColor("#F8BBD0")
    private val colorPlumText = Color.parseColor("#542740")
    private val colorMutedText = Color.parseColor("#9C6F86")

    private val penPalette = listOf(
        Color.parseColor("#3D1E32"), // Berry Espresso
        Color.parseColor("#1A1A2E"), // Ink Black
        Color.parseColor("#D81B60"), // Rose Berry
        Color.parseColor("#F06292"), // Blush Pink
        Color.parseColor("#9C27B0"), // Plum Orchid
        Color.parseColor("#7E57C2"), // Lavender
        Color.parseColor("#3F51B5"), // Royal Blue
        Color.parseColor("#0288D1"), // Sky Ink
        Color.parseColor("#00897B"), // Teal Sage
        Color.parseColor("#43A047"), // Matcha Green
        Color.parseColor("#F4511E"), // Terracotta Coral
        Color.parseColor("#F9A825")  // Warm Honey
    )

    private val highlighterPalette = listOf(
        Color.parseColor("#FFE066"), // Butter Yellow
        Color.parseColor("#FF9EBC"), // Blush Pink
        Color.parseColor("#B8F2C6"), // Soft Mint
        Color.parseColor("#9ADCF9"), // Baby Sky
        Color.parseColor("#CEB6FF"), // Pastel Lavender
        Color.parseColor("#FFC199"), // Peach Cream
        Color.parseColor("#F48FB1"), // Rose Glow
        Color.parseColor("#D7E8A7")  // Matcha Pastel
    )

    private val stampOptions = listOf("★", "♥", "✿", "✓", "🎀", "✨", "🌸", "🦋", "☁️", "📌", "☾", "♡")
    private val alignLabels = listOf("Right", "Center", "Left")
    private val delayOptions = listOf("0.8s" to 800L, "1.2s" to 1200L, "2.0s" to 2000L)

    // Main Views
    private lateinit var inkCanvas: InkCanvasView
    private lateinit var slideRail: PageSlideRailView
    private lateinit var popoverContainer: FrameLayout
    private lateinit var statusPill: TextView
    private lateinit var zoomBadge: Button
    private lateinit var readingRuler: ReadingRulerView
    private lateinit var timerPill: TextView
    private lateinit var outputEditText: EditText

    // Compact Toolbar Tool Icons
    private lateinit var iconPages: ToolIconView
    private lateinit var iconPen: ToolIconView
    private lateinit var iconHighlighter: ToolIconView
    private lateinit var iconEraser: ToolIconView
    private lateinit var iconShape: ToolIconView
    private lateinit var iconStamp: ToolIconView
    private lateinit var iconArabic: ToolIconView
    private lateinit var iconPdf: ToolIconView
    private lateinit var iconSlide: ToolIconView

    // Active popover state
    private var openPopover: Popover = Popover.NONE
    private var currentNoteTitle = "Study Note"

    // Arabic text style state
    private var textFontIndex = 0
    private var textSizeSp = 22f
    private var textBold = false
    private var textItalic = false
    private var textUnderline = false
    private var textAlign = 0
    private var textColorIndex = 0

    // Toast whisper auto-fade
    private val uiHandler = Handler(Looper.getMainLooper())
    private val hideStatusRunnable = Runnable {
        statusPill.animate().alpha(0f).setDuration(260).withEndAction {
            statusPill.visibility = View.GONE
        }.start()
    }

    // Pomodoro study timer
    private var studyTimer: CountDownTimer? = null
    private var timerRunning = false
    private var timerRemainingMs = 25 * 60 * 1000L

    // PDF background worker & compact LRU bitmap cache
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
        refreshToolbarVisuals()
        showWhisper("✨ Welcome! Tap any tool for options • Right strip slides pages")
    }

    override fun onPause() {
        super.onPause()
        if (inkCanvas.hasAnyContent()) {
            saveNoteInternal("autosave", displayTitle = "⚡ Last Session (Autosave)", quiet = true)
        }
    }

    private fun dp(value: Int): Int = (value * resources.displayMetrics.density).toInt()

    private fun makeCardBg(
        fillColor: Int = colorCardBg,
        strokeColor: Int = colorPillBorder,
        radiusDp: Int = 18
    ): GradientDrawable = GradientDrawable().apply {
        shape = GradientDrawable.RECTANGLE
        cornerRadius = dp(radiusDp).toFloat()
        setColor(fillColor)
        setStroke(dp(1), strokeColor)
    }

    private fun makeChip(
        label: String,
        active: Boolean = false,
        onClick: () -> Unit
    ): Button = Button(this).apply {
        text = label
        isAllCaps = false
        textSize = 11.5f
        minHeight = 0
        minimumHeight = 0
        minWidth = 0
        minimumWidth = 0
        setPadding(dp(10), dp(5), dp(10), dp(5))
        typeface = Typeface.create("sans-serif-medium", Typeface.NORMAL)
        styleChip(this, active)
        val lp = LinearLayout.LayoutParams(
            ViewGroup.LayoutParams.WRAP_CONTENT,
            ViewGroup.LayoutParams.WRAP_CONTENT
        )
        lp.setMargins(dp(3), dp(2), dp(3), dp(2))
        layoutParams = lp
        setOnClickListener { onClick() }
    }

    private fun styleChip(btn: Button, active: Boolean) {
        if (active) {
            btn.background = makeCardBg(colorRoseAccent, colorRoseAccent, 16)
            btn.setTextColor(Color.WHITE)
        } else {
            btn.background = makeCardBg(Color.parseColor("#FFF5F8"), colorPillBorder, 16)
            btn.setTextColor(colorPlumText)
        }
    }

    private fun makeSectionLabel(text: String): TextView = TextView(this).apply {
        this.text = text
        textSize = 11f
        setTextColor(colorMutedText)
        typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
        setPadding(dp(4), dp(4), dp(4), dp(2))
    }

    private fun makeColorRow(
        colors: List<Int>,
        selectedColor: Int,
        onPick: (Int, Int) -> Unit
    ): HorizontalScrollView {
        val scroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val row = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(2), dp(2), dp(2), dp(2))
        }
        colors.forEachIndexed { idx, col ->
            val dot = View(this).apply {
                val lp = LinearLayout.LayoutParams(dp(26), dp(26))
                lp.setMargins(dp(4), dp(2), dp(4), dp(2))
                layoutParams = lp
                background = GradientDrawable().apply {
                    shape = GradientDrawable.OVAL
                    setColor(col)
                    if (col == selectedColor) {
                        setStroke(dp(3), colorRoseAccent)
                    } else {
                        setStroke(dp(1), Color.parseColor("#E6CAD7"))
                    }
                }
                setOnClickListener { onPick(idx, col) }
            }
            row.addView(dot)
        }
        scroll.addView(row)
        return scroll
    }

    private fun makeSliderRow(
        label: String,
        minVal: Int,
        maxVal: Int,
        currentVal: Int,
        unit: String,
        onChanged: (Int) -> Unit
    ): LinearLayout {
        val row = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(4), dp(2), dp(4), dp(2))
        }
        val title = TextView(this).apply {
            text = label
            textSize = 11.5f
            setTextColor(colorPlumText)
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            setPadding(0, 0, dp(8), 0)
        }
        val valLabel = TextView(this).apply {
            text = "$currentVal$unit"
            textSize = 11.5f
            setTextColor(colorRoseAccent)
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            minWidth = dp(38)
            gravity = Gravity.END
        }
        val seek = SeekBar(this).apply {
            max = (maxVal - minVal).coerceAtLeast(1)
            progress = (currentVal - minVal).coerceIn(0, max)
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
            setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(sb: SeekBar?, p: Int, fromUser: Boolean) {
                    val v = minVal + p
                    valLabel.text = "$v$unit"
                    if (fromUser) onChanged(v)
                }
                override fun onStartTrackingTouch(sb: SeekBar?) {}
                override fun onStopTrackingTouch(sb: SeekBar?) {}
            })
        }
        row.addView(title)
        row.addView(seek)
        row.addView(valLabel)
        return row
    }

    // ==================== MAIN COMPACT LAYOUT ====================

    private fun setupUi() {
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(colorBgBlush)
        }

        // Hidden-until-opened RTL text editor instance (persists text across popover toggles)
        outputEditText = EditText(this).apply {
            hint = "✨ اكتب أو حوّل خطك هنا..."
            setHintTextColor(colorRoseSoft)
            textDirection = View.TEXT_DIRECTION_RTL
            minLines = 1
            maxLines = 3
            background = makeCardBg(Color.parseColor("#FFF8FB"), colorPillBorder, 12)
            setPadding(dp(12), dp(8), dp(12), dp(8))
        }

        // 1. SINGLE COMPACT JNOTES-STYLE TOP BAR (~54dp)
        val topBarWrap = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setBackgroundColor(colorBarWhite)
            setPadding(dp(6), dp(4), dp(6), dp(4))
            elevation = dp(3).toFloat()
        }

        val leftBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }
        iconPages = ToolIconView(this, ToolIconView.IconKind.PAGES).apply {
            setOnClickListener { togglePopover(Popover.PAGES) }
        }
        leftBar.addView(iconPages, iconLayoutParams())
        leftBar.addView(makeChip("↩") {
            if (!inkCanvas.undo()) showWhisper("Nothing to undo")
        })
        leftBar.addView(makeChip("↪") {
            if (!inkCanvas.redo()) showWhisper("Nothing to redo")
        })
        topBarWrap.addView(leftBar)

        // Center scrollable realistic tool icons
        val toolScroll = HorizontalScrollView(this).apply {
            isHorizontalScrollBarEnabled = false
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        }
        val toolRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER
        }

        iconPen = ToolIconView(this, ToolIconView.IconKind.PEN).apply {
            setOnClickListener {
                val target = inkCanvas.getLastWritingMode()
                if (inkCanvas.getMode() == target) {
                    togglePopover(Popover.PEN)
                } else {
                    inkCanvas.setMode(target)
                    closePopover()
                    refreshToolbarVisuals()
                    showWhisper("${toolFriendlyName(target)} ready — tap again for size & color")
                }
            }
        }

        iconHighlighter = ToolIconView(this, ToolIconView.IconKind.HIGHLIGHTER).apply {
            setOnClickListener {
                if (inkCanvas.getMode() == InkCanvasView.ToolMode.HIGHLIGHTER) {
                    togglePopover(Popover.HIGHLIGHTER)
                } else {
                    inkCanvas.setMode(InkCanvasView.ToolMode.HIGHLIGHTER)
                    closePopover()
                    refreshToolbarVisuals()
                    showWhisper("Highlighter ready — tap again for colors & straight line")
                }
            }
        }

        iconEraser = ToolIconView(this, ToolIconView.IconKind.ERASER).apply {
            setOnClickListener {
                if (inkCanvas.getMode() == InkCanvasView.ToolMode.ERASER) {
                    togglePopover(Popover.ERASER)
                } else {
                    inkCanvas.setMode(InkCanvasView.ToolMode.ERASER)
                    closePopover()
                    refreshToolbarVisuals()
                    showWhisper("Eraser ready — tap again for whole-stroke or spot erase")
                }
            }
        }

        iconShape = ToolIconView(this, ToolIconView.IconKind.SHAPE).apply {
            setOnClickListener {
                if (inkCanvas.getMode() == InkCanvasView.ToolMode.SHAPE) {
                    togglePopover(Popover.SHAPE)
                } else {
                    inkCanvas.setMode(InkCanvasView.ToolMode.SHAPE)
                    togglePopover(Popover.SHAPE)
                    refreshToolbarVisuals()
                }
            }
        }

        iconStamp = ToolIconView(this, ToolIconView.IconKind.STAMP).apply {
            setOnClickListener {
                if (inkCanvas.getMode() == InkCanvasView.ToolMode.STAMP) {
                    togglePopover(Popover.STAMP)
                } else {
                    inkCanvas.setMode(InkCanvasView.ToolMode.STAMP)
                    togglePopover(Popover.STAMP)
                    refreshToolbarVisuals()
                }
            }
        }

        iconArabic = ToolIconView(this, ToolIconView.IconKind.ARABIC).apply {
            setOnClickListener { togglePopover(Popover.ARABIC) }
        }

        iconPdf = ToolIconView(this, ToolIconView.IconKind.PDF).apply {
            setOnClickListener { togglePopover(Popover.PDF) }
        }

        iconSlide = ToolIconView(this, ToolIconView.IconKind.SLIDE).apply {
            setOnClickListener {
                if (inkCanvas.getMode() == InkCanvasView.ToolMode.READ_SCROLL) {
                    inkCanvas.setMode(inkCanvas.getLastWritingMode())
                    showWhisper("Back to ${toolFriendlyName(inkCanvas.getLastWritingMode())}")
                } else {
                    inkCanvas.setMode(InkCanvasView.ToolMode.READ_SCROLL)
                    closePopover()
                    showWhisper("Slide/Read Mode — scroll freely without ink")
                }
                refreshToolbarVisuals()
            }
        }

        listOf(iconPen, iconHighlighter, iconEraser, iconShape, iconStamp, iconSlide, iconArabic, iconPdf).forEach {
            toolRow.addView(it, iconLayoutParams())
        }
        toolScroll.addView(toolRow)
        topBarWrap.addView(toolScroll)

        // Right compact Zoom Reset Pill
        zoomBadge = makeChip("100%") {
            if (inkCanvas.getZoomScale() > 1.03f) {
                inkCanvas.resetZoom()
                showWhisper("Zoom reset to 100%")
            } else {
                togglePopover(Popover.PAGES)
            }
        }
        topBarWrap.addView(zoomBadge)
        root.addView(topBarWrap)

        // Hairline blush divider under top bar
        root.addView(View(this).apply {
            setBackgroundColor(colorPillBorder)
            layoutParams = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(1))
        })

        // 2. WORKSPACE (Canvas + Floating Popover + Reading Ruler + Dedicated Page Slide Rail)
        val mainRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            layoutParams = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f)
        }

        val canvasOverlayFrame = FrameLayout(this).apply {
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.MATCH_PARENT, 1f)
        }

        inkCanvas = InkCanvasView(this).apply {
            onCanvasInteractionStarted = {
                if (openPopover != Popover.NONE) closePopover()
            }
            onAutoInkReady = { batch ->
                recognizeBatchAndReplace(batch)
            }
            onViewportChanged = { visPage, total, frac, zoom ->
                slideRail.updateState(visPage, total, frac, !isPdfOpen)
                val pct = (zoom * 100f).roundToInt()
                zoomBadge.text = "$pct%"
                styleChip(zoomBadge, zoom > 1.03f)
            }
            onStickerSelected = { _, s ->
                textFontIndex = s.fontIndex
                textSizeSp = s.sizeSp
                textBold = s.bold
                textItalic = s.italic
                textUnderline = s.underline
                textAlign = s.align
                val found = penPalette.indexOf(s.color)
                if (found >= 0) textColorIndex = found
                outputEditText.setText(s.text)
                outputEditText.setSelection(s.text.length)
                syncOutputEditTextStyle()
                showPopover(Popover.ARABIC)
                showWhisper("Selected text — adjust Size, B/I/U, Font, or Color ✨")
            }
            pdfBitmapProvider = { pageIdx -> pdfPageCache[pageIdx] }
            onRequestPdfPage = { pageIdx -> requestPdfPageRender(pageIdx) }
        }
        canvasOverlayFrame.addView(
            inkCanvas,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )

        // Optional Translucent Pastel Reading Ruler Guide
        readingRuler = ReadingRulerView(this).apply {
            visibility = View.GONE
            val lp = FrameLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(42))
            lp.topMargin = dp(180)
            layoutParams = lp
        }
        canvasOverlayFrame.addView(readingRuler)

        // Floating Mini Focus Timer Pill
        timerPill = TextView(this).apply {
            text = "⏱ 25:00"
            textSize = 11.5f
            setTextColor(Color.WHITE)
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            background = makeCardBg(colorRoseAccent, colorRoseAccent, 14)
            setPadding(dp(10), dp(4), dp(10), dp(4))
            visibility = View.GONE
            val lp = FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.TOP or Gravity.START
            )
            lp.setMargins(dp(10), dp(8), 0, 0)
            layoutParams = lp
            setOnClickListener { togglePomodoro() }
        }
        canvasOverlayFrame.addView(timerPill)

        // Floating Compact Popover Drawer Container (docked neatly top-center)
        popoverContainer = FrameLayout(this).apply {
            visibility = View.GONE
            val lp = FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.TOP or Gravity.CENTER_HORIZONTAL
            )
            lp.setMargins(dp(10), dp(6), dp(10), 0)
            layoutParams = lp
        }
        canvasOverlayFrame.addView(popoverContainer)

        // Floating Auto-Fade Whisper Status Pill
        statusPill = TextView(this).apply {
            textSize = 11.5f
            setTextColor(Color.WHITE)
            typeface = Typeface.create("sans-serif-medium", Typeface.NORMAL)
            background = makeCardBg(Color.argb(225, 84, 39, 64), Color.TRANSPARENT, 16)
            setPadding(dp(14), dp(6), dp(14), dp(6))
            visibility = View.GONE
            val lp = FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            )
            lp.setMargins(dp(16), 0, dp(16), dp(14))
            layoutParams = lp
        }
        canvasOverlayFrame.addView(statusPill)

        mainRow.addView(canvasOverlayFrame)

        // Dedicated Slim Right-Edge Page Slide Zone (1-finger glide without ink!)
        slideRail = PageSlideRailView(this).apply {
            onScrubFraction = { frac -> inkCanvas.setScrollFraction(frac) }
            onStepPage = { delta ->
                inkCanvas.scrollToPage(inkCanvas.getCurrentVisiblePage() + delta)
            }
            onAddPage = {
                if (!isPdfOpen) {
                    val total = inkCanvas.addBlankPage()
                    showWhisper("Added page $total ✨")
                }
            }
        }
        mainRow.addView(
            slideRail,
            LinearLayout.LayoutParams(dp(36), ViewGroup.LayoutParams.MATCH_PARENT)
        )

        root.addView(mainRow)
        setContentView(root)
    }

    private fun iconLayoutParams(): LinearLayout.LayoutParams =
        LinearLayout.LayoutParams(dp(42), dp(44)).apply {
            setMargins(dp(2), 0, dp(2), 0)
        }

    private fun toolFriendlyName(mode: InkCanvasView.ToolMode): String = when (mode) {
        InkCanvasView.ToolMode.PEN -> "Ballpoint Pen"
        InkCanvasView.ToolMode.PENCIL -> "Pencil"
        InkCanvasView.ToolMode.FOUNTAIN -> "Fountain Pen"
        InkCanvasView.ToolMode.GLOW -> "Glow Pen"
        InkCanvasView.ToolMode.DASHED -> "Dashed Pen"
        InkCanvasView.ToolMode.HIGHLIGHTER -> "Highlighter"
        InkCanvasView.ToolMode.SHAPE -> "Shapes"
        InkCanvasView.ToolMode.ERASER -> "Eraser"
        InkCanvasView.ToolMode.STAMP -> "Stamps"
        InkCanvasView.ToolMode.TEXT -> "Move Text"
        InkCanvasView.ToolMode.READ_SCROLL -> "Slide Mode"
    }

    private fun refreshToolbarVisuals() {
        val m = inkCanvas.getMode()
        val lastW = inkCanvas.getLastWritingMode()
        val penActive = (m == InkCanvasView.ToolMode.PEN || m == InkCanvasView.ToolMode.PENCIL ||
            m == InkCanvasView.ToolMode.FOUNTAIN || m == InkCanvasView.ToolMode.GLOW ||
            m == InkCanvasView.ToolMode.DASHED)

        iconPen.setWritingSubKind(lastW)
        iconPen.setAccentColor(inkCanvas.getInkColor())
        iconPen.setSelectedState(penActive || openPopover == Popover.PEN)

        iconHighlighter.setAccentColor(inkCanvas.getHighlighterColor())
        iconHighlighter.setSelectedState(m == InkCanvasView.ToolMode.HIGHLIGHTER || openPopover == Popover.HIGHLIGHTER)

        iconEraser.setSelectedState(m == InkCanvasView.ToolMode.ERASER || openPopover == Popover.ERASER)

        iconShape.setAccentColor(inkCanvas.getInkColor())
        iconShape.setSelectedState(m == InkCanvasView.ToolMode.SHAPE || openPopover == Popover.SHAPE)

        iconStamp.setAccentColor(inkCanvas.getInkColor())
        iconStamp.setBadgeText(inkCanvas.getStamp())
        iconStamp.setSelectedState(m == InkCanvasView.ToolMode.STAMP || openPopover == Popover.STAMP)

        iconArabic.setAutoDot(inkCanvas.isAutoArabic())
        iconArabic.setSelectedState(openPopover == Popover.ARABIC || m == InkCanvasView.ToolMode.TEXT)

        iconPdf.setSelectedState(openPopover == Popover.PDF)
        iconPages.setSelectedState(openPopover == Popover.PAGES)
        iconSlide.setSelectedState(m == InkCanvasView.ToolMode.READ_SCROLL)
    }

    private fun showWhisper(msg: String) {
        uiHandler.removeCallbacks(hideStatusRunnable)
        statusPill.text = msg
        statusPill.alpha = 1f
        statusPill.visibility = View.VISIBLE
        uiHandler.postDelayed(hideStatusRunnable, 2700L)
    }

    // ==================== COMPACT POPOVERS ====================

    private fun togglePopover(target: Popover) {
        if (openPopover == target) {
            closePopover()
        } else {
            showPopover(target)
        }
    }

    private fun closePopover() {
        openPopover = Popover.NONE
        popoverContainer.removeAllViews()
        popoverContainer.visibility = View.GONE
        refreshToolbarVisuals()
    }

    private fun showPopover(target: Popover) {
        openPopover = target
        popoverContainer.removeAllViews()
        // Detach reusable EditText before re-attaching inside Arabic popover
        (outputEditText.parent as? ViewGroup)?.removeView(outputEditText)

        val card = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            background = makeCardBg(Color.WHITE, colorPillBorder, 18)
            setPadding(dp(12), dp(8), dp(12), dp(10))
            elevation = dp(8).toFloat()
        }

        // Popover header with title + close pill
        val header = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dp(2), 0, 0, dp(4))
        }
        val title = when (target) {
            Popover.PAGES -> "📚 Pages & Zoom • $currentNoteTitle"
            Popover.PEN -> "✒️ Pen, Pencil & Ink"
            Popover.HIGHLIGHTER -> "🖍️ Highlighter"
            Popover.ERASER -> "🧽 Eraser"
            Popover.SHAPE -> "📐 Shapes"
            Popover.STAMP -> "🌸 Stamps"
            Popover.ARABIC -> "عربي • Auto Handwriting & Text Style"
            Popover.PDF -> "📄 PDF, Save, Share & Study Tools"
            Popover.NONE -> ""
        }
        header.addView(TextView(this).apply {
            text = title
            textSize = 12.5f
            setTextColor(colorPlumText)
            typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        })
        header.addView(makeChip("✕") { closePopover() })
        card.addView(header)

        when (target) {
            Popover.PAGES -> buildPagesPopover(card)
            Popover.PEN -> buildPenPopover(card)
            Popover.HIGHLIGHTER -> buildHighlighterPopover(card)
            Popover.ERASER -> buildEraserPopover(card)
            Popover.SHAPE -> buildShapePopover(card)
            Popover.STAMP -> buildStampPopover(card)
            Popover.ARABIC -> buildArabicPopover(card)
            Popover.PDF -> buildPdfPopover(card)
            Popover.NONE -> {}
        }

        popoverContainer.addView(card)
        popoverContainer.visibility = View.VISIBLE
        refreshToolbarVisuals()
    }

    private fun buildPagesPopover(card: LinearLayout) {
        // Zoom controls
        val zoomRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }
        zoomRow.addView(makeSectionLabel("Zoom:"))
        zoomRow.addView(makeChip("−") {
            inkCanvas.setZoomCentered(inkCanvas.getZoomScale() - 0.35f)
        })
        zoomRow.addView(makeChip("100% Fit") {
            inkCanvas.resetZoom()
        })
        zoomRow.addView(makeChip("+") {
            inkCanvas.setZoomCentered(inkCanvas.getZoomScale() + 0.35f)
        })
        zoomRow.addView(makeChip("150%") {
            inkCanvas.setZoomCentered(1.5f)
        })
        zoomRow.addView(makeChip("200%") {
            inkCanvas.setZoomCentered(2.0f)
        })
        card.addView(zoomRow)

        // Page actions
        val actRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }
        if (!isPdfOpen) {
            actRow.addView(makeChip("➕ Add Page", active = true) {
                val total = inkCanvas.addBlankPage()
                showPopover(Popover.PAGES)
                showWhisper("Added page $total ✨")
            })
            if (inkCanvas.getPageCount() > 1) {
                actRow.addView(makeChip("🗑️ Delete Page") {
                    val idx = inkCanvas.getCurrentVisiblePage()
                    if (inkCanvas.deletePage(idx)) {
                        showPopover(Popover.PAGES)
                        showWhisper("Deleted page ${idx + 1}")
                    }
                })
            }
        }
        actRow.addView(makeChip("💾 Save") { showSaveNoteDialog() })
        actRow.addView(makeChip("📚 My Notes") { showLoadNotesDialog() })
        card.addView(actRow)

        // Clickable Page Jump Pills
        card.addView(makeSectionLabel("Jump to Page (${inkCanvas.getPageCount()}):"))
        val pScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val pRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        val cur = inkCanvas.getCurrentVisiblePage()
        for (i in 0 until inkCanvas.getPageCount()) {
            pRow.addView(makeChip("P${i + 1}", active = (i == cur)) {
                inkCanvas.scrollToPage(i)
                closePopover()
            })
        }
        pScroll.addView(pRow)
        card.addView(pScroll)
    }

    private fun buildPenPopover(card: LinearLayout) {
        val types = listOf(
            InkCanvasView.ToolMode.PEN to "✒️ Ballpoint",
            InkCanvasView.ToolMode.PENCIL to "✏️ Pencil",
            InkCanvasView.ToolMode.FOUNTAIN to "🖋️ Fountain",
            InkCanvasView.ToolMode.GLOW to "✨ Glow",
            InkCanvasView.ToolMode.DASHED to "⋯ Dashed"
        )
        val tScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val tRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        for ((mode, label) in types) {
            tRow.addView(makeChip(label, active = (inkCanvas.getMode() == mode)) {
                inkCanvas.setMode(mode)
                showPopover(Popover.PEN)
            })
        }
        tScroll.addView(tRow)
        card.addView(tScroll)

        card.addView(makeSliderRow("Size", 2, 28, inkCanvas.getPenWidth().roundToInt(), "px") { v ->
            inkCanvas.setPenWidth(v.toFloat())
        })
        card.addView(makeColorRow(penPalette, inkCanvas.getInkColor()) { _, col ->
            inkCanvas.setInkColor(col)
            if (inkCanvas.getMode() !in listOf(
                    InkCanvasView.ToolMode.PEN, InkCanvasView.ToolMode.PENCIL,
                    InkCanvasView.ToolMode.FOUNTAIN, InkCanvasView.ToolMode.GLOW,
                    InkCanvasView.ToolMode.DASHED
                )
            ) {
                inkCanvas.setMode(inkCanvas.getLastWritingMode())
            }
            showPopover(Popover.PEN)
        })

        val extraScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val extraRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        extraRow.addView(makeChip("〰️ Smooth: ${inkCanvas.getNeatLevel().label}", inkCanvas.getNeatLevel() != InkCanvasView.NeatLevel.OFF) {
            val all = InkCanvasView.NeatLevel.values()
            inkCanvas.setNeatLevel(all[(inkCanvas.getNeatLevel().ordinal + 1) % all.size])
            showPopover(Popover.PEN)
        })
        extraRow.addView(makeChip("📐 Snap: ${if (inkCanvas.isShapeSnap()) "ON" else "OFF"}", inkCanvas.isShapeSnap()) {
            inkCanvas.setShapeSnap(!inkCanvas.isShapeSnap())
            showPopover(Popover.PEN)
        })
        extraRow.addView(makeChip("✨ Neatify Page") {
            val n = inkCanvas.neatifyCurrentPage()
            showWhisper(if (n > 0) "Smoothed $n strokes ✨" else "Draw strokes first")
        })
        extraRow.addView(makeChip("🎨 Recolor Page") {
            val n = inkCanvas.recolorCurrentPage(inkCanvas.getInkColor())
            showWhisper(if (n > 0) "Recolored $n strokes ✨" else "No ink on page")
        })
        extraScroll.addView(extraRow)
        card.addView(extraScroll)
    }

    private fun buildHighlighterPopover(card: LinearLayout) {
        card.addView(makeSliderRow("Width", 14, 64, inkCanvas.getHighlighterWidth().roundToInt(), "px") { v ->
            inkCanvas.setHighlighterWidth(v.toFloat())
        })
        val opacityPct = ((inkCanvas.getHighlighterAlpha() / 255f) * 100f).roundToInt()
        card.addView(makeSliderRow("Opacity", 20, 70, opacityPct, "%") { pct ->
            inkCanvas.setHighlighterAlpha(((pct / 100f) * 255f).roundToInt())
        })
        card.addView(makeColorRow(highlighterPalette, inkCanvas.getHighlighterColor()) { _, col ->
            inkCanvas.setHighlighterColor(col)
            inkCanvas.setMode(InkCanvasView.ToolMode.HIGHLIGHTER)
            showPopover(Popover.HIGHLIGHTER)
        })
        val row = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        row.addView(makeChip(
            "📏 Straight Line: ${if (inkCanvas.isStraightHighlighter()) "ON" else "OFF"}",
            active = inkCanvas.isStraightHighlighter()
        ) {
            inkCanvas.setStraightHighlighter(!inkCanvas.isStraightHighlighter())
            showPopover(Popover.HIGHLIGHTER)
        })
        card.addView(row)
    }

    private fun buildEraserPopover(card: LinearLayout) {
        val row = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        row.addView(makeChip("⚡ Whole Stroke", active = inkCanvas.isStrokeEraser()) {
            inkCanvas.setStrokeEraser(true)
            inkCanvas.setMode(InkCanvasView.ToolMode.ERASER)
            showPopover(Popover.ERASER)
        })
        row.addView(makeChip("🧽 Spot Erase", active = !inkCanvas.isStrokeEraser()) {
            inkCanvas.setStrokeEraser(false)
            inkCanvas.setMode(InkCanvasView.ToolMode.ERASER)
            showPopover(Popover.ERASER)
        })
        row.addView(makeChip("🗑️ Clear Page") {
            AlertDialog.Builder(this)
                .setTitle("Clear page ${inkCanvas.getCurrentVisiblePage() + 1}?")
                .setMessage("Removes ink and text stickers on this page.")
                .setPositiveButton("Clear") { _, _ ->
                    inkCanvas.clearCurrentPage()
                    closePopover()
                    showWhisper("Page cleared ✨")
                }
                .setNegativeButton("Cancel", null)
                .show()
        })
        card.addView(row)
        card.addView(makeSliderRow("Size", 12, 72, inkCanvas.getEraserWidth().roundToInt(), "px") { v ->
            inkCanvas.setEraserWidth(v.toFloat())
        })
    }

    private fun buildShapePopover(card: LinearLayout) {
        val sScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val sRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        for (shape in InkCanvasView.ShapeType.values()) {
            val icon = when (shape) {
                InkCanvasView.ShapeType.LINE -> "╱"
                InkCanvasView.ShapeType.ARROW -> "↗"
                InkCanvasView.ShapeType.RECT -> "▭"
                InkCanvasView.ShapeType.OVAL -> "◯"
                InkCanvasView.ShapeType.TRIANGLE -> "△"
                InkCanvasView.ShapeType.HEART -> "♡"
                InkCanvasView.ShapeType.STAR -> "☆"
            }
            sRow.addView(makeChip("$icon ${shape.label}", active = (inkCanvas.getShapeType() == shape)) {
                inkCanvas.setShapeType(shape)
                inkCanvas.setMode(InkCanvasView.ToolMode.SHAPE)
                showPopover(Popover.SHAPE)
            })
        }
        sScroll.addView(sRow)
        card.addView(sScroll)

        card.addView(makeSliderRow("Thickness", 2, 20, inkCanvas.getShapeWidth().roundToInt(), "px") { v ->
            inkCanvas.setShapeWidth(v.toFloat())
        })
        card.addView(makeColorRow(penPalette, inkCanvas.getInkColor()) { _, col ->
            inkCanvas.setInkColor(col)
            showPopover(Popover.SHAPE)
        })
        val optRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        optRow.addView(makeChip("🎨 Soft Fill: ${if (inkCanvas.isShapeFilled()) "ON" else "OFF"}", inkCanvas.isShapeFilled()) {
            inkCanvas.setShapeFilled(!inkCanvas.isShapeFilled())
            showPopover(Popover.SHAPE)
        })
        optRow.addView(makeChip("📐 Auto-Snap Pen: ${if (inkCanvas.isShapeSnap()) "ON" else "OFF"}", inkCanvas.isShapeSnap()) {
            inkCanvas.setShapeSnap(!inkCanvas.isShapeSnap())
            showPopover(Popover.SHAPE)
        })
        card.addView(optRow)
    }

    private fun buildStampPopover(card: LinearLayout) {
        val scroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val row = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        for (sym in stampOptions) {
            row.addView(makeChip(sym, active = (inkCanvas.getStamp() == sym)) {
                inkCanvas.setStamp(sym)
                inkCanvas.setMode(InkCanvasView.ToolMode.STAMP)
                showPopover(Popover.STAMP)
            })
        }
        scroll.addView(row)
        card.addView(scroll)

        card.addView(makeSliderRow("Size", 26, 110, inkCanvas.getStampSize().roundToInt(), "px") { v ->
            inkCanvas.setStampSize(v.toFloat())
        })
        card.addView(makeColorRow(penPalette, inkCanvas.getInkColor()) { _, col ->
            inkCanvas.setInkColor(col)
            showPopover(Popover.STAMP)
        })
    }

    private fun buildArabicPopover(card: LinearLayout) {
        // Row 1: Auto-convert switch + delay + manual convert + Move
        val r1Scroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val r1 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        r1.addView(makeChip(
            if (inkCanvas.isAutoArabic()) "✨ Auto عربي: ON" else "Auto عربي: OFF",
            active = inkCanvas.isAutoArabic()
        ) {
            inkCanvas.setAutoArabic(!inkCanvas.isAutoArabic())
            showPopover(Popover.ARABIC)
        })
        for ((label, ms) in delayOptions) {
            r1.addView(makeChip(label, active = (inkCanvas.getAutoConvertDelay() == ms)) {
                inkCanvas.setAutoConvertDelay(ms)
                showPopover(Popover.ARABIC)
            })
        }
        r1.addView(makeChip("✨ Convert Page") {
            closePopover()
            convertCurrentPageManually()
        })
        r1.addView(makeChip("✋ Move Text", active = (inkCanvas.getMode() == InkCanvasView.ToolMode.TEXT)) {
            inkCanvas.setMode(InkCanvasView.ToolMode.TEXT)
            closePopover()
            showWhisper("Drag any Arabic text on the page ✨")
        })
        r1Scroll.addView(r1)
        card.addView(r1Scroll)

        // Row 2: B / I / U + Font + Align + Copy
        val r2Scroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val r2 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        r2.addView(makeChip("B", active = textBold) {
            textBold = !textBold
            applyTextStyleLive()
            showPopover(Popover.ARABIC)
        }.apply { typeface = Typeface.DEFAULT_BOLD })
        r2.addView(makeChip("I", active = textItalic) {
            textItalic = !textItalic
            applyTextStyleLive()
            showPopover(Popover.ARABIC)
        }.apply { typeface = Typeface.create(Typeface.SERIF, Typeface.ITALIC) })
        r2.addView(makeChip("U", active = textUnderline) {
            textUnderline = !textUnderline
            applyTextStyleLive()
            showPopover(Popover.ARABIC)
        }.apply { paintFlags = paintFlags or Paint.UNDERLINE_TEXT_FLAG })
        r2.addView(makeChip("Font: ${InkCanvasView.fontStyles[textFontIndex].label}") {
            textFontIndex = (textFontIndex + 1) % InkCanvasView.fontStyles.size
            applyTextStyleLive()
            showPopover(Popover.ARABIC)
        })
        r2.addView(makeChip("Align: ${alignLabels[textAlign]}") {
            textAlign = (textAlign + 1) % alignLabels.size
            applyTextStyleLive()
            showPopover(Popover.ARABIC)
        })
        r2.addView(makeChip("📋 Copy") { copyRecognizedText() })
        r2Scroll.addView(r2)
        card.addView(r2Scroll)

        // Size slider + colors
        card.addView(makeSliderRow("Text Size", 12, 54, textSizeSp.roundToInt(), "pt") { v ->
            textSizeSp = v.toFloat()
            applyTextStyleLive()
        })
        card.addView(makeColorRow(penPalette, penPalette[textColorIndex]) { idx, col ->
            textColorIndex = idx
            inkCanvas.setInkColor(col)
            applyTextStyleLive()
            showPopover(Popover.ARABIC)
        })

        // Edit box + actions
        syncOutputEditTextStyle()
        card.addView(
            outputEditText,
            LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT).apply {
                setMargins(0, dp(4), 0, dp(4))
            }
        )
        val r3 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        r3.addView(makeChip("✏️ Apply", active = true) {
            val txt = outputEditText.text.toString().trim()
            if (txt.isEmpty()) return@makeChip
            if (!inkCanvas.updateSelectedStickerText(txt)) {
                placeBoxTextOnCanvas()
            } else {
                showWhisper("Updated text on page ✨")
            }
        })
        r3.addView(makeChip("📌 Place New") { placeBoxTextOnCanvas() })
        r3.addView(makeChip("✕ Delete Text") {
            if (inkCanvas.deleteSelectedSticker()) {
                showWhisper("Deleted text")
            } else {
                showWhisper("No text selected")
            }
        })
        card.addView(r3)
    }

    private fun buildPdfPopover(card: LinearLayout) {
        // Row 1: Notebooks & PDF
        val r1Scroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val r1 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        r1.addView(makeChip("📂 Open PDF", active = true) {
            closePopover()
            openPdfLauncher.launch(arrayOf("application/pdf"))
        })
        if (isPdfOpen) {
            r1.addView(makeChip("✕ Close PDF") {
                closePdfToBlank()
                closePopover()
            })
        }
        r1.addView(makeChip("💾 Save Note") { showSaveNoteDialog() })
        r1.addView(makeChip("📚 My Notes") { showLoadNotesDialog() })
        r1.addView(makeChip("➕ New Note") { startNewNote(); closePopover() })
        r1Scroll.addView(r1)
        card.addView(r1Scroll)

        // Row 2: Share & Export to Downloads
        card.addView(makeSectionLabel("Share & Downloads:"))
        val r2Scroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val r2 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        r2.addView(makeChip("📤 Share PDF", active = true) { exportAllPagesPdf(shareAfter = true) })
        r2.addView(makeChip("📥 PDF → Downloads") { exportAllPagesPdf(shareAfter = false) })
        r2.addView(makeChip("🖼️ PNG → Downloads") { exportCurrentPagePng(shareAfter = false) })
        r2.addView(makeChip("📤 Share PNG") { exportCurrentPagePng(shareAfter = true) })
        r2.addView(makeChip("📝 Arabic .txt") { exportArabicTxt() })
        r2Scroll.addView(r2)
        card.addView(r2Scroll)

        // Row 3: Paper & Study Extras
        card.addView(makeSectionLabel("Paper & Study Extras:"))
        val r3Scroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val r3 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        r3.addView(makeChip("🗒️ ${inkCanvas.getPaperStyle().label}") {
            val all = InkCanvasView.PaperStyle.values()
            val next = all[(inkCanvas.getPaperStyle().ordinal + 1) % all.size]
            inkCanvas.setPaperStyle(next)
            showPopover(Popover.PDF)
        })
        r3.addView(makeChip(
            "📏 Reading Ruler",
            active = (readingRuler.visibility == View.VISIBLE)
        ) {
            readingRuler.visibility =
                if (readingRuler.visibility == View.VISIBLE) View.GONE else View.VISIBLE
            showPopover(Popover.PDF)
            showWhisper(if (readingRuler.visibility == View.VISIBLE) "Drag pink ruler to track lines!" else "Ruler hidden")
        })
        r3.addView(makeChip(
            if (timerRunning) "⏱ Stop Timer" else "⏱ 25m Focus",
            active = timerRunning
        ) {
            togglePomodoro()
            showPopover(Popover.PDF)
        })
        r3.addView(makeChip(
            "🛡️ Stylus Only: ${if (inkCanvas.isStylusOnlyMode()) "ON" else "OFF"}",
            active = inkCanvas.isStylusOnlyMode()
        ) {
            val next = !inkCanvas.isStylusOnlyMode()
            inkCanvas.setStylusOnlyMode(next)
            showPopover(Popover.PDF)
            showWhisper(
                if (next) "Active Stylus Only ON (finger scrolls)" else "Finger & passive stylus drawing ON"
            )
        })
        r3Scroll.addView(r3)
        card.addView(r3Scroll)
    }

    // ==================== TEXT STYLE SYNC ====================

    private fun syncOutputEditTextStyle() {
        val currentCol = penPalette[textColorIndex]
        outputEditText.typeface = InkCanvasView.resolveTypeface(textFontIndex, textBold, textItalic)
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
    }

    private fun applyTextStyleLive() {
        syncOutputEditTextStyle()
        inkCanvas.updateSelectedStickerStyle(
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
            showWhisper("Type or write Arabic first ✨")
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
        showWhisper("Placed! Tap ✋ Move Text to drag anywhere ✨")
    }

    // ==================== POMODORO STUDY TIMER ====================

    private fun togglePomodoro() {
        if (timerRunning) {
            studyTimer?.cancel()
            timerRunning = false
            timerRemainingMs = 25 * 60 * 1000L
            timerPill.visibility = View.GONE
            showWhisper("Focus timer stopped")
        } else {
            timerRunning = true
            timerPill.visibility = View.VISIBLE
            studyTimer?.cancel()
            studyTimer = object : CountDownTimer(timerRemainingMs, 1000L) {
                override fun onTick(ms: Long) {
                    timerRemainingMs = ms
                    val mins = (ms / 1000L) / 60L
                    val secs = (ms / 1000L) % 60L
                    timerPill.text = String.format(Locale.US, "⏱ %02d:%02d", mins, secs)
                }
                override fun onFinish() {
                    timerRunning = false
                    timerRemainingMs = 25 * 60 * 1000L
                    timerPill.visibility = View.GONE
                    showWhisper("🎉 25-minute focus session done! Great job!")
                }
            }.start()
            showWhisper("⏱ 25-minute focus started! Tap pill to stop")
        }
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
        arabicRecognizer = DigitalInkRecognition.getClient(
            DigitalInkRecognizerOptions.builder(model).build()
        )
        remoteModelManager.isModelDownloaded(model)
            .addOnSuccessListener { isArabicModelReady = it }
    }

    private fun convertCurrentPageManually() {
        val batch = inkCanvas.exportCurrentPageInk()
        if (batch == null) {
            showWhisper("Write something with a pen first ✒️")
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
            showWhisper("Downloading Arabic model (~20 MB)...")
            return
        }
        showWhisper("Checking offline Arabic model...")
        remoteModelManager.isModelDownloaded(model)
            .addOnSuccessListener { downloaded ->
                if (downloaded) {
                    isArabicModelReady = true
                    runRecognitionForBatch(recognizer, batch)
                } else {
                    isDownloadingArabicModel = true
                    showWhisper("Downloading offline Arabic model (~20 MB, one-time)...")
                    remoteModelManager.download(model, DownloadConditions.Builder().build())
                        .addOnSuccessListener {
                            isDownloadingArabicModel = false
                            isArabicModelReady = true
                            showWhisper("Arabic model ready (offline) ✨")
                            runRecognitionForBatch(recognizer, batch)
                        }
                        .addOnFailureListener { e ->
                            isDownloadingArabicModel = false
                            showWhisper("Download failed: ${e.localizedMessage}")
                        }
                }
            }
            .addOnFailureListener { e -> showWhisper("Model check failed: ${e.localizedMessage}") }
    }

    private fun runRecognitionForBatch(
        recognizer: DigitalInkRecognizer,
        batch: InkCanvasView.InkBatch
    ) {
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
                    showWhisper("✨ Converted! Tap عربي to edit Size / B / I / U / Color")
                } else {
                    showWhisper("Couldn't read that — strokes kept on page")
                }
            }
            .addOnFailureListener { e -> showWhisper("Recognition failed: ${e.localizedMessage}") }
    }

    private fun copyRecognizedText() {
        val text = outputEditText.text.toString()
        if (text.isBlank()) return
        val clipboard = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
        clipboard.setPrimaryClip(ClipData.newPlainText("Arabic Note", text))
        showWhisper("Copied 📋")
    }

    // ==================== PDF VIEWER ====================

    private fun openPdf(uri: Uri) {
        showWhisper("Opening PDF...")
        workerExecutor.execute {
            try {
                closePdfResources()
                val fd = contentResolver.openFileDescriptor(uri, "r") ?: return@execute
                val renderer = PdfRenderer(fd)
                val count = renderer.pageCount.coerceAtLeast(1)
                var aspect = 1.32f
                val firstPage = renderer.openPage(0)
                try {
                    if (firstPage.width > 0) aspect = firstPage.height.toFloat() / firstPage.width.toFloat()
                } finally {
                    firstPage.close()
                }
                pdfFileDescriptor = fd
                pdfRenderer = renderer

                runOnUiThread {
                    clearPdfBitmapCache()
                    isPdfOpen = true
                    inkCanvas.setDocumentPages(count, pdfMode = true, aspectRatio = aspect)
                    showWhisper("Opened $count-page PDF — slide right strip or pinch zoom ✨")
                }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("Could not open PDF: ${e.localizedMessage}") }
            }
        }
    }

    private fun closePdfToBlank() {
        isPdfOpen = false
        clearPdfBitmapCache()
        workerExecutor.execute { closePdfResources() }
        inkCanvas.setDocumentPages(1, pdfMode = false, aspectRatio = 1.32f)
        showWhisper("Back to notebook paper ✨")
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
        for (bmp in pdfPageCache.values) bmp.recycle()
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
                val rawTitle = input.text.toString().trim().ifEmpty { "Study Note" }
                currentNoteTitle = rawTitle
                val safeName = rawTitle.replace(Regex("[^a-zA-Z0-9\\u0600-\\u06FF _-]"), "_").ifBlank { "note" }
                saveNoteInternal(safeName, rawTitle, quiet = false)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun saveNoteInternal(fileBaseName: String, displayTitle: String, quiet: Boolean) {
        val strokesCopy = inkCanvas.getAllStrokesSnapshot()
        val textsCopy = inkCanvas.getAllTextsSnapshot()
        val totalPages = inkCanvas.getPageCount()
        val paper = inkCanvas.getPaperStyle().name
        val arabic = outputEditText.text.toString()

        workerExecutor.execute {
            try {
                val rootObj = JSONObject()
                rootObj.put("title", displayTitle)
                rootObj.put("updatedAt", System.currentTimeMillis())
                rootObj.put("paperStyle", paper)
                rootObj.put("arabicText", arabic)
                rootObj.put("pageCount", totalPages)

                val pagesObj = JSONObject()
                for ((idx, list) in strokesCopy) pagesObj.put(idx.toString(), InkCanvasView.strokesToJson(list))
                rootObj.put("pages", pagesObj)

                val textsObj = JSONObject()
                for ((idx, list) in textsCopy) textsObj.put(idx.toString(), InkCanvasView.stickersToJson(list))
                rootObj.put("pageTexts", textsObj)

                File(notesDir(), "$fileBaseName.json").writeText(rootObj.toString(), Charsets.UTF_8)
                if (!quiet) {
                    runOnUiThread { showWhisper("Saved \"$displayTitle\" 💾") }
                }
            } catch (e: Exception) {
                if (!quiet) {
                    runOnUiThread { showWhisper("Save failed: ${e.localizedMessage}") }
                }
            }
        }
    }

    private fun showLoadNotesDialog() {
        val files = notesDir().listFiles { f -> f.extension == "json" }
            ?.sortedByDescending { it.lastModified() }
            .orEmpty()
        if (files.isEmpty()) {
            showWhisper("No saved notes yet — tap Save first!")
            return
        }
        val names = files.map {
            if (it.nameWithoutExtension == "autosave") "⚡ Last Session (Autosave)" else it.nameWithoutExtension
        }.toTypedArray()

        AlertDialog.Builder(this)
            .setTitle("📚 My Saved Notes")
            .setItems(names) { _, which ->
                val chosen = files[which]
                AlertDialog.Builder(this)
                    .setTitle(names[which])
                    .setPositiveButton("Open") { _, _ -> loadNoteFromFile(chosen); closePopover() }
                    .setNeutralButton("Delete") { _, _ ->
                        chosen.delete()
                        showWhisper("Deleted note")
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
                val paper = try {
                    InkCanvasView.PaperStyle.valueOf(rootObj.optString("paperStyle", "PINK_LINED"))
                } catch (_: Exception) {
                    InkCanvasView.PaperStyle.PINK_LINED
                }
                val arabic = rootObj.optString("arabicText", "")
                val loadedCount = rootObj.optInt("pageCount", 1).coerceAtLeast(1)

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
                    currentNoteTitle = if (file.nameWithoutExtension == "autosave") "Recovered Note" else title
                    inkCanvas.setPaperStyle(paper)
                    inkCanvas.loadAllPages(loadedCount, loadedStrokes, loadedTexts)
                    outputEditText.setText(arabic)
                    showWhisper("Opened \"$currentNoteTitle\" ✨")
                }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("Could not open note: ${e.localizedMessage}") }
            }
        }
    }

    private fun startNewNote() {
        closePdfToBlank()
        currentNoteTitle = "Note ${SimpleDateFormat("HHmm", Locale.US).format(Date())}"
        outputEditText.setText("")
        showWhisper("Started fresh notebook ✨")
    }

    // ==================== EXPORT & SHARE (PDF / PNG / TXT) ====================

    private fun safeFilePrefix(): String {
        val base = currentNoteTitle.replace(Regex("[^a-zA-Z0-9_-]"), "_").ifBlank { "FastNote" }
        val stamp = SimpleDateFormat("yyyyMMdd_HHmm", Locale.US).format(Date())
        return "${base}_$stamp"
    }

    private fun writeExportFile(
        fileName: String,
        mimeType: String,
        writer: (OutputStream) -> Unit
    ): ExportResult {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            val values = ContentValues().apply {
                put(MediaStore.MediaColumns.DISPLAY_NAME, fileName)
                put(MediaStore.MediaColumns.MIME_TYPE, mimeType)
                put(MediaStore.MediaColumns.RELATIVE_PATH, "${Environment.DIRECTORY_DOWNLOADS}/FastNote")
            }
            val uri = contentResolver.insert(MediaStore.Downloads.EXTERNAL_CONTENT_URI, values)
                ?: throw IllegalStateException("Could not create file in Downloads")
            contentResolver.openOutputStream(uri)?.use { writer(it) }
                ?: throw IllegalStateException("Could not open output stream")
            return ExportResult(uri, "Downloads/FastNote/$fileName")
        } else {
            val dir = File(getExternalFilesDir(Environment.DIRECTORY_DOCUMENTS), "FastNote")
            if (!dir.exists()) dir.mkdirs()
            val outFile = File(dir, fileName)
            FileOutputStream(outFile).use { writer(it) }
            return ExportResult(null, outFile.absolutePath)
        }
    }

    private fun launchShareSheet(uri: Uri?, mimeType: String, fallbackPath: String) {
        if (uri == null) {
            showWhisper("Saved to $fallbackPath")
            return
        }
        try {
            val shareIntent = Intent(Intent.ACTION_SEND).apply {
                type = mimeType
                putExtra(Intent.EXTRA_STREAM, uri)
                addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
            }
            startActivity(Intent.createChooser(shareIntent, "Share from FastNote"))
        } catch (e: Exception) {
            showWhisper("Saved to $fallbackPath (share failed)")
        }
    }

    private fun exportCurrentPagePng(shareAfter: Boolean) {
        val pageIdx = inkCanvas.getCurrentVisiblePage()
        val w = inkCanvas.getPageWidthPx().coerceAtLeast(720)
        val h = inkCanvas.getPageHeightPx().coerceAtLeast(950)
        val strokesSnapshot = inkCanvas.getAllStrokesSnapshot()[pageIdx].orEmpty()
        val textsSnapshot = inkCanvas.getAllTextsSnapshot()[pageIdx].orEmpty()
        val paper = inkCanvas.getPaperStyle()
        val pdfOpenNow = isPdfOpen
        val dm = resources.displayMetrics
        val fileName = "${safeFilePrefix()}_p${pageIdx + 1}.png"

        showWhisper(if (shareAfter) "Preparing PNG to share..." else "Exporting PNG...")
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
                val inkCvs = Canvas(inkLayer)
                for (rec in strokesSnapshot) InkCanvasView.drawStrokeRecord(inkCvs, rec)
                outCanvas.drawBitmap(inkLayer, 0f, 0f, null)
                InkCanvasView.drawTextStickers(outCanvas, w, textsSnapshot, dm, -1L)

                val res = writeExportFile(fileName, "image/png") {
                    outBmp.compress(Bitmap.CompressFormat.PNG, 100, it)
                }
                runOnUiThread {
                    if (shareAfter) launchShareSheet(res.uri, "image/png", res.displayPath)
                    else {
                        showWhisper("Saved → ${res.displayPath}")
                        Toast.makeText(this, "Saved to ${res.displayPath}", Toast.LENGTH_LONG).show()
                    }
                }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("PNG failed: ${e.localizedMessage}") }
            } finally {
                inkLayer.recycle()
                outBmp.recycle()
            }
        }
    }

    private fun exportAllPagesPdf(shareAfter: Boolean) {
        val allStrokes = inkCanvas.getAllStrokesSnapshot()
        val allTexts = inkCanvas.getAllTextsSnapshot()
        val w = inkCanvas.getPageWidthPx().coerceAtLeast(720)
        val h = inkCanvas.getPageHeightPx().coerceAtLeast(950)
        val total = inkCanvas.getPageCount()
        val paper = inkCanvas.getPaperStyle()
        val pdfOpenNow = isPdfOpen
        val dm = resources.displayMetrics
        val fileName = "${safeFilePrefix()}.pdf"

        showWhisper(if (shareAfter) "Preparing PDF to share..." else "Exporting $total-page PDF...")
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
                    val sList = allStrokes[i].orEmpty()
                    if (sList.isNotEmpty()) {
                        val inkLayer = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
                        try {
                            val inkCvs = Canvas(inkLayer)
                            for (rec in sList) InkCanvasView.drawStrokeRecord(inkCvs, rec)
                            cvs.drawBitmap(inkLayer, 0f, 0f, null)
                        } finally {
                            inkLayer.recycle()
                        }
                    }
                    val tList = allTexts[i].orEmpty()
                    if (tList.isNotEmpty()) {
                        InkCanvasView.drawTextStickers(cvs, w, tList, dm, -1L)
                    }
                    pdfDoc.finishPage(pdfPage)
                }

                val res = writeExportFile(fileName, "application/pdf") { pdfDoc.writeTo(it) }
                runOnUiThread {
                    if (shareAfter) launchShareSheet(res.uri, "application/pdf", res.displayPath)
                    else {
                        showWhisper("Saved PDF → ${res.displayPath}")
                        Toast.makeText(this, "Saved to ${res.displayPath}", Toast.LENGTH_LONG).show()
                    }
                }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("PDF failed: ${e.localizedMessage}") }
            } finally {
                pdfDoc.close()
            }
        }
    }

    private fun exportArabicTxt() {
        val allTexts = inkCanvas.getAllTextsSnapshot()
        val combined = buildString {
            for (p in allTexts.keys.sorted()) {
                val stickers = allTexts[p].orEmpty()
                if (stickers.isNotEmpty()) {
                    for (s in stickers) appendLine(s.text)
                    appendLine()
                }
            }
            val box = outputEditText.text.toString().trim()
            if (isBlank() && box.isNotEmpty()) append(box)
        }.trim()

        if (combined.isBlank()) {
            showWhisper("No Arabic text to export yet")
            return
        }
        val fileName = "${safeFilePrefix()}.txt"
        workerExecutor.execute {
            try {
                val res = writeExportFile(fileName, "text/plain") { it.write(combined.toByteArray(Charsets.UTF_8)) }
                runOnUiThread { showWhisper("Saved → ${res.displayPath}") }
            } catch (e: Exception) {
                runOnUiThread { showWhisper("Export failed: ${e.localizedMessage}") }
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

    override fun onDestroy() {
        super.onDestroy()
        studyTimer?.cancel()
        arabicRecognizer?.close()
        clearPdfBitmapCache()
        inkCanvas.releaseBitmaps()
        workerExecutor.execute { closePdfResources() }
        workerExecutor.shutdown()
    }
}

// ==================== CUSTOM REALISTIC ILLUSTRATED TOOL ICONS ====================

class ToolIconView(context: Context, private val kind: IconKind) : View(context) {

    enum class IconKind {
        PAGES, PEN, HIGHLIGHTER, ERASER, SHAPE, STAMP, ARABIC, PDF, SLIDE
    }

    private var accentColor = Color.parseColor("#3D1E32")
    private var writingSubKind = InkCanvasView.ToolMode.PEN
    private var isSelectedTool = false
    private var autoDotOn = true
    private var badgeText = "★"

    private val density = resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val path = Path()
    private val bgRect = RectF()

    fun setAccentColor(col: Int) { accentColor = col; invalidate() }
    fun setWritingSubKind(mode: InkCanvasView.ToolMode) { writingSubKind = mode; invalidate() }
    fun setSelectedState(sel: Boolean) { isSelectedTool = sel; invalidate() }
    fun setAutoDot(on: Boolean) { autoDotOn = on; invalidate() }
    fun setBadgeText(txt: String) { badgeText = txt; invalidate() }

    override fun onDraw(canvas: Canvas) {
        val w = width.toFloat()
        val h = height.toFloat()
        val lift = if (isSelectedTool) -2.5f * density else 0f

        // Soft glowing Jnotes-style pill background when selected
        bgRect.set(2f * density, 2f * density, w - 2f * density, h - 2f * density)
        if (isSelectedTool) {
            p.style = Paint.Style.FILL
            p.color = Color.parseColor("#FFE4EE")
            canvas.drawRoundRect(bgRect, 12f * density, 12f * density, p)
            p.style = Paint.Style.STROKE
            p.strokeWidth = 1.6f * density
            p.color = Color.parseColor("#F06292")
            canvas.drawRoundRect(bgRect, 12f * density, 12f * density, p)
        }

        canvas.save()
        canvas.translate(w / 2f, h / 2f + lift)

        when (kind) {
            IconKind.PEN -> drawWritingTool(canvas)
            IconKind.HIGHLIGHTER -> drawHighlighter(canvas)
            IconKind.ERASER -> drawEraser(canvas)
            IconKind.SHAPE -> drawShapes(canvas)
            IconKind.STAMP -> drawStamp(canvas)
            IconKind.ARABIC -> drawArabicBadge(canvas)
            IconKind.PDF -> drawPdfBadge(canvas)
            IconKind.PAGES -> drawPagesIcon(canvas)
            IconKind.SLIDE -> drawSlideIcon(canvas)
        }

        canvas.restore()
    }

    private fun drawWritingTool(canvas: Canvas) {
        val d = density
        canvas.save()
        canvas.rotate(32f)

        when (writingSubKind) {
            InkCanvasView.ToolMode.PENCIL -> {
                // Classic yellow wooden pencil with pink eraser & silver ferrule
                p.style = Paint.Style.FILL
                // Pink eraser cap
                p.color = Color.parseColor("#F48FB1")
                canvas.drawRoundRect(-4.5f * d, -15f * d, 4.5f * d, -9f * d, 2.5f * d, 2.5f * d, p)
                // Silver metal band
                p.color = Color.parseColor("#CFD8DC")
                canvas.drawRect(-4.5f * d, -10.5f * d, 4.5f * d, -7f * d, p)
                // Warm butter yellow pencil body with subtle gradient
                p.shader = LinearGradient(-4.5f * d, 0f, 4.5f * d, 0f,
                    intArrayOf(Color.parseColor("#F9A825"), Color.parseColor("#FFE082"), Color.parseColor("#FBC02D")),
                    null, Shader.TileMode.CLAMP)
                canvas.drawRect(-4.5f * d, -7f * d, 4.5f * d, 7.5f * d, p)
                p.shader = null
                // Sharpened wood cone
                p.color = Color.parseColor("#F5CBA7")
                path.reset()
                path.moveTo(-4.5f * d, 7.5f * d)
                path.lineTo(4.5f * d, 7.5f * d)
                path.lineTo(0f, 15.5f * d)
                path.close()
                canvas.drawPath(path, p)
                // Colored graphite tip
                p.color = accentColor
                path.reset()
                path.moveTo(-1.8f * d, 12.2f * d)
                path.lineTo(1.8f * d, 12.2f * d)
                path.lineTo(0f, 15.8f * d)
                path.close()
                canvas.drawPath(path, p)
            }

            InkCanvasView.ToolMode.FOUNTAIN -> {
                // Sleek rose-gold barrel + gold calligraphy nib
                p.style = Paint.Style.FILL
                p.shader = LinearGradient(-4.8f * d, 0f, 4.8f * d, 0f,
                    intArrayOf(Color.parseColor("#AD1457"), Color.parseColor("#F48FB1"), Color.parseColor("#C2185B")),
                    null, Shader.TileMode.CLAMP)
                canvas.drawRoundRect(-4.5f * d, -15f * d, 4.5f * d, 2.5f * d, 3.5f * d, 3.5f * d, p)
                p.shader = null
                // Gold grip ring
                p.color = Color.parseColor("#FFD54F")
                canvas.drawRect(-4.8f * d, 1.5f * d, 4.8f * d, 4f * d, p)
                // Nib
                p.color = Color.parseColor("#FFE082")
                path.reset()
                path.moveTo(-4f * d, 4f * d)
                path.lineTo(4f * d, 4f * d)
                path.lineTo(0.8f * d, 15.5f * d)
                path.lineTo(-0.8f * d, 15.5f * d)
                path.close()
                canvas.drawPath(path, p)
                // Nib ink slit + tip dot
                p.style = Paint.Style.STROKE
                p.strokeWidth = 1.2f * d
                p.color = accentColor
                canvas.drawLine(0f, 8.5f * d, 0f, 15.2f * d, p)
                p.style = Paint.Style.FILL
                canvas.drawCircle(0f, 8.2f * d, 1.3f * d, p)
            }

            else -> {
                // Glossy Jnotes-style gel/ballpoint pen (+ halo for Glow)
                if (writingSubKind == InkCanvasView.ToolMode.GLOW) {
                    p.style = Paint.Style.FILL
                    p.color = Color.argb(95, Color.red(accentColor), Color.green(accentColor), Color.blue(accentColor))
                    canvas.drawCircle(0f, 13.5f * d, 6.2f * d, p)
                }
                // Cream glossy barrel
                p.style = Paint.Style.FILL
                p.shader = LinearGradient(-4.8f * d, 0f, 4.8f * d, 0f,
                    intArrayOf(Color.parseColor("#FCE4EC"), Color.WHITE, Color.parseColor("#F8BBD0")),
                    null, Shader.TileMode.CLAMP)
                canvas.drawRoundRect(-4.5f * d, -15f * d, 4.5f * d, 6f * d, 3.5f * d, 3.5f * d, p)
                p.shader = null
                // Color band showing active ink color
                p.color = accentColor
                canvas.drawRect(-4.5f * d, -9f * d, 4.5f * d, -3.5f * d, p)
                // Outline for crispness
                p.style = Paint.Style.STROKE
                p.strokeWidth = 0.8f * d
                p.color = Color.parseColor("#C79AB0")
                canvas.drawRoundRect(-4.5f * d, -15f * d, 4.5f * d, 6f * d, 3.5f * d, 3.5f * d, p)
                // Tapered metallic tip cone
                p.style = Paint.Style.FILL
                p.color = Color.parseColor("#CFD8DC")
                path.reset()
                path.moveTo(-4.4f * d, 6f * d)
                path.lineTo(4.4f * d, 6f * d)
                path.lineTo(1.1f * d, 13.2f * d)
                path.lineTo(-1.1f * d, 13.2f * d)
                path.close()
                canvas.drawPath(path, p)
                // Colored nib dot
                p.color = accentColor
                canvas.drawCircle(0f, 14.3f * d, 1.8f * d, p)
                // Little dashes if Dashed mode
                if (writingSubKind == InkCanvasView.ToolMode.DASHED) {
                    p.color = accentColor
                    canvas.drawLine(-4f * d, 15.8f * d, -1f * d, 15.8f * d, p)
                    canvas.drawLine(1.5f * d, 15.8f * d, 4.5f * d, 15.8f * d, p)
                }
            }
        }
        canvas.restore()
    }

    private fun drawHighlighter(canvas: Canvas) {
        val d = density
        canvas.save()
        canvas.rotate(30f)
        // Soft body with translucent tint gradient
        p.style = Paint.Style.FILL
        p.shader = LinearGradient(-6.2f * d, 0f, 6.2f * d, 0f,
            intArrayOf(accentColor, Color.WHITE, accentColor),
            null, Shader.TileMode.CLAMP)
        canvas.drawRoundRect(-6.2f * d, -14f * d, 6.2f * d, 5.5f * d, 3f * d, 3f * d, p)
        p.shader = null
        // Subtle body rim
        p.style = Paint.Style.STROKE
        p.strokeWidth = 0.9f * d
        p.color = Color.argb(120, 90, 50, 70)
        canvas.drawRoundRect(-6.2f * d, -14f * d, 6.2f * d, 5.5f * d, 3f * d, 3f * d, p)
        // White collar
        p.style = Paint.Style.FILL
        p.color = Color.WHITE
        canvas.drawRect(-5.5f * d, 5.5f * d, 5.5f * d, 8.2f * d, p)
        // Iconic wide angled chisel tip
        p.color = accentColor
        path.reset()
        path.moveTo(-4.2f * d, 8.2f * d)
        path.lineTo(4.2f * d, 8.2f * d)
        path.lineTo(4.2f * d, 12.2f * d)
        path.lineTo(-4.2f * d, 15.4f * d)
        path.close()
        canvas.drawPath(path, p)
        canvas.restore()
    }

    private fun drawEraser(canvas: Canvas) {
        val d = density
        canvas.save()
        canvas.rotate(-22f)
        // Soft contact shadow
        p.style = Paint.Style.FILL
        p.color = Color.argb(35, 100, 40, 65)
        canvas.drawRoundRect(-10f * d, -6f * d, 11f * d, 8f * d, 3.5f * d, 3.5f * d, p)
        // Pastel blush rubber block
        p.color = Color.parseColor("#FFADC6")
        canvas.drawRoundRect(-10.5f * d, -7.5f * d, 10.5f * d, 6.5f * d, 3.5f * d, 3.5f * d, p)
        // Crisp white paper sleeve on back half
        p.color = Color.WHITE
        canvas.drawRoundRect(0f, -7.5f * d, 10.5f * d, 6.5f * d, 2.5f * d, 2.5f * d, p)
        p.color = Color.parseColor("#E91E63")
        canvas.drawRect(0f, -7.5f * d, 2.2f * d, 6.5f * d, p)
        // Crisp outline
        p.style = Paint.Style.STROKE
        p.strokeWidth = 1f * d
        p.color = Color.parseColor("#B5748D")
        canvas.drawRoundRect(-10.5f * d, -7.5f * d, 10.5f * d, 6.5f * d, 3.5f * d, 3.5f * d, p)
        canvas.restore()
    }

    private fun drawShapes(canvas: Canvas) {
        val d = density
        p.style = Paint.Style.FILL
        p.color = Color.parseColor("#F8BBD0")
        canvas.drawCircle(-4.5f * d, -4f * d, 6.5f * d, p)
        p.style = Paint.Style.STROKE
        p.strokeWidth = 1.4f * d
        p.color = Color.parseColor("#D81B60")
        canvas.drawCircle(-4.5f * d, -4f * d, 6.5f * d, p)

        p.style = Paint.Style.FILL
        p.color = Color.parseColor("#FFF9FB")
        canvas.drawRoundRect(0f, -1f * d, 11f * d, 10f * d, 2f * d, 2f * d, p)
        p.style = Paint.Style.STROKE
        p.color = accentColor
        canvas.drawRoundRect(0f, -1f * d, 11f * d, 10f * d, 2f * d, 2f * d, p)
    }

    private fun drawStamp(canvas: Canvas) {
        val d = density
        p.style = Paint.Style.FILL
        p.color = Color.parseColor("#FFF0F6")
        canvas.drawCircle(0f, 0f, 12f * d, p)
        p.color = accentColor
        p.textSize = 16f * d
        p.textAlign = Paint.Align.CENTER
        val offset = (p.descent() + p.ascent()) / 2f
        canvas.drawText(badgeText, 0f, -offset, p)
    }

    private fun drawArabicBadge(canvas: Canvas) {
        val d = density
        p.style = Paint.Style.FILL
        p.color = Color.parseColor("#542740")
        p.textSize = 18f * d
        p.textAlign = Paint.Align.CENTER
        p.typeface = Typeface.create("serif", Typeface.BOLD)
        val offset = (p.descent() + p.ascent()) / 2f
        canvas.drawText("ع", -1f * d, -offset - 1f * d, p)
        p.typeface = Typeface.DEFAULT
        // Glowing status dot (green when Auto-Arabic ON)
        p.color = if (autoDotOn) Color.parseColor("#43A047") else Color.parseColor("#BDBDBD")
        canvas.drawCircle(9.5f * d, -9.5f * d, 4f * d, p)
        p.style = Paint.Style.STROKE
        p.strokeWidth = 1.2f * d
        p.color = Color.WHITE
        canvas.drawCircle(9.5f * d, -9.5f * d, 4f * d, p)
    }

    private fun drawPdfBadge(canvas: Canvas) {
        val d = density
        p.style = Paint.Style.FILL
        p.color = Color.WHITE
        canvas.drawRoundRect(-9f * d, -12f * d, 9f * d, 12f * d, 2.5f * d, 2.5f * d, p)
        p.style = Paint.Style.STROKE
        p.strokeWidth = 1.1f * d
        p.color = Color.parseColor("#C2185B")
        canvas.drawRoundRect(-9f * d, -12f * d, 9f * d, 12f * d, 2.5f * d, 2.5f * d, p)
        // Little rose ribbon banner
        p.style = Paint.Style.FILL
        p.color = Color.parseColor("#E91E63")
        canvas.drawRoundRect(-10f * d, -2f * d, 10f * d, 7.5f * d, 2f * d, 2f * d, p)
        p.color = Color.WHITE
        p.textSize = 7.2f * d
        p.textAlign = Paint.Align.CENTER
        p.typeface = Typeface.DEFAULT_BOLD
        canvas.drawText("PDF", 0f, 5.2f * d, p)
    }

    private fun drawPagesIcon(canvas: Canvas) {
        val d = density
        p.style = Paint.Style.FILL
        p.color = Color.parseColor("#F8BBD0")
        canvas.drawRoundRect(-7f * d, -11f * d, 10f * d, 9f * d, 2.5f * d, 2.5f * d, p)
        p.color = Color.WHITE
        canvas.drawRoundRect(-10f * d, -8f * d, 7f * d, 12f * d, 2.5f * d, 2.5f * d, p)
        p.style = Paint.Style.STROKE
        p.strokeWidth = 1.1f * d
        p.color = Color.parseColor("#C2185B")
        canvas.drawRoundRect(-10f * d, -8f * d, 7f * d, 12f * d, 2.5f * d, 2.5f * d, p)
        canvas.drawLine(-6f * d, -2f * d, 3f * d, -2f * d, p)
        canvas.drawLine(-6f * d, 3f * d, 3f * d, 3f * d, p)
    }

    private fun drawSlideIcon(canvas: Canvas) {
        val d = density
        p.style = Paint.Style.STROKE
        p.strokeWidth = 2f * d
        p.strokeCap = Paint.Cap.ROUND
        p.color = Color.parseColor("#AD1457")
        // Up/down page slide double arrow
        canvas.drawLine(0f, -9f * d, 0f, 9f * d, p)
        canvas.drawLine(-4.5f * d, -4.5f * d, 0f, -9f * d, p)
        canvas.drawLine(4.5f * d, -4.5f * d, 0f, -9f * d, p)
        canvas.drawLine(-4.5f * d, 4.5f * d, 0f, 9f * d, p)
        canvas.drawLine(4.5f * d, 4.5f * d, 0f, 9f * d, p)
    }
}

// ==================== DEDICATED RIGHT-EDGE PAGE SLIDE ZONE ====================

class PageSlideRailView(context: Context) : View(context) {

    var onScrubFraction: ((Float) -> Unit)? = null
    var onStepPage: ((Int) -> Unit)? = null
    var onAddPage: (() -> Unit)? = null

    private var visiblePage = 0
    private var totalPages = 1
    private var fraction = 0f
    private var allowAdd = true

    private val d = resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val rect = RectF()

    private val btnSize = 32f * d

    fun updateState(visPage: Int, total: Int, frac: Float, canAdd: Boolean) {
        visiblePage = visPage
        totalPages = total.coerceAtLeast(1)
        fraction = frac.coerceIn(0f, 1f)
        allowAdd = canAdd
        invalidate()
    }

    private fun trackTop(): Float = btnSize + 4f * d
    private fun trackBottom(): Float = height - btnSize * (if (allowAdd) 2f else 1f) - 4f * d

    override fun onDraw(canvas: Canvas) {
        val w = width.toFloat()
        val h = height.toFloat()
        // Soft pastel slide-zone backdrop
        p.style = Paint.Style.FILL
        p.color = Color.parseColor("#FFF0F6")
        canvas.drawRect(0f, 0f, w, h, p)
        p.color = Color.parseColor("#F8BBD0")
        canvas.drawRect(0f, 0f, 1.2f * d, h, p)

        // Top ▲ button
        p.color = Color.parseColor("#AD1457")
        p.textSize = 11f * d
        p.textAlign = Paint.Align.CENTER
        canvas.drawText("▲", w / 2f, btnSize * 0.65f, p)

        // Bottom ▼ (+ optional + page button)
        val downY = if (allowAdd) h - btnSize * 1.35f else h - btnSize * 0.35f
        canvas.drawText("▼", w / 2f, downY, p)
        if (allowAdd) {
            p.color = Color.parseColor("#E91E63")
            p.textSize = 18f * d
            p.typeface = Typeface.DEFAULT_BOLD
            canvas.drawText("+", w / 2f, h - btnSize * 0.30f, p)
            p.typeface = Typeface.DEFAULT
        }

        // Slide Track
        val tTop = trackTop()
        val tBot = trackBottom()
        if (tBot - tTop < 40f * d) return

        p.color = Color.parseColor("#FAD4E4")
        rect.set(w / 2f - 3f * d, tTop, w / 2f + 3f * d, tBot)
        canvas.drawRoundRect(rect, 3f * d, 3f * d, p)

        // Mini dots representing pages (capped at 14)
        if (totalPages in 2..14) {
            p.color = Color.parseColor("#F06292")
            for (i in 0 until totalPages) {
                val py = tTop + (tBot - tTop) * (i.toFloat() / (totalPages - 1))
                canvas.drawCircle(w / 2f, py, 2.2f * d, p)
            }
        }

        // Draggable cute rose pill showing current page
        val thumbH = 42f * d
        val usable = (tBot - tTop - thumbH).coerceAtLeast(1f)
        val thumbTop = tTop + fraction * usable
        rect.set(4f * d, thumbTop, w - 4f * d, thumbTop + thumbH)
        p.color = Color.parseColor("#E91E63")
        canvas.drawRoundRect(rect, 11f * d, 11f * d, p)

        p.color = Color.WHITE
        p.textSize = 9.5f * d
        p.typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
        canvas.drawText("${visiblePage + 1}", w / 2f, thumbTop + 17f * d, p)
        p.textSize = 7.5f * d
        canvas.drawText("/$totalPages", w / 2f, thumbTop + 30f * d, p)
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        val y = event.y
        val h = height.toFloat()
        val tTop = trackTop()
        val tBot = trackBottom()

        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                if (y < btnSize) {
                    onStepPage?.invoke(-1)
                    return true
                }
                if (allowAdd && y > h - btnSize) {
                    onAddPage?.invoke()
                    return true
                }
                val downTop = if (allowAdd) h - btnSize * 2f else h - btnSize
                if (y > downTop) {
                    onStepPage?.invoke(1)
                    return true
                }
                scrubTo(y, tTop, tBot)
                return true
            }
            MotionEvent.ACTION_MOVE -> {
                scrubTo(y, tTop, tBot)
                return true
            }
        }
        return true
    }

    private fun scrubTo(y: Float, tTop: Float, tBot: Float) {
        val span = (tBot - tTop).coerceAtLeast(1f)
        val f = ((y - tTop) / span).coerceIn(0f, 1f)
        fraction = f
        onScrubFraction?.invoke(f)
        invalidate()
    }
}

// ==================== OPTIONAL DRAGGABLE READING RULER ====================

class ReadingRulerView(context: Context) : View(context) {

    private var dragStartRawY = 0f
    private var startTopMargin = 0
    private val d = resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)

    override fun onDraw(canvas: Canvas) {
        val w = width.toFloat()
        val h = height.toFloat()
        // Translucent pastel pink reading guide strip
        p.style = Paint.Style.FILL
        p.color = Color.argb(65, 240, 98, 146)
        canvas.drawRect(0f, 0f, w, h, p)
        // Top & bottom thin rose tracking lines
        p.color = Color.argb(190, 233, 30, 99)
        canvas.drawRect(0f, 0f, w, 2f * d, p)
        canvas.drawRect(0f, h - 2f * d, w, h, p)
        // Drag grip pill on right side
        p.color = Color.parseColor("#E91E63")
        canvas.drawRoundRect(w - 58f * d, h / 2f - 9f * d, w - 8f * d, h / 2f + 9f * d, 9f * d, 9f * d, p)
        p.color = Color.WHITE
        p.textSize = 9.5f * d
        p.textAlign = Paint.Align.CENTER
        canvas.drawText("⋮ Drag", w - 33f * d, h / 2f + 3.5f * d, p)
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        val lp = layoutParams as? FrameLayout.LayoutParams ?: return false
        val parentH = (parent as? View)?.height ?: return false
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                dragStartRawY = event.rawY
                startTopMargin = lp.topMargin
                return true
            }
            MotionEvent.ACTION_MOVE -> {
                val dy = (event.rawY - dragStartRawY).toInt()
                lp.topMargin = (startTopMargin + dy).coerceIn(0, (parentH - height).coerceAtLeast(0))
                layoutParams = lp
                return true
            }
        }
        return true
    }
}
