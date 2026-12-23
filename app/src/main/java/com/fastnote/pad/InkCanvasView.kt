package com.fastnote.pad

import android.content.Context
import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.DashPathEffect
import android.graphics.Paint
import android.graphics.Path
import android.graphics.PorterDuff
import android.graphics.PorterDuffXfermode
import android.graphics.RectF
import android.graphics.Typeface
import android.os.Handler
import android.os.Looper
import android.text.Layout
import android.text.StaticLayout
import android.text.TextDirectionHeuristics
import android.text.TextPaint
import android.util.DisplayMetrics
import android.util.TypedValue
import android.view.MotionEvent
import android.view.ScaleGestureDetector
import android.view.VelocityTracker
import android.view.View
import android.view.ViewConfiguration
import android.widget.OverScroller
import androidx.core.content.res.ResourcesCompat
import com.google.mlkit.vision.digitalink.recognition.Ink
import org.json.JSONArray
import org.json.JSONObject
import kotlin.math.abs
import kotlin.math.atan2
import kotlin.math.cos
import kotlin.math.hypot
import kotlin.math.max
import kotlin.math.min
import kotlin.math.sin
import kotlin.math.sqrt

class InkCanvasView(context: Context) : View(context) {

    enum class ToolMode {
        PEN, PENCIL, FOUNTAIN, GLOW, DASHED, HIGHLIGHTER, SHAPE, ERASER, STAMP, TEXT, READ_SCROLL
    }

    enum class ShapeType(val label: String) {
        LINE("Line"),
        ARROW("Arrow"),
        RECT("Rect"),
        OVAL("Circle"),
        TRIANGLE("Tri"),
        HEART("Heart"),
        STAR("Star")
    }

    enum class PaperStyle(val label: String) {
        PINK_LINED("Pink Lined"),
        DOTTED("Dotted"),
        GRID("Grid"),
        CREAM("Cream"),
        PLAIN("Plain")
    }

    enum class NeatLevel(val label: String, val passes: Int, val minDist: Float) {
        OFF("Raw", 0, 2.0f),
        SOFT("Soft", 1, 2.6f),
        NEAT("Neat", 2, 3.2f),
        SILK("Silk", 4, 4.0f)
    }

    data class FontStyleSpec(
        val label: String,
        val family: String,
        val isCustom: Boolean = false
    )

    data class StrokePoint(val x: Float, val y: Float, val t: Long)

    data class StrokeRecord(
        val id: Long,
        val mode: ToolMode,
        val color: Int,
        val width: Float,
        val points: List<StrokePoint>,
        val alpha: Int = 255,
        val stampText: String? = null,
        val shapeType: String? = null,
        val shapeFilled: Boolean = false
    )

    data class TextSticker(
        val id: Long,
        var text: String,
        var x: Float,
        var y: Float,
        var fontIndex: Int,
        var sizeSp: Float,
        var color: Int,
        var bold: Boolean,
        var italic: Boolean,
        var underline: Boolean,
        var align: Int // 0 = Right, 1 = Center, 2 = Left
    )

    data class InkBatch(
        val pageIndex: Int,
        val strokeIds: Set<Long>,
        val ink: Ink,
        val bounds: RectF
    )

    private sealed class HistoryAction {
        data class StrokeAdded(val page: Int, val stroke: StrokeRecord) : HistoryAction()
        data class StrokeErased(val page: Int, val stroke: StrokeRecord) : HistoryAction()
        data class StickerAdded(val page: Int, val sticker: TextSticker) : HistoryAction()
        data class ConvertedToText(
            val page: Int,
            val removedStrokes: List<StrokeRecord>,
            val addedSticker: TextSticker
        ) : HistoryAction()
    }

    // Callbacks
    var onAutoInkReady: ((InkBatch) -> Unit)? = null
    var onStickerSelected: ((pageIndex: Int, sticker: TextSticker) -> Unit)? = null
    var onViewportChanged: ((visiblePage: Int, totalPages: Int, scrollFraction: Float, zoom: Float) -> Unit)? = null
    var onCanvasInteractionStarted: (() -> Unit)? = null
    var pdfBitmapProvider: ((pageIndex: Int) -> Bitmap?)? = null
    var onRequestPdfPage: ((pageIndex: Int) -> Unit)? = null

    // Active Tool Settings
    private var currentMode: ToolMode = ToolMode.PEN
    private var lastWritingMode: ToolMode = ToolMode.PEN
    private var currentColor: Int = Color.parseColor("#3D1E32")
    private var currentPenWidth: Float = 5.5f
    private var currentHighlighterColor: Int = Color.parseColor("#FFE082")
    private var currentHighlighterWidth: Float = 30f
    private var currentHighlighterAlpha: Int = 100
    private var straightHighlighter: Boolean = false
    private var currentEraserWidth: Float = 34f
    private var strokeEraserEnabled: Boolean = true
    private var currentShapeType: ShapeType = ShapeType.RECT
    private var currentShapeFilled: Boolean = false
    private var currentShapeWidth: Float = 5f
    private var currentStamp: String = "★"
    private var currentStampSize: Float = 56f
    private var shapeSnapEnabled: Boolean = false
    private var autoArabicEnabled: Boolean = true
    private var autoConvertDelayMs: Long = 1200L
    private var stylusOnlyMode: Boolean = false
    private var neatLevel: NeatLevel = NeatLevel.NEAT
    private var paperStyle: PaperStyle = PaperStyle.PINK_LINED
    private var isPdfMode: Boolean = false

    // Vertical pages geometry (in unscaled document coordinates)
    private val density = resources.displayMetrics.density
    private val sideMargin = 10f * density
    private val topMargin = 12f * density
    private val pageGap = 20f * density
    private var pageAspectRatio = 1.32f
    private var pageWidthPx = 720
    private var pageHeightPx = 950
    private var pageCount = 1

    // Zoom + Pan + Vertical Scroll physics
    private var zoomScale = 1.0f
    private val minZoom = 1.0f
    private val maxZoom = 3.5f
    private var scrollXPos = 0f
    private var scrollYPos = 0f
    private var lastReportedPage = -1
    private var lastReportedZoom = -1f
    private var lastReportedFraction = -1f

    private val overScroller = OverScroller(context)
    private var velocityTracker: VelocityTracker? = null
    private val minFlingVelocity = ViewConfiguration.get(context).scaledMinimumFlingVelocity
    private val maxFlingVelocity = ViewConfiguration.get(context).scaledMaximumFlingVelocity
    private val touchSlop = ViewConfiguration.get(context).scaledTouchSlop

    private var isMultiTouchGesture = false
    private var isScrollingGesture = false
    private var scrollTouchDownX = 0f
    private var scrollTouchDownY = 0f
    private var lastScrollTouchX = 0f
    private var lastScrollTouchY = 0f
    private var scrollMoved = false
    private var lastFocusX = 0f
    private var lastFocusY = 0f

    private val scaleDetector = ScaleGestureDetector(
        context,
        object : ScaleGestureDetector.SimpleOnScaleGestureListener() {
            override fun onScaleBegin(detector: ScaleGestureDetector): Boolean {
                abortActiveDrawing()
                dragStickerId = -1L
                overScroller.forceFinished(true)
                isMultiTouchGesture = true
                lastFocusX = detector.focusX
                lastFocusY = detector.focusY
                return true
            }

            override fun onScale(detector: ScaleGestureDetector): Boolean {
                val oldZoom = zoomScale
                val fx = detector.focusX
                val fy = detector.focusY
                val newZoom = (oldZoom * detector.scaleFactor).coerceIn(minZoom, maxZoom)
                val docX = (fx + scrollXPos) / oldZoom
                val docY = (fy + scrollYPos) / oldZoom
                zoomScale = newZoom

                val dx = lastFocusX - fx
                val dy = lastFocusY - fy
                scrollXPos = (docX * newZoom - fx + dx).coerceIn(0f, maxScrollX())
                scrollYPos = (docY * newZoom - fy + dy).coerceIn(0f, maxScrollY())

                lastFocusX = fx
                lastFocusY = fy
                notifyViewportIfNeeded(force = false)
                invalidate()
                return true
            }
        }
    )

    // Multi-page data & undo history
    private var idCounter = 1L
    private val pageStrokes = mutableMapOf<Int, MutableList<StrokeRecord>>()
    private val pageTexts = mutableMapOf<Int, MutableList<TextSticker>>()
    private val undoStack = mutableListOf<HistoryAction>()
    private val redoStack = mutableListOf<HistoryAction>()

    // Selected / dragged sticker
    private var selectedStickerPage = -1
    private var selectedStickerId = -1L
    private var dragStickerPage = -1
    private var dragStickerId = -1L
    private var dragOffsetX = 0f
    private var dragOffsetY = 0f

    // Compact LRU bitmap caches
    private var paperTileBitmap: Bitmap? = null
    private val pageInkCache = LinkedHashMap<Int, Bitmap>(4, 0.75f, true)

    // Auto-Arabic pause timer
    private val mainHandler = Handler(Looper.getMainLooper())
    private var pendingAutoPage = -1
    private val pendingAutoStrokeIds = linkedSetOf<Long>()
    private val autoConvertRunnable = Runnable { flushPendingAutoInk() }

    // Pre-allocated drawing objects
    private var activeStrokePage = -1
    private val activePoints = mutableListOf<StrokePoint>()
    private val activePath = Path()
    private var activeStartX = 0f
    private var activeStartY = 0f
    private var activeCurrX = 0f
    private var activeCurrY = 0f
    private var lastLocalX = 0f
    private var lastLocalY = 0f
    private var fountainLastW = 5.5f
    private var fountainLastX = 0f
    private var fountainLastY = 0f
    private val erasedIdsThisGesture = mutableSetOf<Long>()

    private val deskBgColor = Color.parseColor("#FCE4EC")
    private val fastBitmapPaint = Paint().apply {
        isFilterBitmap = false
        isDither = false
    }
    private val filteredBitmapPaint = Paint().apply {
        isFilterBitmap = true
        isDither = false
    }
    private val pageShadowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#F1BCD0")
        style = Paint.Style.FILL
    }
    private val pageWhitePaint = Paint().apply {
        color = Color.WHITE
        style = Paint.Style.FILL
    }
    private val pageBadgeBgPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.argb(215, 255, 226, 238)
        style = Paint.Style.FILL
    }
    private val pageBadgeTextPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#880E4F")
        textSize = 10.5f * density
        textAlign = Paint.Align.CENTER
        typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
    }
    private val loadingTextPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#AD6B87")
        textSize = 14f * density
        textAlign = Paint.Align.CENTER
    }
    private val liveStrokePaint = Paint().apply {
        style = Paint.Style.STROKE
        strokeJoin = Paint.Join.ROUND
        strokeCap = Paint.Cap.ROUND
        isAntiAlias = true
    }
    private val liveGlowPaint = Paint().apply {
        style = Paint.Style.STROKE
        strokeJoin = Paint.Join.ROUND
        strokeCap = Paint.Cap.ROUND
        isAntiAlias = true
    }
    private val liveFountainPaint = Paint().apply {
        style = Paint.Style.STROKE
        strokeJoin = Paint.Join.ROUND
        strokeCap = Paint.Cap.ROUND
        isAntiAlias = true
    }
    private val eraseLivePaint = Paint().apply {
        color = Color.TRANSPARENT
        style = Paint.Style.STROKE
        strokeJoin = Paint.Join.ROUND
        strokeCap = Paint.Cap.ROUND
        isAntiAlias = true
        xfermode = PorterDuffXfermode(PorterDuff.Mode.CLEAR)
    }
    private val selectionBorderPaint = Paint().apply {
        color = Color.parseColor("#E91E63")
        style = Paint.Style.STROKE
        strokeWidth = 2.2f * density
        isAntiAlias = true
        pathEffect = DashPathEffect(floatArrayOf(12f, 8f), 0f)
    }
    private val dashEffectCache = mutableMapOf<Int, DashPathEffect>()

    private fun nextId(): Long = idCounter++

    init {
        initCustomFonts(context)
    }

    // ==================== PUBLIC SETTINGS ====================

    fun setMode(mode: ToolMode) {
        currentMode = mode
        if (isBeautifyEligible(mode)) {
            lastWritingMode = mode
        }
        if (mode != ToolMode.TEXT) {
            dragStickerId = -1L
        }
        invalidate()
    }

    fun getMode(): ToolMode = currentMode

    fun getLastWritingMode(): ToolMode = lastWritingMode

    fun setInkColor(color: Int) {
        currentColor = color
    }

    fun getInkColor(): Int = currentColor

    fun setPenWidth(width: Float) {
        currentPenWidth = width.coerceIn(2f, 28f)
    }

    fun getPenWidth(): Float = currentPenWidth

    fun setHighlighterColor(color: Int) {
        currentHighlighterColor = color
    }

    fun getHighlighterColor(): Int = currentHighlighterColor

    fun setHighlighterWidth(width: Float) {
        currentHighlighterWidth = width.coerceIn(14f, 64f)
    }

    fun getHighlighterWidth(): Float = currentHighlighterWidth

    fun setHighlighterAlpha(alpha: Int) {
        currentHighlighterAlpha = alpha.coerceIn(45, 180)
    }

    fun getHighlighterAlpha(): Int = currentHighlighterAlpha

    fun setStraightHighlighter(enabled: Boolean) {
        straightHighlighter = enabled
    }

    fun isStraightHighlighter(): Boolean = straightHighlighter

    fun setEraserWidth(width: Float) {
        currentEraserWidth = width.coerceIn(12f, 72f)
    }

    fun getEraserWidth(): Float = currentEraserWidth

    fun setStrokeEraser(enabled: Boolean) {
        strokeEraserEnabled = enabled
    }

    fun isStrokeEraser(): Boolean = strokeEraserEnabled

    fun setShapeType(type: ShapeType) {
        currentShapeType = type
    }

    fun getShapeType(): ShapeType = currentShapeType

    fun setShapeFilled(filled: Boolean) {
        currentShapeFilled = filled
    }

    fun isShapeFilled(): Boolean = currentShapeFilled

    fun setShapeWidth(width: Float) {
        currentShapeWidth = width.coerceIn(2f, 20f)
    }

    fun getShapeWidth(): Float = currentShapeWidth

    fun setStamp(symbol: String) {
        currentStamp = symbol
    }

    fun getStamp(): String = currentStamp

    fun setStampSize(size: Float) {
        currentStampSize = size.coerceIn(26f, 110f)
    }

    fun getStampSize(): Float = currentStampSize

    fun setShapeSnap(enabled: Boolean) {
        shapeSnapEnabled = enabled
    }

    fun isShapeSnap(): Boolean = shapeSnapEnabled

    fun setAutoArabic(enabled: Boolean) {
        autoArabicEnabled = enabled
        if (!enabled) cancelPendingAutoInk()
    }

    fun isAutoArabic(): Boolean = autoArabicEnabled

    fun setAutoConvertDelay(ms: Long) {
        autoConvertDelayMs = ms.coerceIn(600L, 2500L)
    }

    fun getAutoConvertDelay(): Long = autoConvertDelayMs

    fun setStylusOnlyMode(enabled: Boolean) {
        stylusOnlyMode = enabled
    }

    fun isStylusOnlyMode(): Boolean = stylusOnlyMode

    fun setNeatLevel(level: NeatLevel) {
        neatLevel = level
    }

    fun getNeatLevel(): NeatLevel = neatLevel

    fun setPaperStyle(style: PaperStyle) {
        paperStyle = style
        rebuildPaperTile()
        invalidate()
    }

    fun getPaperStyle(): PaperStyle = paperStyle

    fun getPageCount(): Int = pageCount

    fun getPageWidthPx(): Int = pageWidthPx

    fun getPageHeightPx(): Int = pageHeightPx

    fun getZoomScale(): Float = zoomScale

    fun hasAnyContent(): Boolean =
        pageStrokes.values.any { it.isNotEmpty() } || pageTexts.values.any { it.isNotEmpty() }

    // ==================== ZOOM & PAGE SLIDE API ====================

    fun setZoomCentered(targetZoom: Float) {
        val oldZoom = zoomScale
        val newZoom = targetZoom.coerceIn(minZoom, maxZoom)
        if (abs(newZoom - oldZoom) < 0.01f) return
        val cx = width / 2f
        val cy = height / 2f
        val docX = (cx + scrollXPos) / oldZoom
        val docY = (cy + scrollYPos) / oldZoom
        zoomScale = newZoom
        scrollXPos = (docX * newZoom - cx).coerceIn(0f, maxScrollX())
        scrollYPos = (docY * newZoom - cy).coerceIn(0f, maxScrollY())
        notifyViewportIfNeeded(force = true)
        invalidate()
    }

    fun resetZoom() {
        overScroller.forceFinished(true)
        val docCenterY = (scrollYPos + height * 0.45f) / zoomScale
        zoomScale = 1.0f
        scrollXPos = 0f
        scrollYPos = (docCenterY - height * 0.45f).coerceIn(0f, maxScrollY())
        notifyViewportIfNeeded(force = true)
        invalidate()
    }

    fun setScrollFraction(fraction: Float) {
        overScroller.forceFinished(true)
        scrollYPos = fraction.coerceIn(0f, 1f) * maxScrollY()
        notifyViewportIfNeeded(force = true)
        invalidate()
    }

    fun getCurrentVisiblePage(): Int {
        val centerDocY = (scrollYPos + height * 0.45f) / zoomScale
        val stride = pageStride()
        if (stride <= 0f) return 0
        return ((centerDocY - topMargin) / stride).toInt().coerceIn(0, pageCount - 1)
    }

    fun setDocumentPages(count: Int, pdfMode: Boolean, aspectRatio: Float = 1.32f) {
        cancelPendingAutoInk()
        isPdfMode = pdfMode
        pageCount = count.coerceAtLeast(1)
        pageAspectRatio = aspectRatio.coerceIn(0.75f, 1.85f)
        pageStrokes.clear()
        pageTexts.clear()
        undoStack.clear()
        redoStack.clear()
        selectedStickerPage = -1
        selectedStickerId = -1L
        zoomScale = 1.0f
        scrollXPos = 0f
        scrollYPos = 0f
        overScroller.forceFinished(true)
        clearInkCache()
        recalcPageGeometry()
        notifyViewportIfNeeded(force = true)
        invalidate()
    }

    fun addBlankPage(): Int {
        if (isPdfMode) return pageCount
        pageCount += 1
        scrollToPage(pageCount - 1)
        notifyViewportIfNeeded(force = true)
        invalidate()
        return pageCount
    }

    fun deletePage(index: Int): Boolean {
        if (isPdfMode || pageCount <= 1 || index !in 0 until pageCount) return false
        cancelPendingAutoInk()
        val newStrokes = mutableMapOf<Int, MutableList<StrokeRecord>>()
        val newTexts = mutableMapOf<Int, MutableList<TextSticker>>()
        for (i in 0 until pageCount) {
            if (i == index) continue
            val dest = if (i < index) i else i - 1
            pageStrokes[i]?.let { newStrokes[dest] = it }
            pageTexts[i]?.let { newTexts[dest] = it }
        }
        pageStrokes.clear()
        pageStrokes.putAll(newStrokes)
        pageTexts.clear()
        pageTexts.putAll(newTexts)
        pageCount -= 1
        undoStack.clear()
        redoStack.clear()
        clearInkCache()
        selectedStickerPage = -1
        selectedStickerId = -1L
        scrollYPos = scrollYPos.coerceIn(0f, maxScrollY())
        notifyViewportIfNeeded(force = true)
        invalidate()
        return true
    }

    fun scrollToPage(pageIndex: Int) {
        val target = pageIndex.coerceIn(0, pageCount - 1)
        overScroller.forceFinished(true)
        scrollYPos = ((pageTopDoc(target) - topMargin) * zoomScale).coerceIn(0f, maxScrollY())
        notifyViewportIfNeeded(force = true)
        invalidate()
    }

    // ==================== AUTO-ARABIC & MANUAL INK EXPORT ====================

    fun exportCurrentPageInk(): InkBatch? {
        val pageIdx = getCurrentVisiblePage()
        val list = pageStrokes[pageIdx].orEmpty()
            .filter { isBeautifyEligible(it.mode) && it.points.isNotEmpty() }
        if (list.isEmpty()) return null
        return buildInkBatch(pageIdx, list)
    }

    private fun scheduleAutoConvert(pageIdx: Int, strokeId: Long) {
        if (!autoArabicEnabled) return
        if (pendingAutoPage != -1 && pendingAutoPage != pageIdx && pendingAutoStrokeIds.isNotEmpty()) {
            flushPendingAutoInk()
        }
        pendingAutoPage = pageIdx
        pendingAutoStrokeIds.add(strokeId)
        mainHandler.removeCallbacks(autoConvertRunnable)
        mainHandler.postDelayed(autoConvertRunnable, autoConvertDelayMs)
    }

    private fun cancelPendingAutoInk() {
        mainHandler.removeCallbacks(autoConvertRunnable)
        pendingAutoStrokeIds.clear()
        pendingAutoPage = -1
    }

    private fun flushPendingAutoInk() {
        mainHandler.removeCallbacks(autoConvertRunnable)
        val pageIdx = pendingAutoPage
        if (pageIdx < 0 || pendingAutoStrokeIds.isEmpty()) {
            pendingAutoStrokeIds.clear()
            pendingAutoPage = -1
            return
        }
        val batchIds = pendingAutoStrokeIds.toSet()
        pendingAutoStrokeIds.clear()
        pendingAutoPage = -1

        val matched = pageStrokes[pageIdx].orEmpty().filter { it.id in batchIds && it.points.isNotEmpty() }
        if (matched.isEmpty()) return
        val batch = buildInkBatch(pageIdx, matched) ?: return
        onAutoInkReady?.invoke(batch)
    }

    private fun buildInkBatch(pageIdx: Int, records: List<StrokeRecord>): InkBatch? {
        val builder = Ink.builder()
        var minX = Float.MAX_VALUE
        var minY = Float.MAX_VALUE
        var maxX = Float.MIN_VALUE
        var maxY = Float.MIN_VALUE
        val ids = HashSet<Long>(records.size)
        var hasPoints = false

        for (rec in records) {
            if (rec.points.isEmpty()) continue
            val sb = Ink.Stroke.builder()
            for (p in rec.points) {
                sb.addPoint(Ink.Point.create(p.x, p.y, p.t))
                if (p.x < minX) minX = p.x
                if (p.x > maxX) maxX = p.x
                if (p.y < minY) minY = p.y
                if (p.y > maxY) maxY = p.y
                hasPoints = true
            }
            builder.addStroke(sb.build())
            ids.add(rec.id)
        }
        if (!hasPoints) return null
        return InkBatch(pageIdx, ids, builder.build(), RectF(minX, minY, maxX, maxY))
    }

    fun replaceStrokesWithText(
        pageIndex: Int,
        strokeIds: Set<Long>,
        text: String,
        bounds: RectF,
        fontIndex: Int,
        sizeSp: Float,
        color: Int,
        bold: Boolean,
        italic: Boolean,
        underline: Boolean,
        align: Int
    ): TextSticker? {
        val list = pageStrokes[pageIndex] ?: return null
        val removed = list.filter { it.id in strokeIds }
        if (removed.isEmpty()) return null
        list.removeAll { it.id in strokeIds }
        invalidatePageInkBitmap(pageIndex)

        val tempSticker = TextSticker(
            id = nextId(),
            text = text,
            x = 20f,
            y = 20f,
            fontIndex = fontIndex,
            sizeSp = sizeSp,
            color = color,
            bold = bold,
            italic = italic,
            underline = underline,
            align = align
        )
        val layout = buildTextLayout(tempSticker, pageWidthPx, resources.displayMetrics)
        val isRtl = containsArabic(text)
        val maxLeft = (pageWidthPx - layout.width - 18f).coerceAtLeast(18f)
        tempSticker.x = if (isRtl) {
            (bounds.right - layout.width).coerceIn(18f, maxLeft)
        } else {
            bounds.left.coerceIn(18f, maxLeft)
        }
        val maxTop = (pageHeightPx - layout.height - 18f).coerceAtLeast(18f)
        tempSticker.y = bounds.top.coerceIn(18f, maxTop)

        pageTexts.getOrPut(pageIndex) { mutableListOf() }.add(tempSticker)
        selectedStickerPage = pageIndex
        selectedStickerId = tempSticker.id

        undoStack.add(HistoryAction.ConvertedToText(pageIndex, removed, tempSticker.copy()))
        redoStack.clear()
        invalidate()
        return tempSticker
    }

    // ==================== TEXT STICKER CONTROLS ====================

    fun addTextStickerOnVisiblePage(
        text: String,
        fontIndex: Int,
        sizeSp: Float,
        color: Int,
        bold: Boolean,
        italic: Boolean,
        underline: Boolean,
        align: Int
    ): TextSticker {
        val pageIdx = getCurrentVisiblePage()
        val existingCount = pageTexts[pageIdx]?.size ?: 0
        val sticker = TextSticker(
            id = nextId(),
            text = text,
            x = 24f,
            y = 48f,
            fontIndex = fontIndex,
            sizeSp = sizeSp,
            color = color,
            bold = bold,
            italic = italic,
            underline = underline,
            align = align
        )
        val layout = buildTextLayout(sticker, pageWidthPx, resources.displayMetrics)
        val maxLeft = (pageWidthPx - layout.width - 20f).coerceAtLeast(20f)
        sticker.x = when (align) {
            1 -> ((pageWidthPx - layout.width) / 2f).coerceIn(20f, maxLeft)
            2 -> 24f
            else -> if (containsArabic(text)) maxLeft else 24f
        }
        val visibleTopDoc = scrollYPos / zoomScale
        val visibleTopLocal = (visibleTopDoc - pageTopDoc(pageIdx) + 70f)
            .coerceIn(36f, (pageHeightPx - 120f).coerceAtLeast(36f))
        sticker.y = (visibleTopLocal + (existingCount % 4) * 44f)
            .coerceAtMost((pageHeightPx - layout.height - 20f).coerceAtLeast(24f))

        pageTexts.getOrPut(pageIdx) { mutableListOf() }.add(sticker)
        selectedStickerPage = pageIdx
        selectedStickerId = sticker.id
        undoStack.add(HistoryAction.StickerAdded(pageIdx, sticker.copy()))
        redoStack.clear()
        invalidate()
        return sticker
    }

    private fun findSelectedOrLatestSticker(): Pair<Int, TextSticker>? {
        if (selectedStickerPage >= 0 && selectedStickerId >= 0L) {
            val found = pageTexts[selectedStickerPage]?.firstOrNull { it.id == selectedStickerId }
            if (found != null) return selectedStickerPage to found
        }
        val visPage = getCurrentVisiblePage()
        val lastOnVis = pageTexts[visPage]?.lastOrNull()
        if (lastOnVis != null) {
            selectedStickerPage = visPage
            selectedStickerId = lastOnVis.id
            return visPage to lastOnVis
        }
        return null
    }

    fun updateSelectedStickerStyle(
        fontIndex: Int,
        sizeSp: Float,
        color: Int,
        bold: Boolean,
        italic: Boolean,
        underline: Boolean,
        align: Int
    ): Boolean {
        val pair = findSelectedOrLatestSticker() ?: return false
        val s = pair.second
        val alignChanged = (s.align != align)
        s.fontIndex = fontIndex
        s.sizeSp = sizeSp
        s.color = color
        s.bold = bold
        s.italic = italic
        s.underline = underline
        s.align = align

        val layout = buildTextLayout(s, pageWidthPx, resources.displayMetrics)
        val maxLeft = (pageWidthPx - layout.width - 18f).coerceAtLeast(18f)
        if (alignChanged) {
            s.x = when (align) {
                1 -> ((pageWidthPx - layout.width) / 2f).coerceIn(18f, maxLeft)
                2 -> 24f
                else -> maxLeft
            }
        } else {
            s.x = s.x.coerceIn(14f, maxLeft)
        }
        invalidate()
        return true
    }

    fun updateSelectedStickerText(newText: String): Boolean {
        val pair = findSelectedOrLatestSticker() ?: return false
        pair.second.text = newText
        invalidate()
        return true
    }

    fun deleteSelectedSticker(): Boolean {
        val pair = findSelectedOrLatestSticker() ?: return false
        val list = pageTexts[pair.first] ?: return false
        val removed = list.removeAll { it.id == pair.second.id }
        if (removed) {
            val nextSel = list.lastOrNull()
            selectedStickerId = nextSel?.id ?: -1L
            if (nextSel == null) selectedStickerPage = -1
            invalidate()
        }
        return removed
    }

    // ==================== INK RESTYLING & UNDO / REDO ====================

    fun neatifyCurrentPage(): Int {
        val p = getCurrentVisiblePage()
        val list = pageStrokes[p] ?: return 0
        var count = 0
        for (i in list.indices) {
            val s = list[i]
            if (isBeautifyEligible(s.mode) && s.points.size >= 4) {
                list[i] = s.copy(points = smoothStrokePoints(s.points, 2))
                count++
            }
        }
        if (count > 0) {
            invalidatePageInkBitmap(p)
            invalidate()
        }
        return count
    }

    fun recolorCurrentPage(color: Int): Int {
        val p = getCurrentVisiblePage()
        val list = pageStrokes[p] ?: return 0
        var count = 0
        for (i in list.indices) {
            val s = list[i]
            if (s.mode != ToolMode.ERASER && s.mode != ToolMode.HIGHLIGHTER) {
                list[i] = s.copy(color = color)
                count++
            }
        }
        if (count > 0) {
            invalidatePageInkBitmap(p)
            invalidate()
        }
        return count
    }

    fun undo(): Boolean {
        if (undoStack.isEmpty()) return false
        cancelPendingAutoInk()
        val action = undoStack.removeAt(undoStack.lastIndex)
        redoStack.add(action)
        when (action) {
            is HistoryAction.StrokeAdded -> {
                pageStrokes[action.page]?.removeAll { it.id == action.stroke.id }
                invalidatePageInkBitmap(action.page)
            }
            is HistoryAction.StrokeErased -> {
                pageStrokes.getOrPut(action.page) { mutableListOf() }.add(action.stroke)
                invalidatePageInkBitmap(action.page)
            }
            is HistoryAction.StickerAdded -> {
                pageTexts[action.page]?.removeAll { it.id == action.sticker.id }
                if (selectedStickerId == action.sticker.id) selectedStickerId = -1L
            }
            is HistoryAction.ConvertedToText -> {
                pageTexts[action.page]?.removeAll { it.id == action.addedSticker.id }
                if (selectedStickerId == action.addedSticker.id) selectedStickerId = -1L
                pageStrokes.getOrPut(action.page) { mutableListOf() }.addAll(action.removedStrokes)
                invalidatePageInkBitmap(action.page)
            }
        }
        invalidate()
        return true
    }

    fun redo(): Boolean {
        if (redoStack.isEmpty()) return false
        cancelPendingAutoInk()
        val action = redoStack.removeAt(redoStack.lastIndex)
        undoStack.add(action)
        when (action) {
            is HistoryAction.StrokeAdded -> {
                pageStrokes.getOrPut(action.page) { mutableListOf() }.add(action.stroke)
                invalidatePageInkBitmap(action.page)
            }
            is HistoryAction.StrokeErased -> {
                pageStrokes[action.page]?.removeAll { it.id == action.stroke.id }
                invalidatePageInkBitmap(action.page)
            }
            is HistoryAction.StickerAdded -> {
                val copy = action.sticker.copy()
                pageTexts.getOrPut(action.page) { mutableListOf() }.add(copy)
                selectedStickerPage = action.page
                selectedStickerId = copy.id
            }
            is HistoryAction.ConvertedToText -> {
                val ids = action.removedStrokes.map { it.id }.toSet()
                pageStrokes[action.page]?.removeAll { it.id in ids }
                invalidatePageInkBitmap(action.page)
                val copy = action.addedSticker.copy()
                pageTexts.getOrPut(action.page) { mutableListOf() }.add(copy)
                selectedStickerPage = action.page
                selectedStickerId = copy.id
            }
        }
        invalidate()
        return true
    }

    fun clearCurrentPage() {
        cancelPendingAutoInk()
        val p = getCurrentVisiblePage()
        pageStrokes.remove(p)
        pageTexts.remove(p)
        if (selectedStickerPage == p) {
            selectedStickerPage = -1
            selectedStickerId = -1L
        }
        invalidatePageInkBitmap(p)
        invalidate()
    }

    fun getAllStrokesSnapshot(): Map<Int, List<StrokeRecord>> {
        val out = HashMap<Int, List<StrokeRecord>>()
        for ((k, v) in pageStrokes) {
            if (v.isNotEmpty()) out[k] = v.toList()
        }
        return out
    }

    fun getAllTextsSnapshot(): Map<Int, List<TextSticker>> {
        val out = HashMap<Int, List<TextSticker>>()
        for ((k, v) in pageTexts) {
            if (v.isNotEmpty()) out[k] = v.map { it.copy() }
        }
        return out
    }

    fun loadAllPages(
        count: Int,
        strokesMap: Map<Int, List<StrokeRecord>>,
        textsMap: Map<Int, List<TextSticker>>
    ) {
        cancelPendingAutoInk()
        isPdfMode = false
        pageCount = count.coerceAtLeast(1)
        pageAspectRatio = 1.32f
        pageStrokes.clear()
        pageTexts.clear()
        undoStack.clear()
        redoStack.clear()

        var maxLoadedId = idCounter
        for ((k, list) in strokesMap) {
            val mList = mutableListOf<StrokeRecord>()
            for (s in list) {
                val fixed = if (s.id > 0L) s else s.copy(id = nextId())
                if (fixed.id >= maxLoadedId) maxLoadedId = fixed.id + 1
                mList.add(fixed)
            }
            pageStrokes[k] = mList
        }
        for ((k, list) in textsMap) {
            val mList = mutableListOf<TextSticker>()
            for (t in list) {
                val fixed = if (t.id > 0L) t.copy() else t.copy(id = nextId())
                if (fixed.id >= maxLoadedId) maxLoadedId = fixed.id + 1
                mList.add(fixed)
            }
            pageTexts[k] = mList
        }
        idCounter = maxLoadedId
        selectedStickerPage = -1
        selectedStickerId = -1L
        zoomScale = 1.0f
        scrollXPos = 0f
        scrollYPos = 0f
        overScroller.forceFinished(true)
        clearInkCache()
        recalcPageGeometry()
        notifyViewportIfNeeded(force = true)
        invalidate()
    }

    fun releaseBitmaps() {
        cancelPendingAutoInk()
        paperTileBitmap?.recycle()
        paperTileBitmap = null
        clearInkCache()
    }

    // ==================== GEOMETRY & CACHING ====================

    private fun pageStride(): Float = pageHeightPx + pageGap

    private fun pageTopDoc(pageIdx: Int): Float = topMargin + pageIdx * pageStride()

    private fun totalDocHeight(): Float =
        topMargin + pageCount * pageStride() - pageGap + topMargin * 2f

    private fun maxScrollX(): Float =
        if (width <= 0) 0f else max(0f, width * zoomScale - width)

    private fun maxScrollY(): Float =
        if (height <= 0) 0f else max(0f, totalDocHeight() * zoomScale - height)

    private fun recalcPageGeometry() {
        if (width <= 0) return
        val newW = (width - sideMargin * 2f).toInt().coerceAtLeast(320)
        val newH = (newW * pageAspectRatio).toInt().coerceAtLeast(420)
        if (newW != pageWidthPx || newH != pageHeightPx || (!isPdfMode && paperTileBitmap == null)) {
            pageWidthPx = newW
            pageHeightPx = newH
            clearInkCache()
            if (!isPdfMode) {
                rebuildPaperTile()
            } else {
                paperTileBitmap?.recycle()
                paperTileBitmap = null
            }
        }
        scrollXPos = scrollXPos.coerceIn(0f, maxScrollX())
        scrollYPos = scrollYPos.coerceIn(0f, maxScrollY())
    }

    override fun onSizeChanged(w: Int, h: Int, oldw: Int, oldh: Int) {
        super.onSizeChanged(w, h, oldw, oldh)
        if (w <= 0 || h <= 0) return
        recalcPageGeometry()
        notifyViewportIfNeeded(force = true)
    }

    private fun rebuildPaperTile() {
        if (isPdfMode || pageWidthPx <= 0 || pageHeightPx <= 0) return
        val old = paperTileBitmap
        val bmp = Bitmap.createBitmap(pageWidthPx, pageHeightPx, Bitmap.Config.RGB_565)
        drawPaperBackground(Canvas(bmp), pageWidthPx, pageHeightPx, paperStyle)
        paperTileBitmap = bmp
        old?.recycle()
    }

    private fun clearInkCache() {
        for (bmp in pageInkCache.values) {
            bmp.recycle()
        }
        pageInkCache.clear()
    }

    private fun invalidatePageInkBitmap(pageIdx: Int) {
        pageInkCache.remove(pageIdx)?.recycle()
    }

    private fun getOrBuildPageInkBitmap(pageIdx: Int, createIfEmpty: Boolean): Bitmap? {
        if (pageWidthPx <= 0 || pageHeightPx <= 0) return null
        val existing = pageInkCache[pageIdx]
        if (existing != null && !existing.isRecycled) return existing

        val strokesForPage = pageStrokes[pageIdx]
        if (!createIfEmpty && strokesForPage.isNullOrEmpty()) return null

        val bmp = Bitmap.createBitmap(pageWidthPx, pageHeightPx, Bitmap.Config.ARGB_8888)
        if (!strokesForPage.isNullOrEmpty()) {
            val cvs = Canvas(bmp)
            for (rec in strokesForPage) {
                drawStrokeRecord(cvs, rec)
            }
        }
        pageInkCache[pageIdx] = bmp
        trimInkCache(keepPage = pageIdx)
        return bmp
    }

    private fun trimInkCache(keepPage: Int) {
        while (pageInkCache.size > 4) {
            val it = pageInkCache.entries.iterator()
            var removedAny = false
            while (it.hasNext()) {
                val entry = it.next()
                if (entry.key != keepPage) {
                    entry.value.recycle()
                    it.remove()
                    removedAny = true
                    break
                }
            }
            if (!removedAny) break
        }
    }

    private fun notifyViewportIfNeeded(force: Boolean = false) {
        val vis = getCurrentVisiblePage()
        val maxS = maxScrollY()
        val frac = if (maxS > 1f) (scrollYPos / maxS).coerceIn(0f, 1f) else 0f
        if (force || vis != lastReportedPage || abs(zoomScale - lastReportedZoom) > 0.01f ||
            abs(frac - lastReportedFraction) > 0.008f
        ) {
            lastReportedPage = vis
            lastReportedZoom = zoomScale
            lastReportedFraction = frac
            onViewportChanged?.invoke(vis, pageCount, frac, zoomScale)
        }
    }

    // ==================== DRAWING ====================

    override fun computeScroll() {
        if (overScroller.computeScrollOffset()) {
            scrollXPos = overScroller.currX.toFloat().coerceIn(0f, maxScrollX())
            scrollYPos = overScroller.currY.toFloat().coerceIn(0f, maxScrollY())
            notifyViewportIfNeeded()
            postInvalidateOnAnimation()
        }
    }

    override fun onDraw(canvas: Canvas) {
        canvas.drawColor(deskBgColor)
        if (pageWidthPx <= 0 || pageHeightPx <= 0) return

        val docTop = scrollYPos / zoomScale
        val docBottom = (scrollYPos + height) / zoomScale
        val stride = pageStride()
        val firstVisible = max(0, ((docTop - topMargin) / stride).toInt())
        val lastVisible = min(pageCount - 1, ((docBottom - topMargin) / stride).toInt() + 1)

        val dm = resources.displayMetrics
        val shadowOffset = 3f * density
        val bmpPaint = if (zoomScale > 1.02f) filteredBitmapPaint else fastBitmapPaint

        canvas.save()
        canvas.translate(-scrollXPos, -scrollYPos)
        canvas.scale(zoomScale, zoomScale)

        for (pageIdx in firstVisible..lastVisible) {
            val topDoc = pageTopDoc(pageIdx)
            if (topDoc > docBottom || topDoc + pageHeightPx < docTop) continue

            // Soft pastel sheet shadow
            canvas.drawRoundRect(
                sideMargin + shadowOffset,
                topDoc + shadowOffset,
                sideMargin + pageWidthPx + shadowOffset,
                topDoc + pageHeightPx + shadowOffset,
                10f * density,
                10f * density,
                pageShadowPaint
            )

            canvas.save()
            canvas.translate(sideMargin, topDoc)
            canvas.clipRect(0f, 0f, pageWidthPx.toFloat(), pageHeightPx.toFloat())

            // 1. Page background (PDF or Notebook Paper)
            if (isPdfMode) {
                canvas.drawRect(0f, 0f, pageWidthPx.toFloat(), pageHeightPx.toFloat(), pageWhitePaint)
                val pdfBmp = pdfBitmapProvider?.invoke(pageIdx)
                if (pdfBmp != null && !pdfBmp.isRecycled) {
                    val scale = min(
                        pageWidthPx.toFloat() / pdfBmp.width,
                        pageHeightPx.toFloat() / pdfBmp.height
                    )
                    val dw = pdfBmp.width * scale
                    val dh = pdfBmp.height * scale
                    val dl = (pageWidthPx - dw) / 2f
                    val dt = (pageHeightPx - dh) / 2f
                    canvas.drawBitmap(pdfBmp, null, RectF(dl, dt, dl + dw, dt + dh), filteredBitmapPaint)
                } else {
                    canvas.drawText(
                        "Loading page ${pageIdx + 1}...",
                        pageWidthPx / 2f,
                        pageHeightPx / 2f,
                        loadingTextPaint
                    )
                    onRequestPdfPage?.invoke(pageIdx)
                }
            } else {
                paperTileBitmap?.let { canvas.drawBitmap(it, 0f, 0f, bmpPaint) }
                    ?: canvas.drawRect(0f, 0f, pageWidthPx.toFloat(), pageHeightPx.toFloat(), pageWhitePaint)
            }

            // 2. Cached Ink Layer for this page
            val inkBmp = getOrBuildPageInkBitmap(pageIdx, createIfEmpty = false)
            if (inkBmp != null && !inkBmp.isRecycled) {
                canvas.drawBitmap(inkBmp, 0f, 0f, bmpPaint)
            }

            // 3. Styled Text Stickers
            val stickers = pageTexts[pageIdx]
            if (!stickers.isNullOrEmpty()) {
                val showSelId = if (pageIdx == selectedStickerPage &&
                    (currentMode == ToolMode.TEXT || currentMode == ToolMode.READ_SCROLL)
                ) {
                    selectedStickerId
                } else {
                    -1L
                }
                drawTextStickers(canvas, pageWidthPx, stickers, dm, showSelId, selectionBorderPaint)
            }

            // 4. Live active stroke / shape preview
            if (pageIdx == activeStrokePage) {
                drawLiveActivePreview(canvas)
            }

            // 5. Cute page badge
            val badgeText = "${pageIdx + 1} / $pageCount"
            val badgeW = 46f * density
            val badgeH = 18f * density
            canvas.drawRoundRect(
                8f * density,
                8f * density,
                8f * density + badgeW,
                8f * density + badgeH,
                9f * density,
                9f * density,
                pageBadgeBgPaint
            )
            canvas.drawText(
                badgeText,
                8f * density + badgeW / 2f,
                8f * density + badgeH * 0.72f,
                pageBadgeTextPaint
            )

            canvas.restore()
        }

        canvas.restore()
    }

    private fun drawLiveActivePreview(canvas: Canvas) {
        if (currentMode == ToolMode.SHAPE) {
            val preview = StrokeRecord(
                id = 0L,
                mode = ToolMode.SHAPE,
                color = currentColor,
                width = currentShapeWidth,
                points = listOf(
                    StrokePoint(activeStartX, activeStartY, 0L),
                    StrokePoint(activeCurrX, activeCurrY, 0L)
                ),
                shapeType = currentShapeType.name,
                shapeFilled = currentShapeFilled
            )
            drawStrokeRecord(canvas, preview)
            return
        }

        if (currentMode == ToolMode.HIGHLIGHTER && straightHighlighter) {
            liveStrokePaint.color = Color.argb(
                currentHighlighterAlpha,
                Color.red(currentHighlighterColor),
                Color.green(currentHighlighterColor),
                Color.blue(currentHighlighterColor)
            )
            liveStrokePaint.strokeWidth = currentHighlighterWidth
            liveStrokePaint.pathEffect = null
            canvas.drawLine(activeStartX, activeStartY, activeCurrX, activeCurrY, liveStrokePaint)
            return
        }

        if (activePoints.isEmpty()) return

        when (currentMode) {
            ToolMode.PEN -> {
                liveStrokePaint.color = currentColor
                liveStrokePaint.strokeWidth = currentPenWidth
                liveStrokePaint.pathEffect = null
                canvas.drawPath(activePath, liveStrokePaint)
            }

            ToolMode.PENCIL -> {
                liveStrokePaint.color = Color.argb(
                    185,
                    Color.red(currentColor),
                    Color.green(currentColor),
                    Color.blue(currentColor)
                )
                liveStrokePaint.strokeWidth = currentPenWidth
                liveStrokePaint.pathEffect = null
                canvas.drawPath(activePath, liveStrokePaint)

                liveGlowPaint.color = Color.argb(
                    65,
                    Color.red(currentColor),
                    Color.green(currentColor),
                    Color.blue(currentColor)
                )
                liveGlowPaint.strokeWidth = currentPenWidth * 1.45f
                liveGlowPaint.pathEffect = null
                canvas.drawPath(activePath, liveGlowPaint)
            }

            ToolMode.GLOW -> {
                liveGlowPaint.color = Color.argb(
                    75,
                    Color.red(currentColor),
                    Color.green(currentColor),
                    Color.blue(currentColor)
                )
                liveGlowPaint.strokeWidth = currentPenWidth * 2.5f
                liveGlowPaint.pathEffect = null
                canvas.drawPath(activePath, liveGlowPaint)

                liveStrokePaint.color = currentColor
                liveStrokePaint.strokeWidth = currentPenWidth * 0.9f
                liveStrokePaint.pathEffect = null
                canvas.drawPath(activePath, liveStrokePaint)
            }

            ToolMode.DASHED -> {
                val key = currentPenWidth.toInt().coerceAtLeast(1)
                val effect = dashEffectCache.getOrPut(key) {
                    val dash = max(12f, currentPenWidth * 2.5f)
                    val gap = max(10f, currentPenWidth * 2.0f)
                    DashPathEffect(floatArrayOf(dash, gap), 0f)
                }
                liveStrokePaint.color = currentColor
                liveStrokePaint.strokeWidth = currentPenWidth
                liveStrokePaint.pathEffect = effect
                canvas.drawPath(activePath, liveStrokePaint)
            }

            ToolMode.HIGHLIGHTER -> {
                liveStrokePaint.color = Color.argb(
                    currentHighlighterAlpha,
                    Color.red(currentHighlighterColor),
                    Color.green(currentHighlighterColor),
                    Color.blue(currentHighlighterColor)
                )
                liveStrokePaint.strokeWidth = currentHighlighterWidth
                liveStrokePaint.pathEffect = null
                canvas.drawPath(activePath, liveStrokePaint)
            }

            else -> {}
        }
    }

    // ==================== TOUCH, ZOOM & PAN ====================

    private fun screenToPageLocal(screenX: Float, screenY: Float): Triple<Int, Float, Float> {
        val docX = (screenX + scrollXPos) / zoomScale
        val docY = (screenY + scrollYPos) / zoomScale
        val stride = pageStride().coerceAtLeast(1f)
        val pIdx = ((docY - topMargin) / stride).toInt().coerceIn(0, pageCount - 1)
        val localX = (docX - sideMargin).coerceIn(0f, pageWidthPx.toFloat())
        val localY = (docY - pageTopDoc(pIdx)).coerceIn(0f, pageHeightPx.toFloat())
        return Triple(pIdx, localX, localY)
    }

    private fun screenToLockedPageLocal(pageIdx: Int, screenX: Float, screenY: Float): Pair<Float, Float> {
        val docX = (screenX + scrollXPos) / zoomScale
        val docY = (screenY + scrollYPos) / zoomScale
        val localX = (docX - sideMargin).coerceIn(0f, pageWidthPx.toFloat())
        val localY = (docY - pageTopDoc(pageIdx)).coerceIn(0f, pageHeightPx.toFloat())
        return localX to localY
    }

    private fun avgTouchX(event: MotionEvent, skipIndex: Int = -1): Float {
        var sum = 0f; var cnt = 0
        for (i in 0 until event.pointerCount) {
            if (i == skipIndex) continue
            sum += event.getX(i); cnt++
        }
        return if (cnt > 0) sum / cnt else event.x
    }

    private fun avgTouchY(event: MotionEvent, skipIndex: Int = -1): Float {
        var sum = 0f; var cnt = 0
        for (i in 0 until event.pointerCount) {
            if (i == skipIndex) continue
            sum += event.getY(i); cnt++
        }
        return if (cnt > 0) sum / cnt else event.y
    }

    private fun abortActiveDrawing() {
        if (activePoints.isNotEmpty() || activeStrokePage >= 0) {
            val p = activeStrokePage
            activePoints.clear()
            activePath.reset()
            activeStrokePage = -1
            erasedIdsThisGesture.clear()
            if (p >= 0 && (currentMode == ToolMode.ERASER || currentMode == ToolMode.FOUNTAIN)) {
                invalidatePageInkBitmap(p)
            }
            invalidate()
        }
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        val action = event.actionMasked

        // Feed ScaleGestureDetector so pinch-zoom works anywhere anytime
        scaleDetector.onTouchEvent(event)

        if (action == MotionEvent.ACTION_DOWN) {
            onCanvasInteractionStarted?.invoke()
            isMultiTouchGesture = false
        }

        if (action == MotionEvent.ACTION_POINTER_DOWN && event.pointerCount >= 2) {
            abortActiveDrawing()
            dragStickerId = -1L
            overScroller.forceFinished(true)
            isMultiTouchGesture = true
            isScrollingGesture = true
            scrollMoved = true
            lastScrollTouchX = avgTouchX(event)
            lastScrollTouchY = avgTouchY(event)
            velocityTracker?.recycle()
            velocityTracker = VelocityTracker.obtain().apply { addMovement(event) }
            return true
        }

        if (isMultiTouchGesture || scaleDetector.isInProgress) {
            return handlePanZoomTouch(event)
        }

        val isFinger = event.getToolType(0) == MotionEvent.TOOL_TYPE_FINGER
        val actAsScroll = currentMode == ToolMode.READ_SCROLL || (stylusOnlyMode && isFinger)
        if (isScrollingGesture || actAsScroll) {
            return handlePanZoomTouch(event, allowStickerTap = (currentMode == ToolMode.READ_SCROLL))
        }

        if (currentMode == ToolMode.TEXT) {
            return handleTextTouch(event)
        }

        val (pageIdx, localX, localY) = screenToPageLocal(event.x, event.y)
        val t = event.eventTime

        // Cute Stamp tool
        if (currentMode == ToolMode.STAMP) {
            if (action == MotionEvent.ACTION_DOWN) {
                parent?.requestDisallowInterceptTouchEvent(true)
                val rec = StrokeRecord(
                    id = nextId(),
                    mode = ToolMode.STAMP,
                    color = currentColor,
                    width = currentStampSize,
                    points = listOf(StrokePoint(localX, localY, t)),
                    stampText = currentStamp
                )
                pageStrokes.getOrPut(pageIdx) { mutableListOf() }.add(rec)
                undoStack.add(HistoryAction.StrokeAdded(pageIdx, rec))
                redoStack.clear()
                getOrBuildPageInkBitmap(pageIdx, createIfEmpty = true)?.let { bmp ->
                    drawStrokeRecord(Canvas(bmp), rec)
                }
                invalidate()
            }
            return true
        }

        // Direct Shape tool
        if (currentMode == ToolMode.SHAPE) {
            return handleShapeTouch(event, pageIdx, localX, localY, t)
        }

        // Straight-line Highlighter mode
        if (currentMode == ToolMode.HIGHLIGHTER && straightHighlighter) {
            return handleStraightHighlighterTouch(event, pageIdx, localX, localY, t)
        }

        // Whole-stroke Eraser mode
        if (currentMode == ToolMode.ERASER && strokeEraserEnabled) {
            return handleStrokeEraserTouch(event)
        }

        // Freehand writing / spot eraser
        when (action) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                overScroller.forceFinished(true)
                mainHandler.removeCallbacks(autoConvertRunnable)

                activeStrokePage = pageIdx
                activePoints.clear()
                activePoints.add(StrokePoint(localX, localY, t))
                lastLocalX = localX
                lastLocalY = localY

                when (currentMode) {
                    ToolMode.FOUNTAIN -> {
                        fountainLastX = localX
                        fountainLastY = localY
                        fountainLastW = currentPenWidth
                        liveFountainPaint.color = currentColor
                        liveFountainPaint.strokeWidth = fountainLastW
                        getOrBuildPageInkBitmap(pageIdx, createIfEmpty = true)?.let { bmp ->
                            Canvas(bmp).drawPoint(localX, localY, liveFountainPaint)
                        }
                    }

                    ToolMode.ERASER -> {
                        eraseLivePaint.strokeWidth = currentEraserWidth
                        getOrBuildPageInkBitmap(pageIdx, createIfEmpty = false)?.let { bmp ->
                            Canvas(bmp).drawPoint(localX, localY, eraseLivePaint)
                        }
                    }

                    else -> {
                        activePath.reset()
                        activePath.moveTo(localX, localY)
                        activePath.lineTo(localX + 0.1f, localY)
                    }
                }
                invalidate()
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                if (activePoints.isEmpty() || activeStrokePage < 0) return false
                val history = event.historySize
                for (i in 0 until history) {
                    val (hx, hy) = screenToLockedPageLocal(
                        activeStrokePage,
                        event.getHistoricalX(i),
                        event.getHistoricalY(i)
                    )
                    processMovePoint(hx, hy, event.getHistoricalEventTime(i))
                }
                val (cx, cy) = screenToLockedPageLocal(activeStrokePage, event.x, event.y)
                processMovePoint(cx, cy, t)
                invalidate()
                return true
            }

            MotionEvent.ACTION_UP -> {
                if (activePoints.isEmpty() || activeStrokePage < 0) return false
                val pIdx = activeStrokePage
                val (fx, fy) = screenToLockedPageLocal(pIdx, event.x, event.y)
                activePoints.add(StrokePoint(fx, fy, t))

                when (currentMode) {
                    ToolMode.FOUNTAIN -> {
                        liveFountainPaint.color = currentColor
                        liveFountainPaint.strokeWidth = fountainLastW
                        getOrBuildPageInkBitmap(pIdx, createIfEmpty = true)?.let { bmp ->
                            Canvas(bmp).drawLine(fountainLastX, fountainLastY, fx, fy, liveFountainPaint)
                        }
                        val finalPts = if (shapeSnapEnabled && activePoints.size >= 6) {
                            trySnapShape(activePoints)
                        } else {
                            activePoints.toList()
                        }
                        val rec = StrokeRecord(nextId(), ToolMode.FOUNTAIN, currentColor, currentPenWidth, finalPts)
                        pageStrokes.getOrPut(pIdx) { mutableListOf() }.add(rec)
                        undoStack.add(HistoryAction.StrokeAdded(pIdx, rec))
                        redoStack.clear()
                        if (shapeSnapEnabled && finalPts.size != activePoints.size) {
                            invalidatePageInkBitmap(pIdx)
                        }
                        scheduleAutoConvert(pIdx, rec.id)
                    }

                    ToolMode.ERASER -> {
                        eraseLivePaint.strokeWidth = currentEraserWidth
                        getOrBuildPageInkBitmap(pIdx, createIfEmpty = false)?.let { bmp ->
                            Canvas(bmp).drawLine(lastLocalX, lastLocalY, fx, fy, eraseLivePaint)
                        }
                        val rec = StrokeRecord(
                            nextId(),
                            ToolMode.ERASER,
                            Color.TRANSPARENT,
                            currentEraserWidth,
                            activePoints.toList()
                        )
                        pageStrokes.getOrPut(pIdx) { mutableListOf() }.add(rec)
                        undoStack.add(HistoryAction.StrokeAdded(pIdx, rec))
                        redoStack.clear()
                    }

                    ToolMode.HIGHLIGHTER -> {
                        val rec = StrokeRecord(
                            nextId(),
                            ToolMode.HIGHLIGHTER,
                            currentHighlighterColor,
                            currentHighlighterWidth,
                            activePoints.toList(),
                            alpha = currentHighlighterAlpha
                        )
                        pageStrokes.getOrPut(pIdx) { mutableListOf() }.add(rec)
                        undoStack.add(HistoryAction.StrokeAdded(pIdx, rec))
                        redoStack.clear()
                        getOrBuildPageInkBitmap(pIdx, createIfEmpty = true)?.let { bmp ->
                            drawStrokeRecord(Canvas(bmp), rec)
                        }
                    }

                    else -> {
                        var finalPts: List<StrokePoint> = if (neatLevel.passes > 0 && activePoints.size >= 4) {
                            smoothStrokePoints(activePoints, neatLevel.passes)
                        } else {
                            activePoints.toList()
                        }
                        if (shapeSnapEnabled && isBeautifyEligible(currentMode)) {
                            finalPts = trySnapShape(finalPts)
                        }
                        val rec = StrokeRecord(nextId(), currentMode, currentColor, currentPenWidth, finalPts)
                        pageStrokes.getOrPut(pIdx) { mutableListOf() }.add(rec)
                        undoStack.add(HistoryAction.StrokeAdded(pIdx, rec))
                        redoStack.clear()
                        getOrBuildPageInkBitmap(pIdx, createIfEmpty = true)?.let { bmp ->
                            drawStrokeRecord(Canvas(bmp), rec)
                        }
                        if (isBeautifyEligible(currentMode)) {
                            scheduleAutoConvert(pIdx, rec.id)
                        }
                    }
                }

                activePoints.clear()
                activePath.reset()
                activeStrokePage = -1
                invalidate()
                return true
            }

            MotionEvent.ACTION_CANCEL -> {
                abortActiveDrawing()
                return true
            }
        }
        return false
    }

    private fun handleShapeTouch(
        event: MotionEvent,
        pageIdx: Int,
        localX: Float,
        localY: Float,
        t: Long
    ): Boolean {
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                activeStrokePage = pageIdx
                activeStartX = localX
                activeStartY = localY
                activeCurrX = localX
                activeCurrY = localY
                invalidate()
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                if (activeStrokePage < 0) return false
                val (cx, cy) = screenToLockedPageLocal(activeStrokePage, event.x, event.y)
                activeCurrX = cx
                activeCurrY = cy
                invalidate()
                return true
            }

            MotionEvent.ACTION_UP -> {
                if (activeStrokePage < 0) return false
                val pIdx = activeStrokePage
                val (fx, fy) = screenToLockedPageLocal(pIdx, event.x, event.y)
                if (hypot(fx - activeStartX, fy - activeStartY) > 10f) {
                    val rec = StrokeRecord(
                        id = nextId(),
                        mode = ToolMode.SHAPE,
                        color = currentColor,
                        width = currentShapeWidth,
                        points = listOf(StrokePoint(activeStartX, activeStartY, t), StrokePoint(fx, fy, t)),
                        shapeType = currentShapeType.name,
                        shapeFilled = currentShapeFilled
                    )
                    pageStrokes.getOrPut(pIdx) { mutableListOf() }.add(rec)
                    undoStack.add(HistoryAction.StrokeAdded(pIdx, rec))
                    redoStack.clear()
                    getOrBuildPageInkBitmap(pIdx, createIfEmpty = true)?.let { bmp ->
                        drawStrokeRecord(Canvas(bmp), rec)
                    }
                }
                activeStrokePage = -1
                invalidate()
                return true
            }

            MotionEvent.ACTION_CANCEL -> {
                activeStrokePage = -1
                invalidate()
                return true
            }
        }
        return false
    }

    private fun handleStraightHighlighterTouch(
        event: MotionEvent,
        pageIdx: Int,
        localX: Float,
        localY: Float,
        t: Long
    ): Boolean {
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                activeStrokePage = pageIdx
                activeStartX = localX
                activeStartY = localY
                activeCurrX = localX
                activeCurrY = localY
                invalidate()
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                if (activeStrokePage < 0) return false
                val (cx, cy) = screenToLockedPageLocal(activeStrokePage, event.x, event.y)
                val dx = abs(cx - activeStartX)
                val dy = abs(cy - activeStartY)
                activeCurrX = cx
                // Snap nearly-horizontal sweeps perfectly level for Arabic/PDF lines
                activeCurrY = if (dy < dx * 0.25f) activeStartY else cy
                invalidate()
                return true
            }

            MotionEvent.ACTION_UP -> {
                if (activeStrokePage < 0) return false
                val pIdx = activeStrokePage
                val (fx, fy) = screenToLockedPageLocal(pIdx, event.x, event.y)
                val dx = abs(fx - activeStartX)
                val dy = abs(fy - activeStartY)
                val endY = if (dy < dx * 0.25f) activeStartY else fy
                val rec = StrokeRecord(
                    id = nextId(),
                    mode = ToolMode.HIGHLIGHTER,
                    color = currentHighlighterColor,
                    width = currentHighlighterWidth,
                    points = listOf(StrokePoint(activeStartX, activeStartY, t), StrokePoint(fx, endY, t)),
                    alpha = currentHighlighterAlpha
                )
                pageStrokes.getOrPut(pIdx) { mutableListOf() }.add(rec)
                undoStack.add(HistoryAction.StrokeAdded(pIdx, rec))
                redoStack.clear()
                getOrBuildPageInkBitmap(pIdx, createIfEmpty = true)?.let { bmp ->
                    drawStrokeRecord(Canvas(bmp), rec)
                }
                activeStrokePage = -1
                invalidate()
                return true
            }

            MotionEvent.ACTION_CANCEL -> {
                activeStrokePage = -1
                invalidate()
                return true
            }
        }
        return false
    }

    private fun handleStrokeEraserTouch(event: MotionEvent): Boolean {
        val (pIdx, lx, ly) = screenToPageLocal(event.x, event.y)
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                erasedIdsThisGesture.clear()
                eraseHitStrokeAt(pIdx, lx, ly)
                return true
            }
            MotionEvent.ACTION_MOVE -> {
                eraseHitStrokeAt(pIdx, lx, ly)
                return true
            }
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                erasedIdsThisGesture.clear()
                return true
            }
        }
        return false
    }

    private fun eraseHitStrokeAt(pageIdx: Int, x: Float, y: Float) {
        val list = pageStrokes[pageIdx] ?: return
        val radius = currentEraserWidth * 0.65f
        val toRemove = mutableListOf<StrokeRecord>()
        for (rec in list) {
            if (rec.mode == ToolMode.ERASER || rec.id in erasedIdsThisGesture) continue
            if (strokeHitsCircle(rec, x, y, radius)) {
                toRemove.add(rec)
                erasedIdsThisGesture.add(rec.id)
            }
        }
        if (toRemove.isNotEmpty()) {
            val ids = toRemove.map { it.id }.toSet()
            list.removeAll { it.id in ids }
            for (rec in toRemove) {
                undoStack.add(HistoryAction.StrokeErased(pageIdx, rec))
            }
            redoStack.clear()
            invalidatePageInkBitmap(pageIdx)
            invalidate()
        }
    }

    private fun strokeHitsCircle(rec: StrokeRecord, x: Float, y: Float, radius: Float): Boolean {
        val pts = rec.points
        if (pts.isEmpty()) return false
        val hitDist = radius + rec.width * 0.5f

        if (rec.mode == ToolMode.STAMP) {
            return hypot(x - pts[0].x, y - pts[0].y) <= max(hitDist, rec.width * 0.6f)
        }
        if (rec.mode == ToolMode.SHAPE && pts.size >= 2) {
            val l = min(pts[0].x, pts[1].x) - hitDist
            val r = max(pts[0].x, pts[1].x) + hitDist
            val t = min(pts[0].y, pts[1].y) - hitDist
            val b = max(pts[0].y, pts[1].y) + hitDist
            return x in l..r && y in t..b
        }
        if (pts.size == 1) {
            return hypot(x - pts[0].x, y - pts[0].y) <= hitDist
        }
        for (i in 1 until pts.size) {
            if (distToSegment(x, y, pts[i - 1].x, pts[i - 1].y, pts[i].x, pts[i].y) <= hitDist) {
                return true
            }
        }
        return false
    }

    private fun distToSegment(
        px: Float, py: Float, x1: Float, y1: Float, x2: Float, y2: Float
    ): Float {
        val dx = x2 - x1
        val dy = y2 - y1
        val lenSq = dx * dx + dy * dy
        if (lenSq < 0.001f) return hypot(px - x1, py - y1)
        val proj = (((px - x1) * dx + (py - y1) * dy) / lenSq).coerceIn(0f, 1f)
        return hypot(px - (x1 + proj * dx), py - (y1 + proj * dy))
    }

    private fun handlePanZoomTouch(event: MotionEvent, allowStickerTap: Boolean = false): Boolean {
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                overScroller.forceFinished(true)
                isScrollingGesture = true
                scrollMoved = false
                scrollTouchDownX = event.x
                scrollTouchDownY = event.y
                lastScrollTouchX = event.x
                lastScrollTouchY = event.y
                velocityTracker?.recycle()
                velocityTracker = VelocityTracker.obtain().apply { addMovement(event) }
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                velocityTracker?.addMovement(event)
                if (!scaleDetector.isInProgress) {
                    val ax = avgTouchX(event)
                    val ay = avgTouchY(event)
                    val dx = lastScrollTouchX - ax
                    val dy = lastScrollTouchY - ay
                    if (abs(ax - scrollTouchDownX) > touchSlop || abs(ay - scrollTouchDownY) > touchSlop) {
                        scrollMoved = true
                    }
                    scrollXPos = (scrollXPos + dx).coerceIn(0f, maxScrollX())
                    scrollYPos = (scrollYPos + dy).coerceIn(0f, maxScrollY())
                    lastScrollTouchX = ax
                    lastScrollTouchY = ay
                    notifyViewportIfNeeded()
                    invalidate()
                }
                return true
            }

            MotionEvent.ACTION_POINTER_UP -> {
                val upIdx = event.actionIndex
                lastScrollTouchX = avgTouchX(event, skipIndex = upIdx)
                lastScrollTouchY = avgTouchY(event, skipIndex = upIdx)
                return true
            }

            MotionEvent.ACTION_UP -> {
                velocityTracker?.addMovement(event)
                if (!isMultiTouchGesture && !scrollMoved && allowStickerTap) {
                    val (pIdx, lx, ly) = screenToPageLocal(event.x, event.y)
                    val hit = findStickerAt(pIdx, lx, ly)
                    if (hit != null) {
                        selectedStickerPage = pIdx
                        selectedStickerId = hit.id
                        onStickerSelected?.invoke(pIdx, hit)
                        invalidate()
                    }
                } else {
                    velocityTracker?.computeCurrentVelocity(1000, maxFlingVelocity.toFloat())
                    val vx = if (zoomScale > 1.02f) velocityTracker?.xVelocity ?: 0f else 0f
                    val vy = velocityTracker?.yVelocity ?: 0f
                    if (abs(vy) > minFlingVelocity || abs(vx) > minFlingVelocity) {
                        overScroller.fling(
                            scrollXPos.toInt(),
                            scrollYPos.toInt(),
                            -vx.toInt(),
                            -vy.toInt(),
                            0,
                            maxScrollX().toInt(),
                            0,
                            maxScrollY().toInt()
                        )
                        postInvalidateOnAnimation()
                    }
                }
                velocityTracker?.recycle()
                velocityTracker = null
                isScrollingGesture = false
                isMultiTouchGesture = false
                return true
            }

            MotionEvent.ACTION_CANCEL -> {
                velocityTracker?.recycle()
                velocityTracker = null
                isScrollingGesture = false
                isMultiTouchGesture = false
                return true
            }
        }
        return true
    }

    private fun handleTextTouch(event: MotionEvent): Boolean {
        val (pageIdx, localX, localY) = screenToPageLocal(event.x, event.y)
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                val hit = findStickerAt(pageIdx, localX, localY)
                if (hit != null) {
                    selectedStickerPage = pageIdx
                    selectedStickerId = hit.id
                    dragStickerPage = pageIdx
                    dragStickerId = hit.id
                    dragOffsetX = localX - hit.x
                    dragOffsetY = localY - hit.y
                    onStickerSelected?.invoke(pageIdx, hit)
                } else {
                    dragStickerId = -1L
                }
                invalidate()
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                if (dragStickerPage >= 0 && dragStickerId >= 0L) {
                    val s = pageTexts[dragStickerPage]?.firstOrNull { it.id == dragStickerId }
                    if (s != null) {
                        val (cx, cy) = screenToLockedPageLocal(dragStickerPage, event.x, event.y)
                        s.x = (cx - dragOffsetX).coerceIn(8f, (pageWidthPx - 48f).coerceAtLeast(8f))
                        s.y = (cy - dragOffsetY).coerceIn(8f, (pageHeightPx - 48f).coerceAtLeast(8f))
                        invalidate()
                    }
                }
                return true
            }

            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                dragStickerId = -1L
                return true
            }
        }
        return false
    }

    private fun findStickerAt(pageIdx: Int, localX: Float, localY: Float): TextSticker? {
        val list = pageTexts[pageIdx] ?: return null
        val dm = resources.displayMetrics
        for (i in list.indices.reversed()) {
            val s = list[i]
            val layout = buildTextLayout(s, pageWidthPx, dm)
            val pad = 26f
            val rect = RectF(s.x - pad, s.y - pad, s.x + layout.width + pad, s.y + layout.height + pad)
            if (rect.contains(localX, localY)) return s
        }
        return null
    }

    private fun processMovePoint(x: Float, y: Float, t: Long) {
        val dist = hypot(x - lastLocalX, y - lastLocalY)
        val minDist = if (currentMode == ToolMode.ERASER) 2.5f else neatLevel.minDist
        if (dist < minDist) return

        val prevX = lastLocalX
        val prevY = lastLocalY
        activePoints.add(StrokePoint(x, y, t))
        lastLocalX = x
        lastLocalY = y

        when (currentMode) {
            ToolMode.FOUNTAIN -> {
                val tx = if (neatLevel == NeatLevel.OFF) x else (fountainLastX * 0.42f + x * 0.58f)
                val ty = if (neatLevel == NeatLevel.OFF) y else (fountainLastY * 0.42f + y * 0.58f)
                val prevPt = activePoints.getOrNull(activePoints.size - 2)
                val dt = max(1L, t - (prevPt?.t ?: (t - 16L))).toFloat()
                val speed = hypot(tx - fountainLastX, ty - fountainLastY) / dt
                val targetW = (currentPenWidth * (1.42f - speed * 0.42f))
                    .coerceIn(currentPenWidth * 0.42f, currentPenWidth * 1.48f)
                fountainLastW = fountainLastW * 0.65f + targetW * 0.35f
                liveFountainPaint.color = currentColor
                liveFountainPaint.strokeWidth = fountainLastW
                getOrBuildPageInkBitmap(activeStrokePage, createIfEmpty = true)?.let { bmp ->
                    Canvas(bmp).drawLine(fountainLastX, fountainLastY, tx, ty, liveFountainPaint)
                }
                fountainLastX = tx
                fountainLastY = ty
            }

            ToolMode.ERASER -> {
                eraseLivePaint.strokeWidth = currentEraserWidth
                getOrBuildPageInkBitmap(activeStrokePage, createIfEmpty = false)?.let { bmp ->
                    Canvas(bmp).drawLine(prevX, prevY, x, y, eraseLivePaint)
                }
            }

            else -> {
                activePath.quadTo(prevX, prevY, (prevX + x) / 2f, (prevY + y) / 2f)
            }
        }
    }

    private fun isBeautifyEligible(mode: ToolMode): Boolean =
        mode == ToolMode.PEN ||
            mode == ToolMode.PENCIL ||
            mode == ToolMode.FOUNTAIN ||
            mode == ToolMode.GLOW ||
            mode == ToolMode.DASHED

    private fun smoothStrokePoints(pts: List<StrokePoint>, passes: Int): List<StrokePoint> {
        if (pts.size < 4 || passes <= 0) return pts.toList()
        var current = ArrayList<StrokePoint>(pts)
        val next = ArrayList<StrokePoint>(pts.size)
        repeat(passes) {
            next.clear()
            next.add(current.first())
            for (i in 1 until current.lastIndex) {
                val p0 = current[i - 1]
                val p1 = current[i]
                val p2 = current[i + 1]
                next.add(
                    StrokePoint(
                        0.25f * p0.x + 0.50f * p1.x + 0.25f * p2.x,
                        0.25f * p0.y + 0.50f * p1.y + 0.25f * p2.y,
                        p1.t
                    )
                )
            }
            next.add(current.last())
            current = ArrayList(next)
        }
        return current
    }

    private fun trySnapShape(pts: List<StrokePoint>): List<StrokePoint> {
        if (pts.size < 6) return pts
        val first = pts.first()
        val last = pts.last()
        val t0 = first.t

        val dx = last.x - first.x
        val dy = last.y - first.y
        val segLen = hypot(dx, dy)
        if (segLen > 50f) {
            var maxPerp = 0f
            for (p in pts) {
                val perp = abs(dy * p.x - dx * p.y + last.x * first.y - last.y * first.x) / segLen
                if (perp > maxPerp) maxPerp = perp
            }
            if (maxPerp / segLen < 0.11f) return listOf(first, last)
        }

        var minX = Float.MAX_VALUE; var maxX = Float.MIN_VALUE
        var minY = Float.MAX_VALUE; var maxY = Float.MIN_VALUE
        for (p in pts) {
            minX = min(minX, p.x); maxX = max(maxX, p.x)
            minY = min(minY, p.y); maxY = max(maxY, p.y)
        }
        val boxW = maxX - minX; val boxH = maxY - minY
        val diag = hypot(boxW, boxH)
        val endGap = hypot(last.x - first.x, last.y - first.y)

        if (boxW > 35f && boxH > 35f && endGap < diag * 0.35f) {
            val cx = (minX + maxX) / 2f; val cy = (minY + maxY) / 2f
            val rx = boxW / 2f; val ry = boxH / 2f
            var errSum = 0f
            for (p in pts) {
                val nx = (p.x - cx) / rx; val ny = (p.y - cy) / ry
                errSum += abs(sqrt(nx * nx + ny * ny) - 1f)
            }
            if (errSum / pts.size < 0.24f) {
                val steps = 48
                val snapped = ArrayList<StrokePoint>(steps + 1)
                for (i in 0..steps) {
                    val angle = 2.0 * Math.PI * i / steps
                    snapped.add(
                        StrokePoint(
                            cx + (rx * cos(angle)).toFloat(),
                            cy + (ry * sin(angle)).toFloat(),
                            t0 + i * 5L
                        )
                    )
                }
                return snapped
            }
        }
        return pts
    }

    override fun onDetachedFromWindow() {
        super.onDetachedFromWindow()
        cancelPendingAutoInk()
        velocityTracker?.recycle()
        velocityTracker = null
    }

    // ==================== SHARED RENDERING & SERIALIZATION ====================

    companion object {

        @Volatile
        private var farahTypeface: Typeface? = null
        @Volatile
        private var customFontsInitialized = false

        val fontStyles = listOf(
            FontStyleSpec("Farah (فرح)", "sans-serif", isCustom = true),
            FontStyleSpec("Normal", "sans-serif"),
            FontStyleSpec("Casual", "casual"),
            FontStyleSpec("Serif", "serif"),
            FontStyleSpec("Soft", "sans-serif-light"),
            FontStyleSpec("Neat", "sans-serif-medium"),
            FontStyleSpec("Mono", "monospace")
        )

        fun initCustomFonts(context: Context) {
            if (customFontsInitialized && farahTypeface != null) return
            val appCtx = context.applicationContext

            val assetCandidates = listOf(
                "fonts/farah.ttf",
                "fonts/Farah.ttf",
                "farah.ttf",
                "Farah.ttf"
            )
            for (path in assetCandidates) {
                try {
                    val tf = Typeface.createFromAsset(appCtx.assets, path)
                    if (tf != null) {
                        farahTypeface = tf
                        customFontsInitialized = true
                        return
                    }
                } catch (_: Exception) {
                }
            }

            try {
                val resId = appCtx.resources.getIdentifier("farah", "font", appCtx.packageName)
                if (resId != 0) {
                    farahTypeface = ResourcesCompat.getFont(appCtx, resId)
                }
            } catch (_: Exception) {
            }
            customFontsInitialized = true
        }

        fun isFarahLoaded(): Boolean = farahTypeface != null

        fun isCustomFont(fontIndex: Int): Boolean =
            fontStyles.getOrNull(fontIndex)?.isCustom == true

        fun resolveTypeface(fontIndex: Int, bold: Boolean, italic: Boolean): Typeface {
            val spec = fontStyles.getOrNull(fontIndex)
            if (spec?.isCustom == true && farahTypeface != null) {
                return farahTypeface!!
            }
            val family = spec?.family ?: "sans-serif"
            val style = when {
                bold && italic -> Typeface.BOLD_ITALIC
                bold -> Typeface.BOLD
                italic -> Typeface.ITALIC
                else -> Typeface.NORMAL
            }
            return Typeface.create(family, style)
        }

        fun containsArabic(text: String): Boolean =
            text.any { it in '\u0600'..'\u06FF' || it in '\u0750'..'\u077F' || it in '\u08A0'..'\u08FF' }

        fun buildTextLayout(s: TextSticker, pageW: Int, dm: DisplayMetrics): StaticLayout {
            val customLoaded = isCustomFont(s.fontIndex) && farahTypeface != null
            val tp = TextPaint(Paint.ANTI_ALIAS_FLAG).apply {
                color = s.color
                textSize = TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_SP, s.sizeSp, dm)
                typeface = resolveTypeface(s.fontIndex, s.bold, s.italic)
                isUnderlineText = s.underline
                if (customLoaded) {
                    isFakeBoldText = s.bold
                    textSkewX = if (s.italic) -0.22f else 0f
                }
            }
            val maxW = (pageW - 36).coerceAtLeast(160)
            var longest = 0f
            for (line in s.text.split("\n")) {
                longest = max(longest, tp.measureText(line))
            }
            val layoutW = (longest + 32f).toInt().coerceIn(70, maxW)

            val isRtl = containsArabic(s.text)
            val align = when (s.align) {
                1 -> Layout.Alignment.ALIGN_CENTER
                2 -> if (isRtl) Layout.Alignment.ALIGN_OPPOSITE else Layout.Alignment.ALIGN_NORMAL
                else -> if (isRtl) Layout.Alignment.ALIGN_NORMAL else Layout.Alignment.ALIGN_OPPOSITE
            }
            val dir = if (isRtl) TextDirectionHeuristics.RTL else TextDirectionHeuristics.FIRSTSTRONG_LTR
            return StaticLayout.Builder.obtain(s.text, 0, s.text.length, tp, layoutW)
                .setAlignment(align)
                .setTextDirection(dir)
                .setIncludePad(true)
                .build()
        }

        fun drawTextStickers(
            canvas: Canvas,
            pageW: Int,
            stickers: List<TextSticker>,
            dm: DisplayMetrics,
            selectedId: Long,
            borderPaint: Paint? = null
        ) {
            for (s in stickers) {
                val layout = buildTextLayout(s, pageW, dm)
                val drawX = s.x.coerceIn(10f, (pageW - layout.width - 10f).coerceAtLeast(10f))
                canvas.save()
                canvas.translate(drawX, s.y)
                if (s.id == selectedId && borderPaint != null) {
                    val pad = 10f
                    canvas.drawRoundRect(
                        -pad, -pad, layout.width + pad, layout.height + pad, 14f, 14f, borderPaint
                    )
                }
                layout.draw(canvas)
                canvas.restore()
            }
        }

        fun drawPaperBackground(canvas: Canvas, w: Int, h: Int, style: PaperStyle) {
            val bgColor = when (style) {
                PaperStyle.CREAM -> Color.parseColor("#FFFDF5")
                PaperStyle.PINK_LINED -> Color.parseColor("#FFF9FB")
                else -> Color.WHITE
            }
            canvas.drawColor(bgColor)
            if (style == PaperStyle.PLAIN || style == PaperStyle.CREAM) return

            val linePaint = Paint().apply {
                isAntiAlias = false
                strokeWidth = 1.5f
            }

            when (style) {
                PaperStyle.PINK_LINED -> {
                    linePaint.color = Color.parseColor("#FAD4E4")
                    val step = 58f
                    var y = step
                    while (y < h) {
                        canvas.drawLine(0f, y, w.toFloat(), y, linePaint)
                        y += step
                    }
                    linePaint.color = Color.parseColor("#F48FB1")
                    linePaint.strokeWidth = 2.2f
                    val marginX = w - 84f
                    if (marginX > 0f) {
                        canvas.drawLine(marginX, 0f, marginX, h.toFloat(), linePaint)
                    }
                }
                PaperStyle.DOTTED -> {
                    linePaint.color = Color.parseColor("#E8B4CB")
                    linePaint.style = Paint.Style.FILL
                    val step = 44f
                    var y = step
                    while (y < h) {
                        var x = step
                        while (x < w) {
                            canvas.drawCircle(x, y, 2.4f, linePaint)
                            x += step
                        }
                        y += step
                    }
                }
                PaperStyle.GRID -> {
                    linePaint.color = Color.parseColor("#F5DCE7")
                    val step = 48f
                    var x = step
                    while (x < w) {
                        canvas.drawLine(x, 0f, x, h.toFloat(), linePaint)
                        x += step
                    }
                    var y = step
                    while (y < h) {
                        canvas.drawLine(0f, y, w.toFloat(), y, linePaint)
                        y += step
                    }
                }
                else -> {}
            }
        }

        fun drawStrokeRecord(canvas: Canvas, record: StrokeRecord) {
            val pts = record.points
            if (pts.isEmpty()) return

            if (record.mode == ToolMode.STAMP) {
                val p = pts.first()
                val textPaint = Paint().apply {
                    color = record.color
                    textSize = record.width
                    textAlign = Paint.Align.CENTER
                    isAntiAlias = true
                }
                val symbol = record.stampText ?: "★"
                val offsetY = (textPaint.descent() + textPaint.ascent()) / 2f
                canvas.drawText(symbol, p.x, p.y - offsetY, textPaint)
                return
            }

            if (record.mode == ToolMode.SHAPE && pts.size >= 2) {
                drawShapeRecord(canvas, record)
                return
            }

            if (record.mode == ToolMode.FOUNTAIN && pts.size >= 2) {
                val paint = Paint().apply {
                    color = record.color
                    style = Paint.Style.STROKE
                    strokeJoin = Paint.Join.ROUND
                    strokeCap = Paint.Cap.ROUND
                    isAntiAlias = true
                }
                var smoothW = record.width
                for (i in 1 until pts.size) {
                    val p0 = pts[i - 1]; val p1 = pts[i]
                    val dt = max(1L, p1.t - p0.t).toFloat()
                    val speed = hypot(p1.x - p0.x, p1.y - p0.y) / dt
                    val targetW = (record.width * (1.42f - speed * 0.42f))
                        .coerceIn(record.width * 0.42f, record.width * 1.48f)
                    smoothW = smoothW * 0.65f + targetW * 0.35f
                    paint.strokeWidth = smoothW
                    canvas.drawLine(p0.x, p0.y, p1.x, p1.y, paint)
                }
                return
            }

            val path = buildSmoothPath(pts)
            when (record.mode) {
                ToolMode.PEN -> canvas.drawPath(path, baseStrokePaint(record.color, record.width))

                ToolMode.PENCIL -> {
                    val core = Color.argb(185, Color.red(record.color), Color.green(record.color), Color.blue(record.color))
                    val soft = Color.argb(65, Color.red(record.color), Color.green(record.color), Color.blue(record.color))
                    canvas.drawPath(path, baseStrokePaint(soft, record.width * 1.45f))
                    canvas.drawPath(path, baseStrokePaint(core, record.width))
                }

                ToolMode.GLOW -> {
                    val glowColor = Color.argb(75, Color.red(record.color), Color.green(record.color), Color.blue(record.color))
                    canvas.drawPath(path, baseStrokePaint(glowColor, record.width * 2.5f))
                    canvas.drawPath(path, baseStrokePaint(record.color, record.width * 0.9f))
                }

                ToolMode.DASHED -> {
                    val dash = max(12f, record.width * 2.5f)
                    val gap = max(10f, record.width * 2.0f)
                    val paint = baseStrokePaint(record.color, record.width).apply {
                        pathEffect = DashPathEffect(floatArrayOf(dash, gap), 0f)
                    }
                    canvas.drawPath(path, paint)
                }

                ToolMode.HIGHLIGHTER -> {
                    val a = record.alpha.coerceIn(35, 190)
                    val hiColor = Color.argb(a, Color.red(record.color), Color.green(record.color), Color.blue(record.color))
                    canvas.drawPath(path, baseStrokePaint(hiColor, record.width))
                }

                ToolMode.ERASER -> {
                    val paint = Paint().apply {
                        color = Color.TRANSPARENT
                        style = Paint.Style.STROKE
                        strokeWidth = record.width
                        strokeJoin = Paint.Join.ROUND
                        strokeCap = Paint.Cap.ROUND
                        isAntiAlias = true
                        xfermode = PorterDuffXfermode(PorterDuff.Mode.CLEAR)
                    }
                    canvas.drawPath(path, paint)
                }

                else -> {}
            }
        }

        private fun drawShapeRecord(canvas: Canvas, rec: StrokeRecord) {
            val p0 = rec.points[0]
            val p1 = rec.points[1]
            val left = min(p0.x, p1.x)
            val right = max(p0.x, p1.x)
            val top = min(p0.y, p1.y)
            val bottom = max(p0.y, p1.y)
            val cx = (left + right) / 2f
            val cy = (top + bottom) / 2f
            val w = right - left
            val h = bottom - top

            val shape = try {
                ShapeType.valueOf(rec.shapeType ?: ShapeType.RECT.name)
            } catch (_: Exception) {
                ShapeType.RECT
            }

            val strokePaint = baseStrokePaint(rec.color, rec.width)
            val fillPaint = if (rec.shapeFilled) {
                Paint(Paint.ANTI_ALIAS_FLAG).apply {
                    color = Color.argb(55, Color.red(rec.color), Color.green(rec.color), Color.blue(rec.color))
                    style = Paint.Style.FILL
                }
            } else null

            when (shape) {
                ShapeType.LINE -> canvas.drawLine(p0.x, p0.y, p1.x, p1.y, strokePaint)

                ShapeType.ARROW -> {
                    canvas.drawLine(p0.x, p0.y, p1.x, p1.y, strokePaint)
                    val angle = atan2((p1.y - p0.y).toDouble(), (p1.x - p0.x).toDouble())
                    val headLen = max(18f, rec.width * 4.2f)
                    val x1 = p1.x - (headLen * cos(angle - 0.5)).toFloat()
                    val y1 = p1.y - (headLen * sin(angle - 0.5)).toFloat()
                    val x2 = p1.x - (headLen * cos(angle + 0.5)).toFloat()
                    val y2 = p1.y - (headLen * sin(angle + 0.5)).toFloat()
                    canvas.drawLine(p1.x, p1.y, x1, y1, strokePaint)
                    canvas.drawLine(p1.x, p1.y, x2, y2, strokePaint)
                }

                ShapeType.RECT -> {
                    val rect = RectF(left, top, right, bottom)
                    if (fillPaint != null) canvas.drawRoundRect(rect, 10f, 10f, fillPaint)
                    canvas.drawRoundRect(rect, 10f, 10f, strokePaint)
                }

                ShapeType.OVAL -> {
                    val rect = RectF(left, top, right, bottom)
                    if (fillPaint != null) canvas.drawOval(rect, fillPaint)
                    canvas.drawOval(rect, strokePaint)
                }

                ShapeType.TRIANGLE -> {
                    val path = Path().apply {
                        moveTo(cx, top)
                        lineTo(right, bottom)
                        lineTo(left, bottom)
                        close()
                    }
                    if (fillPaint != null) canvas.drawPath(path, fillPaint)
                    canvas.drawPath(path, strokePaint)
                }

                ShapeType.HEART -> {
                    val path = Path().apply {
                        moveTo(cx, top + h * 0.28f)
                        cubicTo(cx, top, left, top, left, top + h * 0.34f)
                        cubicTo(left, top + h * 0.65f, cx, top + h * 0.86f, cx, bottom)
                        cubicTo(cx, top + h * 0.86f, right, top + h * 0.65f, right, top + h * 0.34f)
                        cubicTo(right, top, cx, top, cx, top + h * 0.28f)
                        close()
                    }
                    if (fillPaint != null) canvas.drawPath(path, fillPaint)
                    canvas.drawPath(path, strokePaint)
                }

                ShapeType.STAR -> {
                    val rx = w / 2f
                    val ry = h / 2f
                    val path = Path()
                    for (i in 0 until 10) {
                        val factor = if (i % 2 == 0) 1.0f else 0.44f
                        val ang = Math.toRadians(-90.0 + i * 36.0)
                        val px = cx + (rx * factor * cos(ang)).toFloat()
                        val py = cy + (ry * factor * sin(ang)).toFloat()
                        if (i == 0) path.moveTo(px, py) else path.lineTo(px, py)
                    }
                    path.close()
                    if (fillPaint != null) canvas.drawPath(path, fillPaint)
                    canvas.drawPath(path, strokePaint)
                }
            }
        }

        private fun baseStrokePaint(color: Int, width: Float): Paint = Paint().apply {
            this.color = color
            style = Paint.Style.STROKE
            strokeWidth = width
            strokeJoin = Paint.Join.ROUND
            strokeCap = Paint.Cap.ROUND
            isAntiAlias = true
        }

        private fun buildSmoothPath(pts: List<StrokePoint>): Path {
            val path = Path()
            if (pts.isEmpty()) return path
            path.moveTo(pts[0].x, pts[0].y)
            if (pts.size == 1) {
                path.lineTo(pts[0].x + 0.1f, pts[0].y)
                return path
            }
            for (i in 1 until pts.size) {
                val prev = pts[i - 1]
                val curr = pts[i]
                path.quadTo(prev.x, prev.y, (prev.x + curr.x) / 2f, (prev.y + curr.y) / 2f)
            }
            path.lineTo(pts.last().x, pts.last().y)
            return path
        }

        fun strokesToJson(list: List<StrokeRecord>): JSONArray {
            val arr = JSONArray()
            for (rec in list) {
                val obj = JSONObject()
                obj.put("id", rec.id)
                obj.put("m", rec.mode.name)
                obj.put("c", rec.color)
                obj.put("w", rec.width.toDouble())
                obj.put("al", rec.alpha)
                if (rec.stampText != null) obj.put("s", rec.stampText)
                if (rec.shapeType != null) obj.put("sh", rec.shapeType)
                if (rec.shapeFilled) obj.put("sf", true)
                val ptsArr = JSONArray()
                for (p in rec.points) {
                    val pt = JSONArray()
                    pt.put(p.x.toDouble())
                    pt.put(p.y.toDouble())
                    pt.put(p.t)
                    ptsArr.put(pt)
                }
                obj.put("p", ptsArr)
                arr.put(obj)
            }
            return arr
        }

        fun strokesFromJson(arr: JSONArray): List<StrokeRecord> {
            val out = mutableListOf<StrokeRecord>()
            for (i in 0 until arr.length()) {
                val obj = arr.optJSONObject(i) ?: continue
                val id = obj.optLong("id", 0L)
                val mode = try {
                    ToolMode.valueOf(obj.optString("m", ToolMode.PEN.name))
                } catch (_: Exception) {
                    ToolMode.PEN
                }
                val color = obj.optInt("c", Color.BLACK)
                val width = obj.optDouble("w", 5.0).toFloat()
                val alpha = obj.optInt("al", 255)
                val stamp = if (obj.has("s")) obj.optString("s") else null
                val shapeType = if (obj.has("sh")) obj.optString("sh") else null
                val shapeFilled = obj.optBoolean("sf", false)
                val ptsArr = obj.optJSONArray("p") ?: JSONArray()
                val pts = ArrayList<StrokePoint>(ptsArr.length())
                for (j in 0 until ptsArr.length()) {
                    val pt = ptsArr.optJSONArray(j) ?: continue
                    if (pt.length() >= 3) {
                        pts.add(
                            StrokePoint(
                                pt.optDouble(0).toFloat(),
                                pt.optDouble(1).toFloat(),
                                pt.optLong(2)
                            )
                        )
                    }
                }
                out.add(StrokeRecord(id, mode, color, width, pts, alpha, stamp, shapeType, shapeFilled))
            }
            return out
        }

        fun stickersToJson(list: List<TextSticker>): JSONArray {
            val arr = JSONArray()
            for (s in list) {
                val obj = JSONObject()
                obj.put("id", s.id)
                obj.put("t", s.text)
                obj.put("x", s.x.toDouble())
                obj.put("y", s.y.toDouble())
                obj.put("f", s.fontIndex)
                obj.put("sz", s.sizeSp.toDouble())
                obj.put("c", s.color)
                obj.put("b", s.bold)
                obj.put("i", s.italic)
                obj.put("u", s.underline)
                obj.put("a", s.align)
                arr.put(obj)
            }
            return arr
        }

        fun stickersFromJson(arr: JSONArray): List<TextSticker> {
            val out = mutableListOf<TextSticker>()
            for (i in 0 until arr.length()) {
                val obj = arr.optJSONObject(i) ?: continue
                val txt = obj.optString("t", "")
                if (txt.isEmpty()) continue
                out.add(
                    TextSticker(
                        id = obj.optLong("id", 0L),
                        text = txt,
                        x = obj.optDouble("x", 40.0).toFloat(),
                        y = obj.optDouble("y", 100.0).toFloat(),
                        fontIndex = obj.optInt("f", 0),
                        sizeSp = obj.optDouble("sz", 22.0).toFloat(),
                        color = obj.optInt("c", Color.parseColor("#3D1E32")),
                        bold = obj.optBoolean("b", false),
                        italic = obj.optBoolean("i", false),
                        underline = obj.optBoolean("u", false),
                        align = obj.optInt("a", 0)
                    )
                )
            }
            return out
        }
    }
}
