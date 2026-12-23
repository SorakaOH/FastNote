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
import android.view.VelocityTracker
import android.view.View
import android.view.ViewConfiguration
import android.widget.OverScroller
import com.google.mlkit.vision.digitalink.recognition.Ink
import org.json.JSONArray
import org.json.JSONObject
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.hypot
import kotlin.math.max
import kotlin.math.min
import kotlin.math.sin
import kotlin.math.sqrt

class InkCanvasView(context: Context) : View(context) {

    enum class ToolMode {
        PEN, FOUNTAIN, GLOW, DASHED, HIGHLIGHTER, ERASER, STAMP, TEXT, SCROLL
    }

    enum class PaperStyle(val label: String) {
        PINK_LINED("Pink Lined"),
        DOTTED("Dotted"),
        GRID("Grid"),
        CREAM("Cream"),
        PLAIN("Plain")
    }

    enum class NeatLevel(val label: String, val passes: Int, val minDist: Float) {
        OFF("Raw", 0, 2.2f),
        SOFT("Soft", 1, 2.8f),
        NEAT("Neat", 2, 3.4f),
        SILK("Silk", 4, 4.2f)
    }

    data class FontStyleSpec(val label: String, val family: String)

    data class StrokePoint(val x: Float, val y: Float, val t: Long)

    data class StrokeRecord(
        val id: Long,
        val mode: ToolMode,
        val color: Int,
        val width: Float,
        val points: List<StrokePoint>,
        val stampText: String? = null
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
    var onVisiblePageChanged: ((visiblePage: Int, totalPages: Int) -> Unit)? = null
    var pdfBitmapProvider: ((pageIndex: Int) -> Bitmap?)? = null
    var onRequestPdfPage: ((pageIndex: Int) -> Unit)? = null

    private var currentMode: ToolMode = ToolMode.PEN
    private var currentColor: Int = Color.parseColor("#3D1E32")
    private var currentBaseWidth: Float = 5.5f
    private var currentStamp: String = "★"
    private var shapeSnapEnabled: Boolean = false
    private var autoArabicEnabled: Boolean = true
    private var neatLevel: NeatLevel = NeatLevel.NEAT
    private var paperStyle: PaperStyle = PaperStyle.PINK_LINED
    private var isPdfMode: Boolean = false

    // Vertical pages geometry
    private val density = resources.displayMetrics.density
    private val sideMargin = 10f * density
    private val topMargin = 12f * density
    private val pageGap = 20f * density
    private var pageAspectRatio = 1.32f
    private var pageWidthPx = 720
    private var pageHeightPx = 950
    private var pageCount = 1

    // Vertical scroll + fling physics
    private var scrollYPos = 0f
    private var lastReportedVisiblePage = 0
    private val overScroller = OverScroller(context)
    private var velocityTracker: VelocityTracker? = null
    private val minFlingVelocity = ViewConfiguration.get(context).scaledMinimumFlingVelocity
    private val maxFlingVelocity = ViewConfiguration.get(context).scaledMaximumFlingVelocity
    private val touchSlop = ViewConfiguration.get(context).scaledTouchSlop
    private var isScrollingGesture = false
    private var scrollTouchDownX = 0f
    private var scrollTouchDownY = 0f
    private var lastScrollTouchY = 0f
    private var scrollMoved = false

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

    // Compact LRU bitmap caches (prevents lag & OOM on budget tablets)
    private var paperTileBitmap: Bitmap? = null
    private val pageInkCache = LinkedHashMap<Int, Bitmap>(4, 0.75f, true)

    // Auto-Arabic pause timer
    private val mainHandler = Handler(Looper.getMainLooper())
    private var pendingAutoPage = -1
    private val pendingAutoStrokeIds = linkedSetOf<Long>()
    private val autoConvertDelayMs = 1200L
    private val autoConvertRunnable = Runnable { flushPendingAutoInk() }

    // Pre-allocated drawing objects
    private var activeStrokePage = -1
    private val activePoints = mutableListOf<StrokePoint>()
    private val activePath = Path()
    private var lastLocalX = 0f
    private var lastLocalY = 0f
    private var fountainLastW = 5.5f
    private var fountainLastX = 0f
    private var fountainLastY = 0f

    private val deskBgColor = Color.parseColor("#FCE4EC")
    private val fastBitmapPaint = Paint().apply {
        isFilterBitmap = false
        isDither = false
    }
    private val pageShadowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#F3C1D4")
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
        textSize = 11f * density
        textAlign = Paint.Align.CENTER
        typeface = Typeface.create("sans-serif-medium", Typeface.BOLD)
    }
    private val loadingTextPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#AD6B87")
        textSize = 14f * density
        textAlign = Paint.Align.CENTER
    }
    private val scrollbarPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.argb(175, 233, 30, 99)
        style = Paint.Style.FILL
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
        strokeWidth = 2.5f * density
        isAntiAlias = true
        pathEffect = DashPathEffect(floatArrayOf(12f, 8f), 0f)
    }
    private val dashEffectCache = mutableMapOf<Int, DashPathEffect>()

    private fun nextId(): Long = idCounter++

    // ==================== PUBLIC SETTINGS ====================

    fun setMode(mode: ToolMode) {
        currentMode = mode
        if (mode != ToolMode.TEXT) {
            dragStickerId = -1L
        }
        invalidate()
    }

    fun getMode(): ToolMode = currentMode

    fun setInkColor(color: Int) {
        currentColor = color
    }

    fun setStrokeSize(width: Float) {
        currentBaseWidth = width
    }

    fun setStamp(symbol: String) {
        currentStamp = symbol
    }

    fun setShapeSnap(enabled: Boolean) {
        shapeSnapEnabled = enabled
    }

    fun setAutoArabic(enabled: Boolean) {
        autoArabicEnabled = enabled
        if (!enabled) cancelPendingAutoInk()
    }

    fun isAutoArabic(): Boolean = autoArabicEnabled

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

    fun getCurrentVisiblePage(): Int {
        val centerDocY = scrollYPos + height * 0.45f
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
        scrollYPos = 0f
        overScroller.forceFinished(true)
        clearInkCache()
        recalcPageGeometry()
        notifyVisiblePageIfNeeded(force = true)
        invalidate()
    }

    fun addBlankPage(): Int {
        if (isPdfMode) return pageCount
        pageCount += 1
        scrollToPage(pageCount - 1)
        notifyVisiblePageIfNeeded(force = true)
        invalidate()
        return pageCount
    }

    fun scrollToPage(pageIndex: Int) {
        val target = pageIndex.coerceIn(0, pageCount - 1)
        overScroller.forceFinished(true)
        scrollYPos = (pageTopDoc(target) - topMargin).coerceIn(0f, maxScrollY())
        notifyVisiblePageIfNeeded(force = true)
        invalidate()
    }

    // ==================== AUTO-ARABIC & MANUAL INK EXPORT ====================

    fun exportCurrentPageInk(): InkBatch? {
        val pageIdx = getCurrentVisiblePage()
        val list = pageStrokes[pageIdx].orEmpty().filter { isBeautifyEligible(it.mode) && it.points.isNotEmpty() }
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
        val visibleTopLocal = (scrollYPos - pageTopDoc(pageIdx) + 70f)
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
            if (s.mode != ToolMode.ERASER) {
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

    fun scaleCurrentPageStrokeWidths(factor: Float): Int {
        val p = getCurrentVisiblePage()
        val list = pageStrokes[p] ?: return 0
        var count = 0
        for (i in list.indices) {
            val s = list[i]
            if (s.mode != ToolMode.ERASER) {
                val maxW = if (s.mode == ToolMode.STAMP) 110f else 56f
                val minW = if (s.mode == ToolMode.STAMP) 18f else 2f
                list[i] = s.copy(width = (s.width * factor).coerceIn(minW, maxW))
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
        scrollYPos = 0f
        overScroller.forceFinished(true)
        clearInkCache()
        recalcPageGeometry()
        notifyVisiblePageIfNeeded(force = true)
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

    private fun maxScrollY(): Float {
        if (height <= 0) return 0f
        val totalDocH = topMargin + pageCount * pageStride() - pageGap + topMargin * 2f
        return max(0f, totalDocH - height)
    }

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
        scrollYPos = scrollYPos.coerceIn(0f, maxScrollY())
    }

    override fun onSizeChanged(w: Int, h: Int, oldw: Int, oldh: Int) {
        super.onSizeChanged(w, h, oldw, oldh)
        if (w <= 0 || h <= 0) return
        recalcPageGeometry()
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

    private fun notifyVisiblePageIfNeeded(force: Boolean = false) {
        val vis = getCurrentVisiblePage()
        if (force || vis != lastReportedVisiblePage) {
            lastReportedVisiblePage = vis
            onVisiblePageChanged?.invoke(vis, pageCount)
        }
    }

    // ==================== DRAWING ====================

    override fun computeScroll() {
        if (overScroller.computeScrollOffset()) {
            scrollYPos = overScroller.currY.toFloat().coerceIn(0f, maxScrollY())
            notifyVisiblePageIfNeeded()
            postInvalidateOnAnimation()
        }
    }

    override fun onDraw(canvas: Canvas) {
        canvas.drawColor(deskBgColor)
        if (pageWidthPx <= 0 || pageHeightPx <= 0) return

        val stride = pageStride()
        val firstVisible = max(0, ((scrollYPos - topMargin) / stride).toInt())
        val lastVisible = min(pageCount - 1, ((scrollYPos + height - topMargin) / stride).toInt() + 1)

        val dm = resources.displayMetrics
        val shadowOffset = 3f * density

        for (pageIdx in firstVisible..lastVisible) {
            val topScreen = pageTopDoc(pageIdx) - scrollYPos
            if (topScreen > height || topScreen + pageHeightPx < 0f) continue

            // Soft pastel sheet shadow
            canvas.drawRoundRect(
                sideMargin + shadowOffset,
                topScreen + shadowOffset,
                sideMargin + pageWidthPx + shadowOffset,
                topScreen + pageHeightPx + shadowOffset,
                10f * density,
                10f * density,
                pageShadowPaint
            )

            canvas.save()
            canvas.translate(sideMargin, topScreen)
            canvas.clipRect(0f, 0f, pageWidthPx.toFloat(), pageHeightPx.toFloat())

            // 1. Page Background (PDF or Notebook Paper)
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
                    canvas.drawBitmap(pdfBmp, null, RectF(dl, dt, dl + dw, dt + dh), fastBitmapPaint)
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
                paperTileBitmap?.let { canvas.drawBitmap(it, 0f, 0f, fastBitmapPaint) }
                    ?: canvas.drawRect(0f, 0f, pageWidthPx.toFloat(), pageHeightPx.toFloat(), pageWhitePaint)
            }

            // 2. Cached Ink Layer for this page
            val inkBmp = getOrBuildPageInkBitmap(pageIdx, createIfEmpty = false)
            if (inkBmp != null && !inkBmp.isRecycled) {
                canvas.drawBitmap(inkBmp, 0f, 0f, fastBitmapPaint)
            }

            // 3. Styled Text Stickers on this page
            val stickers = pageTexts[pageIdx]
            if (!stickers.isNullOrEmpty()) {
                val showSelId = if (pageIdx == selectedStickerPage &&
                    (currentMode == ToolMode.TEXT || currentMode == ToolMode.SCROLL)
                ) {
                    selectedStickerId
                } else {
                    -1L
                }
                drawTextStickers(canvas, pageWidthPx, stickers, dm, showSelId, selectionBorderPaint)
            }

            // 4. Live active stroke on this page
            if (pageIdx == activeStrokePage && activePoints.isNotEmpty()) {
                drawLiveActivePath(canvas)
            }

            // 5. Cute page number pill in top-left corner of each sheet
            val badgeText = "${pageIdx + 1} / $pageCount"
            val badgeW = 48f * density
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

        // Sleek vertical rose scrollbar thumb on right edge
        val maxS = maxScrollY()
        if (maxS > 10f && height > 0) {
            val totalDoc = maxS + height
            val thumbH = max(36f * density, height * (height / totalDoc))
            val thumbTop = (scrollYPos / maxS) * (height - thumbH)
            val rightX = width - 3f * density
            canvas.drawRoundRect(
                rightX - 4f * density,
                thumbTop,
                rightX,
                thumbTop + thumbH,
                3f * density,
                3f * density,
                scrollbarPaint
            )
        }
    }

    private fun drawLiveActivePath(canvas: Canvas) {
        when (currentMode) {
            ToolMode.PEN -> {
                liveStrokePaint.color = currentColor
                liveStrokePaint.strokeWidth = currentBaseWidth
                liveStrokePaint.pathEffect = null
                canvas.drawPath(activePath, liveStrokePaint)
            }

            ToolMode.GLOW -> {
                liveGlowPaint.color = Color.argb(
                    75,
                    Color.red(currentColor),
                    Color.green(currentColor),
                    Color.blue(currentColor)
                )
                liveGlowPaint.strokeWidth = currentBaseWidth * 2.5f
                liveGlowPaint.pathEffect = null
                canvas.drawPath(activePath, liveGlowPaint)

                liveStrokePaint.color = currentColor
                liveStrokePaint.strokeWidth = currentBaseWidth * 0.9f
                liveStrokePaint.pathEffect = null
                canvas.drawPath(activePath, liveStrokePaint)
            }

            ToolMode.DASHED -> {
                val key = currentBaseWidth.toInt().coerceAtLeast(1)
                val effect = dashEffectCache.getOrPut(key) {
                    val dash = max(12f, currentBaseWidth * 2.5f)
                    val gap = max(10f, currentBaseWidth * 2.0f)
                    DashPathEffect(floatArrayOf(dash, gap), 0f)
                }
                liveStrokePaint.color = currentColor
                liveStrokePaint.strokeWidth = currentBaseWidth
                liveStrokePaint.pathEffect = effect
                canvas.drawPath(activePath, liveStrokePaint)
            }

            ToolMode.HIGHLIGHTER -> {
                liveStrokePaint.color = Color.argb(
                    92,
                    Color.red(currentColor),
                    Color.green(currentColor),
                    Color.blue(currentColor)
                )
                liveStrokePaint.strokeWidth = effectiveWidth(ToolMode.HIGHLIGHTER, currentBaseWidth)
                liveStrokePaint.pathEffect = null
                canvas.drawPath(activePath, liveStrokePaint)
            }

            else -> {}
        }
    }

    // ==================== TOUCH & VERTICAL SCROLLING ====================

    private fun screenToPageLocal(screenX: Float, screenY: Float): Triple<Int, Float, Float> {
        val docY = screenY + scrollYPos
        val stride = pageStride().coerceAtLeast(1f)
        val pIdx = ((docY - topMargin) / stride).toInt().coerceIn(0, pageCount - 1)
        val localX = (screenX - sideMargin).coerceIn(0f, pageWidthPx.toFloat())
        val localY = (docY - pageTopDoc(pIdx)).coerceIn(0f, pageHeightPx.toFloat())
        return Triple(pIdx, localX, localY)
    }

    private fun averageTouchY(event: MotionEvent, skipIndex: Int = -1): Float {
        var sum = 0f
        var count = 0
        for (i in 0 until event.pointerCount) {
            if (i == skipIndex) continue
            sum += event.getY(i)
            count++
        }
        return if (count > 0) sum / count else event.y
    }

    private fun abortActiveDrawing() {
        if (activePoints.isNotEmpty() || activeStrokePage >= 0) {
            val p = activeStrokePage
            activePoints.clear()
            activePath.reset()
            activeStrokePage = -1
            if (p >= 0 && (currentMode == ToolMode.ERASER || currentMode == ToolMode.FOUNTAIN)) {
                invalidatePageInkBitmap(p)
            }
            invalidate()
        }
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        val action = event.actionMasked

        // Two-finger vertical slide works in ANY mode!
        if (action == MotionEvent.ACTION_POINTER_DOWN && event.pointerCount >= 2) {
            abortActiveDrawing()
            dragStickerId = -1L
            overScroller.forceFinished(true)
            isScrollingGesture = true
            scrollMoved = true
            lastScrollTouchY = averageTouchY(event)
            velocityTracker?.recycle()
            velocityTracker = VelocityTracker.obtain().apply { addMovement(event) }
            return true
        }

        if (isScrollingGesture || currentMode == ToolMode.SCROLL) {
            return handleVerticalScrollTouch(event)
        }

        if (currentMode == ToolMode.TEXT) {
            return handleTextTouch(event)
        }

        val (pageIdx, localX, localY) = screenToPageLocal(event.x, event.y)
        val t = event.eventTime

        // Cute stamps
        if (currentMode == ToolMode.STAMP) {
            if (action == MotionEvent.ACTION_DOWN) {
                parent?.requestDisallowInterceptTouchEvent(true)
                val size = currentBaseWidth * 7f + 22f
                val rec = StrokeRecord(
                    id = nextId(),
                    mode = ToolMode.STAMP,
                    color = currentColor,
                    width = size,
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

        when (action) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                overScroller.forceFinished(true)
                // Pause auto-convert while user is still writing next stroke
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
                        fountainLastW = currentBaseWidth
                        liveFountainPaint.color = currentColor
                        liveFountainPaint.strokeWidth = fountainLastW
                        getOrBuildPageInkBitmap(pageIdx, createIfEmpty = true)?.let { bmp ->
                            Canvas(bmp).drawPoint(localX, localY, liveFountainPaint)
                        }
                    }

                    ToolMode.ERASER -> {
                        val ew = effectiveWidth(ToolMode.ERASER, currentBaseWidth)
                        eraseLivePaint.strokeWidth = ew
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
                val pTop = pageTopDoc(activeStrokePage)
                val history = event.historySize
                for (i in 0 until history) {
                    val hx = (event.getHistoricalX(i) - sideMargin).coerceIn(0f, pageWidthPx.toFloat())
                    val hy = (event.getHistoricalY(i) + scrollYPos - pTop).coerceIn(0f, pageHeightPx.toFloat())
                    processMovePoint(hx, hy, event.getHistoricalEventTime(i))
                }
                val cx = (event.x - sideMargin).coerceIn(0f, pageWidthPx.toFloat())
                val cy = (event.y + scrollYPos - pTop).coerceIn(0f, pageHeightPx.toFloat())
                processMovePoint(cx, cy, t)
                invalidate()
                return true
            }

            MotionEvent.ACTION_UP -> {
                if (activePoints.isEmpty() || activeStrokePage < 0) return false
                val pIdx = activeStrokePage
                val pTop = pageTopDoc(pIdx)
                val fx = (event.x - sideMargin).coerceIn(0f, pageWidthPx.toFloat())
                val fy = (event.y + scrollYPos - pTop).coerceIn(0f, pageHeightPx.toFloat())
                activePoints.add(StrokePoint(fx, fy, t))

                val rawWidth = effectiveWidth(currentMode, currentBaseWidth)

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
                        val rec = StrokeRecord(nextId(), ToolMode.FOUNTAIN, currentColor, rawWidth, finalPts)
                        pageStrokes.getOrPut(pIdx) { mutableListOf() }.add(rec)
                        undoStack.add(HistoryAction.StrokeAdded(pIdx, rec))
                        redoStack.clear()
                        if (shapeSnapEnabled && finalPts.size != activePoints.size) {
                            invalidatePageInkBitmap(pIdx)
                        }
                        scheduleAutoConvert(pIdx, rec.id)
                    }

                    ToolMode.ERASER -> {
                        eraseLivePaint.strokeWidth = rawWidth
                        getOrBuildPageInkBitmap(pIdx, createIfEmpty = false)?.let { bmp ->
                            Canvas(bmp).drawLine(lastLocalX, lastLocalY, fx, fy, eraseLivePaint)
                        }
                        val rec = StrokeRecord(
                            nextId(),
                            ToolMode.ERASER,
                            Color.TRANSPARENT,
                            rawWidth,
                            activePoints.toList()
                        )
                        pageStrokes.getOrPut(pIdx) { mutableListOf() }.add(rec)
                        undoStack.add(HistoryAction.StrokeAdded(pIdx, rec))
                        redoStack.clear()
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
                        val rec = StrokeRecord(nextId(), currentMode, currentColor, rawWidth, finalPts)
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

    private fun handleVerticalScrollTouch(event: MotionEvent): Boolean {
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                overScroller.forceFinished(true)
                isScrollingGesture = true
                scrollMoved = false
                scrollTouchDownX = event.x
                scrollTouchDownY = event.y
                lastScrollTouchY = event.y
                velocityTracker?.recycle()
                velocityTracker = VelocityTracker.obtain().apply { addMovement(event) }
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                velocityTracker?.addMovement(event)
                val avgY = averageTouchY(event)
                val dy = lastScrollTouchY - avgY
                if (abs(event.y - scrollTouchDownY) > touchSlop || abs(event.x - scrollTouchDownX) > touchSlop) {
                    scrollMoved = true
                }
                scrollYPos = (scrollYPos + dy).coerceIn(0f, maxScrollY())
                lastScrollTouchY = avgY
                notifyVisiblePageIfNeeded()
                invalidate()
                return true
            }

            MotionEvent.ACTION_POINTER_UP -> {
                val upIdx = event.actionIndex
                lastScrollTouchY = averageTouchY(event, skipIndex = upIdx)
                return true
            }

            MotionEvent.ACTION_UP -> {
                velocityTracker?.addMovement(event)
                if (!scrollMoved && currentMode == ToolMode.SCROLL) {
                    // Single tap in Slide mode selects a text sticker for quick styling!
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
                    val vy = velocityTracker?.yVelocity ?: 0f
                    if (abs(vy) > minFlingVelocity) {
                        overScroller.fling(
                            0,
                            scrollYPos.toInt(),
                            0,
                            -vy.toInt(),
                            0,
                            0,
                            0,
                            maxScrollY().toInt()
                        )
                        postInvalidateOnAnimation()
                    }
                }
                velocityTracker?.recycle()
                velocityTracker = null
                isScrollingGesture = false
                return true
            }

            MotionEvent.ACTION_CANCEL -> {
                velocityTracker?.recycle()
                velocityTracker = null
                isScrollingGesture = false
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
                        val pTop = pageTopDoc(dragStickerPage)
                        val cx = (event.x - sideMargin)
                        val cy = (event.y + scrollYPos - pTop)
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
            val rect = RectF(
                s.x - pad,
                s.y - pad,
                s.x + layout.width + pad,
                s.y + layout.height + pad
            )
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
                val targetW = (currentBaseWidth * (1.42f - speed * 0.42f))
                    .coerceIn(currentBaseWidth * 0.42f, currentBaseWidth * 1.48f)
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
                eraseLivePaint.strokeWidth = effectiveWidth(ToolMode.ERASER, currentBaseWidth)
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
            mode == ToolMode.FOUNTAIN ||
            mode == ToolMode.GLOW ||
            mode == ToolMode.DASHED

    private fun effectiveWidth(mode: ToolMode, base: Float): Float = when (mode) {
        ToolMode.HIGHLIGHTER -> base * 4.5f + 10f
        ToolMode.ERASER -> base * 5.0f + 16f
        else -> base
    }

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

        var minX = Float.MAX_VALUE
        var maxX = Float.MIN_VALUE
        var minY = Float.MAX_VALUE
        var maxY = Float.MIN_VALUE
        for (p in pts) {
            minX = min(minX, p.x)
            maxX = max(maxX, p.x)
            minY = min(minY, p.y)
            maxY = max(maxY, p.y)
        }
        val boxW = maxX - minX
        val boxH = maxY - minY
        val diag = hypot(boxW, boxH)
        val endGap = hypot(last.x - first.x, last.y - first.y)

        if (boxW > 35f && boxH > 35f && endGap < diag * 0.35f) {
            val cx = (minX + maxX) / 2f
            val cy = (minY + maxY) / 2f
            val rx = boxW / 2f
            val ry = boxH / 2f
            var errSum = 0f
            for (p in pts) {
                val nx = (p.x - cx) / rx
                val ny = (p.y - cy) / ry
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

        val fontStyles = listOf(
            FontStyleSpec("Normal ✍️", "sans-serif"),
            FontStyleSpec("Casual 🌸", "casual"),
            FontStyleSpec("Serif 📖", "serif"),
            FontStyleSpec("Soft 🌷", "sans-serif-light"),
            FontStyleSpec("Neat 🎀", "sans-serif-medium"),
            FontStyleSpec("Mono ⌨️", "monospace")
        )

        fun resolveTypeface(fontIndex: Int, bold: Boolean, italic: Boolean): Typeface {
            val family = fontStyles.getOrNull(fontIndex)?.family ?: "sans-serif"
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

        fun buildTextLayout(
            s: TextSticker,
            pageW: Int,
            dm: DisplayMetrics
        ): StaticLayout {
            val tp = TextPaint(Paint.ANTI_ALIAS_FLAG).apply {
                color = s.color
                textSize = TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_SP, s.sizeSp, dm)
                typeface = resolveTypeface(s.fontIndex, s.bold, s.italic)
                isUnderlineText = s.underline
            }
            val maxW = (pageW - 36).coerceAtLeast(160)
            var longest = 0f
            for (line in s.text.split("\n")) {
                longest = max(longest, tp.measureText(line))
            }
            val layoutW = (longest + 22f).toInt().coerceIn(70, maxW)

            val isRtl = containsArabic(s.text)
            val align = when (s.align) {
                1 -> Layout.Alignment.ALIGN_CENTER
                2 -> if (isRtl) Layout.Alignment.ALIGN_OPPOSITE else Layout.Alignment.ALIGN_NORMAL
                else -> if (isRtl) Layout.Alignment.ALIGN_NORMAL else Layout.Alignment.ALIGN_OPPOSITE
            }
            val dir = if (isRtl) {
                TextDirectionHeuristics.RTL
            } else {
                TextDirectionHeuristics.FIRSTSTRONG_LTR
            }
            return StaticLayout.Builder.obtain(s.text, 0, s.text.length, tp, layoutW)
                .setAlignment(align)
                .setTextDirection(dir)
                .setIncludePad(false)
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
                        -pad,
                        -pad,
                        layout.width + pad,
                        layout.height + pad,
                        14f,
                        14f,
                        borderPaint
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
                    val p0 = pts[i - 1]
                    val p1 = pts[i]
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

                ToolMode.GLOW -> {
                    val glowColor = Color.argb(
                        75,
                        Color.red(record.color),
                        Color.green(record.color),
                        Color.blue(record.color)
                    )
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
                    val hiColor = Color.argb(
                        92,
                        Color.red(record.color),
                        Color.green(record.color),
                        Color.blue(record.color)
                    )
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
                if (rec.stampText != null) obj.put("s", rec.stampText)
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
                val stamp = if (obj.has("s")) obj.optString("s") else null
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
                out.add(StrokeRecord(id, mode, color, width, pts, stamp))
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
