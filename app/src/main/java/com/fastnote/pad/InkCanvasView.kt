package com.fastnote.pad

import android.view.HapticFeedbackConstants
import android.os.Looper
import android.os.Handler
import android.content.Context
import android.graphics.Bitmap
import android.graphics.BlendMode
import android.graphics.BlurMaskFilter
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.DashPathEffect
import android.graphics.Paint
import android.graphics.Path
import android.graphics.PorterDuff
import android.graphics.PorterDuffXfermode
import android.graphics.RectF
import android.graphics.Typeface
import android.os.Build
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
import java.io.File
import java.util.Locale
import java.util.concurrent.Executors
import kotlin.math.abs
import kotlin.math.atan2
import kotlin.math.cos
import kotlin.math.hypot
import kotlin.math.max
import kotlin.math.min
import kotlin.math.roundToInt
import kotlin.math.sin
import kotlin.math.sqrt

class InkCanvasView(context: Context) : View(context) {

    enum class ToolMode {
        PEN,
        PENCIL,
        FOUNTAIN,
        GLOW,
        DASHED,
        HIGHLIGHTER,
        ERASER,
        SHAPE,
        STAMP,
        TEXT,
        TAPE,
        READ_SCROLL
    }

    enum class ShapeKind(val label: String) {
        LINE("Line"),
        ARROW("Arrow"),
        RECT("Box"),
        OVAL("Oval"),
        TRIANGLE("Triangle")
    }

    enum class StabilizerLevel(val label: String, val alpha: Float) {
        OFF("Off", 1.0f),
        GENTLE("Gentle", 0.56f),
        STEADY("Steady", 0.34f)
    }

    enum class PaperStyle(val label: String) {
        WHITE("White"),
        CREAM("Cream"),
        PINK_LINED("Pink Lined"),
        GRID("Grid"),
        DOTTED("Dotted"),
        DARK("Night Dark")
    }

    data class FontStyleSpec(
        val label: String,
        val family: String,
        val isCustom: Boolean = false,
        val filePath: String? = null
    )

    data class StrokePoint(val x: Float, val y: Float, val t: Long)

    data class StrokeRecord(
        val id: Long,
        val mode: ToolMode,
        val color: Int,
        val width: Float,
        val alpha: Int = 255,
        val points: List<StrokePoint>,
        val shapeKind: ShapeKind = ShapeKind.LINE,
        val stampText: String? = null,
        val tapeHidden: Boolean = true
    )

    data class TextSticker(
        val id: Long,
        var text: String,
        var x: Float,
        var y: Float,
        var color: Int,
        var sizeSp: Float = 20f,
        var fontIndex: Int = 0,
        var bold: Boolean = false,
        var italic: Boolean = false,
        var underline: Boolean = false,
        var align: Int = 0 // 0=auto/right for Arabic, 1=center, 2=opposite/left
    )

    private sealed class HistoryAction {
        data class StrokeAdded(val page: Int, val stroke: StrokeRecord) : HistoryAction()
        data class StrokeRemoved(val page: Int, val stroke: StrokeRecord) : HistoryAction()
        data class StickerAdded(val page: Int, val sticker: TextSticker) : HistoryAction()
        data class StickerRemoved(val page: Int, val sticker: TextSticker) : HistoryAction()
        data class PageCleared(
            val page: Int,
            val oldStrokes: List<StrokeRecord>,
            val oldStickers: List<TextSticker>
        ) : HistoryAction()
        data class TapeToggled(
            val page: Int,
            val strokeId: Long,
            val oldHidden: Boolean,
            val newHidden: Boolean
        ) : HistoryAction()
    }

    // ==================== CALLBACKS ====================

    var onCanvasInteractionStarted: (() -> Unit)? = null
    var onPageChanged: ((Int, Int) -> Unit)? = null
    var onStickerSelected: ((Int, TextSticker?) -> Unit)? = null
    var onStickerDoubleTap: ((Int, TextSticker) -> Unit)? = null
    var onTextTapEmpty: ((Int, Float, Float) -> Unit)? = null
    var onContentChanged: (() -> Unit)? = null
    var onGestureUndoRedo: ((isRedo: Boolean, didAct: Boolean) -> Unit)? = null

    // ==================== DOCUMENT STATE ====================

    private val pageWidthPx = 1080
    private val pageHeightPx = 1440
    private val pageGapPx = 28

    private var pageCount = 1
    private var pdfMode = false
    private var paperStyle: PaperStyle = PaperStyle.PINK_LINED
    private var pdfPageProvider: ((pageIndex: Int, targetWidth: Int) -> Bitmap?)? = null

    private val pageStrokes = mutableMapOf<Int, MutableList<StrokeRecord>>()
    private val pageStickers = mutableMapOf<Int, MutableList<TextSticker>>()
    private val bookmarkedPages = mutableSetOf<Int>()

    private val undoStack = mutableListOf<HistoryAction>()
    private val redoStack = mutableListOf<HistoryAction>()

    private var idCounter = 1L
    private fun nextId(): Long = idCounter++

    // ==================== TOOL SETTINGS ====================

    private var currentMode: ToolMode = ToolMode.PEN
    private var lastWritingMode: ToolMode = ToolMode.PEN
    private var currentColor: Int = Color.parseColor("#3D1E32")
    private var currentPenWidth: Float = 5.5f
    private var currentHighlighterColor: Int = Color.parseColor("#FFE066")
    private var currentHighlighterWidth: Float = 26f
    private var currentHighlighterAlpha: Int = 118
    private var straightHighlighter: Boolean = false
    private var currentEraserWidth: Float = 30f
    private var strokeEraserEnabled: Boolean = false
    private var currentShapeKind: ShapeKind = ShapeKind.LINE
    private var currentStamp: String = "★"
    private var currentStampSize: Float = 54f
    private var currentTapeColor: Int = Color.parseColor("#F8BBD0")
    private var neatnessPasses: Int = 1
    private var stylusOnlyMode: Boolean = false
    private var contentDirty: Boolean = false
    private var stabilizerLevel: StabilizerLevel = StabilizerLevel.GENTLE
    private var stabX: Float = 0f
    private var stabY: Float = 0f
    private var holdStraightenEnabled: Boolean = true
    private var holdSnappedLine: Boolean = false
    private var holdAnchorX: Float = 0f
    private var holdAnchorY: Float = 0f
    private val holdHandler = Handler(Looper.getMainLooper())
    private val holdStraightenRunnable = Runnable { tryHoldStraightenActiveStroke() }
    private var multiTapStartTime: Long = 0L
    private var multiTapMaxPointers: Int = 0
    private var multiTapMoved: Boolean = false
    private var multiTapDownX: Float = 0f
    private var multiTapDownY: Float = 0f

    // ==================== VIEWPORT & GESTURES ====================

    private var zoomScale = 1.0f
    private val minZoom = 1.0f
    private val maxZoom = 4.0f
    private var scrollXPos = 0f
    private var scrollYPos = 0f
    private var lastReportedPage = -1

    private val overScroller = OverScroller(context)
    private val viewConfig = ViewConfiguration.get(context)
    private val touchSlop = viewConfig.scaledTouchSlop
    private val minFlingVelocity = viewConfig.scaledMinimumFlingVelocity
    private val maxFlingVelocity = viewConfig.scaledMaximumFlingVelocity
    private var velocityTracker: VelocityTracker? = null

    private var isMultiTouchGesture = false
    private var isScrollingGesture = false
    private var scrollMoved = false
    private var scrollTouchDownX = 0f
    private var scrollTouchDownY = 0f
    private var lastScrollTouchX = 0f
    private var lastScrollTouchY = 0f

    private var activeStrokePage = -1
    private val activePoints = mutableListOf<StrokePoint>()
    private val activePath = Path()
    private var activeStrokeStart: StrokePoint? = null
    private var activeStrokeEnd: StrokePoint? = null
    private var lastEraserX = -1000f
    private var lastEraserY = -1000f
    private var showEraserCursor = false
    private var strokeEraseDeletedAny = false

    private var selectedStickerPage = -1
    private var selectedStickerId = -1L
    private var dragStickerId = -1L
    private var dragStickerPage = -1
    private var dragStartOffsetX = 0f
    private var dragStartOffsetY = 0f
    private var lastStickerTapTime = 0L
    private var lastStickerTapId = -1L

    private val scaleDetector = ScaleGestureDetector(
        context,
        object : ScaleGestureDetector.SimpleOnScaleGestureListener() {
            override fun onScale(detector: ScaleGestureDetector): Boolean {
                val oldScale = zoomScale
                val newScale = (oldScale * detector.scaleFactor).coerceIn(minZoom, maxZoom)
                if (abs(newScale - oldScale) > 0.0001f) {
                    val contentX = (scrollXPos + detector.focusX) / oldScale
                    val contentY = (scrollYPos + detector.focusY) / oldScale
                    zoomScale = newScale
                    scrollXPos = (contentX * zoomScale - detector.focusX).coerceIn(0f, maxScrollX())
                    scrollYPos = (contentY * zoomScale - detector.focusY).coerceIn(0f, maxScrollY())
                    notifyViewportIfNeeded()
                    invalidate()
                }
                return true
            }
        }
    )

    // ==================== BITMAP CACHES (LOW-RAM LRU) ====================

    private val maxCachedInkPages = 4
    private val inkBitmaps = LinkedHashMap<Int, Bitmap>(8, 0.75f, true)
    private val hiBitmaps = LinkedHashMap<Int, Bitmap>(8, 0.75f, true)

    private val maxCachedPdfPages = 3
    private val pdfBitmaps = LinkedHashMap<Int, Bitmap>(6, 0.75f, true)
    private val pdfInFlight = mutableSetOf<Int>()
    private val pdfExecutor = Executors.newSingleThreadExecutor()

    private val paperPaint = Paint(Paint.ANTI_ALIAS_FLAG)
    private val rulePaint = Paint(Paint.ANTI_ALIAS_FLAG)
    private val shadowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.argb(28, 84, 39, 64)
        style = Paint.Style.FILL
    }
    private val hiCompositePaint = Paint(Paint.ANTI_ALIAS_FLAG or Paint.FILTER_BITMAP_FLAG).apply {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
            blendMode = BlendMode.MULTIPLY
        }
    }
    private val liveStrokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.STROKE
        strokeJoin = Paint.Join.ROUND
        strokeCap = Paint.Cap.ROUND
    }
    private val liveFillPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        style = Paint.Style.FILL
    }
    private val badgePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        textSize = 30f
        textAlign = Paint.Align.CENTER
    }
    private val selRectPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#E91E63")
        style = Paint.Style.STROKE
        strokeWidth = 3f
        pathEffect = DashPathEffect(floatArrayOf(10f, 8f), 0f)
    }
    private val eraserCursorPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.argb(180, 233, 30, 99)
        style = Paint.Style.STROKE
        strokeWidth = 2.5f
    }

    init {
        initCustomFonts(context)
        isFocusable = true
        isFocusableInTouchMode = true
    }

    // ==================== PUBLIC API ====================

    fun getPageWidthPx(): Int = pageWidthPx
    fun getPageHeightPx(): Int = pageHeightPx
    fun getPageCount(): Int = pageCount
    fun isPdfMode(): Boolean = pdfMode
    fun getPaperStyle(): PaperStyle = paperStyle
    fun getMode(): ToolMode = currentMode
    fun getLastWritingMode(): ToolMode = lastWritingMode
    fun getColor(): Int = currentColor
    fun getPenWidth(): Float = currentPenWidth
    fun getHighlighterColor(): Int = currentHighlighterColor
    fun getHighlighterWidth(): Float = currentHighlighterWidth
    fun getHighlighterAlpha(): Int = currentHighlighterAlpha
    fun isStraightHighlighter(): Boolean = straightHighlighter
    fun getEraserWidth(): Float = currentEraserWidth
    fun isStrokeEraserEnabled(): Boolean = strokeEraserEnabled
    fun getShapeKind(): ShapeKind = currentShapeKind
    fun getStamp(): String = currentStamp
    fun getStampSize(): Float = currentStampSize
    fun getTapeColor(): Int = currentTapeColor
    fun getNeatnessPasses(): Int = neatnessPasses
    fun isStylusOnlyMode(): Boolean = stylusOnlyMode

    fun setStabilizerLevel(level: StabilizerLevel) {
        stabilizerLevel = level
    }

    fun getStabilizerLevel(): StabilizerLevel = stabilizerLevel

    fun setHoldStraightenEnabled(enabled: Boolean) {
        holdStraightenEnabled = enabled
    }

    fun isHoldStraightenEnabled(): Boolean = holdStraightenEnabled

    fun isDirty(): Boolean = contentDirty

    fun markClean() {
        contentDirty = false
    }
    fun getZoomScale(): Float = zoomScale
    fun getSelectedStickerId(): Long = selectedStickerId
    fun getSelectedStickerPage(): Int = selectedStickerPage

    fun setMode(mode: ToolMode) {
        abortActiveDrawing()
        if (mode != ToolMode.READ_SCROLL) {
            lastWritingMode = mode
        }
        currentMode = mode
        if (mode != ToolMode.TEXT) {
            clearStickerSelection()
        }
        invalidate()
    }

    fun setColor(color: Int) {
        currentColor = color
    }

    fun setPenWidth(w: Float) {
        currentPenWidth = w.coerceIn(1.5f, 28f)
    }

    fun setHighlighterColor(color: Int) {
        currentHighlighterColor = color
    }

    fun setHighlighterWidth(w: Float) {
        currentHighlighterWidth = w.coerceIn(10f, 64f)
    }

    fun setHighlighterAlpha(alpha: Int) {
        currentHighlighterAlpha = alpha.coerceIn(40, 210)
    }

    fun setStraightHighlighter(enabled: Boolean) {
        straightHighlighter = enabled
    }

    fun setEraserWidth(w: Float) {
        currentEraserWidth = w.coerceIn(10f, 90f)
    }

    fun setStrokeEraserEnabled(enabled: Boolean) {
        strokeEraserEnabled = enabled
    }

    fun setShapeKind(kind: ShapeKind) {
        currentShapeKind = kind
    }

    fun setStamp(symbol: String) {
        currentStamp = symbol
    }

    fun setStampSize(size: Float) {
        currentStampSize = size.coerceIn(24f, 120f)
    }

    fun setTapeColor(color: Int) {
        currentTapeColor = color
    }

    fun setNeatnessPasses(passes: Int) {
        neatnessPasses = passes.coerceIn(0, 3)
    }

    fun setStylusOnlyMode(enabled: Boolean) {
        stylusOnlyMode = enabled
    }

    fun setPaperStyle(style: PaperStyle) {
        paperStyle = style
        invalidate()
    }

    fun setPdfPageProvider(provider: ((Int, Int) -> Bitmap?)?) {
        pdfPageProvider = provider
        clearPdfBitmaps()
        invalidate()
    }

    fun setPdfPageCount(count: Int) {
        pdfMode = true
        pageCount = max(1, count)
        pageStrokes.clear()
        pageStickers.clear()
        bookmarkedPages.clear()
        undoStack.clear()
        redoStack.clear()
        clearAllBitmaps()
        clearStickerSelection()
        scrollXPos = 0f
        scrollYPos = 0f
        zoomScale = 1.0f
        notifyViewportIfNeeded()
        invalidate()
    }

    fun startBlankNotebook(style: PaperStyle = paperStyle) {
        pdfMode = false
        pdfPageProvider = null
        paperStyle = style
        pageCount = 1
        pageStrokes.clear()
        pageStickers.clear()
        bookmarkedPages.clear()
        undoStack.clear()
        redoStack.clear()
        clearAllBitmaps()
        clearStickerSelection()
        scrollXPos = 0f
        scrollYPos = 0f
        zoomScale = 1.0f
        notifyViewportIfNeeded()
        invalidate()
    }

    fun addBlankPage(): Int {
        pageCount++
        val newIndex = pageCount - 1
        scrollToPage(newIndex)
        contentDirty = true
        onContentChanged?.invoke()
        notifyViewportIfNeeded()
        invalidate()
        return newIndex
    }

    fun insertBlankPageAt(index: Int): Int {
        val target = index.coerceIn(0, pageCount)
        shiftPagesUpFrom(target)
        pageCount++
        clearAllBitmaps()
        scrollToPage(target)
        contentDirty = true
        onContentChanged?.invoke()
        notifyViewportIfNeeded()
        invalidate()
        return target
    }

    fun duplicatePage(index: Int): Int {
        val src = index.coerceIn(0, pageCount - 1)
        val dst = src + 1
        shiftPagesUpFrom(dst)
        pageCount++
        val copiedStrokes = pageStrokes[src]?.map { it.copy(id = nextId(), points = it.points.toList()) }?.toMutableList()
        if (copiedStrokes != null) pageStrokes[dst] = copiedStrokes
        val copiedStickers = pageStickers[src]?.map { it.copy(id = nextId()) }?.toMutableList()
        if (copiedStickers != null) pageStickers[dst] = copiedStickers
        if (bookmarkedPages.contains(src)) bookmarkedPages.add(dst)
        clearAllBitmaps()
        scrollToPage(dst)
        contentDirty = true
        onContentChanged?.invoke()
        notifyViewportIfNeeded()
        invalidate()
        return dst
    }

    fun deletePage(index: Int): Boolean {
        if (pdfMode || pageCount <= 1) return false
        val target = index.coerceIn(0, pageCount - 1)
        pageStrokes.remove(target)
        pageStickers.remove(target)
        bookmarkedPages.remove(target)
        val newStrokes = mutableMapOf<Int, MutableList<StrokeRecord>>()
        for ((k, v) in pageStrokes) {
            newStrokes[if (k > target) k - 1 else k] = v
        }
        pageStrokes.clear(); pageStrokes.putAll(newStrokes)
        val newStickers = mutableMapOf<Int, MutableList<TextSticker>>()
        for ((k, v) in pageStickers) {
            newStickers[if (k > target) k - 1 else k] = v
        }
        pageStickers.clear(); pageStickers.putAll(newStickers)
        val newBookmarks = bookmarkedPages.map { if (it > target) it - 1 else it }.toSet()
        bookmarkedPages.clear(); bookmarkedPages.addAll(newBookmarks)
        pageCount--
        undoStack.clear()
        redoStack.clear()
        clearAllBitmaps()
        clearStickerSelection()
        scrollYPos = scrollYPos.coerceIn(0f, maxScrollY())
        contentDirty = true
        onContentChanged?.invoke()
        notifyViewportIfNeeded()
        invalidate()
        return true
    }

    fun toggleBookmark(pageIndex: Int): Boolean {
        val added = if (bookmarkedPages.contains(pageIndex)) {
            bookmarkedPages.remove(pageIndex); false
        } else {
            bookmarkedPages.add(pageIndex); true
        }
        contentDirty = true
        onContentChanged?.invoke()
        invalidate()
        return added
    }

    fun isPageBookmarked(pageIndex: Int): Boolean = bookmarkedPages.contains(pageIndex)

    fun getBookmarkedPages(): List<Int> = bookmarkedPages.sorted()

    fun hasAnyContent(): Boolean {
        if (pageStrokes.values.any { it.isNotEmpty() }) return true
        if (pageStickers.values.any { it.isNotEmpty() }) return true
        return false
    }

    fun getStrokesSnapshot(pageIndex: Int): List<StrokeRecord> =
        pageStrokes[pageIndex]?.toList().orEmpty()

    fun getStickersSnapshot(pageIndex: Int): List<TextSticker> =
        pageStickers[pageIndex]?.map { it.copy() }.orEmpty()

    fun addOrUpdateSticker(pageIndex: Int, sticker: TextSticker, isNew: Boolean) {
        val idx = pageIndex.coerceIn(0, pageCount - 1)
        val list = pageStrokes // untouched
        val stickers = pageStickers.getOrPut(idx) { mutableListOf() }
        if (isNew || stickers.none { it.id == sticker.id }) {
            val saved = if (sticker.id <= 0L) sticker.copy(id = nextId()) else sticker.copy()
            stickers.add(saved)
            undoStack.add(HistoryAction.StickerAdded(idx, saved.copy()))
            redoStack.clear()
            selectedStickerPage = idx
            selectedStickerId = saved.id
            onStickerSelected?.invoke(idx, saved.copy())
        } else {
            val pos = stickers.indexOfFirst { it.id == sticker.id }
            if (pos >= 0) {
                stickers[pos] = sticker.copy()
                selectedStickerPage = idx
                selectedStickerId = sticker.id
                onStickerSelected?.invoke(idx, sticker.copy())
            }
        }
        list.hashCode()
        contentDirty = true
        onContentChanged?.invoke()
        invalidate()
    }

    fun deleteSelectedSticker(): Boolean {
        if (selectedStickerPage < 0 || selectedStickerId < 0L) return false
        val list = pageStickers[selectedStickerPage] ?: return false
        val pos = list.indexOfFirst { it.id == selectedStickerId }
        if (pos < 0) return false
        val removed = list.removeAt(pos)
        undoStack.add(HistoryAction.StickerRemoved(selectedStickerPage, removed.copy()))
        redoStack.clear()
        clearStickerSelection()
        contentDirty = true
        onContentChanged?.invoke()
        invalidate()
        return true
    }

    fun clearStickerSelection() {
        selectedStickerPage = -1
        selectedStickerId = -1L
        onStickerSelected?.invoke(-1, null)
    }

    fun revealAllTapesOnPage(pageIndex: Int) {
        setTapesHiddenOnPage(pageIndex, hidden = false)
    }

    fun hideAllTapesOnPage(pageIndex: Int) {
        setTapesHiddenOnPage(pageIndex, hidden = true)
    }

    private fun setTapesHiddenOnPage(pageIndex: Int, hidden: Boolean) {
        val list = pageStrokes[pageIndex] ?: return
        var changed = false
        for (i in list.indices) {
            val r = list[i]
            if (r.mode == ToolMode.TAPE && r.tapeHidden != hidden) {
                list[i] = r.copy(tapeHidden = hidden)
                changed = true
            }
        }
        if (changed) {
            rebuildPageCache(pageIndex)
            contentDirty = true
        onContentChanged?.invoke()
            invalidate()
        }
    }

    fun undo() {
        if (undoStack.isEmpty()) return
        val act = undoStack.removeAt(undoStack.lastIndex)
        when (act) {
            is HistoryAction.StrokeAdded -> {
                pageStrokes[act.page]?.removeAll { it.id == act.stroke.id }
                rebuildPageCache(act.page)
            }
            is HistoryAction.StrokeRemoved -> {
                pageStrokes.getOrPut(act.page) { mutableListOf() }.add(act.stroke)
                rebuildPageCache(act.page)
            }
            is HistoryAction.StickerAdded -> {
                pageStickers[act.page]?.removeAll { it.id == act.sticker.id }
                if (selectedStickerId == act.sticker.id) clearStickerSelection()
            }
            is HistoryAction.StickerRemoved -> {
                pageStickers.getOrPut(act.page) { mutableListOf() }.add(act.sticker.copy())
            }
            is HistoryAction.PageCleared -> {
                pageStrokes[act.page] = act.oldStrokes.toMutableList()
                pageStickers[act.page] = act.oldStickers.map { it.copy() }.toMutableList()
                rebuildPageCache(act.page)
            }
            is HistoryAction.TapeToggled -> {
                toggleTapeState(act.page, act.strokeId, act.oldHidden)
            }
        }
        redoStack.add(act)
        contentDirty = true
        onContentChanged?.invoke()
        invalidate()
    }

    fun redo() {
        if (redoStack.isEmpty()) return
        val act = redoStack.removeAt(redoStack.lastIndex)
        when (act) {
            is HistoryAction.StrokeAdded -> {
                pageStrokes.getOrPut(act.page) { mutableListOf() }.add(act.stroke)
                rebuildPageCache(act.page)
            }
            is HistoryAction.StrokeRemoved -> {
                pageStrokes[act.page]?.removeAll { it.id == act.stroke.id }
                rebuildPageCache(act.page)
            }
            is HistoryAction.StickerAdded -> {
                pageStickers.getOrPut(act.page) { mutableListOf() }.add(act.sticker.copy())
            }
            is HistoryAction.StickerRemoved -> {
                pageStickers[act.page]?.removeAll { it.id == act.sticker.id }
                if (selectedStickerId == act.sticker.id) clearStickerSelection()
            }
            is HistoryAction.PageCleared -> {
                pageStrokes[act.page]?.clear()
                pageStickers[act.page]?.clear()
                rebuildPageCache(act.page)
            }
            is HistoryAction.TapeToggled -> {
                toggleTapeState(act.page, act.strokeId, act.newHidden)
            }
        }
        undoStack.add(act)
        contentDirty = true
        onContentChanged?.invoke()
        invalidate()
    }

    fun clearPage(pageIndex: Int = getCurrentVisiblePage()) {
        val oldStrokes = pageStrokes[pageIndex]?.toList().orEmpty()
        val oldStickers = pageStickers[pageIndex]?.map { it.copy() }.orEmpty()
        if (oldStrokes.isEmpty() && oldStickers.isEmpty()) return
        undoStack.add(HistoryAction.PageCleared(pageIndex, oldStrokes, oldStickers))
        redoStack.clear()
        pageStrokes[pageIndex]?.clear()
        pageStickers[pageIndex]?.clear()
        if (selectedStickerPage == pageIndex) clearStickerSelection()
        rebuildPageCache(pageIndex)
        contentDirty = true
        onContentChanged?.invoke()
        invalidate()
    }

    fun getCurrentVisiblePage(): Int {
        if (height <= 0) return 0
        val centerYDoc = (scrollYPos + height * 0.45f) / max(0.01f, zoomScale * fitScale())
        val stride = pageHeightPx + pageGapPx
        return (centerYDoc / stride).toInt().coerceIn(0, max(0, pageCount - 1))
    }

    fun scrollToPage(pageIndex: Int) {
        val target = pageIndex.coerceIn(0, max(0, pageCount - 1))
        val s = fitScale() * zoomScale
        val y = target * (pageHeightPx + pageGapPx) * s
        scrollYPos = y.coerceIn(0f, maxScrollY())
        notifyViewportIfNeeded()
        invalidate()
    }

    fun setZoomCentered(targetZoom: Float) {
        val clamped = targetZoom.coerceIn(minZoom, maxZoom)
        val cx = width * 0.5f
        val cy = height * 0.5f
        val docX = (scrollXPos + cx) / zoomScale
        val docY = (scrollYPos + cy) / zoomScale
        zoomScale = clamped
        scrollXPos = (docX * zoomScale - cx).coerceIn(0f, maxScrollX())
        scrollYPos = (docY * zoomScale - cy).coerceIn(0f, maxScrollY())
        notifyViewportIfNeeded()
        invalidate()
    }

    fun exportInkForRecognition(pageIndex: Int = getCurrentVisiblePage()): Ink {
        val builder = Ink.builder()
        val strokes = pageStrokes[pageIndex].orEmpty()
        for (rec in strokes) {
            if (rec.mode == ToolMode.HIGHLIGHTER ||
                rec.mode == ToolMode.ERASER ||
                rec.mode == ToolMode.STAMP ||
                rec.mode == ToolMode.SHAPE ||
                rec.mode == ToolMode.TAPE
            ) continue
            if (rec.points.isEmpty()) continue
            val sb = Ink.Stroke.builder()
            for (p in rec.points) {
                sb.addPoint(Ink.Point.create(p.x, p.y, p.t))
            }
            builder.addStroke(sb.build())
        }
        return builder.build()
    }

    fun renderPageThumbnail(pageIndex: Int, thumbWidth: Int, pdfBg: Bitmap?): Bitmap {
        val tw = thumbWidth.coerceIn(80, 320)
        val th = (tw * (pageHeightPx.toFloat() / pageWidthPx.toFloat())).roundToInt().coerceAtLeast(100)
        val out = Bitmap.createBitmap(tw, th, Bitmap.Config.ARGB_8888)
        val c = Canvas(out)
        val scale = tw.toFloat() / pageWidthPx.toFloat()
        if (pdfBg != null && !pdfBg.isRecycled) {
            c.drawColor(Color.WHITE)
            c.drawBitmap(pdfBg, null, RectF(0f, 0f, tw.toFloat(), th.toFloat()), null)
        } else {
            c.save()
            c.scale(scale, scale)
            drawPaperBackground(c, pageWidthPx.toFloat(), pageHeightPx.toFloat(), paperStyle)
            c.restore()
        }
        c.save()
        c.scale(scale, scale)
        val strokes = pageStrokes[pageIndex].orEmpty()
        for (rec in strokes) {
            if (rec.mode != ToolMode.ERASER) {
                drawStrokeRecord(c, rec)
            }
        }
        drawTextStickers(c, pageStickers[pageIndex].orEmpty(), pageWidthPx, resources.displayMetrics)
        c.restore()
        return out
    }

    // ==================== SERIALIZATION ====================

    fun toJsonString(title: String = "Study Note"): String {
        val root = JSONObject()
        root.put("version", 6)
        root.put("title", title)
        root.put("paperStyle", paperStyle.name)
        root.put("pageCount", pageCount)

        val bmArr = JSONArray()
        bookmarkedPages.sorted().forEach { bmArr.put(it) }
        root.put("bookmarks", bmArr)

        val pagesArr = JSONArray()
        val activePageKeys = (pageStrokes.keys + pageStickers.keys).toSortedSet()
        for (pIdx in activePageKeys) {
            val sList = pageStrokes[pIdx].orEmpty()
            val tList = pageStickers[pIdx].orEmpty()
            if (sList.isEmpty() && tList.isEmpty()) continue
            val pObj = JSONObject()
            pObj.put("index", pIdx)

            val stArr = JSONArray()
            for (r in sList) {
                val o = JSONObject()
                o.put("id", r.id)
                o.put("m", r.mode.name)
                o.put("c", r.color)
                o.put("w", r.width.toDouble())
                o.put("a", r.alpha)
                o.put("sh", r.shapeKind.name)
                if (r.stampText != null) o.put("st", r.stampText)
                if (r.mode == ToolMode.TAPE) o.put("th", r.tapeHidden)
                val ptArr = JSONArray()
                for (pt in r.points) {
                    val pa = JSONArray()
                    pa.put(pt.x.toDouble()); pa.put(pt.y.toDouble()); pa.put(pt.t)
                    ptArr.put(pa)
                }
                o.put("pts", ptArr)
                stArr.put(o)
            }
            pObj.put("strokes", stArr)

            val tkArr = JSONArray()
            for (s in tList) {
                val o = JSONObject()
                o.put("id", s.id)
                o.put("tx", s.text)
                o.put("x", s.x.toDouble())
                o.put("y", s.y.toDouble())
                o.put("c", s.color)
                o.put("sz", s.sizeSp.toDouble())
                o.put("fi", s.fontIndex)
                o.put("b", s.bold)
                o.put("i", s.italic)
                o.put("u", s.underline)
                o.put("al", s.align)
                tkArr.put(o)
            }
            pObj.put("stickers", tkArr)
            pagesArr.put(pObj)
        }
        root.put("pages", pagesArr)
        return root.toString()
    }

    fun loadFromJsonString(raw: String, annotationsOnly: Boolean = false): String {
        val root = JSONObject(raw)
        val title = root.optString("title", "Study Note")
        if (!annotationsOnly) {
            pdfMode = false
            pdfPageProvider = null
            val styleName = root.optString("paperStyle", PaperStyle.PINK_LINED.name)
            paperStyle = try {
                PaperStyle.valueOf(styleName)
            } catch (_: Exception) {
                PaperStyle.PINK_LINED
            }
            pageCount = max(1, root.optInt("pageCount", 1))
        }
        pageStrokes.clear()
        pageStickers.clear()
        bookmarkedPages.clear()
        undoStack.clear()
        redoStack.clear()
        clearStickerSelection()

        var maxSeenId = 1L
        val bmArr = root.optJSONArray("bookmarks")
        if (bmArr != null) {
            for (i in 0 until bmArr.length()) {
                val p = bmArr.optInt(i, -1)
                if (p in 0 until pageCount) bookmarkedPages.add(p)
            }
        }

        val pagesArr = root.optJSONArray("pages")
        if (pagesArr != null) {
            for (i in 0 until pagesArr.length()) {
                val pObj = pagesArr.optJSONObject(i) ?: continue
                val pIdx = pObj.optInt("index", -1)
                if (pIdx < 0) continue
                if (!annotationsOnly && pIdx >= pageCount) pageCount = pIdx + 1

                val stArr = pObj.optJSONArray("strokes")
                if (stArr != null) {
                    val list = mutableListOf<StrokeRecord>()
                    for (j in 0 until stArr.length()) {
                        val o = stArr.optJSONObject(j) ?: continue
                        val sid = o.optLong("id", nextId())
                        maxSeenId = max(maxSeenId, sid + 1)
                        val mode = try {
                            ToolMode.valueOf(o.optString("m", ToolMode.PEN.name))
                        } catch (_: Exception) {
                            ToolMode.PEN
                        }
                        val shape = try {
                            ShapeKind.valueOf(o.optString("sh", ShapeKind.LINE.name))
                        } catch (_: Exception) {
                            ShapeKind.LINE
                        }
                        val ptsJson = o.optJSONArray("pts")
                        val pts = mutableListOf<StrokePoint>()
                        if (ptsJson != null) {
                            for (k in 0 until ptsJson.length()) {
                                val pa = ptsJson.optJSONArray(k) ?: continue
                                pts.add(
                                    StrokePoint(
                                        pa.optDouble(0, 0.0).toFloat(),
                                        pa.optDouble(1, 0.0).toFloat(),
                                        pa.optLong(2, 0L)
                                    )
                                )
                            }
                        }
                        list.add(
                            StrokeRecord(
                                id = sid,
                                mode = mode,
                                color = o.optInt("c", Color.BLACK),
                                width = o.optDouble("w", 5.0).toFloat(),
                                alpha = o.optInt("a", 255),
                                points = pts,
                                shapeKind = shape,
                                stampText = if (o.has("st")) o.optString("st") else null,
                                tapeHidden = o.optBoolean("th", true)
                            )
                        )
                    }
                    pageStrokes[pIdx] = list
                }

                val tkArr = pObj.optJSONArray("stickers")
                if (tkArr != null) {
                    val list = mutableListOf<TextSticker>()
                    for (j in 0 until tkArr.length()) {
                        val o = tkArr.optJSONObject(j) ?: continue
                        val sid = o.optLong("id", nextId())
                        maxSeenId = max(maxSeenId, sid + 1)
                        list.add(
                            TextSticker(
                                id = sid,
                                text = o.optString("tx", ""),
                                x = o.optDouble("x", 80.0).toFloat(),
                                y = o.optDouble("y", 100.0).toFloat(),
                                color = o.optInt("c", Color.BLACK),
                                sizeSp = o.optDouble("sz", 20.0).toFloat(),
                                fontIndex = o.optInt("fi", 0),
                                bold = o.optBoolean("b", false),
                                italic = o.optBoolean("i", false),
                                underline = o.optBoolean("u", false),
                                align = o.optInt("al", 0)
                            )
                        )
                    }
                    pageStickers[pIdx] = list
                }
            }
        }
        idCounter = max(idCounter, maxSeenId)
        clearAllBitmaps()
        if (!annotationsOnly) {
            scrollXPos = 0f
            scrollYPos = 0f
            zoomScale = 1.0f
        }
        notifyViewportIfNeeded()
        invalidate()
        return title
    }

    // ==================== LAYOUT & COORDINATE MAPPING ====================

    private fun fitScale(): Float {
        if (width <= 0) return 1f
        val horizontalMargin = 28f
        return ((width - horizontalMargin).coerceAtLeast(100f)) / pageWidthPx.toFloat()
    }

    private fun totalScale(): Float = fitScale() * zoomScale

    private fun pageLeftScreen(s: Float): Float {
        val scaledW = pageWidthPx * s
        return if (scaledW < width) {
            (width - scaledW) * 0.5f
        } else {
            -scrollXPos
        }
    }

    private fun totalDocHeightPx(): Float =
        pageCount * pageHeightPx.toFloat() + max(0, pageCount - 1) * pageGapPx.toFloat()

    private fun maxScrollX(): Float {
        val scaledW = pageWidthPx * totalScale()
        return max(0f, scaledW - width)
    }

    private fun maxScrollY(): Float {
        val scaledH = totalDocHeightPx() * totalScale()
        return max(0f, scaledH + 140f - height)
    }

    private fun screenToPageLocal(sx: Float, sy: Float): Triple<Int, Float, Float> {
        val s = max(0.01f, totalScale())
        val left = pageLeftScreen(s)
        val localX = ((sx - left) / s).coerceIn(0f, pageWidthPx.toFloat())
        val docY = (sy + scrollYPos) / s
        val stride = (pageHeightPx + pageGapPx).toFloat()
        val pageIdx = (docY / stride).toInt().coerceIn(0, max(0, pageCount - 1))
        val localY = (docY - pageIdx * stride).coerceIn(0f, pageHeightPx.toFloat())
        return Triple(pageIdx, localX, localY)
    }

    private fun notifyViewportIfNeeded() {
        val cur = getCurrentVisiblePage()
        if (cur != lastReportedPage) {
            lastReportedPage = cur
            onPageChanged?.invoke(cur, pageCount)
        }
    }

    override fun onSizeChanged(w: Int, h: Int, oldw: Int, oldh: Int) {
        super.onSizeChanged(w, h, oldw, oldh)
        scrollXPos = scrollXPos.coerceIn(0f, maxScrollX())
        scrollYPos = scrollYPos.coerceIn(0f, maxScrollY())
        notifyViewportIfNeeded()
    }

    override fun computeScroll() {
        if (overScroller.computeScrollOffset()) {
            scrollXPos = overScroller.currX.toFloat().coerceIn(0f, maxScrollX())
            scrollYPos = overScroller.currY.toFloat().coerceIn(0f, maxScrollY())
            notifyViewportIfNeeded()
            postInvalidateOnAnimation()
        }
    }

    // ==================== DRAWING ====================

    override fun onDraw(canvas: Canvas) {
        super.onDraw(canvas)
        val isDark = paperStyle == PaperStyle.DARK && !pdfMode
        canvas.drawColor(if (isDark) Color.parseColor("#131318") else Color.parseColor("#FBEBF1"))

        val s = totalScale()
        val left = pageLeftScreen(s)
        val stride = (pageHeightPx + pageGapPx).toFloat()
        val visTopDoc = scrollYPos / max(0.01f, s) - 40f
        val visBotDoc = (scrollYPos + height) / max(0.01f, s) + 40f

        val firstPage = (visTopDoc / stride).toInt().coerceIn(0, max(0, pageCount - 1))
        val lastPage = (visBotDoc / stride).toInt().coerceIn(0, max(0, pageCount - 1))

        for (pIdx in firstPage..lastPage) {
            val topDoc = pIdx * stride
            val topScreen = topDoc * s - scrollYPos

            canvas.save()
            canvas.translate(left, topScreen)
            canvas.scale(s, s)

            // Subtle page drop shadow
            canvas.drawRoundRect(
                RectF(4f, 6f, pageWidthPx + 4f, pageHeightPx + 6f),
                10f, 10f, shadowPaint
            )

            // Background: PDF page or paper style
            if (pdfMode) {
                paperPaint.color = Color.WHITE
                canvas.drawRect(0f, 0f, pageWidthPx.toFloat(), pageHeightPx.toFloat(), paperPaint)
                val pdfBmp = getOrRequestPdfBitmap(pIdx)
                if (pdfBmp != null && !pdfBmp.isRecycled) {
                    canvas.drawBitmap(
                        pdfBmp,
                        null,
                        RectF(0f, 0f, pageWidthPx.toFloat(), pageHeightPx.toFloat()),
                        null
                    )
                } else {
                    badgePaint.color = Color.parseColor("#B0889C")
                    canvas.drawText(
                        "Loading page ${pIdx + 1}…",
                        pageWidthPx * 0.5f,
                        pageHeightPx * 0.5f,
                        badgePaint
                    )
                }
            } else {
                drawPaperBackground(canvas, pageWidthPx.toFloat(), pageHeightPx.toFloat(), paperStyle)
            }

            // Highlighter layer with Multiply blending so black PDF text stays razor crisp
            val hiBmp = getOrBuildLayerBitmap(pIdx, isHighlighter = true, createIfEmpty = false)
            if (hiBmp != null && !hiBmp.isRecycled) {
                canvas.drawBitmap(hiBmp, 0f, 0f, hiCompositePaint)
            }

            // Live straight highlighter preview
            if (activeStrokePage == pIdx &&
                currentMode == ToolMode.HIGHLIGHTER &&
                straightHighlighter &&
                activeStrokeStart != null &&
                activeStrokeEnd != null
            ) {
                val p0 = activeStrokeStart!!
                val p1 = activeStrokeEnd!!
                liveStrokePaint.color = applyAlpha(currentHighlighterColor, currentHighlighterAlpha)
                liveStrokePaint.strokeWidth = currentHighlighterWidth
                liveStrokePaint.pathEffect = null
                canvas.drawLine(p0.x, p0.y, p1.x, p1.y, liveStrokePaint)
            }

            // Ink / Shapes / Stamps / Tapes layer
            val inkBmp = getOrBuildLayerBitmap(pIdx, isHighlighter = false, createIfEmpty = false)
            if (inkBmp != null && !inkBmp.isRecycled) {
                canvas.drawBitmap(inkBmp, 0f, 0f, null)
            }

            // Live active freehand/shape/tape preview
            if (activeStrokePage == pIdx) {
                drawLivePreview(canvas)
            }

            // RTL Arabic & English Text stickers
            drawTextStickers(canvas, pageStickers[pIdx].orEmpty(), pageWidthPx, resources.displayMetrics)

            // Selected sticker outline
            if (selectedStickerPage == pIdx && selectedStickerId >= 0L) {
                val sel = pageStickers[pIdx]?.firstOrNull { it.id == selectedStickerId }
                if (sel != null) {
                    val lay = buildTextLayout(sel, pageWidthPx, resources.displayMetrics)
                    canvas.drawRoundRect(
                        RectF(sel.x - 10f, sel.y - 8f, sel.x + lay.width + 10f, sel.y + lay.height + 8f),
                        10f, 10f, selRectPaint
                    )
                }
            }

            // Eraser indicator circle
            if (showEraserCursor && currentMode == ToolMode.ERASER && activeStrokePage == pIdx) {
                canvas.drawCircle(lastEraserX, lastEraserY, currentEraserWidth * 0.5f, eraserCursorPaint)
            }

            // Gold star bookmark badge in top-right corner of page
            if (bookmarkedPages.contains(pIdx)) {
                badgePaint.color = Color.parseColor("#FFB300")
                badgePaint.textSize = 40f
                canvas.drawText("★", pageWidthPx - 44f, 52f, badgePaint)
                badgePaint.textSize = 30f
            }

            canvas.restore()
        }
    }

    private fun drawLivePreview(canvas: Canvas) {
        when (currentMode) {
            ToolMode.SHAPE -> {
                val s = activeStrokeStart ?: return
                val e = activeStrokeEnd ?: return
                drawStrokeRecord(
                    canvas,
                    StrokeRecord(0L, ToolMode.SHAPE, currentColor, currentPenWidth, 255, listOf(s, e), currentShapeKind)
                )
            }
            ToolMode.TAPE -> {
                val s = activeStrokeStart ?: return
                val e = activeStrokeEnd ?: return
                drawTapeRect(canvas, s.x, s.y, e.x, e.y, currentTapeColor, hidden = true)
            }
            ToolMode.HIGHLIGHTER -> {
                if (!straightHighlighter && !activePath.isEmpty) {
                    liveStrokePaint.color = applyAlpha(currentHighlighterColor, currentHighlighterAlpha)
                    liveStrokePaint.strokeWidth = currentHighlighterWidth
                    liveStrokePaint.pathEffect = null
                    canvas.drawPath(activePath, liveStrokePaint)
                }
            }
            ToolMode.GLOW -> {
                if (!activePath.isEmpty) {
                    liveStrokePaint.pathEffect = null
                    liveStrokePaint.color = applyAlpha(currentColor, 78)
                    liveStrokePaint.strokeWidth = currentPenWidth * 2.8f
                    canvas.drawPath(activePath, liveStrokePaint)
                    liveStrokePaint.color = Color.WHITE
                    liveStrokePaint.strokeWidth = max(1.8f, currentPenWidth * 0.65f)
                    canvas.drawPath(activePath, liveStrokePaint)
                }
            }
            ToolMode.DASHED -> {
                if (!activePath.isEmpty) {
                    liveStrokePaint.color = currentColor
                    liveStrokePaint.strokeWidth = currentPenWidth
                    liveStrokePaint.pathEffect = DashPathEffect(
                        floatArrayOf(currentPenWidth * 2.8f, currentPenWidth * 2.0f), 0f
                    )
                    canvas.drawPath(activePath, liveStrokePaint)
                    liveStrokePaint.pathEffect = null
                }
            }
            ToolMode.PENCIL -> {
                if (!activePath.isEmpty) {
                    liveStrokePaint.color = applyAlpha(currentColor, 185)
                    liveStrokePaint.strokeWidth = currentPenWidth * 0.9f
                    liveStrokePaint.pathEffect = null
                    canvas.drawPath(activePath, liveStrokePaint)
                }
            }
            ToolMode.PEN, ToolMode.FOUNTAIN -> {
                if (!activePath.isEmpty) {
                    liveStrokePaint.color = currentColor
                    liveStrokePaint.strokeWidth = currentPenWidth
                    liveStrokePaint.pathEffect = null
                    canvas.drawPath(activePath, liveStrokePaint)
                }
            }
            else -> {}
        }
    }

    // ==================== TOUCH HANDLING ====================

    override fun onTouchEvent(event: MotionEvent): Boolean {
        val action = event.actionMasked
        scaleDetector.onTouchEvent(event)

        if (action == MotionEvent.ACTION_DOWN) {
            onCanvasInteractionStarted?.invoke()
            isMultiTouchGesture = false
            multiTapStartTime = event.eventTime
            multiTapMaxPointers = 1
            multiTapMoved = false
            multiTapDownX = event.x
            multiTapDownY = event.y
        }

        if (action == MotionEvent.ACTION_POINTER_DOWN && event.pointerCount >= 2) {
            abortActiveDrawing()
            dragStickerId = -1L
            overScroller.forceFinished(true)
            if (!isMultiTouchGesture) {
                multiTapStartTime = event.eventTime
                multiTapMoved = false
            }
            multiTapMaxPointers = max(multiTapMaxPointers, event.pointerCount)
            isMultiTouchGesture = true
            isScrollingGesture = true
            scrollMoved = true
            lastScrollTouchX = avgTouchX(event)
            lastScrollTouchY = avgTouchY(event)
            multiTapDownX = lastScrollTouchX
            multiTapDownY = lastScrollTouchY
            velocityTracker?.recycle()
            velocityTracker = VelocityTracker.obtain().apply { addMovement(event) }
            return true
        }

        if (isMultiTouchGesture || scaleDetector.isInProgress) {
            return handlePanZoomTouch(event, allowTapInspect = false)
        }

        val isFinger = event.getToolType(0) == MotionEvent.TOOL_TYPE_FINGER
        val actAsScroll = currentMode == ToolMode.READ_SCROLL || (stylusOnlyMode && isFinger)
        if (isScrollingGesture || actAsScroll) {
            return handlePanZoomTouch(event, allowTapInspect = (currentMode == ToolMode.READ_SCROLL))
        }

        if (currentMode == ToolMode.TEXT) {
            return handleTextTouch(event)
        }

        val (pageIdx, localX, localY) = screenToPageLocal(event.x, event.y)
        val t = event.eventTime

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
                commitStroke(pageIdx, rec)
            }
            return true
        }

        if (currentMode == ToolMode.SHAPE) {
            return handleTwoPointToolTouch(event, pageIdx, localX, localY, t, ToolMode.SHAPE)
        }

        if (currentMode == ToolMode.TAPE) {
            return handleTapeTouch(event, pageIdx, localX, localY, t)
        }

        if (currentMode == ToolMode.HIGHLIGHTER && straightHighlighter) {
            return handleTwoPointToolTouch(event, pageIdx, localX, localY, t, ToolMode.HIGHLIGHTER)
        }

        if (currentMode == ToolMode.ERASER && strokeEraserEnabled) {
            return handleWholeStrokeEraserTouch(event)
        }

        return handleFreehandTouch(event, pageIdx, localX, localY, t)
    }

    private fun handleFreehandTouch(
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
                activePoints.clear()
                activePoints.add(StrokePoint(localX, localY, t))
                activePath.reset()
                activePath.moveTo(localX, localY)
                stabX = localX
                stabY = localY
                holdSnappedLine = false
                holdAnchorX = localX
                holdAnchorY = localY
                holdHandler.removeCallbacks(holdStraightenRunnable)
                if (currentMode == ToolMode.ERASER) {
                    lastEraserX = localX
                    lastEraserY = localY
                    showEraserCursor = true
                    eraseSegmentOnCache(pageIdx, localX, localY, localX, localY, currentEraserWidth)
                }
                invalidate()
            }
            MotionEvent.ACTION_MOVE -> {
                val targetPage = if (activeStrokePage >= 0) activeStrokePage else pageIdx
                val s = max(0.01f, totalScale())
                val rawX = ((event.x - pageLeftScreen(s)) / s).coerceIn(0f, pageWidthPx.toFloat())
                val stride = (pageHeightPx + pageGapPx).toFloat()
                val docY = (event.y + scrollYPos) / s
                val rawY = (docY - targetPage * stride).coerceIn(0f, pageHeightPx.toFloat())

                if (holdSnappedLine && activePoints.isNotEmpty()) {
                    val startPt = activePoints.first()
                    activePath.reset()
                    activePath.moveTo(startPt.x, startPt.y)
                    activePath.lineTo(rawX, rawY)
                    if (activePoints.size > 1) {
                        activePoints[activePoints.lastIndex] = StrokePoint(rawX, rawY, t)
                    } else {
                        activePoints.add(StrokePoint(rawX, rawY, t))
                    }
                    invalidate()
                    return true
                }

                val last = activePoints.lastOrNull()
                if (last == null || hypot(rawX - last.x, rawY - last.y) >= 2.5f) {
                    val lx: Float
                    val ly: Float
                    if (currentMode != ToolMode.ERASER && stabilizerLevel != StabilizerLevel.OFF) {
                        val a = stabilizerLevel.alpha
                        stabX += (rawX - stabX) * a
                        stabY += (rawY - stabY) * a
                        lx = stabX
                        ly = stabY
                    } else {
                        lx = rawX
                        ly = rawY
                    }

                    if (holdStraightenEnabled &&
                        currentMode in listOf(ToolMode.PEN, ToolMode.PENCIL, ToolMode.FOUNTAIN, ToolMode.GLOW, ToolMode.DASHED, ToolMode.HIGHLIGHTER)
                    ) {
                        if (hypot(lx - holdAnchorX, ly - holdAnchorY) > 6f) {
                            holdAnchorX = lx
                            holdAnchorY = ly
                            holdHandler.removeCallbacks(holdStraightenRunnable)
                            holdHandler.postDelayed(holdStraightenRunnable, 450L)
                        }
                    }

                    if (last != null) {
                        activePath.quadTo(last.x, last.y, (last.x + lx) * 0.5f, (last.y + ly) * 0.5f)
                        if (currentMode == ToolMode.ERASER) {
                            eraseSegmentOnCache(targetPage, last.x, last.y, lx, ly, currentEraserWidth)
                        }
                    } else {
                        activePath.lineTo(lx, ly)
                    }
                    activePoints.add(StrokePoint(lx, ly, t))
                    lastEraserX = lx
                    lastEraserY = ly
                    invalidate()
                }
            }
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                holdHandler.removeCallbacks(holdStraightenRunnable)
                val wasSnapped = holdSnappedLine
                holdSnappedLine = false
                val targetPage = activeStrokePage
                showEraserCursor = false
                if (targetPage >= 0 && activePoints.isNotEmpty() && event.actionMasked == MotionEvent.ACTION_UP) {
                    val finalPts = if (wasSnapped && activePoints.size >= 2) {
                        listOf(activePoints.first(), activePoints.last())
                    } else if (isBeautifyEligible(currentMode) && neatnessPasses > 0) {
                        smoothStrokePoints(activePoints, neatnessPasses)
                    } else {
                        activePoints.toList()
                    }
                    val rec = StrokeRecord(
                        id = nextId(),
                        mode = currentMode,
                        color = if (currentMode == ToolMode.HIGHLIGHTER) currentHighlighterColor else currentColor,
                        width = when (currentMode) {
                            ToolMode.HIGHLIGHTER -> currentHighlighterWidth
                            ToolMode.ERASER -> currentEraserWidth
                            else -> currentPenWidth
                        },
                        alpha = if (currentMode == ToolMode.HIGHLIGHTER) currentHighlighterAlpha else 255,
                        points = finalPts
                    )
                    commitStroke(targetPage, rec)
                }
                activeStrokePage = -1
                activePoints.clear()
                activePath.reset()
                invalidate()
            }
        }
        return true
    }

    private fun handleTwoPointToolTouch(
        event: MotionEvent,
        pageIdx: Int,
        localX: Float,
        localY: Float,
        t: Long,
        mode: ToolMode
    ): Boolean {
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                activeStrokePage = pageIdx
                activeStrokeStart = StrokePoint(localX, localY, t)
                activeStrokeEnd = StrokePoint(localX, localY, t)
                invalidate()
            }
            MotionEvent.ACTION_MOVE -> {
                val targetPage = if (activeStrokePage >= 0) activeStrokePage else pageIdx
                val s = max(0.01f, totalScale())
                val lx = ((event.x - pageLeftScreen(s)) / s).coerceIn(0f, pageWidthPx.toFloat())
                val stride = (pageHeightPx + pageGapPx).toFloat()
                val ly = (((event.y + scrollYPos) / s) - targetPage * stride).coerceIn(0f, pageHeightPx.toFloat())
                activeStrokeEnd = StrokePoint(lx, ly, t)
                invalidate()
            }
            MotionEvent.ACTION_UP -> {
                val targetPage = activeStrokePage
                val p0 = activeStrokeStart
                val p1 = activeStrokeEnd
                if (targetPage >= 0 && p0 != null && p1 != null && hypot(p1.x - p0.x, p1.y - p0.y) >= 8f) {
                    val end = if (mode == ToolMode.HIGHLIGHTER && abs(p1.y - p0.y) < 38f) {
                        StrokePoint(p1.x, p0.y, p1.t)
                    } else p1
                    val rec = StrokeRecord(
                        id = nextId(),
                        mode = mode,
                        color = if (mode == ToolMode.HIGHLIGHTER) currentHighlighterColor else currentColor,
                        width = if (mode == ToolMode.HIGHLIGHTER) currentHighlighterWidth else currentPenWidth,
                        alpha = if (mode == ToolMode.HIGHLIGHTER) currentHighlighterAlpha else 255,
                        points = listOf(p0, end),
                        shapeKind = currentShapeKind
                    )
                    commitStroke(targetPage, rec)
                }
                activeStrokePage = -1
                activeStrokeStart = null
                activeStrokeEnd = null
                invalidate()
            }
            MotionEvent.ACTION_CANCEL -> {
                activeStrokePage = -1
                activeStrokeStart = null
                activeStrokeEnd = null
                invalidate()
            }
        }
        return true
    }

    private fun handleTapeTouch(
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
                activeStrokeStart = StrokePoint(localX, localY, t)
                activeStrokeEnd = StrokePoint(localX, localY, t)
                invalidate()
            }
            MotionEvent.ACTION_MOVE -> {
                val targetPage = if (activeStrokePage >= 0) activeStrokePage else pageIdx
                val s = max(0.01f, totalScale())
                val lx = ((event.x - pageLeftScreen(s)) / s).coerceIn(0f, pageWidthPx.toFloat())
                val stride = (pageHeightPx + pageGapPx).toFloat()
                val ly = (((event.y + scrollYPos) / s) - targetPage * stride).coerceIn(0f, pageHeightPx.toFloat())
                activeStrokeEnd = StrokePoint(lx, ly, t)
                invalidate()
            }
            MotionEvent.ACTION_UP -> {
                val targetPage = activeStrokePage
                val p0 = activeStrokeStart
                val p1 = activeStrokeEnd
                if (targetPage >= 0 && p0 != null && p1 != null) {
                    val dist = hypot(p1.x - p0.x, p1.y - p0.y)
                    if (dist < 18f) {
                        // Tap to toggle peek/hide on existing Study Tape strip
                        toggleTapeAt(targetPage, p0.x, p0.y)
                    } else {
                        val rec = StrokeRecord(
                            id = nextId(),
                            mode = ToolMode.TAPE,
                            color = currentTapeColor,
                            width = 36f,
                            alpha = 255,
                            points = listOf(p0, p1),
                            tapeHidden = true
                        )
                        commitStroke(targetPage, rec)
                    }
                }
                activeStrokePage = -1
                activeStrokeStart = null
                activeStrokeEnd = null
                invalidate()
            }
            MotionEvent.ACTION_CANCEL -> {
                activeStrokePage = -1
                activeStrokeStart = null
                activeStrokeEnd = null
                invalidate()
            }
        }
        return true
    }

    private fun handleWholeStrokeEraserTouch(event: MotionEvent): Boolean {
        val (pIdx, lx, ly) = screenToPageLocal(event.x, event.y)
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                strokeEraseDeletedAny = false
                eraseWholeStrokesAt(pIdx, lx, ly)
            }
            MotionEvent.ACTION_MOVE -> {
                eraseWholeStrokesAt(pIdx, lx, ly)
            }
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                if (strokeEraseDeletedAny) {
                    contentDirty = true
        onContentChanged?.invoke()
                }
                strokeEraseDeletedAny = false
            }
        }
        return true
    }

    private fun eraseWholeStrokesAt(pageIdx: Int, x: Float, y: Float) {
        val list = pageStrokes[pageIdx] ?: return
        val radius = currentEraserWidth * 0.65f
        val hit = list.lastOrNull { it.mode != ToolMode.ERASER && strokeHitsCircle(it, x, y, radius) }
        if (hit != null) {
            list.remove(hit)
            undoStack.add(HistoryAction.StrokeRemoved(pageIdx, hit))
            redoStack.clear()
            strokeEraseDeletedAny = true
            rebuildPageCache(pageIdx)
            invalidate()
        }
    }

    private fun handleTextTouch(event: MotionEvent): Boolean {
        val (pIdx, lx, ly) = screenToPageLocal(event.x, event.y)
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                val hit = findStickerAt(pIdx, lx, ly)
                if (hit != null) {
                    val now = System.currentTimeMillis()
                    if (lastStickerTapId == hit.id && now - lastStickerTapTime < 380L) {
                        lastStickerTapTime = 0L
                        selectedStickerPage = pIdx
                        selectedStickerId = hit.id
                        onStickerDoubleTap?.invoke(pIdx, hit.copy())
                        invalidate()
                        return true
                    }
                    lastStickerTapTime = now
                    lastStickerTapId = hit.id
                    selectedStickerPage = pIdx
                    selectedStickerId = hit.id
                    dragStickerId = hit.id
                    dragStickerPage = pIdx
                    dragStartOffsetX = lx - hit.x
                    dragStartOffsetY = ly - hit.y
                    onStickerSelected?.invoke(pIdx, hit.copy())
                    invalidate()
                } else {
                    clearStickerSelection()
                    onTextTapEmpty?.invoke(pIdx, lx, ly)
                    invalidate()
                }
            }
            MotionEvent.ACTION_MOVE -> {
                if (dragStickerId >= 0L && dragStickerPage >= 0) {
                    val sticker = pageStickers[dragStickerPage]?.firstOrNull { it.id == dragStickerId }
                    if (sticker != null) {
                        val s = max(0.01f, totalScale())
                        val curX = ((event.x - pageLeftScreen(s)) / s).coerceIn(0f, pageWidthPx.toFloat())
                        val stride = (pageHeightPx + pageGapPx).toFloat()
                        val curY = (((event.y + scrollYPos) / s) - dragStickerPage * stride)
                            .coerceIn(0f, pageHeightPx.toFloat())
                        sticker.x = (curX - dragStartOffsetX).coerceIn(10f, pageWidthPx - 80f)
                        sticker.y = (curY - dragStartOffsetY).coerceIn(10f, pageHeightPx - 60f)
                        invalidate()
                    }
                }
            }
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                if (dragStickerId >= 0L) {
                    contentDirty = true
        onContentChanged?.invoke()
                }
                dragStickerId = -1L
                dragStickerPage = -1
            }
        }
        return true
    }

    private fun handlePanZoomTouch(event: MotionEvent, allowTapInspect: Boolean): Boolean {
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
                if (scaleDetector.isInProgress) {
                    multiTapMoved = true
                } else {
                    val ax = avgTouchX(event)
                    val ay = avgTouchY(event)
                    val dx = lastScrollTouchX - ax
                    val dy = lastScrollTouchY - ay
                    if (abs(ax - scrollTouchDownX) > touchSlop || abs(ay - scrollTouchDownY) > touchSlop) {
                        scrollMoved = true
                    }
                    if (isMultiTouchGesture &&
                        (abs(ax - multiTapDownX) > touchSlop * 1.5f || abs(ay - multiTapDownY) > touchSlop * 1.5f)
                    ) {
                        multiTapMoved = true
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
                val isMultiTap = isMultiTouchGesture &&
                    !multiTapMoved &&
                    multiTapMaxPointers >= 2 &&
                    (event.eventTime - multiTapStartTime) <= 340L
                if (isMultiTap) {
                    if (multiTapMaxPointers == 2) {
                        val canAct = undoStack.isNotEmpty()
                        if (canAct) undo()
                        onGestureUndoRedo?.invoke(false, canAct)
                    } else {
                        val canAct = redoStack.isNotEmpty()
                        if (canAct) redo()
                        onGestureUndoRedo?.invoke(true, canAct)
                    }
                    velocityTracker?.recycle()
                    velocityTracker = null
                    isScrollingGesture = false
                    isMultiTouchGesture = false
                    multiTapMaxPointers = 0
                    return true
                }
                if (!isMultiTouchGesture && !scrollMoved && allowTapInspect) {
                    val (pIdx, lx, ly) = screenToPageLocal(event.x, event.y)
                    if (!toggleTapeAt(pIdx, lx, ly)) {
                        val hit = findStickerAt(pIdx, lx, ly)
                        if (hit != null) {
                            selectedStickerPage = pIdx
                            selectedStickerId = hit.id
                            onStickerSelected?.invoke(pIdx, hit.copy())
                            invalidate()
                        }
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

    private fun toggleTapeAt(pageIdx: Int, x: Float, y: Float): Boolean {
        val list = pageStrokes[pageIdx] ?: return false
        for (i in list.indices.reversed()) {
            val r = list[i]
            if (r.mode == ToolMode.TAPE && r.points.size >= 2) {
                val rect = normalizedTapeRect(r.points[0].x, r.points[0].y, r.points[1].x, r.points[1].y)
                if (x in rect.left..rect.right && y in rect.top..rect.bottom) {
                    val newHidden = !r.tapeHidden
                    list[i] = r.copy(tapeHidden = newHidden)
                    undoStack.add(HistoryAction.TapeToggled(pageIdx, r.id, r.tapeHidden, newHidden))
                    redoStack.clear()
                    rebuildPageCache(pageIdx)
                    contentDirty = true
        onContentChanged?.invoke()
                    invalidate()
                    return true
                }
            }
        }
        return false
    }

    private fun toggleTapeState(pageIdx: Int, strokeId: Long, hidden: Boolean) {
        val list = pageStrokes[pageIdx] ?: return
        val idx = list.indexOfFirst { it.id == strokeId }
        if (idx >= 0) {
            list[idx] = list[idx].copy(tapeHidden = hidden)
            rebuildPageCache(pageIdx)
        }
    }

    private fun findStickerAt(pageIdx: Int, x: Float, y: Float): TextSticker? {
        val list = pageStickers[pageIdx] ?: return null
        for (i in list.indices.reversed()) {
            val s = list[i]
            val lay = buildTextLayout(s, pageWidthPx, resources.displayMetrics)
            if (x in (s.x - 16f)..(s.x + lay.width + 16f) &&
                y in (s.y - 12f)..(s.y + lay.height + 12f)
            ) {
                return s
            }
        }
        return null
    }

    private fun abortActiveDrawing() {
        holdHandler.removeCallbacks(holdStraightenRunnable)
        holdSnappedLine = false
        activeStrokePage = -1
        activePoints.clear()
        activePath.reset()
        activeStrokeStart = null
        activeStrokeEnd = null
        showEraserCursor = false
    }

    private fun tryHoldStraightenActiveStroke() {
        if (!holdStraightenEnabled || holdSnappedLine) return
        if (activeStrokePage < 0 || activePoints.size < 4) return
        if (currentMode !in listOf(ToolMode.PEN, ToolMode.PENCIL, ToolMode.FOUNTAIN, ToolMode.GLOW, ToolMode.DASHED, ToolMode.HIGHLIGHTER)) {
            return
        }
        val first = activePoints.first()
        val last = activePoints.last()
        val lineLen = hypot(last.x - first.x, last.y - first.y)
        if (lineLen < 42f) return
        var maxDev = 0f
        for (pt in activePoints) {
            val d = distToSegment(pt.x, pt.y, first.x, first.y, last.x, last.y)
            if (d > maxDev) maxDev = d
        }
        if (maxDev <= max(36f, lineLen * 0.22f)) {
            holdSnappedLine = true
            activePoints.clear()
            activePoints.add(first)
            activePoints.add(last)
            activePath.reset()
            activePath.moveTo(first.x, first.y)
            activePath.lineTo(last.x, last.y)
            performHapticFeedback(HapticFeedbackConstants.LONG_PRESS)
            invalidate()
        }
    }

    private fun commitStroke(pageIdx: Int, rec: StrokeRecord) {
        pageStrokes.getOrPut(pageIdx) { mutableListOf() }.add(rec)
        undoStack.add(HistoryAction.StrokeAdded(pageIdx, rec))
        redoStack.clear()
        when (rec.mode) {
            ToolMode.HIGHLIGHTER -> {
                getOrBuildLayerBitmap(pageIdx, isHighlighter = true, createIfEmpty = true)?.let {
                    drawStrokeRecord(Canvas(it), rec)
                }
            }
            ToolMode.ERASER -> {
                hiBitmaps[pageIdx]?.let { drawStrokeRecord(Canvas(it), rec) }
                inkBitmaps[pageIdx]?.let { drawStrokeRecord(Canvas(it), rec) }
            }
            else -> {
                getOrBuildLayerBitmap(pageIdx, isHighlighter = false, createIfEmpty = true)?.let {
                    drawStrokeRecord(Canvas(it), rec)
                }
            }
        }
        contentDirty = true
        onContentChanged?.invoke()
        invalidate()
    }

    private fun eraseSegmentOnCache(pageIdx: Int, x1: Float, y1: Float, x2: Float, y2: Float, width: Float) {
        val p = Paint(Paint.ANTI_ALIAS_FLAG).apply {
            xfermode = PorterDuffXfermode(PorterDuff.Mode.CLEAR)
            style = Paint.Style.STROKE
            strokeWidth = width
            strokeCap = Paint.Cap.ROUND
            strokeJoin = Paint.Join.ROUND
        }
        inkBitmaps[pageIdx]?.let { Canvas(it).drawLine(x1, y1, x2, y2, p) }
        hiBitmaps[pageIdx]?.let { Canvas(it).drawLine(x1, y1, x2, y2, p) }
    }

    private fun shiftPagesUpFrom(startIndex: Int) {
        val newStrokes = mutableMapOf<Int, MutableList<StrokeRecord>>()
        for ((k, v) in pageStrokes) {
            newStrokes[if (k >= startIndex) k + 1 else k] = v
        }
        pageStrokes.clear(); pageStrokes.putAll(newStrokes)
        val newStickers = mutableMapOf<Int, MutableList<TextSticker>>()
        for ((k, v) in pageStickers) {
            newStickers[if (k >= startIndex) k + 1 else k] = v
        }
        pageStickers.clear(); pageStickers.putAll(newStickers)
        val newBm = bookmarkedPages.map { if (it >= startIndex) it + 1 else it }.toSet()
        bookmarkedPages.clear(); bookmarkedPages.addAll(newBm)
        undoStack.clear()
        redoStack.clear()
    }

    // ==================== BITMAP CACHE MANAGEMENT ====================

    private fun getOrBuildLayerBitmap(
        pageIdx: Int,
        isHighlighter: Boolean,
        createIfEmpty: Boolean
    ): Bitmap? {
        val map = if (isHighlighter) hiBitmaps else inkBitmaps
        val existing = map[pageIdx]
        if (existing != null && !existing.isRecycled) return existing

        val strokes = pageStrokes[pageIdx].orEmpty()
        val hasRelevant = if (isHighlighter) {
            strokes.any { it.mode == ToolMode.HIGHLIGHTER }
        } else {
            strokes.any { it.mode != ToolMode.HIGHLIGHTER && it.mode != ToolMode.ERASER }
        }
        if (!hasRelevant && !createIfEmpty) return null

        val bmp = try {
            Bitmap.createBitmap(pageWidthPx, pageHeightPx, Bitmap.Config.ARGB_8888)
        } catch (_: OutOfMemoryError) {
            clearAllBitmaps()
            return null
        }

        val c = Canvas(bmp)
        for (rec in strokes) {
            if (isHighlighter) {
                if (rec.mode == ToolMode.HIGHLIGHTER || rec.mode == ToolMode.ERASER) {
                    drawStrokeRecord(c, rec)
                }
            } else {
                if (rec.mode != ToolMode.HIGHLIGHTER) {
                    drawStrokeRecord(c, rec)
                }
            }
        }

        map[pageIdx] = bmp
        while (map.size > maxCachedInkPages) {
            val oldestKey = map.entries.firstOrNull()?.key ?: break
            if (oldestKey == pageIdx) break
            map.remove(oldestKey)
        }
        return bmp
    }

    private fun rebuildPageCache(pageIdx: Int) {
        inkBitmaps.remove(pageIdx)
        hiBitmaps.remove(pageIdx)
        getOrBuildLayerBitmap(pageIdx, isHighlighter = true, createIfEmpty = false)
        getOrBuildLayerBitmap(pageIdx, isHighlighter = false, createIfEmpty = false)
    }

    private fun getOrRequestPdfBitmap(pageIdx: Int): Bitmap? {
        val cached = pdfBitmaps[pageIdx]
        if (cached != null && !cached.isRecycled) return cached
        val provider = pdfPageProvider ?: return null
        if (pdfInFlight.contains(pageIdx)) return null
        pdfInFlight.add(pageIdx)
        pdfExecutor.execute {
            val rendered = try {
                provider(pageIdx, pageWidthPx)
            } catch (_: Exception) {
                null
            }
            post {
                pdfInFlight.remove(pageIdx)
                if (rendered != null && !rendered.isRecycled && pdfMode) {
                    pdfBitmaps[pageIdx] = rendered
                    while (pdfBitmaps.size > maxCachedPdfPages) {
                        val oldest = pdfBitmaps.entries.firstOrNull()?.key ?: break
                        if (oldest == pageIdx) break
                        pdfBitmaps.remove(oldest)
                    }
                    invalidate()
                }
            }
        }
        return null
    }

    private fun clearPdfBitmaps() {
        pdfBitmaps.clear()
        pdfInFlight.clear()
    }

    private fun clearAllBitmaps() {
        inkBitmaps.clear()
        hiBitmaps.clear()
        pdfBitmaps.clear()
        pdfInFlight.clear()
    }

    override fun onDetachedFromWindow() {
        super.onDetachedFromWindow()
        clearAllBitmaps()
        pdfExecutor.shutdownNow()
    }

    // ==================== GEOMETRY HELPERS ====================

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
            for (i in 1 until current.size - 1) {
                val p0 = current[i - 1]; val p1 = current[i]; val p2 = current[i + 1]
                val nx = p0.x * 0.25f + p1.x * 0.5f + p2.x * 0.25f
                val ny = p0.y * 0.25f + p1.y * 0.5f + p2.y * 0.25f
                next.add(StrokePoint(nx, ny, p1.t))
            }
            next.add(current.last())
            current = ArrayList(next)
        }
        return current
    }

    private fun strokeHitsCircle(rec: StrokeRecord, x: Float, y: Float, radius: Float): Boolean {
        val pts = rec.points
        if (pts.isEmpty()) return false
        val hitDist = radius + rec.width * 0.5f
        if (rec.mode == ToolMode.STAMP) {
            return hypot(x - pts[0].x, y - pts[0].y) <= max(hitDist, rec.width * 0.6f)
        }
        if ((rec.mode == ToolMode.SHAPE || rec.mode == ToolMode.TAPE) && pts.size >= 2) {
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
        val t = (((px - x1) * dx + (py - y1) * dy) / lenSq).coerceIn(0f, 1f)
        val projX = x1 + t * dx
        val projY = y1 + t * dy
        return hypot(px - projX, py - projY)
    }

    // ==================== SHARED RENDERING & FONT COMPANION ====================

    companion object {

        @Volatile
        private var farahTypeface: Typeface? = null
        private var customFontsInitialized = false
        private val importedTypefaces = mutableMapOf<String, Typeface>()

        var fontStyles: List<FontStyleSpec> = baseFontStyles()
            private set

        private fun baseFontStyles(): List<FontStyleSpec> = listOf(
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
            customFontsInitialized = true
            val appCtx = context.applicationContext
            val assetCandidates = listOf(
                "fonts/farah.ttf",
                "fonts/Farah.ttf",
                "farah.ttf",
                "Farah.ttf"
            )
            for (path in assetCandidates) {
                try {
                    farahTypeface = Typeface.createFromAsset(appCtx.assets, path)
                    if (farahTypeface != null) return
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
        }

        fun registerImportedFonts(fontsDir: File) {
            val list = baseFontStyles().toMutableList()
            importedTypefaces.clear()
            val files = fontsDir.listFiles { f ->
                f.isFile && f.extension.lowercase(Locale.ROOT) in listOf("ttf", "otf")
            }?.sortedBy { it.name.lowercase(Locale.ROOT) }.orEmpty()
            for (f in files) {
                try {
                    val tf = Typeface.createFromFile(f)
                    importedTypefaces[f.absolutePath] = tf
                    list.add(
                        FontStyleSpec(
                            label = f.nameWithoutExtension,
                            family = f.name,
                            isCustom = true,
                            filePath = f.absolutePath
                        )
                    )
                } catch (_: Exception) {
                }
            }
            fontStyles = list
            textLayoutFontsVersion++
            synchronized(textLayoutCache) { textLayoutCache.clear() }
        }

        fun findFontIndexByName(fileName: String?): Int {
            if (fileName.isNullOrBlank()) return 0
            val idx = fontStyles.indexOfFirst {
                it.filePath != null && File(it.filePath).name.equals(fileName, ignoreCase = true)
            }
            return if (idx >= 0) idx else 0
        }

        fun isFarahLoaded(): Boolean = farahTypeface != null

        fun isCustomFont(fontIndex: Int): Boolean =
            fontStyles.getOrNull(fontIndex)?.isCustom == true

        fun resolveTypeface(fontIndex: Int, bold: Boolean, italic: Boolean): Typeface {
            val spec = fontStyles.getOrNull(fontIndex)
            if (spec?.filePath != null) {
                val tf = importedTypefaces[spec.filePath]
                if (tf != null) return tf
            }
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

        private var textLayoutFontsVersion = 1
        private val textLayoutCache = object : LinkedHashMap<String, StaticLayout>(48, 0.75f, true) {
            override fun removeEldestEntry(eldest: MutableMap.MutableEntry<String, StaticLayout>?): Boolean = size > 48
        }

        fun buildTextLayout(s: TextSticker, pageW: Int, dm: DisplayMetrics): StaticLayout {
            val cacheKey = "$textLayoutFontsVersion|$pageW|${dm.scaledDensity}|${s.fontIndex}|${s.sizeSp}|${s.color}|${s.bold}|${s.italic}|${s.underline}|${s.align}|${s.text}"
            synchronized(textLayoutCache) {
                textLayoutCache[cacheKey]?.let { return it }
            }
            val customActive = isCustomFont(s.fontIndex) &&
                (fontStyles.getOrNull(s.fontIndex)?.filePath != null || farahTypeface != null)
            val tp = TextPaint(Paint.ANTI_ALIAS_FLAG).apply {
                color = s.color
                textSize = TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_SP, s.sizeSp, dm)
                typeface = resolveTypeface(s.fontIndex, s.bold, s.italic)
                isUnderlineText = s.underline
                if (customActive) {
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
            val built = StaticLayout.Builder.obtain(s.text, 0, s.text.length, tp, layoutW)
                .setAlignment(align)
                .setTextDirection(dir)
                .setIncludePad(true)
                .build()
            synchronized(textLayoutCache) {
                textLayoutCache[cacheKey] = built
            }
            return built
        }

        fun drawTextStickers(canvas: Canvas, stickers: List<TextSticker>, pageW: Int, dm: DisplayMetrics) {
            for (s in stickers) {
                if (s.text.isEmpty()) continue
                val lay = buildTextLayout(s, pageW, dm)
                canvas.save()
                canvas.translate(s.x, s.y)
                lay.draw(canvas)
                canvas.restore()
            }
        }

        fun drawPaperBackground(canvas: Canvas, w: Float, h: Float, style: PaperStyle) {
            val bg = Paint(Paint.ANTI_ALIAS_FLAG)
            val line = Paint(Paint.ANTI_ALIAS_FLAG)
            when (style) {
                PaperStyle.WHITE -> {
                    bg.color = Color.WHITE
                    canvas.drawRect(0f, 0f, w, h, bg)
                }
                PaperStyle.CREAM -> {
                    bg.color = Color.parseColor("#FFF9F0")
                    canvas.drawRect(0f, 0f, w, h, bg)
                    line.color = Color.parseColor("#EFE3CE")
                    line.strokeWidth = 1.6f
                    var y = 110f
                    while (y < h - 40f) {
                        canvas.drawLine(48f, y, w - 48f, y, line)
                        y += 48f
                    }
                }
                PaperStyle.PINK_LINED -> {
                    bg.color = Color.parseColor("#FFFDFD")
                    canvas.drawRect(0f, 0f, w, h, bg)
                    line.color = Color.parseColor("#F8D7E4")
                    line.strokeWidth = 1.8f
                    var y = 116f
                    while (y < h - 40f) {
                        canvas.drawLine(42f, y, w - 42f, y, line)
                        y += 48f
                    }
                    line.color = Color.parseColor("#F4B1CA")
                    line.strokeWidth = 2.4f
                    canvas.drawLine(w - 92f, 0f, w - 92f, h, line)
                }
                PaperStyle.GRID -> {
                    bg.color = Color.parseColor("#FFFFFF")
                    canvas.drawRect(0f, 0f, w, h, bg)
                    line.color = Color.parseColor("#E6EBF5")
                    line.strokeWidth = 1.4f
                    var x = 40f
                    while (x < w) {
                        canvas.drawLine(x, 0f, x, h, line)
                        x += 40f
                    }
                    var y = 40f
                    while (y < h) {
                        canvas.drawLine(0f, y, w, y, line)
                        y += 40f
                    }
                }
                PaperStyle.DOTTED -> {
                    bg.color = Color.parseColor("#FFFFFF")
                    canvas.drawRect(0f, 0f, w, h, bg)
                    line.color = Color.parseColor("#D8C9D2")
                    var y = 44f
                    while (y < h - 20f) {
                        var x = 44f
                        while (x < w - 20f) {
                            canvas.drawCircle(x, y, 2.3f, line)
                            x += 38f
                        }
                        y += 38f
                    }
                }
                PaperStyle.DARK -> {
                    bg.color = Color.parseColor("#1E1E24")
                    canvas.drawRect(0f, 0f, w, h, bg)
                    line.color = Color.parseColor("#32323E")
                    line.strokeWidth = 1.7f
                    var y = 112f
                    while (y < h - 40f) {
                        canvas.drawLine(44f, y, w - 44f, y, line)
                        y += 48f
                    }
                }
            }
        }

        private fun applyAlpha(color: Int, alpha: Int): Int =
            Color.argb(alpha.coerceIn(0, 255), Color.red(color), Color.green(color), Color.blue(color))

        private fun normalizedTapeRect(x1: Float, y1: Float, x2: Float, y2: Float): RectF {
            val l = min(x1, x2)
            val r = max(x1, x2)
            val t = min(y1, y2)
            val b = max(y1, y2)
            val h = b - t
            return if (h < 34f) {
                val mid = (t + b) * 0.5f
                RectF(l, mid - 20f, max(l + 40f, r), mid + 20f)
            } else {
                RectF(l, t, max(l + 40f, r), b)
            }
        }

        private fun drawTapeRect(
            canvas: Canvas,
            x1: Float,
            y1: Float,
            x2: Float,
            y2: Float,
            color: Int,
            hidden: Boolean
        ) {
            val rect = normalizedTapeRect(x1, y1, x2, y2)
            val fill = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                this.color = if (hidden) applyAlpha(color, 238) else applyAlpha(color, 52)
                style = Paint.Style.FILL
            }
            val border = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                this.color = if (hidden) applyAlpha(Color.parseColor("#D81B60"), 110) else applyAlpha(color, 150)
                style = Paint.Style.STROKE
                strokeWidth = 2.2f
                if (!hidden) pathEffect = DashPathEffect(floatArrayOf(8f, 6f), 0f)
            }
            canvas.drawRoundRect(rect, 8f, 8f, fill)
            canvas.drawRoundRect(rect, 8f, 8f, border)
            if (hidden) {
                val label = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                    this.color = Color.argb(135, 84, 39, 64)
                    textSize = min(22f, rect.height() * 0.45f)
                    textAlign = Paint.Align.CENTER
                }
                val cy = rect.centerY() - (label.descent() + label.ascent()) * 0.5f
                canvas.drawText("Tap to peek", rect.centerX(), cy, label)
            }
        }

        fun drawStrokeRecord(canvas: Canvas, record: StrokeRecord) {
            val pts = record.points
            if (pts.isEmpty()) return

            if (record.mode == ToolMode.STAMP) {
                val p = pts.first()
                val textPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                    color = record.color
                    textSize = record.width
                    textAlign = Paint.Align.CENTER
                }
                val symbol = record.stampText ?: "★"
                val offsetY = (textPaint.descent() + textPaint.ascent()) * 0.5f
                canvas.drawText(symbol, p.x, p.y - offsetY, textPaint)
                return
            }

            if (record.mode == ToolMode.TAPE && pts.size >= 2) {
                drawTapeRect(canvas, pts[0].x, pts[0].y, pts[1].x, pts[1].y, record.color, record.tapeHidden)
                return
            }

            if (record.mode == ToolMode.SHAPE && pts.size >= 2) {
                drawShapeRecord(canvas, record)
                return
            }

            if (record.mode == ToolMode.FOUNTAIN && pts.size >= 2) {
                val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                    color = record.color
                    style = Paint.Style.STROKE
                    strokeJoin = Paint.Join.ROUND
                    strokeCap = Paint.Cap.ROUND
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

            val path = Path()
            if (pts.size == 1) {
                val dot = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                    color = if (record.mode == ToolMode.HIGHLIGHTER) {
                        applyAlpha(record.color, record.alpha)
                    } else record.color
                    style = Paint.Style.FILL
                    if (record.mode == ToolMode.ERASER) {
                        xfermode = PorterDuffXfermode(PorterDuff.Mode.CLEAR)
                    }
                }
                canvas.drawCircle(pts[0].x, pts[0].y, record.width * 0.5f, dot)
                return
            }

            path.moveTo(pts[0].x, pts[0].y)
            for (i in 1 until pts.size - 1) {
                val p0 = pts[i]
                val p1 = pts[i + 1]
                path.quadTo(p0.x, p0.y, (p0.x + p1.x) * 0.5f, (p0.y + p1.y) * 0.5f)
            }
            path.lineTo(pts.last().x, pts.last().y)

            when (record.mode) {
                ToolMode.HIGHLIGHTER -> {
                    val p = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = applyAlpha(record.color, record.alpha)
                        style = Paint.Style.STROKE
                        strokeWidth = record.width
                        strokeCap = Paint.Cap.ROUND
                        strokeJoin = Paint.Join.ROUND
                    }
                    canvas.drawPath(path, p)
                }
                ToolMode.ERASER -> {
                    val p = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        xfermode = PorterDuffXfermode(PorterDuff.Mode.CLEAR)
                        style = Paint.Style.STROKE
                        strokeWidth = record.width
                        strokeCap = Paint.Cap.ROUND
                        strokeJoin = Paint.Join.ROUND
                    }
                    canvas.drawPath(path, p)
                }
                ToolMode.GLOW -> {
                    val outer = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = applyAlpha(record.color, 130)
                        style = Paint.Style.STROKE
                        strokeWidth = record.width * 2.4f
                        strokeCap = Paint.Cap.ROUND
                        strokeJoin = Paint.Join.ROUND
                        maskFilter = BlurMaskFilter(max(4f, record.width * 1.1f), BlurMaskFilter.Blur.NORMAL)
                    }
                    val core = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = Color.WHITE
                        style = Paint.Style.STROKE
                        strokeWidth = max(1.8f, record.width * 0.65f)
                        strokeCap = Paint.Cap.ROUND
                        strokeJoin = Paint.Join.ROUND
                    }
                    canvas.drawPath(path, outer)
                    canvas.drawPath(path, core)
                }
                ToolMode.DASHED -> {
                    val p = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = record.color
                        style = Paint.Style.STROKE
                        strokeWidth = record.width
                        strokeCap = Paint.Cap.ROUND
                        strokeJoin = Paint.Join.ROUND
                        pathEffect = DashPathEffect(floatArrayOf(record.width * 2.8f, record.width * 2.0f), 0f)
                    }
                    canvas.drawPath(path, p)
                }
                ToolMode.PENCIL -> {
                    val p = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = applyAlpha(record.color, 185)
                        style = Paint.Style.STROKE
                        strokeWidth = record.width * 0.9f
                        strokeCap = Paint.Cap.ROUND
                        strokeJoin = Paint.Join.ROUND
                    }
                    canvas.drawPath(path, p)
                }
                else -> {
                    val p = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                        color = record.color
                        style = Paint.Style.STROKE
                        strokeWidth = record.width
                        strokeCap = Paint.Cap.ROUND
                        strokeJoin = Paint.Join.ROUND
                    }
                    canvas.drawPath(path, p)
                }
            }
        }

        private fun drawShapeRecord(canvas: Canvas, record: StrokeRecord) {
            val p0 = record.points[0]
            val p1 = record.points[1]
            val paint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
                color = record.color
                style = Paint.Style.STROKE
                strokeWidth = record.width
                strokeCap = Paint.Cap.ROUND
                strokeJoin = Paint.Join.ROUND
            }
            val rect = RectF(min(p0.x, p1.x), min(p0.y, p1.y), max(p0.x, p1.x), max(p0.y, p1.y))
            when (record.shapeKind) {
                ShapeKind.LINE -> canvas.drawLine(p0.x, p0.y, p1.x, p1.y, paint)
                ShapeKind.ARROW -> {
                    canvas.drawLine(p0.x, p0.y, p1.x, p1.y, paint)
                    val angle = atan2((p1.y - p0.y).toDouble(), (p1.x - p0.x).toDouble())
                    val headLen = max(18f, record.width * 3.8f)
                    val a1 = angle - 0.52
                    val a2 = angle + 0.52
                    canvas.drawLine(
                        p1.x, p1.y,
                        p1.x - (cos(a1) * headLen).toFloat(),
                        p1.y - (sin(a1) * headLen).toFloat(),
                        paint
                    )
                    canvas.drawLine(
                        p1.x, p1.y,
                        p1.x - (cos(a2) * headLen).toFloat(),
                        p1.y - (sin(a2) * headLen).toFloat(),
                        paint
                    )
                }
                ShapeKind.RECT -> canvas.drawRect(rect, paint)
                ShapeKind.OVAL -> canvas.drawOval(rect, paint)
                ShapeKind.TRIANGLE -> {
                    val path = Path().apply {
                        moveTo(rect.centerX(), rect.top)
                        lineTo(rect.right, rect.bottom)
                        lineTo(rect.left, rect.bottom)
                        close()
                    }
                    canvas.drawPath(path, paint)
                }
            }
        }
    }
}
