package com.fastnote.pad

import android.content.Context
import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.DashPathEffect
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RectF
import android.graphics.Typeface
import android.text.Layout
import android.text.StaticLayout
import android.text.TextDirectionHeuristics
import android.text.TextPaint
import android.util.DisplayMetrics
import android.util.TypedValue
import android.view.MotionEvent
import android.view.ScaleGestureDetector
import android.view.View
import android.view.ViewConfiguration
import com.google.mlkit.vision.digitalink.recognition.Ink
import org.json.JSONArray
import org.json.JSONObject
import java.io.File
import java.util.Locale
import kotlin.math.abs
import kotlin.math.atan2
import kotlin.math.cos
import kotlin.math.hypot
import kotlin.math.max
import kotlin.math.min
import kotlin.math.sin

class InkCanvasView(context: Context) : View(context) {

    enum class ToolMode {
        PEN, PENCIL, FOUNTAIN, GLOW, DASHED, HIGHLIGHTER, SHAPE, ERASER, TEXT, READ_SCROLL
    }

    enum class ShapeKind {
        LINE, RECT, CIRCLE, ARROW
    }

    enum class PaperStyle {
        PLAIN, RULED, GRID, DOT, DARK
    }

    data class StrokePt(val x: Float, val y: Float, val t: Long)

    data class StrokeRecord(
        val id: Long,
        val tool: ToolMode,
        val color: Int,
        val width: Float,
        val pts: List<StrokePt>,
        val shapeKind: ShapeKind? = null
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
        var align: Layout.Alignment
    )

    data class FontStyleSpec(
        val label: String,
        val family: String,
        val fontFilePath: String? = null
    )

    data class InkBatch(
        val pageIndex: Int,
        val strokeIds: Set<Long>,
        val bounds: RectF,
        val ink: Ink
    )

    private data class PageSnapshot(
        val strokes: List<StrokeRecord>,
        val stickers: List<TextSticker>
    )

    // Callbacks wired by MainActivity
    var onPageChanged: ((Int, Int) -> Unit)? = null
    var onContentChanged: (() -> Unit)? = null
    var onStrokeAddedForArabic: ((Long) -> Unit)? = null
    var onStickerSelected: ((TextSticker?) -> Unit)? = null
    var onEmptyTextTap: ((Float, Float) -> Unit)? = null
    var onZoomChanged: ((Float) -> Unit)? = null

    // Document state
    private var pageCount = 1
    private var currentPage = 0
    private var pageWidthPx = 900
    private var pageHeightPx = 1200
    private var paperStyle = PaperStyle.RULED
    private var pdfMode = false
    private var pdfBgBitmap: Bitmap? = null
    private var pdfBgPageIndex = -1

    private val pageStrokes = HashMap<Int, MutableList<StrokeRecord>>()
    private val pageStickers = HashMap<Int, MutableList<TextSticker>>()
    private val undoStacks = HashMap<Int, MutableList<PageSnapshot>>()
    private val redoStacks = HashMap<Int, MutableList<PageSnapshot>>()
    private val pendingArabicIds = LinkedHashSet<Long>()
    private var idCounter = 1L

    // Tool settings
    var currentMode: ToolMode = ToolMode.PEN
        set(value) {
            field = value
            if (value != ToolMode.TEXT) {
                selectedStickerId = -1L
                onStickerSelected?.invoke(null)
            }
            invalidate()
        }

    var currentShapeKind: ShapeKind = ShapeKind.LINE
    var currentColor: Int = Color.parseColor("#2B2330")
    var currentPenWidth: Float = 5f
    var currentHighlighterWidth: Float = 26f
    var currentEraserRadius: Float = 26f

    // Offscreen double-buffer for active page's committed strokes
    private var committedBitmap: Bitmap? = null
    private var committedDirty = true

    // Live drawing state
    private val activePts = ArrayList<StrokePt>()
    private val activePath = Path()
    private var shapeStartX = 0f
    private var shapeStartY = 0f
    private var shapeEndX = 0f
    private var shapeEndY = 0f
    private var isDrawing = false
    private var eraserSnapshotTaken = false

    // Text sticker interaction state
    private var selectedStickerId = -1L
    private var draggingSticker = false
    private var dragOffsetX = 0f
    private var dragOffsetY = 0f
    private var dragStartX = 0f
    private var dragStartY = 0f
    private var dragSnapshotTaken = false
    private val touchSlop = ViewConfiguration.get(context).scaledTouchSlop

    // Zoom & pan
    private var zoomScale = 1f
    private var panX = 0f
    private var panY = 0f
    private var hasInitializedFit = false
    private var isMultiTouch = false
    private var lastPanFocusX = 0f
    private var lastPanFocusY = 0f
    private var singlePanLastX = 0f
    private var singlePanLastY = 0f

    private val strokePaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        isDither = true
    }
    private val pageShadowPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#228E5B74")
        style = Paint.Style.FILL
    }
    private val bitmapPaint = Paint(Paint.FILTER_BITMAP_FLAG)
    private val selectionBorderPaint = Paint(Paint.ANTI_ALIAS_FLAG).apply {
        color = Color.parseColor("#E91E63")
        style = Paint.Style.STROKE
        strokeWidth = 2.5f
        pathEffect = DashPathEffect(floatArrayOf(10f, 8f), 0f)
    }
    private val pageRect = RectF()

    private val scaleDetector = ScaleGestureDetector(
        context,
        object : ScaleGestureDetector.SimpleOnScaleGestureListener() {
            override fun onScale(detector: ScaleGestureDetector): Boolean {
                val oldZoom = zoomScale
                val nextZoom = (zoomScale * detector.scaleFactor).coerceIn(0.45f, 4.0f)
                val ratio = nextZoom / oldZoom
                panX = detector.focusX - (detector.focusX - panX) * ratio
                panY = detector.focusY - (detector.focusY - panY) * ratio
                zoomScale = nextZoom
                onZoomChanged?.invoke(zoomScale)
                invalidate()
                return true
            }
        }
    )

    private fun nextId(): Long = idCounter++

    private fun activeStrokes(): MutableList<StrokeRecord> =
        pageStrokes.getOrPut(currentPage) { mutableListOf() }

    private fun activeStickers(): MutableList<TextSticker> =
        pageStickers.getOrPut(currentPage) { mutableListOf() }

    private fun pushUndoSnapshot(pageIdx: Int = currentPage) {
        val stack = undoStacks.getOrPut(pageIdx) { mutableListOf() }
        val strokesCopy = pageStrokes[pageIdx].orEmpty().toList()
        val stickersCopy = pageStickers[pageIdx].orEmpty().map { it.copy() }
        stack.add(PageSnapshot(strokesCopy, stickersCopy))
        if (stack.size > 30) stack.removeAt(0)
        redoStacks[pageIdx]?.clear()
    }

    override fun onSizeChanged(w: Int, h: Int, oldw: Int, oldh: Int) {
        super.onSizeChanged(w, h, oldw, oldh)
        if (w > 0 && h > 0 && !hasInitializedFit) {
            fitWidthToView(w)
            hasInitializedFit = true
        }
    }

    fun fitWidthToView(viewW: Int = width) {
        if (viewW <= 0) return
        val margin = 24f
        zoomScale = ((viewW - margin * 2f) / pageWidthPx.toFloat()).coerceIn(0.45f, 2.5f)
        panX = (viewW - pageWidthPx * zoomScale) / 2f
        panY = 20f
        onZoomChanged?.invoke(zoomScale)
        invalidate()
    }

    fun setZoomValue(targetZoom: Float) {
        val clamped = targetZoom.coerceIn(0.45f, 4.0f)
        val cx = width / 2f
        val cy = height / 2f
        val ratio = clamped / zoomScale
        panX = cx - (cx - panX) * ratio
        panY = cy - (cy - panY) * ratio
        zoomScale = clamped
        onZoomChanged?.invoke(zoomScale)
        invalidate()
    }

    fun getZoomScale(): Float = zoomScale

    fun setPaperStyle(style: PaperStyle) {
        paperStyle = style
        invalidate()
    }

    fun getPaperStyle(): PaperStyle = paperStyle

    fun getPageWidthPx(): Int = pageWidthPx
    fun getPageHeightPx(): Int = pageHeightPx
    fun getPageCount(): Int = pageCount
    fun getCurrentVisiblePage(): Int = currentPage

    fun setDocumentPages(count: Int, isPdf: Boolean, aspectRatio: Float = 1.333f) {
        pageCount = count.coerceAtLeast(1)
        pdfMode = isPdf
        pageWidthPx = 900
        pageHeightPx = (900f * aspectRatio.coerceIn(0.6f, 2.2f)).toInt().coerceAtLeast(600)
        if (currentPage >= pageCount) currentPage = pageCount - 1
        pdfBgBitmap = null
        pdfBgPageIndex = -1
        committedBitmap = null
        committedDirty = true
        if (width > 0) fitWidthToView(width)
        onPageChanged?.invoke(currentPage, pageCount)
        invalidate()
    }

    fun resetBlankDocument() {
        pageStrokes.clear()
        pageStickers.clear()
        undoStacks.clear()
        redoStacks.clear()
        pendingArabicIds.clear()
        selectedStickerId = -1L
        pdfMode = false
        pdfBgBitmap = null
        pdfBgPageIndex = -1
        pageCount = 1
        currentPage = 0
        pageWidthPx = 900
        pageHeightPx = 1200
        committedBitmap = null
        committedDirty = true
        if (width > 0) fitWidthToView(width)
        onPageChanged?.invoke(currentPage, pageCount)
        onStickerSelected?.invoke(null)
        invalidate()
    }

    fun setPdfBackgroundBitmap(pageIdx: Int, bitmap: Bitmap?) {
        if (pageIdx == currentPage) {
            pdfBgBitmap = bitmap
            pdfBgPageIndex = pageIdx
            invalidate()
        }
    }

    fun goToPage(index: Int) {
        val target = index.coerceIn(0, pageCount - 1)
        if (target == currentPage) return
        currentPage = target
        selectedStickerId = -1L
        pendingArabicIds.clear()
        committedDirty = true
        onStickerSelected?.invoke(null)
        onPageChanged?.invoke(currentPage, pageCount)
        invalidate()
    }

    fun addBlankPage() {
        pageCount++
        goToPage(pageCount - 1)
        onContentChanged?.invoke()
    }

    fun clearCurrentPage() {
        if (activeStrokes().isEmpty() && activeStickers().isEmpty()) return
        pushUndoSnapshot()
        activeStrokes().clear()
        activeStickers().clear()
        pendingArabicIds.clear()
        selectedStickerId = -1L
        committedDirty = true
        onStickerSelected?.invoke(null)
        onContentChanged?.invoke()
        invalidate()
    }

    fun undo(): Boolean {
        val stack = undoStacks[currentPage] ?: return false
        if (stack.isEmpty()) return false
        val redo = redoStacks.getOrPut(currentPage) { mutableListOf() }
        redo.add(PageSnapshot(activeStrokes().toList(), activeStickers().map { it.copy() }))
        val prev = stack.removeAt(stack.size - 1)
        pageStrokes[currentPage] = prev.strokes.toMutableList()
        pageStickers[currentPage] = prev.stickers.map { it.copy() }.toMutableList()
        selectedStickerId = -1L
        committedDirty = true
        onStickerSelected?.invoke(null)
        onContentChanged?.invoke()
        invalidate()
        return true
    }

    fun redo(): Boolean {
        val stack = redoStacks[currentPage] ?: return false
        if (stack.isEmpty()) return false
        val undo = undoStacks.getOrPut(currentPage) { mutableListOf() }
        undo.add(PageSnapshot(activeStrokes().toList(), activeStickers().map { it.copy() }))
        val next = stack.removeAt(stack.size - 1)
        pageStrokes[currentPage] = next.strokes.toMutableList()
        pageStickers[currentPage] = next.stickers.map { it.copy() }.toMutableList()
        selectedStickerId = -1L
        committedDirty = true
        onStickerSelected?.invoke(null)
        onContentChanged?.invoke()
        invalidate()
        return true
    }

    fun hasAnyContent(): Boolean {
        return pageStrokes.values.any { it.isNotEmpty() } || pageStickers.values.any { it.isNotEmpty() }
    }

    fun getAllStrokesSnapshot(): Map<Int, List<StrokeRecord>> {
        val out = HashMap<Int, List<StrokeRecord>>()
        for ((k, v) in pageStrokes) out[k] = v.toList()
        return out
    }

    fun getAllTextsSnapshot(): Map<Int, List<TextSticker>> {
        val out = HashMap<Int, List<TextSticker>>()
        for ((k, v) in pageStickers) out[k] = v.map { it.copy() }
        return out
    }

    // ==================== TEXT STICKERS ====================

    fun getSelectedSticker(): TextSticker? =
        activeStickers().firstOrNull { it.id == selectedStickerId }

    fun addTextStickerOnVisiblePage(
        text: String,
        fontIndex: Int,
        sizeSp: Float,
        color: Int,
        bold: Boolean,
        italic: Boolean,
        underline: Boolean,
        align: Layout.Alignment,
        pageX: Float? = null,
        pageY: Float? = null
    ): TextSticker {
        pushUndoSnapshot()
        val sticker = TextSticker(
            id = nextId(),
            text = text,
            x = 24f,
            y = 40f,
            fontIndex = fontIndex.coerceIn(0, (fontStyles.size - 1).coerceAtLeast(0)),
            sizeSp = sizeSp.coerceIn(10f, 72f),
            color = color,
            bold = bold,
            italic = italic,
            underline = underline,
            align = align
        )
        val layout = buildTextLayout(sticker, pageWidthPx, resources.displayMetrics)
        val maxLeft = (pageWidthPx - layout.width - 20f).coerceAtLeast(16f)
        sticker.x = when {
            pageX != null -> pageX.coerceIn(12f, maxLeft)
            containsArabic(text) -> maxLeft
            else -> 24f
        }
        sticker.y = (pageY ?: ((activeStickers().size * 64f + 48f) % (pageHeightPx - 120f).coerceAtLeast(120f)))
            .coerceIn(12f, (pageHeightPx - layout.height - 16f).coerceAtLeast(16f))
        activeStickers().add(sticker)
        selectedStickerId = sticker.id
        onStickerSelected?.invoke(sticker)
        onContentChanged?.invoke()
        invalidate()
        return sticker
    }

    fun updateSelectedSticker(
        fontIndex: Int,
        sizeSp: Float,
        color: Int,
        bold: Boolean,
        italic: Boolean,
        underline: Boolean,
        align: Layout.Alignment,
        textOverride: String? = null
    ): Boolean {
        val s = getSelectedSticker() ?: return false
        pushUndoSnapshot()
        s.fontIndex = fontIndex.coerceIn(0, (fontStyles.size - 1).coerceAtLeast(0))
        s.sizeSp = sizeSp.coerceIn(10f, 72f)
        s.color = color
        s.bold = bold
        s.italic = italic
        s.underline = underline
        s.align = align
        if (textOverride != null && textOverride.isNotBlank()) {
            s.text = textOverride
        }
        onContentChanged?.invoke()
        invalidate()
        return true
    }

    fun deleteSelectedSticker(): Boolean {
        val s = getSelectedSticker() ?: return false
        pushUndoSnapshot()
        activeStickers().removeAll { it.id == s.id }
        selectedStickerId = -1L
        onStickerSelected?.invoke(null)
        onContentChanged?.invoke()
        invalidate()
        return true
    }

    // ==================== ARABIC HANDWRITING (ML KIT INK) ====================

    fun buildArabicInkBatch(usePendingOnly: Boolean = true): InkBatch? {
        val pageList = activeStrokes()
        val eligible = pageList.filter {
            it.tool != ToolMode.HIGHLIGHTER && it.tool != ToolMode.SHAPE && it.pts.isNotEmpty()
        }
        if (eligible.isEmpty()) return null
        val chosen = if (usePendingOnly && pendingArabicIds.isNotEmpty()) {
            eligible.filter { it.id in pendingArabicIds }.ifEmpty { eligible }
        } else {
            eligible
        }
        val inkBuilder = Ink.builder()
        val ids = HashSet<Long>()
        var minX = Float.MAX_VALUE
        var minY = Float.MAX_VALUE
        var maxX = Float.MIN_VALUE
        var maxY = Float.MIN_VALUE
        for (rec in chosen) {
            ids.add(rec.id)
            val sb = Ink.Stroke.builder()
            for (pt in rec.pts) {
                sb.addPoint(Ink.Point.create(pt.x, pt.y, pt.t))
                if (pt.x < minX) minX = pt.x
                if (pt.y < minY) minY = pt.y
                if (pt.x > maxX) maxX = pt.x
                if (pt.y > maxY) maxY = pt.y
            }
            inkBuilder.addStroke(sb.build())
        }
        return InkBatch(
            pageIndex = currentPage,
            strokeIds = ids,
            bounds = RectF(minX, minY, maxX, maxY),
            ink = inkBuilder.build()
        )
    }

    fun clearPendingArabicIds() {
        pendingArabicIds.clear()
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
        align: Layout.Alignment
    ) {
        pushUndoSnapshot(pageIndex)
        pageStrokes[pageIndex]?.removeAll { it.id in strokeIds }
        pendingArabicIds.removeAll(strokeIds)
        val sticker = TextSticker(
            id = nextId(),
            text = text,
            x = bounds.left,
            y = bounds.top,
            fontIndex = fontIndex.coerceIn(0, (fontStyles.size - 1).coerceAtLeast(0)),
            sizeSp = sizeSp.coerceIn(10f, 72f),
            color = color,
            bold = bold,
            italic = italic,
            underline = underline,
            align = align
        )
        val layout = buildTextLayout(sticker, pageWidthPx, resources.displayMetrics)
        val maxLeft = (pageWidthPx - layout.width - 16f).coerceAtLeast(12f)
        sticker.x = if (containsArabic(text)) {
            (bounds.right - layout.width).coerceIn(12f, maxLeft)
        } else {
            bounds.left.coerceIn(12f, maxLeft)
        }
        sticker.y = bounds.top.coerceIn(12f, (pageHeightPx - layout.height - 16f).coerceAtLeast(12f))
        pageStickers.getOrPut(pageIndex) { mutableListOf() }.add(sticker)
        if (pageIndex == currentPage) {
            selectedStickerId = sticker.id
            committedDirty = true
            onStickerSelected?.invoke(sticker)
        }
        onContentChanged?.invoke()
        invalidate()
    }

    // ==================== SERIALIZATION (SAVE / LOAD / PDF SIDECAR) ====================

    fun toJson(): String {
        val root = JSONObject()
        root.put("pageCount", pageCount)
        root.put("pageWidthPx", pageWidthPx)
        root.put("pageHeightPx", pageHeightPx)
        root.put("paperStyle", paperStyle.name)
        val pagesArr = JSONArray()
        val allPageKeys = (pageStrokes.keys + pageStickers.keys).toSortedSet()
        for (p in allPageKeys) {
            val sList = pageStrokes[p].orEmpty()
            val tList = pageStickers[p].orEmpty()
            if (sList.isEmpty() && tList.isEmpty()) continue
            val pObj = JSONObject()
            pObj.put("index", p)
            val sArr = JSONArray()
            for (s in sList) {
                val o = JSONObject()
                o.put("id", s.id)
                o.put("tool", s.tool.name)
                o.put("color", s.color)
                o.put("width", s.width.toDouble())
                if (s.shapeKind != null) o.put("shape", s.shapeKind.name)
                val pArr = JSONArray()
                for (pt in s.pts) {
                    pArr.put(JSONArray().put(pt.x.toDouble()).put(pt.y.toDouble()).put(pt.t))
                }
                o.put("pts", pArr)
                sArr.put(o)
            }
            pObj.put("strokes", sArr)

            val tArr = JSONArray()
            for (t in tList) {
                tArr.put(JSONObject().apply {
                    put("id", t.id)
                    put("text", t.text)
                    put("x", t.x.toDouble())
                    put("y", t.y.toDouble())
                    put("fontIndex", t.fontIndex)
                    put("sizeSp", t.sizeSp.toDouble())
                    put("color", t.color)
                    put("bold", t.bold)
                    put("italic", t.italic)
                    put("underline", t.underline)
                    put("align", t.align.name)
                })
            }
            pObj.put("stickers", tArr)
            pagesArr.put(pObj)
        }
        root.put("pages", pagesArr)
        return root.toString()
    }

    fun loadFromJson(raw: String, keepPdfDimensions: Boolean = false): Boolean {
        return try {
            val root = JSONObject(raw)
            pageStrokes.clear()
            pageStickers.clear()
            undoStacks.clear()
            redoStacks.clear()
            pendingArabicIds.clear()
            selectedStickerId = -1L

            if (!keepPdfDimensions) {
                pageCount = root.optInt("pageCount", 1).coerceAtLeast(1)
                pageWidthPx = root.optInt("pageWidthPx", 900).coerceAtLeast(400)
                pageHeightPx = root.optInt("pageHeightPx", 1200).coerceAtLeast(400)
            }
            paperStyle = try {
                PaperStyle.valueOf(root.optString("paperStyle", PaperStyle.RULED.name))
            } catch (_: Exception) {
                PaperStyle.RULED
            }

            var maxId = 0L
            val pagesArr = root.optJSONArray("pages") ?: JSONArray()
            for (i in 0 until pagesArr.length()) {
                val pObj = pagesArr.optJSONObject(i) ?: continue
                val idx = pObj.optInt("index", 0).coerceAtLeast(0)
                if (!keepPdfDimensions && idx >= pageCount) pageCount = idx + 1

                val sList = mutableListOf<StrokeRecord>()
                val sArr = pObj.optJSONArray("strokes") ?: JSONArray()
                for (j in 0 until sArr.length()) {
                    val o = sArr.optJSONObject(j) ?: continue
                    val id = o.optLong("id", 0L).let { if (it > 0L) it else ++maxId }
                    if (id > maxId) maxId = id
                    val tool = try {
                        ToolMode.valueOf(o.optString("tool", ToolMode.PEN.name))
                    } catch (_: Exception) {
                        ToolMode.PEN
                    }
                    val shape = o.optString("shape", "").takeIf { it.isNotEmpty() }?.let {
                        try { ShapeKind.valueOf(it) } catch (_: Exception) { null }
                    }
                    val pArr = o.optJSONArray("pts") ?: JSONArray()
                    val pts = ArrayList<StrokePt>(pArr.length())
                    for (k in 0 until pArr.length()) {
                        val arrPt = pArr.optJSONArray(k) ?: continue
                        pts.add(
                            StrokePt(
                                arrPt.optDouble(0, 0.0).toFloat(),
                                arrPt.optDouble(1, 0.0).toFloat(),
                                arrPt.optLong(2, 0L)
                            )
                        )
                    }
                    if (pts.isNotEmpty()) {
                        sList.add(
                            StrokeRecord(
                                id = id,
                                tool = tool,
                                color = o.optInt("color", Color.BLACK),
                                width = o.optDouble("width", 5.0).toFloat(),
                                pts = pts,
                                shapeKind = shape
                            )
                        )
                    }
                }
                if (sList.isNotEmpty()) pageStrokes[idx] = sList

                val tList = mutableListOf<TextSticker>()
                val tArr = pObj.optJSONArray("stickers") ?: JSONArray()
                for (j in 0 until tArr.length()) {
                    val o = tArr.optJSONObject(j) ?: continue
                    val id = o.optLong("id", 0L).let { if (it > 0L) it else ++maxId }
                    if (id > maxId) maxId = id
                    val align = try {
                        Layout.Alignment.valueOf(o.optString("align", Layout.Alignment.ALIGN_NORMAL.name))
                    } catch (_: Exception) {
                        Layout.Alignment.ALIGN_NORMAL
                    }
                    tList.add(
                        TextSticker(
                            id = id,
                            text = o.optString("text", ""),
                            x = o.optDouble("x", 24.0).toFloat(),
                            y = o.optDouble("y", 40.0).toFloat(),
                            fontIndex = o.optInt("fontIndex", 0).coerceIn(0, (fontStyles.size - 1).coerceAtLeast(0)),
                            sizeSp = o.optDouble("sizeSp", 20.0).toFloat(),
                            color = o.optInt("color", Color.BLACK),
                            bold = o.optBoolean("bold", false),
                            italic = o.optBoolean("italic", false),
                            underline = o.optBoolean("underline", false),
                            align = align
                        )
                    )
                }
                if (tList.isNotEmpty()) pageStickers[idx] = tList
            }
            idCounter = maxId + 1L
            committedDirty = true
            onPageChanged?.invoke(currentPage, pageCount)
            invalidate()
            true
        } catch (_: Exception) {
            false
        }
    }

    // ==================== RENDERING ====================

    private fun ensureCommittedBitmap() {
        val existing = committedBitmap
        if (existing == null || existing.width != pageWidthPx || existing.height != pageHeightPx) {
            committedBitmap = try {
                Bitmap.createBitmap(pageWidthPx, pageHeightPx, Bitmap.Config.ARGB_8888)
            } catch (_: OutOfMemoryError) {
                null
            }
            committedDirty = true
        }
        val bmp = committedBitmap ?: return
        if (!committedDirty) return
        bmp.eraseColor(Color.TRANSPARENT)
        val c = Canvas(bmp)
        val strokes = activeStrokes()
        for (rec in strokes) {
            if (rec.tool == ToolMode.HIGHLIGHTER) drawStrokeRecord(c, rec, strokePaint)
        }
        for (rec in strokes) {
            if (rec.tool != ToolMode.HIGHLIGHTER) drawStrokeRecord(c, rec, strokePaint)
        }
        committedDirty = false
    }

    override fun onDraw(canvas: Canvas) {
        super.onDraw(canvas)
        val bg = if (paperStyle == PaperStyle.DARK && !pdfMode) "#15151B" else "#FBEFF4"
        canvas.drawColor(Color.parseColor(bg))

        canvas.save()
        canvas.translate(panX, panY)
        canvas.scale(zoomScale, zoomScale)

        pageRect.set(6f, 8f, pageWidthPx + 6f, pageHeightPx + 8f)
        canvas.drawRoundRect(pageRect, 14f, 14f, pageShadowPaint)

        pageRect.set(0f, 0f, pageWidthPx.toFloat(), pageHeightPx.toFloat())
        val pdfBmp = if (pdfMode && pdfBgPageIndex == currentPage) pdfBgBitmap else null
        if (pdfBmp != null) {
            strokePaint.reset()
            strokePaint.color = Color.WHITE
            strokePaint.style = Paint.Style.FILL
            canvas.drawRect(pageRect, strokePaint)
            canvas.drawBitmap(pdfBmp, null, pageRect, bitmapPaint)
        } else {
            drawPaperBackground(canvas, pageWidthPx, pageHeightPx, paperStyle)
        }

        ensureCommittedBitmap()
        committedBitmap?.let { canvas.drawBitmap(it, 0f, 0f, bitmapPaint) }

        // Live stroke / shape preview
        if (isDrawing) {
            if (currentMode == ToolMode.SHAPE) {
                val preview = StrokeRecord(
                    id = -1L,
                    tool = ToolMode.SHAPE,
                    color = currentColor,
                    width = currentPenWidth,
                    pts = listOf(
                        StrokePt(shapeStartX, shapeStartY, 0L),
                        StrokePt(shapeEndX, shapeEndY, 0L)
                    ),
                    shapeKind = currentShapeKind
                )
                drawStrokeRecord(canvas, preview, strokePaint)
            } else if (activePts.isNotEmpty()) {
                val liveRec = StrokeRecord(
                    id = -1L,
                    tool = currentMode,
                    color = currentColor,
                    width = if (currentMode == ToolMode.HIGHLIGHTER) currentHighlighterWidth else currentPenWidth,
                    pts = activePts
                )
                drawStrokeRecord(canvas, liveRec, strokePaint)
            }
        }

        drawTextStickers(
            canvas = canvas,
            pageW = pageWidthPx,
            stickers = activeStickers(),
            dm = resources.displayMetrics,
            selectedId = selectedStickerId,
            borderPaint = selectionBorderPaint
        )

        canvas.restore()
    }

    // ==================== TOUCH HANDLING ====================

    private fun screenToPageX(sx: Float): Float = (sx - panX) / zoomScale
    private fun screenToPageY(sy: Float): Float = (sy - panY) / zoomScale

    private fun hitTestSticker(px: Float, py: Float): TextSticker? {
        val list = activeStickers()
        for (i in list.indices.reversed()) {
            val s = list[i]
            val layout = buildTextLayout(s, pageWidthPx, resources.displayMetrics)
            val rect = RectF(s.x - 14f, s.y - 12f, s.x + layout.width + 14f, s.y + layout.height + 12f)
            if (rect.contains(px, py)) return s
        }
        return null
    }

    private fun eraseNear(px: Float, py: Float): Boolean {
        val list = activeStrokes()
        val r = currentEraserRadius
        val toRemove = list.filter { rec ->
            when {
                rec.tool == ToolMode.SHAPE && rec.pts.size >= 2 -> {
                    pointToSegmentDist(px, py, rec.pts.first().x, rec.pts.first().y, rec.pts.last().x, rec.pts.last().y) <= r + rec.width * 0.5f
                }
                else -> rec.pts.any { pt -> hypot(pt.x - px, pt.y - py) <= r + rec.width * 0.4f }
            }
        }
        if (toRemove.isEmpty()) return false
        if (!eraserSnapshotTaken) {
            pushUndoSnapshot()
            eraserSnapshotTaken = true
        }
        val rmIds = toRemove.map { it.id }.toSet()
        list.removeAll { it.id in rmIds }
        pendingArabicIds.removeAll(rmIds)
        committedDirty = true
        onContentChanged?.invoke()
        return true
    }

    override fun performClick(): Boolean {
        super.performClick()
        return true
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        scaleDetector.onTouchEvent(event)

        if (event.pointerCount >= 2) {
            if (isDrawing) {
                isDrawing = false
                activePts.clear()
                activePath.reset()
            }
            draggingSticker = false
            val fx = (event.getX(0) + event.getX(1)) / 2f
            val fy = (event.getY(0) + event.getY(1)) / 2f
            if (!isMultiTouch) {
                isMultiTouch = true
                lastPanFocusX = fx
                lastPanFocusY = fy
            } else {
                panX += fx - lastPanFocusX
                panY += fy - lastPanFocusY
                lastPanFocusX = fx
                lastPanFocusY = fy
                invalidate()
            }
            return true
        } else if (isMultiTouch) {
            if (event.actionMasked == MotionEvent.ACTION_UP || event.actionMasked == MotionEvent.ACTION_CANCEL) {
                isMultiTouch = false
            }
            return true
        }

        val px = screenToPageX(event.x)
        val py = screenToPageY(event.y)
        val now = System.currentTimeMillis()

        when (currentMode) {
            ToolMode.READ_SCROLL -> {
                when (event.actionMasked) {
                    MotionEvent.ACTION_DOWN -> {
                        singlePanLastX = event.x
                        singlePanLastY = event.y
                    }
                    MotionEvent.ACTION_MOVE -> {
                        panX += event.x - singlePanLastX
                        panY += event.y - singlePanLastY
                        singlePanLastX = event.x
                        singlePanLastY = event.y
                        invalidate()
                    }
                    MotionEvent.ACTION_UP -> performClick()
                }
                return true
            }

            ToolMode.TEXT -> {
                when (event.actionMasked) {
                    MotionEvent.ACTION_DOWN -> {
                        dragStartX = event.x
                        dragStartY = event.y
                        dragSnapshotTaken = false
                        val hit = hitTestSticker(px, py)
                        if (hit != null) {
                            selectedStickerId = hit.id
                            draggingSticker = true
                            dragOffsetX = px - hit.x
                            dragOffsetY = py - hit.y
                            onStickerSelected?.invoke(hit)
                        } else {
                            selectedStickerId = -1L
                            draggingSticker = false
                            onStickerSelected?.invoke(null)
                        }
                        invalidate()
                    }
                    MotionEvent.ACTION_MOVE -> {
                        if (draggingSticker) {
                            val s = getSelectedSticker()
                            if (s != null) {
                                if (!dragSnapshotTaken) {
                                    pushUndoSnapshot()
                                    dragSnapshotTaken = true
                                }
                                s.x = (px - dragOffsetX).coerceIn(0f, (pageWidthPx - 40f).coerceAtLeast(0f))
                                s.y = (py - dragOffsetY).coerceIn(0f, (pageHeightPx - 40f).coerceAtLeast(0f))
                                invalidate()
                            }
                        }
                    }
                    MotionEvent.ACTION_UP -> {
                        val moved = hypot(event.x - dragStartX, event.y - dragStartY)
                        if (!draggingSticker && moved < touchSlop) {
                            onEmptyTextTap?.invoke(px, py)
                        } else if (dragSnapshotTaken) {
                            onContentChanged?.invoke()
                        }
                        draggingSticker = false
                        performClick()
                    }
                    MotionEvent.ACTION_CANCEL -> draggingSticker = false
                }
                return true
            }

            ToolMode.ERASER -> {
                when (event.actionMasked) {
                    MotionEvent.ACTION_DOWN -> {
                        eraserSnapshotTaken = false
                        if (eraseNear(px, py)) invalidate()
                    }
                    MotionEvent.ACTION_MOVE -> {
                        if (eraseNear(px, py)) invalidate()
                    }
                    MotionEvent.ACTION_UP -> {
                        eraserSnapshotTaken = false
                        performClick()
                    }
                }
                return true
            }

            ToolMode.SHAPE -> {
                when (event.actionMasked) {
                    MotionEvent.ACTION_DOWN -> {
                        isDrawing = true
                        shapeStartX = px
                        shapeStartY = py
                        shapeEndX = px
                        shapeEndY = py
                        invalidate()
                    }
                    MotionEvent.ACTION_MOVE -> {
                        if (isDrawing) {
                            shapeEndX = px
                            shapeEndY = py
                            invalidate()
                        }
                    }
                    MotionEvent.ACTION_UP -> {
                        if (isDrawing && hypot(shapeEndX - shapeStartX, shapeEndY - shapeStartY) > 6f) {
                            pushUndoSnapshot()
                            val rec = StrokeRecord(
                                id = nextId(),
                                tool = ToolMode.SHAPE,
                                color = currentColor,
                                width = currentPenWidth,
                                pts = listOf(StrokePt(shapeStartX, shapeStartY, now), StrokePt(shapeEndX, shapeEndY, now)),
                                shapeKind = currentShapeKind
                            )
                            activeStrokes().add(rec)
                            committedDirty = true
                            onContentChanged?.invoke()
                        }
                        isDrawing = false
                        invalidate()
                        performClick()
                    }
                    MotionEvent.ACTION_CANCEL -> {
                        isDrawing = false
                        invalidate()
                    }
                }
                return true
            }

            else -> {
                when (event.actionMasked) {
                    MotionEvent.ACTION_DOWN -> {
                        isDrawing = true
                        activePts.clear()
                        activePts.add(StrokePt(px, py, now))
                        invalidate()
                    }
                    MotionEvent.ACTION_MOVE -> {
                        if (isDrawing) {
                            val last = activePts.lastOrNull()
                            if (last == null || hypot(px - last.x, py - last.y) >= 1.5f) {
                                activePts.add(StrokePt(px, py, now))
                                invalidate()
                            }
                        }
                    }
                    MotionEvent.ACTION_UP -> {
                        if (isDrawing && activePts.isNotEmpty()) {
                            pushUndoSnapshot()
                            val rec = StrokeRecord(
                                id = nextId(),
                                tool = currentMode,
                                color = currentColor,
                                width = if (currentMode == ToolMode.HIGHLIGHTER) currentHighlighterWidth else currentPenWidth,
                                pts = ArrayList(activePts)
                            )
                            activeStrokes().add(rec)
                            committedDirty = true
                            if (currentMode != ToolMode.HIGHLIGHTER) {
                                pendingArabicIds.add(rec.id)
                                onStrokeAddedForArabic?.invoke(rec.id)
                            }
                            onContentChanged?.invoke()
                        }
                        isDrawing = false
                        activePts.clear()
                        invalidate()
                        performClick()
                    }
                    MotionEvent.ACTION_CANCEL -> {
                        isDrawing = false
                        activePts.clear()
                        invalidate()
                    }
                }
                return true
            }
        }
    }

    fun releaseBitmaps() {
        committedBitmap = null
        pdfBgBitmap = null
    }

    companion object {
        private val builtInFonts = listOf(
            FontStyleSpec("Normal", "sans-serif"),
            FontStyleSpec("Casual", "casual"),
            FontStyleSpec("Serif", "serif"),
            FontStyleSpec("Soft", "sans-serif-light"),
            FontStyleSpec("Neat", "sans-serif-medium"),
            FontStyleSpec("Mono", "monospace")
        )

        val fontStyles: MutableList<FontStyleSpec> = builtInFonts.toMutableList()
        private val loadedTypefaces = HashMap<String, Typeface>()

        fun registerImportedFonts(dir: File) {
            fontStyles.clear()
            fontStyles.addAll(builtInFonts)
            loadedTypefaces.clear()
            val files = dir.listFiles { f ->
                f.isFile && f.extension.lowercase(Locale.ROOT) in listOf("ttf", "otf")
            }?.sortedBy { it.name.lowercase(Locale.ROOT) }.orEmpty()
            for (f in files) {
                try {
                    val tf = Typeface.createFromFile(f)
                    loadedTypefaces[f.absolutePath] = tf
                    fontStyles.add(FontStyleSpec(f.nameWithoutExtension, "sans-serif", f.absolutePath))
                } catch (_: Exception) {
                }
            }
        }

        fun findFontIndexByName(fileName: String?): Int {
            if (fileName.isNullOrBlank()) return 0
            val idx = fontStyles.indexOfFirst { spec ->
                spec.fontFilePath != null && File(spec.fontFilePath).name.equals(fileName, ignoreCase = true)
            }
            return if (idx >= 0) idx else 0
        }

        fun resolveTypeface(fontIndex: Int, bold: Boolean, italic: Boolean): Typeface {
            val spec = fontStyles.getOrNull(fontIndex) ?: builtInFonts.first()
            val style = when {
                bold && italic -> Typeface.BOLD_ITALIC
                bold -> Typeface.BOLD
                italic -> Typeface.ITALIC
                else -> Typeface.NORMAL
            }
            val path = spec.fontFilePath
            if (path != null) {
                val base = loadedTypefaces[path] ?: try {
                    Typeface.createFromFile(path).also { loadedTypefaces[path] = it }
                } catch (_: Exception) {
                    null
                }
                if (base != null) return Typeface.create(base, style)
            }
            return Typeface.create(spec.family, style)
        }

        fun containsArabic(text: String): Boolean = text.any { ch ->
            ch in '\u0600'..'\u06FF' || ch in '\u0750'..'\u077F' || ch in '\u08A0'..'\u08FF'
        }

        fun buildTextLayout(s: TextSticker, pageW: Int, dm: DisplayMetrics): StaticLayout {
            val tp = TextPaint(Paint.ANTI_ALIAS_FLAG).apply {
                color = s.color
                textSize = TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_SP, s.sizeSp, dm)
                typeface = resolveTypeface(s.fontIndex, s.bold, s.italic)
                isUnderlineText = s.underline
            }
            val maxW = (pageW - 36).coerceAtLeast(160)
            val lines = s.text.split('\n')
            val longest = lines.maxOfOrNull { tp.measureText(it) } ?: 60f
            val layoutW = (longest + 24f).toInt().coerceIn(72, maxW)
            val isRtl = containsArabic(s.text)
            return StaticLayout.Builder.obtain(s.text, 0, s.text.length, tp, layoutW)
                .setAlignment(s.align)
                .setTextDirection(if (isRtl) TextDirectionHeuristics.RTL else TextDirectionHeuristics.LTR)
                .setIncludePad(false)
                .build()
        }

        fun drawPaperBackground(canvas: Canvas, w: Int, h: Int, style: PaperStyle) {
            val p = Paint(Paint.ANTI_ALIAS_FLAG)
            val bgColor = when (style) {
                PaperStyle.DARK -> Color.parseColor("#22222A")
                PaperStyle.PLAIN -> Color.WHITE
                else -> Color.parseColor("#FFFCFD")
            }
            p.color = bgColor
            p.style = Paint.Style.FILL
            canvas.drawRect(0f, 0f, w.toFloat(), h.toFloat(), p)

            when (style) {
                PaperStyle.RULED -> {
                    p.color = Color.parseColor("#F1D7E2")
                    p.strokeWidth = 1.5f
                    var y = 64f
                    while (y < h) {
                        canvas.drawLine(0f, y, w.toFloat(), y, p)
                        y += 42f
                    }
                    p.color = Color.parseColor("#F4A6C1")
                    p.strokeWidth = 2f
                    canvas.drawLine(w - 64f, 0f, w - 64f, h.toFloat(), p)
                }
                PaperStyle.GRID -> {
                    p.color = Color.parseColor("#EFE0E8")
                    p.strokeWidth = 1.2f
                    var x = 40f
                    while (x < w) {
                        canvas.drawLine(x, 0f, x, h.toFloat(), p)
                        x += 40f
                    }
                    var y = 40f
                    while (y < h) {
                        canvas.drawLine(0f, y, w.toFloat(), y, p)
                        y += 40f
                    }
                }
                PaperStyle.DOT -> {
                    p.color = Color.parseColor("#E3C7D5")
                    var y = 40f
                    while (y < h) {
                        var x = 40f
                        while (x < w) {
                            canvas.drawCircle(x, y, 2.2f, p)
                            x += 40f
                        }
                        y += 40f
                    }
                }
                PaperStyle.DARK -> {
                    p.color = Color.parseColor("#353542")
                    p.strokeWidth = 1.2f
                    var y = 64f
                    while (y < h) {
                        canvas.drawLine(0f, y, w.toFloat(), y, p)
                        y += 42f
                    }
                }
                PaperStyle.PLAIN -> Unit
            }
        }

        fun drawStrokeRecord(canvas: Canvas, rec: StrokeRecord, paint: Paint) {
            if (rec.pts.isEmpty()) return
            paint.reset()
            paint.isAntiAlias = true
            paint.isDither = true
            paint.style = Paint.Style.STROKE
            paint.strokeCap = Paint.Cap.ROUND
            paint.strokeJoin = Paint.Join.ROUND
            paint.color = rec.color
            paint.strokeWidth = rec.width

            if (rec.tool == ToolMode.SHAPE && rec.pts.size >= 2) {
                val x1 = rec.pts.first().x
                val y1 = rec.pts.first().y
                val x2 = rec.pts.last().x
                val y2 = rec.pts.last().y
                when (rec.shapeKind ?: ShapeKind.LINE) {
                    ShapeKind.LINE -> canvas.drawLine(x1, y1, x2, y2, paint)
                    ShapeKind.RECT -> canvas.drawRect(min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2), paint)
                    ShapeKind.CIRCLE -> canvas.drawOval(RectF(min(x1, x2), min(y1, y2), max(x1, x2), max(y1, y2)), paint)
                    ShapeKind.ARROW -> {
                        canvas.drawLine(x1, y1, x2, y2, paint)
                        val angle = atan2((y2 - y1).toDouble(), (x2 - x1).toDouble())
                        val head = max(14f, rec.width * 3.2f)
                        val a1 = angle + Math.toRadians(150.0)
                        val a2 = angle - Math.toRadians(150.0)
                        canvas.drawLine(x2, y2, (x2 + head * cos(a1)).toFloat(), (y2 + head * sin(a1)).toFloat(), paint)
                        canvas.drawLine(x2, y2, (x2 + head * cos(a2)).toFloat(), (y2 + head * sin(a2)).toFloat(), paint)
                    }
                }
                return
            }

            if (rec.pts.size == 1) {
                val pt = rec.pts.first()
                paint.style = Paint.Style.FILL
                if (rec.tool == ToolMode.HIGHLIGHTER) paint.alpha = 88
                canvas.drawCircle(pt.x, pt.y, rec.width * 0.5f, paint)
                return
            }

            val path = Path()
            path.moveTo(rec.pts[0].x, rec.pts[0].y)
            for (i in 1 until rec.pts.size - 1) {
                val midX = (rec.pts[i].x + rec.pts[i + 1].x) / 2f
                val midY = (rec.pts[i].y + rec.pts[i + 1].y) / 2f
                path.quadTo(rec.pts[i].x, rec.pts[i].y, midX, midY)
            }
            val last = rec.pts.last()
            path.lineTo(last.x, last.y)

            when (rec.tool) {
                ToolMode.HIGHLIGHTER -> {
                    paint.alpha = 88
                    paint.strokeCap = Paint.Cap.SQUARE
                    canvas.drawPath(path, paint)
                }
                ToolMode.PENCIL -> {
                    paint.alpha = 185
                    paint.strokeWidth = max(1.5f, rec.width * 0.85f)
                    canvas.drawPath(path, paint)
                }
                ToolMode.FOUNTAIN -> {
                    paint.strokeCap = Paint.Cap.BUTT
                    paint.strokeWidth = max(2f, rec.width * 1.15f)
                    canvas.drawPath(path, paint)
                }
                ToolMode.GLOW -> {
                    val outerColor = Color.argb(72, Color.red(rec.color), Color.green(rec.color), Color.blue(rec.color))
                    paint.color = outerColor
                    paint.strokeWidth = rec.width * 2.5f
                    canvas.drawPath(path, paint)
                    paint.color = rec.color
                    paint.strokeWidth = rec.width * 0.9f
                    canvas.drawPath(path, paint)
                }
                ToolMode.DASHED -> {
                    val dash = max(10f, rec.width * 2.5f)
                    paint.pathEffect = DashPathEffect(floatArrayOf(dash, dash * 0.9f), 0f)
                    canvas.drawPath(path, paint)
                }
                else -> canvas.drawPath(path, paint)
            }
        }

        fun drawTextStickers(
            canvas: Canvas,
            pageW: Int,
            stickers: List<TextSticker>,
            dm: DisplayMetrics,
            selectedId: Long,
            borderPaint: Paint?
        ) {
            for (s in stickers) {
                val layout = buildTextLayout(s, pageW, dm)
                canvas.save()
                canvas.translate(s.x, s.y)
                layout.draw(canvas)
                if (s.id == selectedId && borderPaint != null) {
                    canvas.drawRoundRect(
                        RectF(-10f, -8f, layout.width + 10f, layout.height + 8f),
                        10f,
                        10f,
                        borderPaint
                    )
                }
                canvas.restore()
            }
        }

        fun renderPageToCanvas(
            canvas: Canvas,
            pageW: Int,
            pageH: Int,
            paper: PaperStyle,
            pdfActive: Boolean,
            strokes: List<StrokeRecord>,
            stickers: List<TextSticker>,
            dm: DisplayMetrics,
            drawPdfBg: (Canvas, Int, Int) -> Unit
        ) {
            val paint = Paint(Paint.ANTI_ALIAS_FLAG)
            if (pdfActive) {
                paint.color = Color.WHITE
                paint.style = Paint.Style.FILL
                canvas.drawRect(0f, 0f, pageW.toFloat(), pageH.toFloat(), paint)
                drawPdfBg(canvas, pageW, pageH)
            } else {
                drawPaperBackground(canvas, pageW, pageH, paper)
            }
            for (rec in strokes) {
                if (rec.tool == ToolMode.HIGHLIGHTER) drawStrokeRecord(canvas, rec, paint)
            }
            for (rec in strokes) {
                if (rec.tool != ToolMode.HIGHLIGHTER) drawStrokeRecord(canvas, rec, paint)
            }
            drawTextStickers(canvas, pageW, stickers, dm, -1L, null)
        }

        private fun pointToSegmentDist(px: Float, py: Float, x1: Float, y1: Float, x2: Float, y2: Float): Float {
            val dx = x2 - x1
            val dy = y2 - y1
            val lenSq = dx * dx + dy * dy
            if (lenSq == 0f) return hypot(px - x1, py - y1)
            val t = (((px - x1) * dx + (py - y1) * dy) / lenSq).coerceIn(0f, 1f)
            return hypot(px - (x1 + t * dx), py - (y1 + t * dy))
        }
    }
}
