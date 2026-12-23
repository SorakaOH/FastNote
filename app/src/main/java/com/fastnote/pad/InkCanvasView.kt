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
import android.text.Layout
import android.text.StaticLayout
import android.text.TextDirectionHeuristics
import android.text.TextPaint
import android.util.DisplayMetrics
import android.util.TypedValue
import android.view.MotionEvent
import android.view.View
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
        PEN, FOUNTAIN, GLOW, DASHED, HIGHLIGHTER, ERASER, STAMP, TEXT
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
        val mode: ToolMode,
        val color: Int,
        val width: Float,
        val points: List<StrokePoint>,
        val stampText: String? = null
    )

    data class TextSticker(
        val text: String,
        var x: Float,
        var y: Float,
        var fontIndex: Int,
        var sizeSp: Float,
        var color: Int,
        var bold: Boolean,
        var italic: Boolean,
        var align: Int // 0 = Right/Start, 1 = Center, 2 = Left/End
    )

    var onStickerSelected: ((TextSticker) -> Unit)? = null

    private var currentMode: ToolMode = ToolMode.PEN
    private var currentColor: Int = Color.parseColor("#3D1E32")
    private var currentBaseWidth: Float = 6.0f
    private var currentStamp: String = "★"
    private var shapeSnapEnabled: Boolean = false
    private var neatLevel: NeatLevel = NeatLevel.NEAT
    private var paperStyle: PaperStyle = PaperStyle.PINK_LINED
    private var showPaperBackground: Boolean = true

    // Cached bitmaps for ultra-fast drawing on low-end tablets
    private var paperBitmap: Bitmap? = null
    private var cacheBitmap: Bitmap? = null
    private var cacheCanvas: Canvas? = null

    private val strokes = mutableListOf<StrokeRecord>()
    private val redoStack = mutableListOf<StrokeRecord>()
    private val textStickers = mutableListOf<TextSticker>()

    private var selectedStickerIndex: Int = -1
    private var dragStickerIndex: Int = -1
    private var dragOffsetX = 0f
    private var dragOffsetY = 0f

    // Pre-allocated objects (zero allocations inside onDraw / onTouchEvent)
    private val activePoints = mutableListOf<StrokePoint>()
    private val activePath = Path()
    private var lastX = 0f
    private var lastY = 0f
    private var fountainLastW = 6f
    private var fountainLastX = 0f
    private var fountainLastY = 0f

    private val fastBitmapPaint = Paint().apply {
        isFilterBitmap = false
        isDither = false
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

    private val stampLivePaint = Paint().apply {
        textAlign = Paint.Align.CENTER
        isAntiAlias = true
    }

    private val selectionBorderPaint = Paint().apply {
        color = Color.parseColor("#E91E63")
        style = Paint.Style.STROKE
        strokeWidth = 3f
        isAntiAlias = true
        pathEffect = DashPathEffect(floatArrayOf(12f, 8f), 0f)
    }

    private val dashEffectCache = mutableMapOf<Int, DashPathEffect>()

    fun setMode(mode: ToolMode) {
        currentMode = mode
        if (mode != ToolMode.TEXT) {
            dragStickerIndex = -1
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

    fun setNeatLevel(level: NeatLevel) {
        neatLevel = level
    }

    fun getNeatLevel(): NeatLevel = neatLevel

    fun setPaperStyle(style: PaperStyle) {
        paperStyle = style
        rebuildPaperBitmap()
        invalidate()
    }

    fun getPaperStyle(): PaperStyle = paperStyle

    fun setShowPaperBackground(show: Boolean) {
        showPaperBackground = show
        if (show) {
            rebuildPaperBitmap()
        } else {
            paperBitmap?.recycle()
            paperBitmap = null
        }
        invalidate()
    }

    // ==================== INK RESTYLING & BEAUTIFY ====================

    fun neatifyAllStrokes(): Int {
        var count = 0
        for (i in strokes.indices) {
            val s = strokes[i]
            if (isBeautifyEligible(s.mode) && s.points.size >= 4) {
                strokes[i] = s.copy(points = smoothStrokePoints(s.points, 2))
                count++
            }
        }
        if (count > 0) {
            redrawCache()
            invalidate()
        }
        return count
    }

    fun recolorAllStrokes(color: Int): Int {
        var count = 0
        for (i in strokes.indices) {
            val s = strokes[i]
            if (s.mode != ToolMode.ERASER) {
                strokes[i] = s.copy(color = color)
                count++
            }
        }
        if (count > 0) {
            redrawCache()
            invalidate()
        }
        return count
    }

    fun scaleAllStrokeWidths(factor: Float): Int {
        var count = 0
        for (i in strokes.indices) {
            val s = strokes[i]
            if (s.mode != ToolMode.ERASER) {
                val maxW = if (s.mode == ToolMode.STAMP) 110f else 56f
                val minW = if (s.mode == ToolMode.STAMP) 18f else 2f
                strokes[i] = s.copy(width = (s.width * factor).coerceIn(minW, maxW))
                count++
            }
        }
        if (count > 0) {
            redrawCache()
            invalidate()
        }
        return count
    }

    // ==================== TEXT STICKERS ====================

    fun addTextSticker(
        text: String,
        fontIndex: Int,
        sizeSp: Float,
        color: Int,
        bold: Boolean,
        italic: Boolean,
        align: Int
    ) {
        val w = width.coerceAtLeast(360)
        val h = height.coerceAtLeast(360)
        val x = (w * 0.11f)
        val y = (h * 0.20f + (textStickers.size % 5) * 48f).coerceAtMost(h * 0.72f)
        textStickers.add(
            TextSticker(text, x, y, fontIndex, sizeSp, color, bold, italic, align)
        )
        selectedStickerIndex = textStickers.lastIndex
        currentMode = ToolMode.TEXT
        invalidate()
    }

    fun updateSelectedSticker(
        fontIndex: Int,
        sizeSp: Float,
        color: Int,
        bold: Boolean,
        italic: Boolean,
        align: Int
    ): Boolean {
        val idx = if (selectedStickerIndex in textStickers.indices) {
            selectedStickerIndex
        } else {
            textStickers.lastIndex
        }
        if (idx !in textStickers.indices) return false
        val s = textStickers[idx]
        s.fontIndex = fontIndex
        s.sizeSp = sizeSp
        s.color = color
        s.bold = bold
        s.italic = italic
        s.align = align
        selectedStickerIndex = idx
        invalidate()
        return true
    }

    fun deleteSelectedOrLastSticker(): Boolean {
        if (textStickers.isEmpty()) return false
        val idx = if (selectedStickerIndex in textStickers.indices) {
            selectedStickerIndex
        } else {
            textStickers.lastIndex
        }
        textStickers.removeAt(idx)
        selectedStickerIndex = textStickers.lastIndex
        dragStickerIndex = -1
        invalidate()
        return true
    }

    fun getTextStickersSnapshot(): List<TextSticker> =
        textStickers.map { it.copy() }

    fun loadPageContent(savedStrokes: List<StrokeRecord>, savedTexts: List<TextSticker>) {
        strokes.clear()
        strokes.addAll(savedStrokes)
        textStickers.clear()
        textStickers.addAll(savedTexts.map { it.copy() })
        selectedStickerIndex = textStickers.lastIndex
        dragStickerIndex = -1
        redoStack.clear()
        activePoints.clear()
        activePath.reset()
        redrawCache()
        invalidate()
    }

    // ==================== UNDO / REDO / CLEAR ====================

    fun undo(): Boolean {
        if (strokes.isEmpty()) return false
        redoStack.add(strokes.removeAt(strokes.lastIndex))
        redrawCache()
        invalidate()
        return true
    }

    fun redo(): Boolean {
        if (redoStack.isEmpty()) return false
        strokes.add(redoStack.removeAt(redoStack.lastIndex))
        redrawCache()
        invalidate()
        return true
    }

    fun clearAll() {
        strokes.clear()
        redoStack.clear()
        textStickers.clear()
        selectedStickerIndex = -1
        dragStickerIndex = -1
        activePoints.clear()
        activePath.reset()
        cacheBitmap?.eraseColor(Color.TRANSPARENT)
        invalidate()
    }

    fun getStrokesSnapshot(): List<StrokeRecord> = strokes.toList()

    fun exportInk(): Ink? {
        val builder = Ink.builder()
        var hasStroke = false
        for (record in strokes) {
            if (isBeautifyEligible(record.mode) && record.points.isNotEmpty()) {
                val sb = Ink.Stroke.builder()
                for (p in record.points) {
                    sb.addPoint(Ink.Point.create(p.x, p.y, p.t))
                }
                builder.addStroke(sb.build())
                hasStroke = true
            }
        }
        return if (hasStroke) builder.build() else null
    }

    // ==================== BITMAP LIFECYCLE ====================

    override fun onSizeChanged(w: Int, h: Int, oldw: Int, oldh: Int) {
        super.onSizeChanged(w, h, oldw, oldh)
        if (w <= 0 || h <= 0) return

        val oldCache = cacheBitmap
        cacheBitmap = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
        cacheCanvas = Canvas(cacheBitmap!!)
        redrawCache()
        oldCache?.recycle()

        if (showPaperBackground) {
            rebuildPaperBitmap()
        }
    }

    private fun rebuildPaperBitmap() {
        val w = width
        val h = height
        if (!showPaperBackground || w <= 0 || h <= 0) return
        val oldPaper = paperBitmap
        val newPaper = Bitmap.createBitmap(w, h, Bitmap.Config.RGB_565)
        val cvs = Canvas(newPaper)
        drawPaperBackground(cvs, w, h, paperStyle)
        paperBitmap = newPaper
        oldPaper?.recycle()
    }

    private fun redrawCache() {
        val bmp = cacheBitmap ?: return
        val cvs = cacheCanvas ?: return
        bmp.eraseColor(Color.TRANSPARENT)
        for (record in strokes) {
            drawStrokeRecord(cvs, record)
        }
    }

    // ==================== FAST DRAWING ====================

    override fun onDraw(canvas: Canvas) {
        if (showPaperBackground) {
            paperBitmap?.let { canvas.drawBitmap(it, 0f, 0f, fastBitmapPaint) }
        }
        cacheBitmap?.let { canvas.drawBitmap(it, 0f, 0f, fastBitmapPaint) }

        if (textStickers.isNotEmpty()) {
            val showSel = if (currentMode == ToolMode.TEXT) selectedStickerIndex else -1
            drawTextStickers(
                canvas,
                width,
                textStickers,
                resources.displayMetrics,
                showSel,
                selectionBorderPaint
            )
        }

        // Only draw active non-incremental strokes here (PEN, GLOW, DASHED, HIGHLIGHTER)
        if (activePoints.isNotEmpty()) {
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
    }

    @Suppress("DEPRECATION")
    private fun invalidateSegment(x1: Float, y1: Float, x2: Float, y2: Float, pad: Float) {
        val left = (min(x1, x2) - pad).toInt().coerceAtLeast(0)
        val top = (min(y1, y2) - pad).toInt().coerceAtLeast(0)
        val right = (max(x1, x2) + pad).toInt().coerceAtMost(width)
        val bottom = (max(y1, y2) + pad).toInt().coerceAtMost(height)
        invalidate(left, top, right, bottom)
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        val x = event.x
        val y = event.y
        val t = event.eventTime

        // Dragging styled Arabic text stickers
        if (currentMode == ToolMode.TEXT) {
            return handleTextTouch(event, x, y)
        }

        // Cute stamps on single tap
        if (currentMode == ToolMode.STAMP) {
            if (event.actionMasked == MotionEvent.ACTION_DOWN) {
                parent?.requestDisallowInterceptTouchEvent(true)
                val size = currentBaseWidth * 7f + 22f
                val record = StrokeRecord(
                    mode = ToolMode.STAMP,
                    color = currentColor,
                    width = size,
                    points = listOf(StrokePoint(x, y, t)),
                    stampText = currentStamp
                )
                strokes.add(record)
                redoStack.clear()
                stampLivePaint.color = currentColor
                stampLivePaint.textSize = size
                val offsetY = (stampLivePaint.descent() + stampLivePaint.ascent()) / 2f
                cacheCanvas?.drawText(currentStamp, x, y - offsetY, stampLivePaint)
                invalidateSegment(x, y, x, y, size)
            }
            return true
        }

        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                activePoints.clear()
                activePoints.add(StrokePoint(x, y, t))
                lastX = x
                lastY = y

                when (currentMode) {
                    ToolMode.FOUNTAIN -> {
                        fountainLastX = x
                        fountainLastY = y
                        fountainLastW = currentBaseWidth
                        liveFountainPaint.color = currentColor
                        liveFountainPaint.strokeWidth = fountainLastW
                        cacheCanvas?.drawPoint(x, y, liveFountainPaint)
                        invalidateSegment(x, y, x, y, currentBaseWidth * 2f + 6f)
                    }

                    ToolMode.ERASER -> {
                        val ew = effectiveWidth(ToolMode.ERASER, currentBaseWidth)
                        eraseLivePaint.strokeWidth = ew
                        cacheCanvas?.drawPoint(x, y, eraseLivePaint)
                        invalidateSegment(x, y, x, y, ew + 8f)
                    }

                    else -> {
                        activePath.reset()
                        activePath.moveTo(x, y)
                        activePath.lineTo(x + 0.1f, y)
                        invalidateSegment(x, y, x, y, effectiveWidth(currentMode, currentBaseWidth) * 2f + 10f)
                    }
                }
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                if (activePoints.isEmpty()) return false
                val history = event.historySize
                for (i in 0 until history) {
                    processMovePoint(
                        event.getHistoricalX(i),
                        event.getHistoricalY(i),
                        event.getHistoricalEventTime(i)
                    )
                }
                processMovePoint(x, y, t)
                return true
            }

            MotionEvent.ACTION_UP -> {
                if (activePoints.isEmpty()) return false
                activePoints.add(StrokePoint(x, y, t))

                val rawWidth = effectiveWidth(currentMode, currentBaseWidth)

                when (currentMode) {
                    ToolMode.FOUNTAIN -> {
                        liveFountainPaint.color = currentColor
                        liveFountainPaint.strokeWidth = fountainLastW
                        cacheCanvas?.drawLine(fountainLastX, fountainLastY, x, y, liveFountainPaint)

                        val didSnap = shapeSnapEnabled && activePoints.size >= 6
                        val finalPts = if (didSnap) {
                            trySnapShape(activePoints)
                        } else {
                            activePoints.toList()
                        }
                        strokes.add(StrokeRecord(ToolMode.FOUNTAIN, currentColor, rawWidth, finalPts))
                        redoStack.clear()
                        if (didSnap && finalPts.size != activePoints.size) {
                            redrawCache()
                            invalidate()
                        } else {
                            invalidateSegment(fountainLastX, fountainLastY, x, y, fountainLastW * 2f + 8f)
                        }
                    }

                    ToolMode.ERASER -> {
                        eraseLivePaint.strokeWidth = rawWidth
                        cacheCanvas?.drawLine(lastX, lastY, x, y, eraseLivePaint)
                        strokes.add(
                            StrokeRecord(ToolMode.ERASER, Color.TRANSPARENT, rawWidth, activePoints.toList())
                        )
                        redoStack.clear()
                        invalidateSegment(lastX, lastY, x, y, rawWidth + 8f)
                    }

                    else -> {
                        // Beautify / smooth handwriting right on pen-up!
                        var finalPts: List<StrokePoint> = if (neatLevel.passes > 0 && activePoints.size >= 4) {
                            smoothStrokePoints(activePoints, neatLevel.passes)
                        } else {
                            activePoints.toList()
                        }
                        if (shapeSnapEnabled) {
                            finalPts = trySnapShape(finalPts)
                        }
                        val record = StrokeRecord(currentMode, currentColor, rawWidth, finalPts)
                        strokes.add(record)
                        redoStack.clear()
                        cacheCanvas?.let { drawStrokeRecord(it, record) }
                        activePath.reset()
                        invalidate()
                    }
                }

                activePoints.clear()
                return true
            }

            MotionEvent.ACTION_CANCEL -> {
                activePoints.clear()
                activePath.reset()
                if (currentMode == ToolMode.ERASER || currentMode == ToolMode.FOUNTAIN) {
                    redrawCache()
                }
                invalidate()
                return true
            }
        }
        return false
    }

    private fun processMovePoint(x: Float, y: Float, t: Long) {
        val dist = hypot(x - lastX, y - lastY)
        val minDist = if (currentMode == ToolMode.ERASER) 2.5f else neatLevel.minDist
        if (dist < minDist) return

        val prevX = lastX
        val prevY = lastY
        activePoints.add(StrokePoint(x, y, t))
        lastX = x
        lastY = y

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
                cacheCanvas?.drawLine(fountainLastX, fountainLastY, tx, ty, liveFountainPaint)
                invalidateSegment(fountainLastX, fountainLastY, tx, ty, fountainLastW * 2f + 8f)
                fountainLastX = tx
                fountainLastY = ty
            }

            ToolMode.ERASER -> {
                val ew = effectiveWidth(ToolMode.ERASER, currentBaseWidth)
                eraseLivePaint.strokeWidth = ew
                cacheCanvas?.drawLine(prevX, prevY, x, y, eraseLivePaint)
                invalidateSegment(prevX, prevY, x, y, ew + 8f)
            }

            else -> {
                activePath.quadTo(prevX, prevY, (prevX + x) / 2f, (prevY + y) / 2f)
                val pad = if (currentMode == ToolMode.GLOW) {
                    currentBaseWidth * 3f + 12f
                } else {
                    effectiveWidth(currentMode, currentBaseWidth) + 12f
                }
                invalidateSegment(prevX, prevY, x, y, pad)
            }
        }
    }

    private fun handleTextTouch(event: MotionEvent, x: Float, y: Float): Boolean {
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                val hitIdx = findStickerAt(x, y)
                if (hitIdx >= 0) {
                    selectedStickerIndex = hitIdx
                    dragStickerIndex = hitIdx
                    val s = textStickers[hitIdx]
                    dragOffsetX = x - s.x
                    dragOffsetY = y - s.y
                    onStickerSelected?.invoke(s)
                } else {
                    dragStickerIndex = -1
                }
                invalidate()
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                if (dragStickerIndex in textStickers.indices) {
                    val s = textStickers[dragStickerIndex]
                    s.x = (x - dragOffsetX).coerceIn(-60f, width - 40f)
                    s.y = (y - dragOffsetY).coerceIn(-20f, height - 40f)
                    invalidate()
                }
                return true
            }

            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                dragStickerIndex = -1
                return true
            }
        }
        return false
    }

    private fun findStickerAt(x: Float, y: Float): Int {
        val dm = resources.displayMetrics
        for (i in textStickers.indices.reversed()) {
            val s = textStickers[i]
            val layout = buildTextLayout(s, width, dm)
            val pad = 28f
            val rect = RectF(
                s.x - pad,
                s.y - pad,
                s.x + layout.width + pad,
                s.y + layout.height + pad
            )
            if (rect.contains(x, y)) return i
        }
        return -1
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

    // ==================== HANDWRITING SMOOTHING & SHAPES ====================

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
            val tmp = ArrayList<StrokePoint>(next)
            current = tmp
        }
        return current
    }

    private fun trySnapShape(pts: List<StrokePoint>): List<StrokePoint> {
        if (pts.size < 6) return pts
        val first = pts.first()
        val last = pts.last()
        val t0 = first.t

        // Straight Line
        val dx = last.x - first.x
        val dy = last.y - first.y
        val segLen = hypot(dx, dy)
        if (segLen > 50f) {
            var maxPerp = 0f
            for (p in pts) {
                val perp = abs(dy * p.x - dx * p.y + last.x * first.y - last.y * first.x) / segLen
                if (perp > maxPerp) maxPerp = perp
            }
            if (maxPerp / segLen < 0.11f) {
                return listOf(first, last)
            }
        }

        // Circle / Oval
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

    // ==================== SHARED RENDERING & SERIALIZATION ====================

    companion object {

        val fontStyles = listOf(
            FontStyleSpec("Casual ✍️", "casual"),
            FontStyleSpec("Cursive 🌸", "cursive"),
            FontStyleSpec("Serif 📖", "serif"),
            FontStyleSpec("Soft 🌷", "sans-serif-light"),
            FontStyleSpec("Neat 🎀", "sans-serif-medium"),
            FontStyleSpec("Mono ⌨️", "monospace")
        )

        fun resolveTypeface(fontIndex: Int, bold: Boolean, italic: Boolean): Typeface {
            val family = fontStyles.getOrNull(fontIndex)?.family ?: "casual"
            val style = when {
                bold && italic -> Typeface.BOLD_ITALIC
                bold -> Typeface.BOLD
                italic -> Typeface.ITALIC
                else -> Typeface.NORMAL
            }
            return Typeface.create(family, style)
        }

        private fun containsArabic(text: String): Boolean =
            text.any { it in '\u0600'..'\u06FF' || it in '\u0750'..'\u077F' || it in '\u08A0'..'\u08FF' }

        fun buildTextLayout(
            s: TextSticker,
            canvasW: Int,
            dm: DisplayMetrics
        ): StaticLayout {
            val tp = TextPaint(Paint.ANTI_ALIAS_FLAG).apply {
                color = s.color
                textSize = TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_SP, s.sizeSp, dm)
                typeface = resolveTypeface(s.fontIndex, s.bold, s.italic)
            }
            val maxW = (canvasW * 0.78f).toInt().coerceAtLeast(180)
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
            return StaticLayout.Builder.obtain(s.text, 0, s.text.length, tp, maxW)
                .setAlignment(align)
                .setTextDirection(dir)
                .setIncludePad(false)
                .build()
        }

        fun drawTextStickers(
            canvas: Canvas,
            canvasW: Int,
            stickers: List<TextSticker>,
            dm: DisplayMetrics,
            selectedIdx: Int,
            borderPaint: Paint? = null
        ) {
            stickers.forEachIndexed { idx, s ->
                val layout = buildTextLayout(s, canvasW, dm)
                canvas.save()
                canvas.translate(s.x, s.y)
                if (idx == selectedIdx && borderPaint != null) {
                    val pad = 12f
                    canvas.drawRoundRect(
                        -pad,
                        -pad,
                        layout.width + pad,
                        layout.height + pad,
                        16f,
                        16f,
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
                out.add(StrokeRecord(mode, color, width, pts, stamp))
            }
            return out
        }

        fun stickersToJson(list: List<TextSticker>): JSONArray {
            val arr = JSONArray()
            for (s in list) {
                val obj = JSONObject()
                obj.put("t", s.text)
                obj.put("x", s.x.toDouble())
                obj.put("y", s.y.toDouble())
                obj.put("f", s.fontIndex)
                obj.put("sz", s.sizeSp.toDouble())
                obj.put("c", s.color)
                obj.put("b", s.bold)
                obj.put("i", s.italic)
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
                        text = txt,
                        x = obj.optDouble("x", 40.0).toFloat(),
                        y = obj.optDouble("y", 100.0).toFloat(),
                        fontIndex = obj.optInt("f", 0),
                        sizeSp = obj.optDouble("sz", 20.0).toFloat(),
                        color = obj.optInt("c", Color.parseColor("#3D1E32")),
                        bold = obj.optBoolean("b", false),
                        italic = obj.optBoolean("i", false),
                        align = obj.optInt("a", 0)
                    )
                )
            }
            return out
        }
    }
}
