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
        PEN, FOUNTAIN, GLOW, DASHED, HIGHLIGHTER, ERASER, STAMP
    }

    enum class PaperStyle(val label: String) {
        PINK_LINED("Pink Lined"),
        DOTTED("Dotted"),
        GRID("Grid"),
        CREAM("Cream"),
        PLAIN("Plain")
    }

    data class StrokePoint(val x: Float, val y: Float, val t: Long)

    data class StrokeRecord(
        val mode: ToolMode,
        val color: Int,
        val width: Float,
        val points: List<StrokePoint>,
        val stampText: String? = null
    )

    private var currentMode: ToolMode = ToolMode.PEN
    private var currentColor: Int = Color.parseColor("#3D1E32")
    private var currentBaseWidth: Float = 5f
    private var currentStamp: String = "★"
    private var shapeSnapEnabled: Boolean = false
    private var paperStyle: PaperStyle = PaperStyle.PINK_LINED
    private var showPaperBackground: Boolean = true

    private var cacheBitmap: Bitmap? = null
    private var cacheCanvas: Canvas? = null

    private val strokes = mutableListOf<StrokeRecord>()
    private val redoStack = mutableListOf<StrokeRecord>()

    private var activePoints = mutableListOf<StrokePoint>()
    private var activePath: Path? = null
    private var lastX = 0f
    private var lastY = 0f

    private val eraseLivePaint = Paint().apply {
        color = Color.TRANSPARENT
        style = Paint.Style.STROKE
        strokeJoin = Paint.Join.ROUND
        strokeCap = Paint.Cap.ROUND
        isAntiAlias = true
        xfermode = PorterDuffXfermode(PorterDuff.Mode.CLEAR)
    }

    fun setMode(mode: ToolMode) {
        currentMode = mode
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

    fun setPaperStyle(style: PaperStyle) {
        paperStyle = style
        invalidate()
    }

    fun getPaperStyle(): PaperStyle = paperStyle

    fun setShowPaperBackground(show: Boolean) {
        showPaperBackground = show
        invalidate()
    }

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
        activePoints.clear()
        activePath = null
        cacheBitmap?.eraseColor(Color.TRANSPARENT)
        invalidate()
    }

    fun getStrokesSnapshot(): List<StrokeRecord> = strokes.toList()

    fun loadStrokes(saved: List<StrokeRecord>) {
        strokes.clear()
        strokes.addAll(saved)
        redoStack.clear()
        activePoints.clear()
        activePath = null
        redrawCache()
        invalidate()
    }

    fun exportInk(): Ink? {
        val builder = Ink.builder()
        var hasStroke = false
        for (record in strokes) {
            if (record.mode == ToolMode.PEN ||
                record.mode == ToolMode.FOUNTAIN ||
                record.mode == ToolMode.GLOW ||
                record.mode == ToolMode.DASHED
            ) {
                if (record.points.isNotEmpty()) {
                    val sb = Ink.Stroke.builder()
                    for (p in record.points) {
                        sb.addPoint(Ink.Point.create(p.x, p.y, p.t))
                    }
                    builder.addStroke(sb.build())
                    hasStroke = true
                }
            }
        }
        return if (hasStroke) builder.build() else null
    }

    override fun onSizeChanged(w: Int, h: Int, oldw: Int, oldh: Int) {
        super.onSizeChanged(w, h, oldw, oldh)
        if (w <= 0 || h <= 0) return
        val oldBitmap = cacheBitmap
        cacheBitmap = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888)
        cacheCanvas = Canvas(cacheBitmap!!)
        redrawCache()
        oldBitmap?.recycle()
    }

    private fun redrawCache() {
        val bmp = cacheBitmap ?: return
        val cvs = cacheCanvas ?: return
        bmp.eraseColor(Color.TRANSPARENT)
        for (record in strokes) {
            drawStrokeRecord(cvs, record)
        }
    }

    override fun onDraw(canvas: Canvas) {
        if (showPaperBackground) {
            drawPaperBackground(canvas, width, height, paperStyle)
        }
        cacheBitmap?.let { canvas.drawBitmap(it, 0f, 0f, null) }

        if (activePoints.isNotEmpty() && currentMode != ToolMode.ERASER && currentMode != ToolMode.STAMP) {
            val preview = StrokeRecord(
                mode = currentMode,
                color = currentColor,
                width = effectiveWidth(currentMode, currentBaseWidth),
                points = activePoints
            )
            drawStrokeRecord(canvas, preview)
        }
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        val x = event.x
        val y = event.y
        val t = System.currentTimeMillis()

        if (currentMode == ToolMode.STAMP) {
            if (event.actionMasked == MotionEvent.ACTION_DOWN) {
                parent?.requestDisallowInterceptTouchEvent(true)
                val record = StrokeRecord(
                    mode = ToolMode.STAMP,
                    color = currentColor,
                    width = currentBaseWidth * 7f + 22f,
                    points = listOf(StrokePoint(x, y, t)),
                    stampText = currentStamp
                )
                strokes.add(record)
                redoStack.clear()
                cacheCanvas?.let { drawStrokeRecord(it, record) }
                invalidate()
            }
            return true
        }

        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                activePoints = mutableListOf(StrokePoint(x, y, t))
                lastX = x
                lastY = y
                activePath = Path().apply {
                    moveTo(x, y)
                    lineTo(x + 0.1f, y)
                }
                if (currentMode == ToolMode.ERASER) {
                    eraseLivePaint.strokeWidth = effectiveWidth(ToolMode.ERASER, currentBaseWidth)
                    cacheCanvas?.drawPath(activePath!!, eraseLivePaint)
                }
                invalidate()
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                if (activePoints.isEmpty()) return false
                val dist = hypot(x - lastX, y - lastY)
                if (dist >= 1.5f) {
                    activePoints.add(StrokePoint(x, y, t))
                    activePath?.quadTo(lastX, lastY, (lastX + x) / 2f, (lastY + y) / 2f)
                    lastX = x
                    lastY = y
                    if (currentMode == ToolMode.ERASER) {
                        eraseLivePaint.strokeWidth = effectiveWidth(ToolMode.ERASER, currentBaseWidth)
                        activePath?.let { cacheCanvas?.drawPath(it, eraseLivePaint) }
                    }
                    invalidate()
                }
                return true
            }

            MotionEvent.ACTION_UP -> {
                if (activePoints.isEmpty()) return false
                activePoints.add(StrokePoint(x, y, t))
                val finalPoints = if (shapeSnapEnabled && isSnapEligible(currentMode)) {
                    trySnapShape(activePoints)
                } else {
                    activePoints.toList()
                }

                val record = StrokeRecord(
                    mode = currentMode,
                    color = currentColor,
                    width = effectiveWidth(currentMode, currentBaseWidth),
                    points = finalPoints
                )
                strokes.add(record)
                redoStack.clear()
                cacheCanvas?.let { drawStrokeRecord(it, record) }

                activePoints = mutableListOf()
                activePath = null
                invalidate()
                return true
            }

            MotionEvent.ACTION_CANCEL -> {
                activePoints = mutableListOf()
                activePath = null
                if (currentMode == ToolMode.ERASER) {
                    redrawCache()
                }
                invalidate()
                return true
            }
        }
        return false
    }

    private fun isSnapEligible(mode: ToolMode): Boolean {
        return mode == ToolMode.PEN ||
            mode == ToolMode.FOUNTAIN ||
            mode == ToolMode.GLOW ||
            mode == ToolMode.DASHED
    }

    private fun effectiveWidth(mode: ToolMode, base: Float): Float = when (mode) {
        ToolMode.HIGHLIGHTER -> base * 4.8f + 10f
        ToolMode.ERASER -> base * 5.2f + 16f
        else -> base
    }

    private fun trySnapShape(pts: List<StrokePoint>): List<StrokePoint> {
        if (pts.size < 6) return pts.toList()
        val first = pts.first()
        val last = pts.last()
        val t0 = first.t

        // 1. Check for Straight Line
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

        // 2. Check for Circle / Oval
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
                val r = sqrt(nx * nx + ny * ny)
                errSum += abs(r - 1f)
            }
            if (errSum / pts.size < 0.24f) {
                val steps = 48
                val snapped = ArrayList<StrokePoint>(steps + 1)
                for (i in 0..steps) {
                    val angle = (2.0 * Math.PI * i / steps)
                    val sx = cx + (rx * cos(angle)).toFloat()
                    val sy = cy + (ry * sin(angle)).toFloat()
                    snapped.add(StrokePoint(sx, sy, t0 + i * 5L))
                }
                return snapped
            }
        }

        return pts.toList()
    }

    companion object {

        fun drawPaperBackground(canvas: Canvas, w: Int, h: Int, style: PaperStyle) {
            val bgColor = when (style) {
                PaperStyle.CREAM -> Color.parseColor("#FFFDF5")
                PaperStyle.PINK_LINED -> Color.parseColor("#FFF9FB")
                else -> Color.WHITE
            }
            canvas.drawColor(bgColor)

            if (style == PaperStyle.PLAIN || style == PaperStyle.CREAM) return

            val linePaint = Paint().apply {
                isAntiAlias = true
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
                    // Cute rose margin line on the right (great for Arabic RTL!)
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
                            canvas.drawCircle(x, y, 2.5f, linePaint)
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
                    val targetW = (record.width * (1.45f - speed * 0.45f))
                        .coerceIn(record.width * 0.45f, record.width * 1.5f)
                    smoothW = smoothW * 0.65f + targetW * 0.35f
                    paint.strokeWidth = smoothW
                    canvas.drawLine(p0.x, p0.y, p1.x, p1.y, paint)
                }
                return
            }

            val path = buildSmoothPath(pts)
            when (record.mode) {
                ToolMode.PEN -> {
                    val paint = baseStrokePaint(record.color, record.width)
                    canvas.drawPath(path, paint)
                }

                ToolMode.GLOW -> {
                    val glowColor = Color.argb(
                        75,
                        Color.red(record.color),
                        Color.green(record.color),
                        Color.blue(record.color)
                    )
                    val haloPaint = baseStrokePaint(glowColor, record.width * 2.6f)
                    val corePaint = baseStrokePaint(record.color, record.width * 0.9f)
                    canvas.drawPath(path, haloPaint)
                    canvas.drawPath(path, corePaint)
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
                    val paint = baseStrokePaint(hiColor, record.width)
                    canvas.drawPath(path, paint)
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
    }
}
