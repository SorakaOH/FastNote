package com.fastnote.pad

import android.content.Context
import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.graphics.Path
import android.graphics.PorterDuff
import android.graphics.PorterDuffXfermode
import android.view.MotionEvent
import android.view.View
import com.google.mlkit.vision.digitalink.recognition.Ink

class InkCanvasView(context: Context) : View(context) {

    enum class Mode { PEN, HIGHLIGHTER, ERASER }

    data class StrokeRecord(
        val mode: Mode,
        val path: Path,
        val inkStroke: Ink.Stroke?
    )

    private val penPaint = Paint().apply {
        color = Color.rgb(18, 28, 45)
        style = Paint.Style.STROKE
        strokeWidth = 4.5f
        strokeJoin = Paint.Join.ROUND
        strokeCap = Paint.Cap.ROUND
        isAntiAlias = true
    }

    private val highlightPaint = Paint().apply {
        color = Color.argb(95, 255, 224, 51)
        style = Paint.Style.STROKE
        strokeWidth = 28f
        strokeJoin = Paint.Join.ROUND
        strokeCap = Paint.Cap.ROUND
        isAntiAlias = true
    }

    private val erasePaint = Paint().apply {
        color = Color.TRANSPARENT
        style = Paint.Style.STROKE
        strokeWidth = 34f
        strokeJoin = Paint.Join.ROUND
        strokeCap = Paint.Cap.ROUND
        isAntiAlias = true
        xfermode = PorterDuffXfermode(PorterDuff.Mode.CLEAR)
    }

    private var currentMode: Mode = Mode.PEN
    private var cacheBitmap: Bitmap? = null
    private var cacheCanvas: Canvas? = null

    private val strokes = mutableListOf<StrokeRecord>()
    private var activePath: Path? = null
    private var activeStrokeBuilder: Ink.Stroke.Builder? = null
    private var lastX = 0f
    private var lastY = 0f

    fun setMode(mode: Mode) {
        currentMode = mode
    }

    fun undo() {
        if (strokes.isNotEmpty()) {
            strokes.removeAt(strokes.lastIndex)
            redrawCache()
            invalidate()
        }
    }

    fun clearAll() {
        strokes.clear()
        activePath = null
        activeStrokeBuilder = null
        cacheBitmap?.eraseColor(Color.TRANSPARENT)
        invalidate()
    }

    fun getStrokesSnapshot(): List<StrokeRecord> = strokes.toList()

    fun loadStrokes(saved: List<StrokeRecord>) {
        strokes.clear()
        strokes.addAll(saved)
        activePath = null
        activeStrokeBuilder = null
        redrawCache()
        invalidate()
    }

    fun exportInk(): Ink? {
        val builder = Ink.builder()
        var hasPenStroke = false
        for (record in strokes) {
            if (record.inkStroke != null) {
                builder.addStroke(record.inkStroke)
                hasPenStroke = true
            }
        }
        return if (hasPenStroke) builder.build() else null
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
            cvs.drawPath(record.path, paintFor(record.mode))
        }
    }

    private fun paintFor(mode: Mode): Paint = when (mode) {
        Mode.PEN -> penPaint
        Mode.HIGHLIGHTER -> highlightPaint
        Mode.ERASER -> erasePaint
    }

    override fun onDraw(canvas: Canvas) {
        cacheBitmap?.let { canvas.drawBitmap(it, 0f, 0f, null) }
        val path = activePath ?: return
        if (currentMode != Mode.ERASER) {
            canvas.drawPath(path, paintFor(currentMode))
        }
    }

    override fun onTouchEvent(event: MotionEvent): Boolean {
        val x = event.x
        val y = event.y
        val t = System.currentTimeMillis()

        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                val path = Path().apply {
                    moveTo(x, y)
                    lineTo(x + 0.1f, y)
                }
                activePath = path
                lastX = x
                lastY = y

                if (currentMode == Mode.PEN) {
                    activeStrokeBuilder = Ink.Stroke.builder().apply {
                        addPoint(Ink.Point.create(x, y, t))
                    }
                } else {
                    activeStrokeBuilder = null
                }

                if (currentMode == Mode.ERASER) {
                    cacheCanvas?.drawPath(path, erasePaint)
                }
                invalidate()
                return true
            }

            MotionEvent.ACTION_MOVE -> {
                val path = activePath ?: return false
                val midX = (lastX + x) / 2f
                val midY = (lastY + y) / 2f
                path.quadTo(lastX, lastY, midX, midY)
                lastX = x
                lastY = y

                if (currentMode == Mode.PEN) {
                    activeStrokeBuilder?.addPoint(Ink.Point.create(x, y, t))
                } else if (currentMode == Mode.ERASER) {
                    cacheCanvas?.drawPath(path, erasePaint)
                }
                invalidate()
                return true
            }

            MotionEvent.ACTION_UP -> {
                val path = activePath ?: return false
                path.lineTo(x, y)

                val inkStroke = if (currentMode == Mode.PEN) {
                    activeStrokeBuilder?.addPoint(Ink.Point.create(x, y, t))
                    activeStrokeBuilder?.build()
                } else {
                    null
                }

                cacheCanvas?.drawPath(path, paintFor(currentMode))
                strokes.add(StrokeRecord(currentMode, Path(path), inkStroke))

                activePath = null
                activeStrokeBuilder = null
                invalidate()
                return true
            }

            MotionEvent.ACTION_CANCEL -> {
                activePath = null
                activeStrokeBuilder = null
                if (currentMode == Mode.ERASER) {
                    redrawCache()
                }
                invalidate()
                return true
            }
        }
        return false
    }
}
