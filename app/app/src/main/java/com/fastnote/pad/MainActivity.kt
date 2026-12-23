package com.fastnote.pad

import android.content.ClipData
import android.content.ClipboardManager
import android.content.Context
import android.graphics.Bitmap
import android.graphics.Color
import android.graphics.pdf.PdfRenderer
import android.net.Uri
import android.os.Bundle
import android.os.ParcelFileDescriptor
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
import androidx.appcompat.app.AppCompatActivity
import com.google.mlkit.common.model.DownloadConditions
import com.google.mlkit.common.model.RemoteModelManager
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognition
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognitionModel
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognitionModelIdentifier
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognizer
import com.google.mlkit.vision.digitalink.recognition.DigitalInkRecognizerOptions
import java.util.concurrent.Executors

class MainActivity : AppCompatActivity() {

    private lateinit var inkCanvas: InkCanvasView
    private lateinit var pdfImageView: ImageView
    private lateinit var outputEditText: EditText
    private lateinit var statusText: TextView
    private lateinit var pageLabel: TextView
    private lateinit var prevPageBtn: Button
    private lateinit var nextPageBtn: Button

    private val pdfExecutor = Executors.newSingleThreadExecutor()
    private var pdfFileDescriptor: ParcelFileDescriptor? = null
    private var pdfRenderer: PdfRenderer? = null
    private var currentPdfBitmap: Bitmap? = null
    private var currentPageIndex = 0
    private var pageCount = 0
    private val pageStrokes = mutableMapOf<Int, List<InkCanvasView.StrokeRecord>>()

    private var arabicModel: DigitalInkRecognitionModel? = null
    private var arabicRecognizer: DigitalInkRecognizer? = null
    private val remoteModelManager = RemoteModelManager.getInstance()

    private val openPdfLauncher = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        if (uri != null) {
            openPdf(uri)
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        setupUi()
        initArabicRecognizer()
    }

    private fun setupUi() {
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.WHITE)
        }

        // Top Toolbar
        val toolbarScroll = HorizontalScrollView(this).apply {
            setBackgroundColor(Color.rgb(240, 242, 246))
            isHorizontalScrollBarEnabled = false
        }
        val toolbar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(12, 8, 12, 8)
        }

        fun makeButton(label: String, onClick: () -> Unit): Button {
            return Button(this).apply {
                text = label
                isAllCaps = false
                textSize = 13f
                setPadding(20, 8, 20, 8)
                setOnClickListener { onClick() }
            }
        }

        toolbar.addView(makeButton("Pen") {
            inkCanvas.setMode(InkCanvasView.Mode.PEN)
            setStatus("Pen active")
        })
        toolbar.addView(makeButton("Highlight") {
            inkCanvas.setMode(InkCanvasView.Mode.HIGHLIGHTER)
            setStatus("Highlighter active")
        })
        toolbar.addView(makeButton("Eraser") {
            inkCanvas.setMode(InkCanvasView.Mode.ERASER)
            setStatus("Eraser active")
        })
        toolbar.addView(makeButton("Undo") { inkCanvas.undo() })
        toolbar.addView(makeButton("Clear") { inkCanvas.clearAll() })
        toolbar.addView(makeButton("Open PDF") {
            openPdfLauncher.launch(arrayOf("application/pdf"))
        })

        prevPageBtn = makeButton("<") { changePage(-1) }.apply {
            visibility = View.GONE
        }
        pageLabel = TextView(this).apply {
            text = ""
            textSize = 13f
            setPadding(12, 0, 12, 0)
            setTextColor(Color.BLACK)
            visibility = View.GONE
        }
        nextPageBtn = makeButton(">") { changePage(1) }.apply {
            visibility = View.GONE
        }
        toolbar.addView(prevPageBtn)
        toolbar.addView(pageLabel)
        toolbar.addView(nextPageBtn)

        toolbar.addView(makeButton("→ عربي") { recognizeArabic() })
        toolbar.addView(makeButton("Copy") { copyRecognizedText() })

        toolbarScroll.addView(toolbar)
        root.addView(
            toolbarScroll,
            LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT
            )
        )

        // Canvas + PDF Workspace
        val workspace = FrameLayout(this).apply {
            setBackgroundColor(Color.WHITE)
        }
        pdfImageView = ImageView(this).apply {
            scaleType = ImageView.ScaleType.FIT_CENTER
            setBackgroundColor(Color.WHITE)
        }
        inkCanvas = InkCanvasView(this)

        workspace.addView(
            pdfImageView,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )
        workspace.addView(
            inkCanvas,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )
        root.addView(
            workspace,
            LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                0,
                1f
            )
        )

        // Bottom RTL Arabic Output Box
        val bottomPanel = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.rgb(245, 247, 250))
            setPadding(16, 8, 16, 12)
        }
        statusText = TextView(this).apply {
            text = "Ready — write Arabic and tap → عربي"
            textSize = 12f
            setTextColor(Color.DKGRAY)
        }
        outputEditText = EditText(this).apply {
            hint = "النص العربي المحوّل يظهر هنا..."
            textDirection = View.TEXT_DIRECTION_RTL
            gravity = Gravity.START or Gravity.TOP
            minLines = 2
            maxLines = 4
            textSize = 17f
            setTextColor(Color.BLACK)
            setBackgroundColor(Color.WHITE)
            setPadding(16, 12, 16, 12)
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

    private fun initArabicRecognizer() {
        val identifier = try {
            DigitalInkRecognitionModelIdentifier.fromLanguageTag("ar")
        } catch (e: Exception) {
            null
        }
        if (identifier == null) {
            setStatus("Arabic model identifier unavailable")
            return
        }
        val model = DigitalInkRecognitionModel.builder(identifier).build()
        arabicModel = model
        val options = DigitalInkRecognizerOptions.builder(model).build()
        arabicRecognizer = DigitalInkRecognition.getClient(options)
    }

    private fun recognizeArabic() {
        val ink = inkCanvas.exportInk()
        if (ink == null) {
            Toast.makeText(this, "Write something with Pen first", Toast.LENGTH_SHORT).show()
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
                            setStatus("Arabic model ready (offline)")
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
        setStatus("Recognizing...")
        recognizer.recognize(ink)
            .addOnSuccessListener { result ->
                val text = result.candidates.firstOrNull()?.text.orEmpty()
                if (text.isNotEmpty()) {
                    val existing = outputEditText.text.toString()
                    val combined = if (existing.isBlank()) text else "$existing $text"
                    outputEditText.setText(combined)
                    outputEditText.setSelection(combined.length)
                    setStatus("Converted to Arabic text")
                } else {
                    setStatus("No text recognized — try larger strokes")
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
        Toast.makeText(this, "Copied", Toast.LENGTH_SHORT).show()
    }

    private fun openPdf(uri: Uri) {
        setStatus("Opening PDF...")
        pageStrokes.clear()
        pdfExecutor.execute {
            try {
                closePdfResources()
                val fd = contentResolver.openFileDescriptor(uri, "r") ?: return@execute
                val renderer = PdfRenderer(fd)
                pdfFileDescriptor = fd
                pdfRenderer = renderer
                pageCount = renderer.pageCount
                currentPageIndex = 0
                runOnUiThread {
                    prevPageBtn.visibility = View.VISIBLE
                    nextPageBtn.visibility = View.VISIBLE
                    pageLabel.visibility = View.VISIBLE
                    inkCanvas.clearAll()
                    renderCurrentPage()
                }
            } catch (e: Exception) {
                runOnUiThread {
                    setStatus("Could not open PDF: ${e.localizedMessage}")
                }
            }
        }
    }

    private fun changePage(delta: Int) {
        if (pageCount <= 0) return
        val next = (currentPageIndex + delta).coerceIn(0, pageCount - 1)
        if (next == currentPageIndex) return

        // Save current page ink strokes in RAM before flipping
        pageStrokes[currentPageIndex] = inkCanvas.getStrokesSnapshot()
        currentPageIndex = next
        inkCanvas.loadStrokes(pageStrokes[currentPageIndex].orEmpty())
        renderCurrentPage()
    }

    private fun renderCurrentPage() {
        val pageIdx = currentPageIndex
        val total = pageCount
        val targetWidth = resources.displayMetrics.widthPixels.coerceIn(720, 1440)

        pdfExecutor.execute {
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
                pageLabel.text = "${pageIdx + 1} / $total"
                setStatus("PDF page ${pageIdx + 1} of $total")
            }
        }
    }

    private fun closePdfResources() {
        try {
            pdfRenderer?.close()
        } catch (_: Exception) {}
        try {
            pdfFileDescriptor?.close()
        } catch (_: Exception) {}
        pdfRenderer = null
        pdfFileDescriptor = null
    }

    private fun setStatus(msg: String) {
        statusText.text = msg
    }

    override fun onDestroy() {
        super.onDestroy()
        arabicRecognizer?.close()
        pdfExecutor.execute {
            closePdfResources()
        }
        pdfExecutor.shutdown()
        pdfImageView.setImageDrawable(null)
        currentPdfBitmap?.recycle()
        currentPdfBitmap = null
    }
}
