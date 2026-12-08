package com.example.engine

import android.annotation.SuppressLint
import android.content.Context
import android.net.Uri
import android.util.Base64
import android.view.View
import android.webkit.ConsoleMessage
import android.webkit.CookieManager
import android.webkit.JavascriptInterface
import android.webkit.RenderProcessGoneDetail
import android.webkit.WebChromeClient
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.FrameLayout
import androidx.webkit.ProfileStore
import androidx.webkit.WebViewCompat
import androidx.webkit.WebViewFeature
import com.example.model.InstalledExtension
import com.example.storage.ExtensionRepository
import java.io.ByteArrayInputStream
import java.io.File
import java.lang.ref.WeakReference
import java.util.Locale
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.ConcurrentLinkedQueue
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.launch
import okhttp3.Cookie
import okhttp3.CookieJar
import okhttp3.HttpUrl
import okhttp3.Request
import org.json.JSONArray
import org.json.JSONObject

class ExtensionInjectionHelper(
  private val context: Context,
  private val extensionRepo: ExtensionRepository,
) {
  private val scope = CoroutineScope(SupervisorJob() + Dispatchers.IO)
  private val extStorageDir = File(context.filesDir, "user_ext_storage").apply { mkdirs() }
  private val extStores = ConcurrentHashMap<String, ConcurrentHashMap<String, String>>()

  private val bgContainer = FrameLayout(context)
  private val bgWebViews = ConcurrentHashMap<String, WebView>()
  private val bgReadyFlags = ConcurrentHashMap<String, Boolean>()
  private val offscreenWebViews = ConcurrentHashMap<String, WebView>()
  private val offscreenReadyFlags = ConcurrentHashMap<String, Boolean>()
  private val offscreenUrls = ConcurrentHashMap<String, String>()
  private val pendingBgMessages = ConcurrentHashMap<String, ConcurrentLinkedQueue<PendingBgMessage>>()
  private val pendingBgWorkerJs = ConcurrentHashMap<String, ConcurrentLinkedQueue<String>>()
  private val sessionStores = ConcurrentHashMap<String, ConcurrentHashMap<String, String>>()
  private val pageWebViewRefs = arrayOfNulls<WeakReference<WebView>>(4)
  private val pageUrlRefs = Array(4) { "about:blank" }
  private val slotUserAgents = Array(4) { "" }
  private var activePopupRef: WeakReference<Pair<String, WebView>>? = null
  @Volatile private var activeSlotIndex: Int = 0

  private data class PendingBgMessage(
    val slotIndex: Int,
    val reqId: String,
    val msgJson: String,
    val senderUrl: String = "",
    val frameId: Int = 0,
  )

  private data class PendingDispatch(
    val extId: String,
    val slotIndex: Int,
    val remaining: AtomicInteger,
    val resolved: AtomicBoolean = AtomicBoolean(false),
  )

  private val pendingDispatches = ConcurrentHashMap<String, PendingDispatch>()
  private val resolvedPageReplies = ConcurrentHashMap<String, String>()
  private val portSlotMap = ConcurrentHashMap<String, Int>()
  private val forwardSeq = AtomicInteger(1)

  var onExtensionLog: ((slotIndex: Int, message: String) -> Unit)? = null

  fun getBackgroundContainer(): FrameLayout = bgContainer

  fun markSlotActive(slotIndex: Int) {
    if (slotIndex in pageWebViewRefs.indices) {
      activeSlotIndex = slotIndex
    }
  }

  fun registerPageWebView(slotIndex: Int, webView: WebView?) {
    if (slotIndex in pageWebViewRefs.indices) {
      pageWebViewRefs[slotIndex] = if (webView != null) WeakReference(webView) else null
      if (webView == null) pageUrlRefs[slotIndex] = "about:blank"
    }
  }

  fun updatePageUrl(slotIndex: Int, url: String) {
    if (slotIndex in pageUrlRefs.indices && url.isNotBlank()) {
      pageUrlRefs[slotIndex] = url
    }
  }

  fun updateSlotUserAgent(slotIndex: Int, userAgent: String) {
    if (slotIndex in slotUserAgents.indices && userAgent.isNotBlank()) {
      slotUserAgents[slotIndex] = userAgent
    }
  }

  fun createPageBridge(): UserExtGlobalPageBridge = UserExtGlobalPageBridge()

  @SuppressLint("SetJavaScriptEnabled")
  fun syncBackgroundRunners() {
    val active =
      extensionRepo.extensions.value.filter {
        it.enabled && (it.backgroundScripts.isNotEmpty() || !it.backgroundPage.isNullOrBlank())
      }
    val activeIds = active.map { it.id }.toSet()

    for (existingId in bgWebViews.keys.toList()) {
      if (existingId !in activeIds) {
        bgReadyFlags.remove(existingId)
        pendingBgMessages.remove(existingId)
        pendingBgWorkerJs.remove(existingId)
        bgWebViews.remove(existingId)?.let { wv ->
          bgContainer.removeView(wv)
          runCatching {
            wv.stopLoading()
            wv.destroy()
          }
        }
        closeOffscreenWebView(existingId)
      }
    }

    for (ext in active) {
      if (bgWebViews.containsKey(ext.id)) continue
      runCatching {
        bgReadyFlags[ext.id] = false
        val wv = createWorkerContextWebView(ext, markBgReadyOnFinish = true)
        bgWebViews[ext.id] = wv
        bgContainer.addView(wv, FrameLayout.LayoutParams(1, 1))

        val shimTag = "<script>${safeInlineScript(buildExtensionShimJs(ext, isBackground = true, slotIndex = -1))}</script>"
        val bgPage = ext.backgroundPage
        val (baseUrl, html) =
          if (!bgPage.isNullOrBlank()) {
            val rawPage =
              extensionRepo.readExtensionFile(ext, bgPage).orEmpty()
                .replace(
                  Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy(?:-Report-Only)?[\"']?[^>]*>", RegexOption.IGNORE_CASE),
                  "",
                )
            "https://ext-${ext.id}.local/${bgPage.trimStart('/')}" to insertPayloadInHead(rawPage, shimTag)
          } else {
            val scriptsHtml =
              ext.backgroundScripts.joinToString("\n") { rel ->
                val cleanRel = rel.trimStart('/').removePrefix("./")
                val js = extensionRepo.readExtensionFile(ext, cleanRel).orEmpty()
                val looksLikeModule = ext.backgroundModule || isEsModuleScript(js)
                if (looksLikeModule) {
                  "<script type=\"module\" src=\"https://ext-${ext.id}.local/$cleanRel\"></script>"
                } else {
                  "<script src=\"https://ext-${ext.id}.local/$cleanRel\"></script>"
                }
              }
            val generated =
              """
              <!DOCTYPE html><html><head><meta charset="utf-8">
              $shimTag
              </head><body>
              $scriptsHtml
              </body></html>
              """.trimIndent()
            "https://ext-${ext.id}.local/background.html" to generated
          }

        wv.loadDataWithBaseURL(baseUrl, html, "text/html", "UTF-8", null)
        onExtensionLog?.invoke(0, "[Ext:${ext.name}] Background runtime started")
      }
    }
  }

  @SuppressLint("SetJavaScriptEnabled")
  private fun createWorkerContextWebView(
    ext: InstalledExtension,
    markBgReadyOnFinish: Boolean = false,
    markOffscreenReadyOnFinish: Boolean = false,
  ): WebView {
    return WebView(context).apply {
      setBackgroundColor(0x00000000)
      if (WebViewFeature.isFeatureSupported(WebViewFeature.MULTI_PROFILE)) {
        runCatching {
          val workerProfile = ProfileStore.getInstance().getOrCreateProfile("meta_workers")
          WebViewCompat.setProfile(this, workerProfile.name)
        }
      }
      settings.apply {
        javaScriptEnabled = true
        domStorageEnabled = true
        cacheMode = WebSettings.LOAD_NO_CACHE
        mixedContentMode = WebSettings.MIXED_CONTENT_COMPATIBILITY_MODE
        javaScriptCanOpenWindowsAutomatically = true
        mediaPlaybackRequiresUserGesture = false
        val baseUa = userAgentString ?: ""
        if (baseUa.isNotBlank()) {
          userAgentString = baseUa.replace("; wv)", ")").replace(" wv", "")
        }
      }
      addJavascriptInterface(UserExtBridge(ext.id), "__UserExtBridge")
      webChromeClient =
        object : WebChromeClient() {
          override fun onConsoleMessage(consoleMessage: ConsoleMessage): Boolean {
            if (consoleMessage.messageLevel() == ConsoleMessage.MessageLevel.ERROR) {
              onExtensionLog?.invoke(
                0,
                "[Ext:${ext.name}] ${consoleMessage.message()} (line ${consoleMessage.lineNumber()})",
              )
            }
            return super.onConsoleMessage(consoleMessage)
          }
        }
      webViewClient =
        object : WebViewClient() {
          override fun shouldInterceptRequest(
            view: WebView,
            request: WebResourceRequest,
          ): WebResourceResponse? {
            return maybeInterceptExtensionResource(request)
          }

          override fun onPageFinished(view: WebView, url: String?) {
            super.onPageFinished(view, url)
            if (markBgReadyOnFinish) {
              view.postDelayed(
                {
                  if (bgWebViews[ext.id] === view && bgReadyFlags[ext.id] != true) {
                    bgReadyFlags[ext.id] = true
                    flushPendingBgMessages(ext.id)
                    onExtensionLog?.invoke(0, "[Ext:${ext.name}] Background ready")
                  }
                },
                80L,
              )
            }
            if (markOffscreenReadyOnFinish) {
              view.postDelayed(
                {
                  if (offscreenWebViews[ext.id] === view && offscreenReadyFlags[ext.id] != true) {
                    offscreenReadyFlags[ext.id] = true
                    flushPendingBgMessages(ext.id)
                    bgWebViews[ext.id]?.let { bg ->
                      bg.post {
                        bg.evaluateJavascript("window.__userExtOffscreenReady && window.__userExtOffscreenReady();", null)
                      }
                    }
                    onExtensionLog?.invoke(0, "[Ext:${ext.name}] Offscreen ready")
                  }
                },
                80L,
              )
            }
          }

          override fun onRenderProcessGone(
            view: WebView,
            detail: RenderProcessGoneDetail,
          ): Boolean {
            onExtensionLog?.invoke(
              0,
              "[Ext:${ext.name}] Background worker renderer restarted (didCrash=${detail.didCrash()})",
            )
            bgContainer.post {
              if (bgWebViews[ext.id] === view) {
                bgWebViews.remove(ext.id)
                bgReadyFlags[ext.id] = false
                bgContainer.removeView(view)
                runCatching { view.destroy() }
                syncBackgroundRunners()
              } else if (offscreenWebViews[ext.id] === view) {
                offscreenWebViews.remove(ext.id)
                offscreenReadyFlags.remove(ext.id)
                bgContainer.removeView(view)
                runCatching { view.destroy() }
              }
            }
            return true
          }
        }
    }
  }

  private fun openOffscreenWebView(extId: String, relUrl: String) {
    val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId } ?: return
    val cleanRel = Uri.decode(relUrl.substringAfter("ext-$extId.local/", relUrl)).trimStart('/').removePrefix("./")
    offscreenReadyFlags[extId] = false
    offscreenUrls[extId] = "https://ext-$extId.local/$cleanRel"
    bgContainer.post {
      closeOffscreenWebView(extId, preservePendingFlag = true)
      runCatching {
        offscreenReadyFlags[extId] = false
        offscreenUrls[extId] = "https://ext-$extId.local/$cleanRel"
        val rawHtml =
          extensionRepo.readExtensionFile(ext, cleanRel).orEmpty()
            .replace(
              Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy(?:-Report-Only)?[\"']?[^>]*>", RegexOption.IGNORE_CASE),
              "",
            )
        val shimTag = "<script>${safeInlineScript(buildExtensionShimJs(ext, isBackground = true, slotIndex = -1))}</script>"
        val patched = insertPayloadInHead(rawHtml, shimTag)
        val offWv = createWorkerContextWebView(ext, markOffscreenReadyOnFinish = true)
        offscreenWebViews[extId] = offWv
        bgContainer.addView(offWv, FrameLayout.LayoutParams(1, 1))
        offWv.loadDataWithBaseURL("https://ext-$extId.local/$cleanRel", patched, "text/html", "UTF-8", null)
        onExtensionLog?.invoke(0, "[Ext:${ext.name}] Offscreen document loaded ($cleanRel)")
      }
    }
  }

  private fun closeOffscreenWebView(extId: String, preservePendingFlag: Boolean = false) {
    if (!preservePendingFlag) {
      offscreenReadyFlags.remove(extId)
      offscreenUrls.remove(extId)
    }
    offscreenWebViews.remove(extId)?.let { wv ->
      bgContainer.post {
        bgContainer.removeView(wv)
        runCatching {
          wv.stopLoading()
          wv.destroy()
        }
      }
    }
  }

  fun maybeInterceptExtensionResource(request: WebResourceRequest): WebResourceResponse? {
    val uri = request.url ?: return null
    val host = uri.host?.lowercase(Locale.US) ?: return null
    if (!host.startsWith("ext-") || !host.endsWith(".local")) return null

    val reqHeaders = request.requestHeaders
    val origin = reqHeaders["Origin"] ?: reqHeaders["origin"]
    val corsHeaders =
      buildMap {
        if (!origin.isNullOrBlank() && !origin.equals("null", ignoreCase = true)) {
          put("Access-Control-Allow-Origin", origin)
          put("Access-Control-Allow-Credentials", "true")
          put("Vary", "Origin")
        } else {
          put("Access-Control-Allow-Origin", "*")
        }
        put("Access-Control-Allow-Methods", "GET, POST, PUT, DELETE, OPTIONS")
        put("Access-Control-Allow-Headers", "*")
        put("Access-Control-Expose-Headers", "*")
        put("Cross-Origin-Resource-Policy", "cross-origin")
      }
    if (request.method.equals("OPTIONS", ignoreCase = true)) {
      return WebResourceResponse("text/plain", "utf-8", 204, "No Content", corsHeaders, ByteArrayInputStream(ByteArray(0)))
    }

    val extId = host.removePrefix("ext-").removeSuffix(".local")
    val ext = extensionRepo.extensions.value.firstOrNull { it.id.equals(extId, ignoreCase = true) } ?: return null
    val relPath = uri.path?.trimStart('/').orEmpty()
    if (relPath.isBlank()) return null

    val bytes = extensionRepo.readExtensionBytes(ext, relPath) ?: return null
    val mime = guessMimeType(relPath)
    val encoding =
      if (
        mime.startsWith("text/") ||
          mime == "application/javascript" ||
          mime == "application/json" ||
          mime == "application/xml"
      ) {
        "UTF-8"
      } else {
        null
      }
    return WebResourceResponse(mime, encoding, 200, "OK", corsHeaders, ByteArrayInputStream(bytes))
  }

  fun injectMatchingScripts(webView: WebView, url: String, runAt: String, slotIndex: Int) {
    if (runAt == "document_start" && slotIndex in slotSubframes.indices) {
      slotSubframes[slotIndex].clear()
    }
    if (url.startsWith("http")) {
      markSlotActive(slotIndex)
    }
    val matches = extensionRepo.matchingRulesForUrl(url, runAtFilter = runAt)
    if (matches.isEmpty()) return

    val groupedByExt = matches.groupBy { it.first }
    for ((ext, rules) in groupedByExt) {
      val cssList = rules.flatMap { it.second.cssFiles }.distinct()
      val jsList = rules.flatMap { it.second.jsFiles }.distinct()
      if (cssList.isEmpty() && jsList.isEmpty()) continue

      val shimAndCss = StringBuilder()
      shimAndCss.append(buildExtensionShimJs(ext, isBackground = false, slotIndex = slotIndex)).append("\n")
      if (cssList.isNotEmpty()) {
        shimAndCss.append("(function(){\n")
        for (cssRel in cssList) {
          val css = extensionRepo.readExtensionFile(ext, cssRel) ?: continue
          val safeCssKey = "${ext.id}_${cssRel}".replace(Regex("[^a-zA-Z0-9_]"), "_")
          shimAndCss.append(
            """
            try {
              if (!document.getElementById('__userExtCss_$safeCssKey')) {
                var s = document.createElement('style');
                s.id = '__userExtCss_$safeCssKey';
                s.textContent = ${JSONObject.quote(css)};
                (document.head || document.documentElement).appendChild(s);
              }
            } catch(e){}
            """.trimIndent()
          ).append("\n")
        }
        shimAndCss.append("})();")
      }
      webView.evaluateJavascript(shimAndCss.toString(), null)

      // Execute each content script directly via evaluateJavascript (never eval()) so strict site CSP
      // without 'unsafe-eval' (e.g. auth.meta.com) cannot block extension scripts, and guard per file
      // so repeated SPA/history callbacks never duplicate polling loops.
      for (jsRel in jsList) {
        val rawJs = extensionRepo.readExtensionFile(ext, jsRel) ?: continue
        val sanitizedJs = rawJs.replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")
        val safeJsKey = "${ext.id}_${jsRel}".replace(Regex("[^a-zA-Z0-9_]"), "_")
        val cleanJs = jsRel.trimStart('/').removePrefix("./")
        val directScript =
          if (isEsModuleScript(rawJs) && cleanJs.isNotBlank()) {
            """
            (function(){
              var runKey = '__userExtRan_$safeJsKey';
              if (window[runKey]) return;
              window[runKey] = true;
              try {
                var s = document.createElement('script');
                s.type = 'module';
                s.src = 'https://ext-${ext.id}.local/$cleanJs';
                (document.head || document.documentElement).appendChild(s);
              } catch(e){}
            })();
            """.trimIndent()
          } else {
            """
            (function(){
              var runKey = '__userExtRan_$safeJsKey';
              if (window[runKey]) return;
              window[runKey] = true;
              try {
            $sanitizedJs
              } catch(e) {
                try {
                  if (window.__UserExtGlobalBridge && window.__UserExtGlobalBridge.logMsg) {
                    window.__UserExtGlobalBridge.logMsg($slotIndex, ${JSONObject.quote(ext.name)}, 'Content script error ($jsRel): ' + (e && e.message || e));
                  }
                } catch(_){}
              }
            })();
            """.trimIndent()
          }
        webView.evaluateJavascript(directScript, null)
      }
    }
  }

  fun maybeInterceptSubframeForExtensions(
    request: WebResourceRequest,
    cookieManager: CookieManager,
    slotIndex: Int,
  ): WebResourceResponse? {
    if (request.isForMainFrame) return null
    if (!request.method.equals("GET", ignoreCase = true)) return null
    val secFetchDest =
      (request.requestHeaders["Sec-Fetch-Dest"] ?: request.requestHeaders["sec-fetch-dest"])
        ?.trim()
        ?.lowercase(Locale.US)
        .orEmpty()
    if (
      secFetchDest.isNotEmpty() &&
        secFetchDest != "iframe" &&
        secFetchDest != "document" &&
        secFetchDest != "frame"
    ) {
      return null
    }
    val url = request.url?.toString().orEmpty()
    val accept = request.requestHeaders["Accept"] ?: request.requestHeaders["accept"] ?: ""
    val lower = url.lowercase(Locale.US)
    val pathOnly = (request.url?.path ?: "").lowercase(Locale.US)

    val isNonDocSubresource =
      pathOnly.endsWith(".js") ||
        pathOnly.endsWith(".mjs") ||
        pathOnly.endsWith(".css") ||
        pathOnly.endsWith(".png") ||
        pathOnly.endsWith(".jpg") ||
        pathOnly.endsWith(".jpeg") ||
        pathOnly.endsWith(".gif") ||
        pathOnly.endsWith(".webp") ||
        pathOnly.endsWith(".svg") ||
        pathOnly.endsWith(".woff") ||
        pathOnly.endsWith(".woff2") ||
        pathOnly.endsWith(".wasm") ||
        pathOnly.contains("/recaptcha/api2/payload") ||
        pathOnly.contains("/recaptcha/enterprise/payload") ||
        pathOnly.contains("/recaptcha/api2/reload") ||
        pathOnly.contains("/recaptcha/enterprise/reload") ||
        pathOnly.contains("/recaptcha/api2/userverify") ||
        pathOnly.contains("/recaptcha/enterprise/userverify") ||
        pathOnly.contains("/recaptcha/api2/clr") ||
        pathOnly.contains("/recaptcha/enterprise/clr") ||
        pathOnly.contains("/recaptcha/api2/replaceimage") ||
        pathOnly.contains("/recaptcha/enterprise/replaceimage") ||
        pathOnly.contains("/recaptcha/api2/log") ||
        pathOnly.contains("/recaptcha/enterprise/log") ||
        pathOnly.contains("/recaptcha/api2/webworker") ||
        pathOnly.contains("/recaptcha/enterprise/webworker")
    if (isNonDocSubresource) return null

    val isDocPath =
      pathOnly.contains("/recaptcha/") ||
        lower.contains("fbsbx.com/captcha") ||
        lower.contains("facebook.com/captcha") ||
        lower.contains("meta.com/captcha") ||
        lower.contains("hcaptcha.com") ||
        lower.contains("challenges.cloudflare.com")
    val looksHtml =
      accept.contains("text/html", ignoreCase = true) ||
        isDocPath
    if (!looksHtml) return null

    val fetchUrl = extensionRepo.rewriteUrlForDnr(url, "sub_frame")
    val allFrameRules =
      (extensionRepo.matchingRulesForUrl(fetchUrl, runAtFilter = null, requireAllFrames = true) +
        extensionRepo.matchingRulesForUrl(url, runAtFilter = null, requireAllFrames = true))
        .distinctBy { it.first.id to it.second }
    if (allFrameRules.isEmpty()) return null
    markSlotActive(slotIndex)

    return runCatching {
      val reqBuilder = Request.Builder().url(fetchUrl)
      var hasUa = false
      var hasLang = false
      var hasAccept = false
      for ((k, v) in request.requestHeaders) {
        if (
          !k.equals("Accept-Encoding", ignoreCase = true) &&
            !k.equals("Host", ignoreCase = true) &&
            !k.equals("Content-Length", ignoreCase = true) &&
            !k.equals("Connection", ignoreCase = true)
        ) {
          if (k.equals("User-Agent", ignoreCase = true)) hasUa = true
          if (k.equals("Accept-Language", ignoreCase = true)) hasLang = true
          if (k.equals("Accept", ignoreCase = true)) hasAccept = true
          runCatching { reqBuilder.header(k, v) }
        }
      }
      if (!hasUa) {
        val fallbackUa =
          slotUserAgents.getOrNull(slotIndex)?.takeIf { it.isNotBlank() }
            ?: "Mozilla/5.0 (Linux; Android 14) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36"
        reqBuilder.header("User-Agent", fallbackUa)
      }
      if (!hasLang) {
        reqBuilder.header("Accept-Language", "en-US,en;q=0.9")
      }
      if (!hasAccept) {
        reqBuilder.header("Accept", "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8")
      }
      val cookieHeader =
        cookieManager.getCookie(fetchUrl)?.takeIf { it.isNotBlank() }
          ?: cookieManager.getCookie(url)
      if (!cookieHeader.isNullOrBlank()) {
        runCatching { reqBuilder.header("Cookie", cookieHeader) }
      }
      val frameCookieJar =
        object : CookieJar {
          override fun loadForRequest(url: HttpUrl): List<Cookie> {
            val raw = cookieManager.getCookie(url.toString()).orEmpty()
            if (raw.isBlank()) return emptyList()
            return raw.split(";").mapNotNull { part ->
              val trimmed = part.trim()
              val eq = trimmed.indexOf('=')
              if (eq <= 0) return@mapNotNull null
              val name = trimmed.substring(0, eq).trim()
              val value = trimmed.substring(eq + 1).trim()
              if (name.isEmpty()) return@mapNotNull null
              runCatching {
                Cookie.Builder()
                  .name(name)
                  .value(value)
                  .domain(url.host)
                  .path("/")
                  .build()
              }.getOrNull()
            }
          }

          override fun saveFromResponse(url: HttpUrl, cookies: List<Cookie>) {
            val u = url.toString()
            for (c in cookies) {
              runCatching { cookieManager.setCookie(u, c.toString()) }
            }
          }
        }
      NativeHttpClient.client
        .newBuilder()
        .cookieJar(frameCookieJar)
        .build()
        .newCall(reqBuilder.build())
        .execute()
        .use { resp ->
        val finalUrl = resp.request.url.toString()
        for (sc in resp.headers("Set-Cookie")) {
          if (sc.isNotBlank()) {
            cookieManager.setCookie(url, sc)
            if (fetchUrl != url) cookieManager.setCookie(fetchUrl, sc)
            if (finalUrl != fetchUrl && finalUrl != url) cookieManager.setCookie(finalUrl, sc)
          }
        }
        val contentType = resp.header("Content-Type").orEmpty()
        if (!resp.isSuccessful || !contentType.contains("text/html", ignoreCase = true)) {
          if (isDocPath) {
            onExtensionLog?.invoke(
              slotIndex,
              "[ExtFrame] Skipped ${Uri.parse(fetchUrl).path ?: fetchUrl}: HTTP ${resp.code} ($contentType)",
            )
          }
          return@use null
        }
        val rawHtml = resp.body?.string() ?: return@use null
        // Strip meta CSP if present so extension captcha solver scripts & WASM can execute inside iframe
        val html =
          rawHtml.replace(
            Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy(?:-Report-Only)?[\"']?[^>]*>", RegexOption.IGNORE_CASE),
            "",
          )

        val startPayload = StringBuilder()
        val idlePayload = StringBuilder()

        for ((ext, rules) in allFrameRules.groupBy { it.first }) {
          val startRules = rules.filter { it.second.runAt == "document_start" }
          val idleRules = rules.filter { it.second.runAt != "document_start" }

          if (startRules.isNotEmpty()) {
            startPayload.append(
              buildSubframeExternalBlock(
                ext = ext,
                cssFiles = startRules.flatMap { it.second.cssFiles }.distinct(),
                jsFiles = startRules.flatMap { it.second.jsFiles }.distinct(),
                slotIndex = slotIndex,
                defer = false,
              )
            )
          }
          if (idleRules.isNotEmpty()) {
            idlePayload.append(
              buildSubframeExternalBlock(
                ext = ext,
                cssFiles = idleRules.flatMap { it.second.cssFiles }.distinct(),
                jsFiles = idleRules.flatMap { it.second.jsFiles }.distinct(),
                slotIndex = slotIndex,
                defer = true,
              )
            )
          }
          onExtensionLog?.invoke(slotIndex, "[Ext:${ext.name}] Active in frame: ${Uri.parse(fetchUrl).path ?: fetchUrl}")
        }

        var modified = html
        if (startPayload.isNotEmpty()) {
          modified = insertPayloadInHead(modified, startPayload.toString())
        }
        if (idlePayload.isNotEmpty()) {
          val bodyRegex = Regex("</body\\s*>", RegexOption.IGNORE_CASE)
          val bodyMatch = bodyRegex.findAll(modified).lastOrNull()
          modified =
            if (bodyMatch != null) {
              modified.replaceRange(bodyMatch.range, "$idlePayload${bodyMatch.value}")
            } else {
              "$modified$idlePayload"
            }
        }

        WebResourceResponse(
          "text/html",
          "UTF-8",
          200,
          "OK",
          emptyMap(),
          ByteArrayInputStream(modified.toByteArray(Charsets.UTF_8)),
        )
      }
    }.onFailure { t ->
      onExtensionLog?.invoke(slotIndex, "[ExtFrame] Error loading subframe: ${t.message}")
    }.getOrNull()
  }

  private fun insertPayloadInHead(html: String, payload: String): String {
    val headMatch = Regex("<head(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE).find(html)
    if (headMatch != null) {
      return html.replaceRange(headMatch.range, "${headMatch.value}$payload")
    }
    val htmlTagMatch = Regex("<html(?:\\s[^>]*)?>", RegexOption.IGNORE_CASE).find(html)
    if (htmlTagMatch != null) {
      return html.replaceRange(htmlTagMatch.range, "${htmlTagMatch.value}<head>$payload</head>")
    }
    val doctypeMatch = Regex("<!DOCTYPE[^>]*>", RegexOption.IGNORE_CASE).find(html)
    if (doctypeMatch != null) {
      return html.replaceRange(doctypeMatch.range, "${doctypeMatch.value}$payload")
    }
    return "$payload$html"
  }

  /**
   * Lexical scanner that returns true ONLY when a JS file contains genuine top-level
   * ES module `import` / `export` declarations outside comments and string/template literals.
   * Classic Webpack/Rollup/Vite/ORT/TFJS UMD/IIFE bundles that contain `import.meta` or
   * commented/quoted examples are never falsely loaded as `<script type="module">`.
   */
  internal fun isEsModuleScript(js: String): Boolean {
    val n = js.length
    if (n == 0) return false
    var i = 0
    var braceDepth = 0
    var parenDepth = 0
    var bracketDepth = 0
    var lineStartOrSemi = true

    fun skipWhitespaceAndComments() {
      while (i < n) {
        val c = js[i]
        when {
          c == '\n' || c == '\r' -> {
            lineStartOrSemi = true
            i++
          }
          c.isWhitespace() -> i++
          c == '/' && i + 1 < n && js[i + 1] == '/' -> {
            i += 2
            while (i < n && js[i] != '\n' && js[i] != '\r') i++
          }
          c == '/' && i + 1 < n && js[i + 1] == '*' -> {
            val end = js.indexOf("*/", i + 2)
            if (end < 0) {
              i = n
              return
            }
            if (js.substring(i, end).contains('\n')) lineStartOrSemi = true
            i = end + 2
          }
          else -> return
        }
      }
    }

    fun skipQuotedString(quote: Char) {
      i++
      while (i < n) {
        val ch = js[i]
        if (ch == '\\') {
          i += 2
        } else if (ch == quote) {
          i++
          return
        } else {
          i++
        }
      }
    }

    fun skipTemplateLiteral() {
      i++
      while (i < n) {
        val ch = js[i]
        if (ch == '\\') {
          i += 2
        } else if (ch == '`') {
          i++
          return
        } else if (ch == '$' && i + 1 < n && js[i + 1] == '{') {
          i += 2
          var interpDepth = 1
          while (i < n && interpDepth > 0) {
            val ic = js[i]
            when {
              ic == '\'' || ic == '"' -> skipQuotedString(ic)
              ic == '`' -> skipTemplateLiteral()
              ic == '{' -> { interpDepth++; i++ }
              ic == '}' -> { interpDepth--; i++ }
              ic == '/' && i + 1 < n && js[i + 1] == '/' -> {
                i += 2
                while (i < n && js[i] != '\n') i++
              }
              ic == '/' && i + 1 < n && js[i + 1] == '*' -> {
                val end = js.indexOf("*/", i + 2)
                i = if (end < 0) n else end + 2
              }
              else -> i++
            }
          }
        } else {
          i++
        }
      }
    }

    fun readIdent(): String {
      val start = i
      while (i < n && (js[i].isLetterOrDigit() || js[i] == '_' || js[i] == '$')) i++
      return js.substring(start, i)
    }

    while (i < n) {
      skipWhitespaceAndComments()
      if (i >= n) break
      val c = js[i]
      when {
        c == '\'' || c == '"' -> {
          val wasStart = lineStartOrSemi && braceDepth == 0 && parenDepth == 0 && bracketDepth == 0
          val qStart = i
          skipQuotedString(c)
          if (wasStart) {
            val lit = js.substring(qStart, i)
            if (lit == "'use strict'" || lit == "\"use strict\"") {
              skipWhitespaceAndComments()
              if (i < n && js[i] == ';') i++
              lineStartOrSemi = true
              continue
            }
          }
          lineStartOrSemi = false
        }
        c == '`' -> {
          skipTemplateLiteral()
          lineStartOrSemi = false
        }
        c == ';' -> {
          i++
          lineStartOrSemi = true
        }
        c == '{' -> {
          braceDepth++
          i++
          lineStartOrSemi = true
        }
        c == '}' -> {
          if (braceDepth > 0) braceDepth--
          i++
          lineStartOrSemi = true
        }
        c == '(' -> {
          parenDepth++
          i++
          lineStartOrSemi = false
        }
        c == ')' -> {
          if (parenDepth > 0) parenDepth--
          i++
          lineStartOrSemi = false
        }
        c == '[' -> {
          bracketDepth++
          i++
          lineStartOrSemi = false
        }
        c == ']' -> {
          if (bracketDepth > 0) bracketDepth--
          i++
          lineStartOrSemi = false
        }
        c.isLetter() || c == '_' || c == '$' -> {
          val word = readIdent()
          if (lineStartOrSemi && braceDepth == 0 && parenDepth == 0 && bracketDepth == 0) {
            if (word == "import") {
              val saved = i
              skipWhitespaceAndComments()
              if (i < n) {
                val next = js[i]
                // Ignore dynamic import(...) and import.meta
                if (next != '(' && next != '.') {
                  if (next == '\'' || next == '"' || next == '*' || next == '{' || next.isLetter() || next == '_' || next == '$') {
                    return true
                  }
                }
              }
              i = saved
            } else if (word == "export") {
              val saved = i
              skipWhitespaceAndComments()
              if (i < n) {
                val next = js[i]
                if (next == '{' || next == '*') return true
                if (next.isLetter()) {
                  val kw = readIdent()
                  if (kw == "default" || kw == "const" || kw == "let" || kw == "var" || kw == "function" || kw == "class" || kw == "async") {
                    return true
                  }
                }
              }
              i = saved
            }
          }
          lineStartOrSemi = false
        }
        else -> {
          i++
          lineStartOrSemi = false
        }
      }
    }
    return false
  }

  private fun safeInlineScript(js: String): String =
    js.replace("</script", "<\\/script", ignoreCase = true)

  private fun buildSubframeExternalBlock(
    ext: InstalledExtension,
    cssFiles: List<String>,
    jsFiles: List<String>,
    slotIndex: Int,
    defer: Boolean,
  ): String = buildString {
    append("<script>")
    append(safeInlineScript(buildExtensionShimJs(ext, isBackground = false, slotIndex = slotIndex)))
    append("</script>")
    for (cssRel in cssFiles) {
      val cleanCss = cssRel.trimStart('/').removePrefix("./")
      if (cleanCss.isNotBlank()) {
        append("<link rel=\"stylesheet\" href=\"https://ext-${ext.id}.local/$cleanCss\">")
      }
    }
    val deferAttr = if (defer) " defer" else ""
    for (jsRel in jsFiles) {
      val cleanJs = jsRel.trimStart('/').removePrefix("./")
      if (cleanJs.isNotBlank()) {
        val raw = extensionRepo.readExtensionFile(ext, cleanJs).orEmpty()
        val isMod = isEsModuleScript(raw)
        val typeAttr = if (isMod) " type=\"module\"" else ""
        append("<script$typeAttr$deferAttr src=\"https://ext-${ext.id}.local/$cleanJs\"></script>")
      }
    }
  }

  @SuppressLint("SetJavaScriptEnabled")
  fun createPopupWebView(ext: InstalledExtension): WebView {
    return WebView(context).apply {
      setBackgroundColor(0xFF111827.toInt())
      if (WebViewFeature.isFeatureSupported(WebViewFeature.MULTI_PROFILE)) {
        runCatching {
          val workerProfile = ProfileStore.getInstance().getOrCreateProfile("meta_workers")
          WebViewCompat.setProfile(this, workerProfile.name)
        }
      }
      settings.javaScriptEnabled = true
      settings.domStorageEnabled = true
      settings.cacheMode = WebSettings.LOAD_NO_CACHE
      settings.setSupportZoom(false)
      settings.builtInZoomControls = false
      settings.displayZoomControls = false
      addJavascriptInterface(UserExtBridge(ext.id), "__UserExtBridge")
      webChromeClient =
        object : WebChromeClient() {
          override fun onConsoleMessage(consoleMessage: ConsoleMessage): Boolean {
            if (consoleMessage.messageLevel() == ConsoleMessage.MessageLevel.ERROR) {
              onExtensionLog?.invoke(0, "[Popup:${ext.name}] ${consoleMessage.message()}")
            }
            return super.onConsoleMessage(consoleMessage)
          }
        }
      webViewClient =
        object : WebViewClient() {
          override fun shouldInterceptRequest(
            view: WebView,
            request: WebResourceRequest,
          ): WebResourceResponse? {
            return maybeInterceptExtensionResource(request)
          }

          override fun onPageStarted(view: WebView, url: String?, favicon: android.graphics.Bitmap?) {
            view.evaluateJavascript(buildExtensionShimJs(ext, isBackground = false, slotIndex = -1), null)
          }
        }
      activePopupRef = WeakReference(ext.id to this)

      val popupRel = ext.popupPath ?: ext.optionsPath ?: "popup.html"
      val rawHtml =
        extensionRepo.readExtensionFile(ext, popupRel).orEmpty()
          .replace(
            Regex("<meta[^>]*http-equiv\\s*=\\s*[\"']?Content-Security-Policy(?:-Report-Only)?[\"']?[^>]*>", RegexOption.IGNORE_CASE),
            "",
          )
      val shimTag = "<script>${safeInlineScript(buildExtensionShimJs(ext, isBackground = false, slotIndex = -1))}</script>"
      val patchedHtml = insertPayloadInHead(rawHtml, shimTag)
      val cleanRel = popupRel.trimStart('/').removePrefix("./")
      val baseUrl = "https://ext-${ext.id}.local/$cleanRel"
      loadDataWithBaseURL(baseUrl, patchedHtml, "text/html", "UTF-8", null)
    }
  }

  fun destroyAll() {
    bgReadyFlags.clear()
    offscreenReadyFlags.clear()
    offscreenUrls.clear()
    pendingBgMessages.clear()
    pendingBgWorkerJs.clear()
    pendingDispatches.clear()
    resolvedPageReplies.clear()
    portSlotMap.clear()
    sessionStores.clear()
    for (i in slotSubframes.indices) slotSubframes[i].clear()
    for (wv in bgWebViews.values) {
      runCatching {
        bgContainer.removeView(wv)
        wv.stopLoading()
        wv.destroy()
      }
    }
    bgWebViews.clear()
    for (wv in offscreenWebViews.values) {
      runCatching {
        bgContainer.removeView(wv)
        wv.stopLoading()
        wv.destroy()
      }
    }
    offscreenWebViews.clear()
  }

  private val slotSubframes = Array(4) { ConcurrentHashMap<Int, String>() }
  private val ackedTabMsgs = ConcurrentHashMap<String, Boolean>()

  private fun getExtStore(extId: String): ConcurrentHashMap<String, String> {
    return extStores.getOrPut(extId) {
      val map = ConcurrentHashMap<String, String>()
      val file = File(extStorageDir, "$extId.json")
      if (file.exists()) {
        runCatching {
          val obj = JSONObject(file.readText(Charsets.UTF_8))
          val it = obj.keys()
          while (it.hasNext()) {
            val k = it.next()
            map[k] = obj.get(k).toString()
          }
        }
      }
      map
    }
  }

  private fun getSessionStore(extId: String): ConcurrentHashMap<String, String> =
    sessionStores.getOrPut(extId) { ConcurrentHashMap() }

  private fun persistExtStore(extId: String, map: ConcurrentHashMap<String, String>) {
    scope.launch {
      runCatching {
        val obj = JSONObject()
        for ((k, v) in map) obj.put(k, v)
        File(extStorageDir, "$extId.json").writeText(obj.toString(), Charsets.UTF_8)
      }
    }
  }

  private fun performStorageGet(extId: String, keysJson: String): String =
    performMapStorageGet(getExtStore(extId), keysJson)

  private fun performSessionStorageGet(extId: String, keysJson: String): String =
    performMapStorageGet(getSessionStore(extId), keysJson)

  private fun performMapStorageGet(map: ConcurrentHashMap<String, String>, keysJson: String): String {
    val out = JSONObject()
    val trimmed = keysJson.trim()
    if (trimmed == "null" || trimmed.isEmpty()) {
      for ((k, v) in map) runCatching { out.put(k, parseVal(v)) }
      return out.toString()
    }
    val keys = mutableListOf<String>()
    if (trimmed.startsWith("[")) {
      val arr = JSONArray(trimmed)
      for (i in 0 until arr.length()) keys.add(arr.optString(i))
    } else if (trimmed.startsWith("{")) {
      val obj = JSONObject(trimmed)
      val it = obj.keys()
      while (it.hasNext()) {
        val k = it.next()
        keys.add(k)
        out.put(k, obj.get(k))
      }
    } else {
      keys.add(trimmed.trim('"'))
    }
    for (k in keys) {
      map[k]?.let { runCatching { out.put(k, parseVal(it)) } }
    }
    return out.toString()
  }

  private fun performStorageSet(extId: String, objJson: String) {
    val map = getExtStore(extId)
    val changes = applyStorageSet(map, objJson) ?: return
    persistExtStore(extId, map)
    broadcastStorageChanged(extId, changes.toString(), "local")
  }

  private fun performSessionStorageSet(extId: String, objJson: String) {
    val map = getSessionStore(extId)
    val changes = applyStorageSet(map, objJson) ?: return
    broadcastStorageChanged(extId, changes.toString(), "session")
  }

  private fun applyStorageSet(map: ConcurrentHashMap<String, String>, objJson: String): JSONObject? {
    val obj = runCatching { JSONObject(objJson) }.getOrNull() ?: return null
    val changes = JSONObject()
    val it = obj.keys()
    while (it.hasNext()) {
      val k = it.next()
      val v = obj.get(k)
      val oldRaw = map[k]
      val newSerialized = if (v is String) JSONObject.quote(v) else v.toString()
      map[k] = newSerialized
      val changeEntry =
        JSONObject().apply {
          if (oldRaw != null) put("oldValue", parseVal(oldRaw))
          put("newValue", v)
        }
      changes.put(k, changeEntry)
    }
    return changes
  }

  private fun performStorageRemove(extId: String, keysJson: String) {
    val map = getExtStore(extId)
    val changes = applyStorageRemove(map, keysJson) ?: return
    persistExtStore(extId, map)
    broadcastStorageChanged(extId, changes.toString(), "local")
  }

  private fun performSessionStorageRemove(extId: String, keysJson: String) {
    val map = getSessionStore(extId)
    val changes = applyStorageRemove(map, keysJson) ?: return
    broadcastStorageChanged(extId, changes.toString(), "session")
  }

  private fun applyStorageRemove(map: ConcurrentHashMap<String, String>, keysJson: String): JSONObject? {
    val arr = runCatching { JSONArray(keysJson) }.getOrNull() ?: return null
    val changes = JSONObject()
    for (i in 0 until arr.length()) {
      val k = arr.optString(i)
      val oldRaw = map.remove(k)
      if (oldRaw != null) {
        changes.put(k, JSONObject().apply { put("oldValue", parseVal(oldRaw)) })
      }
    }
    return changes
  }

  private fun performStorageClear(extId: String) {
    val map = getExtStore(extId)
    val changes = applyStorageClear(map)
    persistExtStore(extId, map)
    if (changes.length() > 0) {
      broadcastStorageChanged(extId, changes.toString(), "local")
    }
  }

  private fun performSessionStorageClear(extId: String) {
    val map = getSessionStore(extId)
    val changes = applyStorageClear(map)
    if (changes.length() > 0) {
      broadcastStorageChanged(extId, changes.toString(), "session")
    }
  }

  private fun applyStorageClear(map: ConcurrentHashMap<String, String>): JSONObject {
    val changes = JSONObject()
    for ((k, oldRaw) in map) {
      changes.put(k, JSONObject().apply { put("oldValue", parseVal(oldRaw)) })
    }
    map.clear()
    return changes
  }

  private fun broadcastToFramesJs(
    action: String,
    extId: String,
    p1: String,
    p2: String = "",
    p3: Int = -1,
  ): String {
    val msgSeq = forwardSeq.getAndIncrement()
    return """
      (function(act, eid, a, b, c, mSeq){
        if (act === 'storage' && window.__userExtNotifyStorageChanged) window.__userExtNotifyStorageChanged(eid, a, b || 'local');
        if (act === 'resolve' && window.__userExtResolvePageMsg) window.__userExtResolvePageMsg(eid, a, b);
        if (act === 'contentMsg' && window.__userExtDispatchToContent) window.__userExtDispatchToContent(eid, a, b, c);
        if (act === 'portOpen' && window.__userExtOpenContentPort) window.__userExtOpenContentPort(eid, a, b, c);
        if (act === 'portMsg' && window.__userExtPortMessage) window.__userExtPortMessage(eid, a, b);
        if (act === 'portClose' && window.__userExtPortDisconnect) window.__userExtPortDisconnect(eid, a);
        if (act === 'execCode' && window.__userExtExecInFrame) window.__userExtExecInFrame(eid, a, b, c);
        function relay(win){
          try {
            for (var i = 0; i < win.frames.length; i++) {
              try {
                win.frames[i].postMessage({ __metaExtForward: act, extId: eid, a: a, b: b, c: c, seq: mSeq }, '*');
                relay(win.frames[i]);
              } catch(e){}
            }
          } catch(e){}
        }
        relay(window);
      })(${JSONObject.quote(action)}, ${JSONObject.quote(extId)}, ${JSONObject.quote(p1)}, ${JSONObject.quote(p2)}, $p3, $msgSeq);
    """.trimIndent()
  }

  private fun broadcastStorageChanged(extId: String, changesJson: String, areaName: String = "local") {
    val bgJs =
      "window.__userExtNotifyStorageChanged && window.__userExtNotifyStorageChanged(${JSONObject.quote(extId)}, ${JSONObject.quote(changesJson)}, ${JSONObject.quote(areaName)});"
    bgWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(bgJs, null) } }
    offscreenWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(bgJs, null) } }
    activePopupRef?.get()?.let { (pExtId, pwv) ->
      if (pExtId == extId) {
        pwv.post { pwv.evaluateJavascript(bgJs, null) }
      }
    }
    val pageJs = broadcastToFramesJs("storage", extId, changesJson, areaName)
    for (ref in pageWebViewRefs) {
      val wv = ref?.get() ?: continue
      wv.post { wv.evaluateJavascript(pageJs, null) }
    }
  }

  private fun isWorkerEnvironmentWaiting(extId: String): Boolean {
    val bgWv = bgWebViews[extId]
    val offWv = offscreenWebViews[extId]
    val isBgReady = bgWv != null && bgReadyFlags[extId] == true
    val isOffReady = offWv != null && offscreenReadyFlags[extId] == true
    val hasBgSpec =
      extensionRepo.extensions.value.any {
        it.id == extId && it.enabled && (it.backgroundScripts.isNotEmpty() || !it.backgroundPage.isNullOrBlank())
      }
    val waitingForBg = (bgWv != null && !isBgReady) || (bgWv == null && offWv == null && hasBgSpec)
    val waitingForOff = (offWv != null && !isOffReady)
    return waitingForBg || waitingForOff
  }

  private fun enqueueOrDispatchToWorkers(extId: String, js: String) {
    if (isWorkerEnvironmentWaiting(extId)) {
      pendingBgWorkerJs.getOrPut(extId) { ConcurrentLinkedQueue() }.add(js)
      if (bgWebViews[extId] == null) {
        bgContainer.post { syncBackgroundRunners() }
      }
      return
    }
    dispatchJsToWorkers(extId, js)
  }

  private fun flushPendingBgMessages(extId: String) {
    val bgWv = bgWebViews[extId]
    val offWv = offscreenWebViews[extId]
    if (bgWv != null && bgReadyFlags[extId] != true) return
    if (offWv != null && offscreenReadyFlags[extId] != true) return
    val queue = pendingBgMessages[extId]
    if (queue != null) {
      while (true) {
        val item = queue.poll() ?: break
        dispatchMessageToBackground(extId, item.slotIndex, item.reqId, item.msgJson, item.senderUrl, item.frameId)
      }
    }
    val jsQueue = pendingBgWorkerJs[extId]
    if (jsQueue != null) {
      while (true) {
        val js = jsQueue.poll() ?: break
        dispatchJsToWorkers(extId, js)
      }
    }
  }

  private fun dispatchMessageToBackground(
    extId: String,
    slotIndex: Int,
    reqId: String,
    msgJson: String,
    senderUrl: String = "",
    frameId: Int = 0,
  ) {
    val bgWv = bgWebViews[extId]
    val offWv = offscreenWebViews[extId]
    val isBgReady = bgWv != null && bgReadyFlags[extId] == true
    val isOffReady = offWv != null && offscreenReadyFlags[extId] == true
    val hasBgSpec =
      extensionRepo.extensions.value.any {
        it.id == extId && it.enabled && (it.backgroundScripts.isNotEmpty() || !it.backgroundPage.isNullOrBlank())
      }
    val waitingForBg = (bgWv != null && !isBgReady) || (bgWv == null && offWv == null && hasBgSpec)
    val waitingForOff = (offWv != null && !isOffReady)
    if (waitingForBg || waitingForOff) {
      pendingBgMessages.getOrPut(extId) { ConcurrentLinkedQueue() }
        .add(PendingBgMessage(slotIndex, reqId, msgJson, senderUrl, frameId))
      if (bgWv == null && hasBgSpec) {
        bgContainer.post { syncBackgroundRunners() }
      }
      return
    }
    val targets = mutableListOf<WebView>()
    if (bgWv != null && isBgReady) targets.add(bgWv)
    if (offWv != null && isOffReady) targets.add(offWv)
    if (targets.isEmpty()) {
      resolvePageMessage(extId, slotIndex, reqId, "null")
      return
    }
    val tabUrl = if (slotIndex in pageUrlRefs.indices) pageUrlRefs[slotIndex] else ""
    val effectiveSenderUrl = senderUrl.ifBlank { tabUrl }
    pendingDispatches[reqId] = PendingDispatch(extId, slotIndex, AtomicInteger(targets.size))
    val callJs =
      "window.__userExtDispatch && window.__userExtDispatch(${JSONObject.quote(reqId)}, $slotIndex, ${JSONObject.quote(msgJson)}, 0, ${JSONObject.quote(effectiveSenderUrl)}, $frameId, ${JSONObject.quote(tabUrl)});"
    for (target in targets) {
      target.post { target.evaluateJavascript(callJs, null) }
    }
  }

  private fun onWorkerReply(extId: String, slotIndex: Int, reqId: String, replyJson: String) {
    val dispatch = pendingDispatches[reqId]
    if (dispatch == null) {
      if (replyJson != "__NO_HANDLER__") {
        resolvePageMessage(extId, slotIndex, reqId, replyJson)
      }
      return
    }
    if (replyJson == "__NO_HANDLER__") {
      if (dispatch.remaining.decrementAndGet() <= 0 && dispatch.resolved.compareAndSet(false, true)) {
        pendingDispatches.remove(reqId)
        resolvePageMessage(extId, slotIndex, reqId, "null")
      }
    } else if (dispatch.resolved.compareAndSet(false, true)) {
      pendingDispatches.remove(reqId)
      resolvePageMessage(extId, slotIndex, reqId, replyJson)
    }
  }

  private fun resolvePageMessage(extId: String, slotIndex: Int, reqId: String, replyJson: String) {
    if (slotIndex in pageWebViewRefs.indices) {
      if (resolvedPageReplies.size > 500) {
        val it = resolvedPageReplies.keys.iterator()
        var evicted = 0
        while (it.hasNext() && evicted < 150) {
          it.next()
          it.remove()
          evicted++
        }
      }
      resolvedPageReplies[reqId] = replyJson
      val pageJs = broadcastToFramesJs("resolve", extId, reqId, replyJson)
      pageWebViewRefs[slotIndex]?.get()?.let { wv ->
        wv.post { wv.evaluateJavascript(pageJs, null) }
      }
    } else {
      val popJs =
        "window.__userExtResolvePageMsg && window.__userExtResolvePageMsg(${JSONObject.quote(extId)}, ${JSONObject.quote(reqId)}, ${JSONObject.quote(replyJson)});"
      activePopupRef?.get()?.let { (pExtId, pwv) ->
        if (pExtId == extId) {
          pwv.post { pwv.evaluateJavascript(popJs, null) }
        }
      }
      bgWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(popJs, null) } }
      offscreenWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(popJs, null) } }
    }
  }

  private fun dispatchJsToWorkers(extId: String, js: String) {
    bgWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(js, null) } }
    offscreenWebViews[extId]?.let { wv -> wv.post { wv.evaluateJavascript(js, null) } }
    activePopupRef?.get()?.let { (pExtId, pwv) ->
      if (pExtId == extId) {
        pwv.post { pwv.evaluateJavascript(js, null) }
      }
    }
  }

  inner class UserExtGlobalPageBridge {
    @JavascriptInterface
    fun storageGet(extId: String, keysJson: String): String = performStorageGet(extId, keysJson)

    @JavascriptInterface
    fun storageSet(extId: String, objJson: String) = performStorageSet(extId, objJson)

    @JavascriptInterface
    fun storageRemove(extId: String, keysJson: String) = performStorageRemove(extId, keysJson)

    @JavascriptInterface
    fun storageClear(extId: String) = performStorageClear(extId)

    @JavascriptInterface
    fun storageSessionGet(extId: String, keysJson: String): String = performSessionStorageGet(extId, keysJson)

    @JavascriptInterface
    fun storageSessionSet(extId: String, objJson: String) = performSessionStorageSet(extId, objJson)

    @JavascriptInterface
    fun storageSessionRemove(extId: String, keysJson: String) = performSessionStorageRemove(extId, keysJson)

    @JavascriptInterface
    fun storageSessionClear(extId: String) = performSessionStorageClear(extId)

    @JavascriptInterface
    fun registerSubframe(slotIndex: Int, frameId: Int, url: String) {
      if (slotIndex in slotSubframes.indices && frameId > 0 && url.isNotBlank()) {
        slotSubframes[slotIndex][frameId] = url
      }
    }

    @JavascriptInterface
    fun clearSubframes(slotIndex: Int) {
      if (slotIndex in slotSubframes.indices) {
        slotSubframes[slotIndex].clear()
      }
    }

    @JavascriptInterface
    fun ackContentMsg(extId: String, reqId: String) {
      if (reqId.isNotBlank()) {
        ackedTabMsgs["$extId:$reqId"] = true
      }
    }

    @JavascriptInterface
    fun sendToBackground(extId: String, slotIndex: Int, reqId: String, msgJson: String) {
      dispatchMessageToBackground(extId, slotIndex, reqId, msgJson)
    }

    @JavascriptInterface
    fun sendToBackgroundWithMeta(
      extId: String,
      slotIndex: Int,
      reqId: String,
      msgJson: String,
      senderUrl: String,
      frameId: Int,
    ) {
      dispatchMessageToBackground(extId, slotIndex, reqId, msgJson, senderUrl, frameId)
    }

    @JavascriptInterface
    fun replyFromContent(extId: String, reqId: String, replyJson: String) {
      ackedTabMsgs.remove("$extId:$reqId")
      resolvePageMessage(extId, -1, reqId, replyJson)
    }

    @JavascriptInterface
    fun openPortFromPage(
      extId: String,
      slotIndex: Int,
      portId: String,
      portName: String,
      senderUrl: String,
      frameId: Int,
    ) {
      portSlotMap[portId] = slotIndex
      val tabUrl = if (slotIndex in pageUrlRefs.indices) pageUrlRefs[slotIndex] else ""
      val effectiveUrl = senderUrl.ifBlank { tabUrl }
      val isActive = slotIndex == activeSlotIndex
      val js =
        "window.__userExtOpenPort && window.__userExtOpenPort(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)}, $slotIndex, ${JSONObject.quote(portName)}, ${JSONObject.quote(effectiveUrl)}, $frameId, ${JSONObject.quote(tabUrl)}, $isActive);"
      enqueueOrDispatchToWorkers(extId, js)
    }

    @JavascriptInterface
    fun postPortFromPage(extId: String, portId: String, msgJson: String) {
      val js =
        "window.__userExtPortMessage && window.__userExtPortMessage(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)}, ${JSONObject.quote(msgJson)});"
      enqueueOrDispatchToWorkers(extId, js)
    }

    @JavascriptInterface
    fun closePortFromPage(extId: String, portId: String) {
      portSlotMap.remove(portId)
      val js =
        "window.__userExtPortDisconnect && window.__userExtPortDisconnect(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)});"
      enqueueOrDispatchToWorkers(extId, js)
    }

    @JavascriptInterface
    fun takeReply(reqId: String): String? = resolvedPageReplies.remove(reqId)

    @JavascriptInterface
    fun logMsg(slotIndex: Int, extName: String, msg: String) {
      if (msg.isNotBlank()) {
        onExtensionLog?.invoke(if (slotIndex in 0..3) slotIndex else 0, "[Ext:$extName] $msg")
      }
    }
  }

  inner class UserExtBridge(private val extId: String) {
    @JavascriptInterface
    fun storageGet(keysJson: String): String = performStorageGet(extId, keysJson)

    @JavascriptInterface
    fun storageSet(objJson: String) = performStorageSet(extId, objJson)

    @JavascriptInterface
    fun storageRemove(keysJson: String) = performStorageRemove(extId, keysJson)

    @JavascriptInterface
    fun storageClear() = performStorageClear(extId)

    @JavascriptInterface
    fun storageSessionGet(keysJson: String): String = performSessionStorageGet(extId, keysJson)

    @JavascriptInterface
    fun storageSessionSet(objJson: String) = performSessionStorageSet(extId, objJson)

    @JavascriptInterface
    fun storageSessionRemove(keysJson: String) = performSessionStorageRemove(extId, keysJson)

    @JavascriptInterface
    fun storageSessionClear() = performSessionStorageClear(extId)

    @JavascriptInterface
    fun readAssetText(relPath: String): String {
      val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId } ?: return ""
      return extensionRepo.readExtensionFile(ext, relPath).orEmpty()
    }

    @JavascriptInterface
    fun getActiveSlotIndex(): Int = activeSlotIndex

    @JavascriptInterface
    fun queryTabs(): String {
      val arr = JSONArray()
      val currentActive = activeSlotIndex
      for (i in pageUrlRefs.indices) {
        val url = pageUrlRefs[i]
        arr.put(
          JSONObject().apply {
            put("id", 1000 + i)
            put("windowId", 1)
            put("index", i)
            put("active", i == currentActive)
            put("highlighted", i == currentActive)
            put("selected", i == currentActive)
            put("status", if (url.startsWith("http")) "complete" else "loading")
            put("url", url)
          }
        )
      }
      return arr.toString()
    }

    @JavascriptInterface
    fun getAllFramesJson(tabId: Int): String {
      val sIdx = if (tabId >= 1000) (tabId - 1000) % 4 else activeSlotIndex
      val safeSlot = if (sIdx in pageUrlRefs.indices) sIdx else 0
      val arr = JSONArray()
      arr.put(
        JSONObject().apply {
          put("frameId", 0)
          put("parentFrameId", -1)
          put("url", pageUrlRefs[safeSlot])
          put("errorOccurred", false)
        }
      )
      for ((fid, fUrl) in slotSubframes[safeSlot]) {
        arr.put(
          JSONObject().apply {
            put("frameId", fid)
            put("parentFrameId", 0)
            put("url", fUrl)
            put("errorOccurred", false)
          }
        )
      }
      return arr.toString()
    }

    @JavascriptInterface
    fun sendToBackground(reqId: String, msgJson: String) {
      dispatchMessageToBackground(extId, -1, reqId, msgJson)
    }

    @JavascriptInterface
    fun sendToBackgroundWithMeta(reqId: String, msgJson: String, senderUrl: String, frameId: Int) {
      dispatchMessageToBackground(extId, -1, reqId, msgJson, senderUrl, frameId)
    }

    @JavascriptInterface
    fun replyFromBackground(slotIndex: Int, reqId: String, replyJson: String) {
      onWorkerReply(extId, slotIndex, reqId, replyJson)
    }

    @JavascriptInterface
    fun sendToTab(slotIndex: Int, msgJson: String) {
      val targetWv = pageWebViewRefs.getOrNull(slotIndex)?.get() ?: return
      val js = broadcastToFramesJs("contentMsg", extId, msgJson, "", -1)
      targetWv.post { targetWv.evaluateJavascript(js, null) }
    }

    @JavascriptInterface
    fun sendToTabWithFrame(slotIndex: Int, targetFrameId: Int, reqId: String, msgJson: String) {
      val targetWv = pageWebViewRefs.getOrNull(slotIndex)?.get()
      if (targetWv == null) {
        resolvePageMessage(extId, -1, reqId, "null")
        return
      }
      val ackKey = "$extId:$reqId"
      ackedTabMsgs.remove(ackKey)
      val js = broadcastToFramesJs("contentMsg", extId, msgJson, reqId, targetFrameId)
      targetWv.post {
        targetWv.evaluateJavascript(js, null)
        if (targetFrameId < 0) {
          targetWv.postDelayed(
            {
              val isAcked = ackedTabMsgs.remove(ackKey) == true
              if (!isAcked) {
                resolvePageMessage(extId, -1, reqId, "null")
              }
            },
            450L,
          )
        }
      }
    }

    @JavascriptInterface
    fun openPortToTab(slotIndex: Int, targetFrameId: Int, portId: String, portName: String) {
      portSlotMap[portId] = slotIndex
      val targetWv = pageWebViewRefs.getOrNull(slotIndex)?.get() ?: return
      val js = broadcastToFramesJs("portOpen", extId, portId, portName, targetFrameId)
      targetWv.post { targetWv.evaluateJavascript(js, null) }
    }

    @JavascriptInterface
    fun postPortToRemote(portId: String, msgJson: String) {
      val targetSlot = portSlotMap[portId]
      if (targetSlot != null && targetSlot in pageWebViewRefs.indices) {
        val targetWv = pageWebViewRefs[targetSlot]?.get() ?: return
        val js = broadcastToFramesJs("portMsg", extId, portId, msgJson)
        targetWv.post { targetWv.evaluateJavascript(js, null) }
      } else {
        val js =
          "window.__userExtPortMessage && window.__userExtPortMessage(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)}, ${JSONObject.quote(msgJson)});"
        enqueueOrDispatchToWorkers(extId, js)
      }
    }

    @JavascriptInterface
    fun closePortFromWorker(portId: String) {
      val targetSlot = portSlotMap.remove(portId)
      if (targetSlot != null && targetSlot in pageWebViewRefs.indices) {
        val targetWv = pageWebViewRefs[targetSlot]?.get() ?: return
        val js = broadcastToFramesJs("portClose", extId, portId)
        targetWv.post { targetWv.evaluateJavascript(js, null) }
      } else {
        val js =
          "window.__userExtPortDisconnect && window.__userExtPortDisconnect(${JSONObject.quote(extId)}, ${JSONObject.quote(portId)});"
        enqueueOrDispatchToWorkers(extId, js)
      }
    }

    @JavascriptInterface
    fun executeScriptInTab(slotIndex: Int, targetFrameId: Int, mode: String, payloadJson: String) {
      val targetWv = pageWebViewRefs.getOrNull(slotIndex)?.get() ?: return
      val ext = extensionRepo.extensions.value.firstOrNull { it.id == extId } ?: return
      val isCssMode = mode == "css" || mode == "cssFiles"
      val effectiveMode = if (isCssMode) "css" else "code"
      val codeToRun =
        when (mode) {
          "files", "cssFiles" -> {
            val arr = runCatching { JSONArray(payloadJson) }.getOrNull() ?: return
            buildString {
              for (i in 0 until arr.length()) {
                val rel = arr.optString(i).trimStart('/').removePrefix("./")
                if (rel.isNotBlank()) {
                  val content = extensionRepo.readExtensionFile(ext, rel)
                  if (!content.isNullOrBlank()) {
                    append(content).append("\n")
                  }
                }
              }
            }
          }
          else -> payloadJson
        }
      if (codeToRun.isBlank()) return

      // Execute top-frame payload via native evaluateJavascript directly so strict page CSP
      // (without 'unsafe-eval', e.g. auth.meta.com) cannot block injected scripts.
      if (targetFrameId == 0 || targetFrameId < 0) {
        val mainFrameJs =
          if (effectiveMode == "css") {
            """
            (function(){
              try {
                var st = document.createElement('style');
                st.textContent = ${JSONObject.quote(codeToRun)};
                (document.head || document.documentElement).appendChild(st);
              } catch(e){}
            })();
            """.trimIndent()
          } else {
            val sanitized = codeToRun.replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")
            """
            (function(){
              try {
            $sanitized
              } catch(e){}
            })();
            """.trimIndent()
          }
        targetWv.post { targetWv.evaluateJavascript(mainFrameJs, null) }
      }

      if (targetFrameId != 0) {
        val relayFrameTarget = if (targetFrameId < 0) -2 else targetFrameId
        val js = broadcastToFramesJs("execCode", extId, codeToRun, effectiveMode, relayFrameTarget)
        targetWv.post { targetWv.evaluateJavascript(js, null) }
      }
    }

    @JavascriptInterface
    fun updateDynamicDnrRules(optsJson: String) {
      extensionRepo.updateDynamicDnrRules(extId, optsJson)
    }

    @JavascriptInterface
    fun getDynamicRules(): String = extensionRepo.getDynamicRulesJson(extId)

    @JavascriptInterface
    fun createOffscreen(url: String) {
      openOffscreenWebView(extId, url)
    }

    @JavascriptInterface
    fun closeOffscreen() {
      closeOffscreenWebView(extId)
    }

    @JavascriptInterface
    fun hasOffscreen(): Boolean = offscreenWebViews.containsKey(extId) || offscreenUrls.containsKey(extId)

    @JavascriptInterface
    fun getContextsJson(): String {
      val arr = JSONArray()
      if (bgWebViews.containsKey(extId)) {
        arr.put(
          JSONObject().apply {
            put("contextType", "BACKGROUND")
            put("documentUrl", "https://ext-$extId.local/background.html")
            put("documentOrigin", "https://ext-$extId.local")
            put("tabId", -1)
            put("frameId", -1)
            put("incognito", false)
          }
        )
      }
      val offUrl = offscreenUrls[extId]
      if (!offUrl.isNullOrBlank() && (offscreenWebViews.containsKey(extId) || offscreenReadyFlags.containsKey(extId))) {
        arr.put(
          JSONObject().apply {
            put("contextType", "OFFSCREEN_DOCUMENT")
            put("documentUrl", offUrl)
            put("documentOrigin", "https://ext-$extId.local")
            put("tabId", -1)
            put("frameId", -1)
            put("incognito", false)
          }
        )
      }
      return arr.toString()
    }

    @JavascriptInterface
    fun logMsg(msg: String) {
      val name = extensionRepo.extensions.value.firstOrNull { it.id == extId }?.name ?: extId
      if (msg.isNotBlank()) onExtensionLog?.invoke(0, "[Ext:$name] $msg")
    }

    @JavascriptInterface
    fun nativeFetch(reqId: String, url: String, method: String, headersJson: String, body: String) {
      executeNativeFetch(reqId, url, method, headersJson, body, bodyBytes = null)
    }

    @JavascriptInterface
    fun nativeFetchBinary(reqId: String, url: String, method: String, headersJson: String, bodyBase64: String) {
      val decoded = runCatching { Base64.decode(bodyBase64, Base64.DEFAULT) }.getOrElse { ByteArray(0) }
      executeNativeFetch(reqId, url, method, headersJson, "", bodyBytes = decoded)
    }

    private fun executeNativeFetch(
      reqId: String,
      url: String,
      method: String,
      headersJson: String,
      body: String,
      bodyBytes: ByteArray?,
    ) {
      scope.launch {
        val targetWv = offscreenWebViews[extId] ?: bgWebViews[extId]
        val resultJson =
          try {
            val hMap = mutableMapOf<String, String>()
            val obj = runCatching { JSONObject(headersJson) }.getOrNull()
            if (obj != null) {
              val it = obj.keys()
              while (it.hasNext()) {
                val k = it.next()
                hMap[k] = obj.optString(k)
              }
            }
            val resp = NativeHttpClient.execute(url, method, hMap, body, bodyBytes)
            val b64 = Base64.encodeToString(resp.bodyBytes, Base64.NO_WRAP)
            JSONObject()
              .apply {
                put("status", resp.status)
                put("statusText", resp.statusText)
                put("bodyText", resp.bodyText)
                put("bodyBase64", b64)
                put("contentType", resp.headers["content-type"] ?: "application/octet-stream")
                put("headers", JSONObject(resp.headers))
              }
              .toString()
          } catch (t: Throwable) {
            JSONObject().apply { put("error", t.message ?: "Fetch failed") }.toString()
          }
        val evalJs =
          "window.__userExtResolve && window.__userExtResolve(${JSONObject.quote(reqId)}, ${JSONObject.quote(resultJson)});"
        bgWebViews[extId]?.let { it.post { it.evaluateJavascript(evalJs, null) } }
        if (targetWv != null && targetWv !== bgWebViews[extId]) {
          targetWv.post { targetWv.evaluateJavascript(evalJs, null) }
        }
      }
    }
  }

  private fun parseVal(raw: String): Any {
    val t = raw.trim()
    return runCatching {
      when {
        t == "null" -> JSONObject.NULL
        t == "true" -> true
        t == "false" -> false
        t.startsWith("{") -> JSONObject(t)
        t.startsWith("[") -> JSONArray(t)
        t.startsWith("\"") && t.endsWith("\"") -> JSONObject("{\"v\":$t}").getString("v")
        t.toLongOrNull() != null -> t.toLong()
        t.toDoubleOrNull() != null -> t.toDouble()
        else -> t
      }
    }.getOrDefault(t)
  }

  private fun guessMimeType(path: String): String {
    val lower = path.lowercase(Locale.US)
    return when {
      lower.endsWith(".js") || lower.endsWith(".mjs") || lower.endsWith(".cjs") -> "application/javascript"
      lower.endsWith(".html") || lower.endsWith(".htm") -> "text/html"
      lower.endsWith(".css") -> "text/css"
      lower.endsWith(".json") || lower.endsWith(".map") -> "application/json"
      lower.endsWith(".xml") -> "application/xml"
      lower.endsWith(".wasm") -> "application/wasm"
      lower.endsWith(".onnx") || lower.endsWith(".ort") || lower.endsWith(".tflite") || lower.endsWith(".bin") || lower.endsWith(".model") -> "application/octet-stream"
      lower.endsWith(".png") -> "image/png"
      lower.endsWith(".jpg") || lower.endsWith(".jpeg") -> "image/jpeg"
      lower.endsWith(".gif") -> "image/gif"
      lower.endsWith(".svg") -> "image/svg+xml"
      lower.endsWith(".webp") -> "image/webp"
      lower.endsWith(".wav") -> "audio/wav"
      lower.endsWith(".mp3") -> "audio/mpeg"
      lower.endsWith(".ogg") -> "audio/ogg"
      lower.endsWith(".woff2") -> "font/woff2"
      lower.endsWith(".woff") -> "font/woff"
      lower.endsWith(".ttf") -> "font/ttf"
      lower.endsWith(".txt") -> "text/plain"
      else -> "application/octet-stream"
    }
  }

  internal fun buildExtensionShimJs(
    ext: InstalledExtension,
    isBackground: Boolean,
    slotIndex: Int,
  ): String {
    val extId = ext.id
    val safeSuffix = extId.replace("-", "_")
    val manifestObj =
      JSONObject().apply {
        put("manifest_version", 3)
        put("name", ext.name)
        put("version", ext.version)
        put("description", ext.description)
      }

    return """
      (function(){
        var EXT_ID = ${JSONObject.quote(extId)};
        var EXT_NAME = ${JSONObject.quote(ext.name)};
        var EXT_VER = ${JSONObject.quote(ext.version)};
        var SLOT_IDX = $slotIndex;
        if (window['__userExtShim_' + EXT_ID]) return;
        window['__userExtShim_' + EXT_ID] = true;

        var FRAME_ID = 0;
        try {
          if (window !== window.top) {
            FRAME_ID = window.__metaExtFrameId || (window.__metaExtFrameId = Math.floor(Math.random() * 900000000) + 1000);
          }
        } catch(e){
          FRAME_ID = window.__metaExtFrameId || (window.__metaExtFrameId = Math.floor(Math.random() * 900000000) + 1000);
        }

        var B = window.__UserExtBridge;
        var G = window.__UserExtGlobalBridge;

        if (G && SLOT_IDX >= 0) {
          try {
            if (FRAME_ID > 0 && typeof G.registerSubframe === 'function') {
              G.registerSubframe(SLOT_IDX, FRAME_ID, String(location.href || ''));
            }
          } catch(e){}
        }

        if (!window['__userExtErrHook_' + EXT_ID]) {
          window['__userExtErrHook_' + EXT_ID] = true;
          var reportErr = function(msg) {
            try {
              if (B && B.logMsg) B.logMsg(String(msg));
              else if (G && G.logMsg) G.logMsg(SLOT_IDX, EXT_NAME, String(msg));
            } catch(e){}
          };
          window.addEventListener('error', function(ev) {
            if (ev && ev.message) reportErr('JS error: ' + ev.message);
          });
          window.addEventListener('unhandledrejection', function(ev) {
            var reason = ev && ev.reason;
            if (reason) reportErr('Promise error: ' + (reason.message || reason));
          });
        }

        var listeners = [];
        var portListeners = [];
        var installedListeners = [];
        var storageListeners = [];
        var localStorageListeners = [];
        var sessionStorageListeners = [];
        var alarmListeners = [];
        var alarmsMap = {};
        var alarmTimers = {};
        var pendingFetch = {};
        var pendingMsgs = {};
        var activePorts = {};
        var offscreenWaiters = [];
        var seenForwardSeqs = {};
        var seq = 1;

        function createEventTarget(list) {
          return {
            addListener: function(fn) {
              if (typeof fn === 'function' && list.indexOf(fn) === -1) list.push(fn);
            },
            removeListener: function(fn) {
              var idx = list.indexOf(fn);
              if (idx >= 0) list.splice(idx, 1);
            },
            hasListener: function(fn) {
              return list.indexOf(fn) >= 0;
            },
            hasListeners: function() {
              return list.length > 0;
            }
          };
        }

        function createPortObj(portId, portName, senderObj, isWorkerSide) {
          var pMsgListeners = [];
          var pDiscListeners = [];
          var disconnected = false;
          var portObj = {
            name: portName || 'port',
            sender: senderObj,
            postMessage: function(m) {
              if (disconnected) return;
              var payload = JSON.stringify(m === undefined ? null : m);
              if (isWorkerSide && B && typeof B.postPortToRemote === 'function') {
                B.postPortToRemote(portId, payload);
              } else if (G && typeof G.postPortFromPage === 'function') {
                G.postPortFromPage(EXT_ID, portId, payload);
              } else if (B && typeof B.postPortToRemote === 'function') {
                B.postPortToRemote(portId, payload);
              }
            },
            disconnect: function() {
              if (disconnected) return;
              disconnected = true;
              delete activePorts[portId];
              if (isWorkerSide && B && typeof B.closePortFromWorker === 'function') {
                B.closePortFromWorker(portId);
              } else if (G && typeof G.closePortFromPage === 'function') {
                G.closePortFromPage(EXT_ID, portId);
              } else if (B && typeof B.closePortFromWorker === 'function') {
                B.closePortFromWorker(portId);
              }
            },
            onMessage: createEventTarget(pMsgListeners),
            onDisconnect: createEventTarget(pDiscListeners),
            __deliverMessage: function(m) {
              if (disconnected) return;
              for (var i = 0; i < pMsgListeners.length; i++) {
                try { pMsgListeners[i](m, portObj); } catch(e){}
              }
            },
            __deliverDisconnect: function() {
              if (disconnected) return;
              disconnected = true;
              delete activePorts[portId];
              for (var i = 0; i < pDiscListeners.length; i++) {
                try { pDiscListeners[i](portObj); } catch(e){}
              }
            }
          };
          activePorts[portId] = portObj;
          return portObj;
        }

        var prevOffscreenReady = window.__userExtOffscreenReady;
        window.__userExtOffscreenReady = function() {
          while (offscreenWaiters.length > 0) {
            var fn = offscreenWaiters.shift();
            try { fn(); } catch(e){}
          }
          if (typeof prevOffscreenReady === 'function') prevOffscreenReady();
        };

        var prevResolvePage = window.__userExtResolvePageMsg;
        window.__userExtResolvePageMsg = function(targetExtId, reqId, replyJson) {
          if (targetExtId === EXT_ID && pendingMsgs[reqId]) {
            var cb = pendingMsgs[reqId];
            delete pendingMsgs[reqId];
            try {
              var parsed = (replyJson === undefined || replyJson === '' || replyJson === 'null') ? undefined : JSON.parse(replyJson);
              cb(parsed);
            } catch(e){ cb(undefined); }
            return;
          }
          if (typeof prevResolvePage === 'function') prevResolvePage(targetExtId, reqId, replyJson);
        };

        var prevStorageChanged = window.__userExtNotifyStorageChanged;
        window.__userExtNotifyStorageChanged = function(targetExtId, changesJson, areaName) {
          if (targetExtId === EXT_ID) {
            try {
              var ch = JSON.parse(changesJson || '{}');
              var area = areaName || 'local';
              for (var i = 0; i < storageListeners.length; i++) {
                try { storageListeners[i](ch, area); } catch(e){}
              }
              if (area === 'session') {
                for (var j = 0; j < sessionStorageListeners.length; j++) {
                  try { sessionStorageListeners[j](ch, area); } catch(e){}
                }
              } else {
                for (var k = 0; k < localStorageListeners.length; k++) {
                  try { localStorageListeners[k](ch, area); } catch(e){}
                }
              }
            } catch(e){}
          }
          if (typeof prevStorageChanged === 'function') prevStorageChanged(targetExtId, changesJson, areaName);
        };

        function handleContentMsg(msgJson, reqId, targetFrameId) {
          if (typeof targetFrameId === 'number' && targetFrameId >= 0 && targetFrameId !== FRAME_ID) {
            return;
          }
          var msg;
          try { msg = JSON.parse(msgJson || '{}'); } catch(e){ msg = {}; }
          var hasReq = Boolean(reqId);
          var replied = false;
          var sendResponse = function(reply) {
            if (replied) return;
            replied = true;
            if (hasReq && G && typeof G.replyFromContent === 'function') {
              var out = reply === undefined ? 'null' : JSON.stringify(reply);
              G.replyFromContent(EXT_ID, String(reqId), out);
            }
          };
          var anyCallbackAsync = false;
          var promises = [];
          var senderOrigin = 'https://ext-' + EXT_ID + '.local';
          for (var i = 0; i < listeners.length; i++) {
            try {
              var r = listeners[i](msg, { id: EXT_ID, origin: senderOrigin }, sendResponse);
              if (r === true) {
                anyCallbackAsync = true;
              } else if (r && typeof r.then === 'function') {
                promises.push(Promise.resolve(r).then(function(val){
                  if (val !== undefined && !replied) sendResponse(val);
                }, function(){}));
              }
            } catch(e){}
          }
          if (hasReq && !replied && (anyCallbackAsync || promises.length > 0)) {
            if (G && typeof G.ackContentMsg === 'function') {
              try { G.ackContentMsg(EXT_ID, String(reqId)); } catch(e){}
            }
          }
          if (hasReq && !anyCallbackAsync && !replied && typeof targetFrameId === 'number' && targetFrameId === FRAME_ID) {
            if (promises.length > 0) {
              Promise.all(promises).then(function(){
                if (!replied) sendResponse(undefined);
              });
            } else {
              sendResponse(undefined);
            }
          } else if (hasReq && !anyCallbackAsync && promises.length > 0) {
            Promise.all(promises).then(function(){
              if (!replied && typeof targetFrameId === 'number' && targetFrameId === FRAME_ID) {
                sendResponse(undefined);
              }
            });
          }
        }

        var prevDispatchContent = window.__userExtDispatchToContent;
        window.__userExtDispatchToContent = function(targetExtId, msgJson, reqId, targetFrameId) {
          if (targetExtId === EXT_ID) {
            handleContentMsg(msgJson, reqId, targetFrameId);
          }
          if (typeof prevDispatchContent === 'function') prevDispatchContent(targetExtId, msgJson, reqId, targetFrameId);
        };

        var prevOpenPort = window.__userExtOpenPort;
        window.__userExtOpenPort = function(targetExtId, portId, fromSlot, portName, senderUrl, frameId, tabUrl, isTabActive) {
          if (targetExtId === EXT_ID) {
            var sIdx = Number(fromSlot);
            var sOrigin = '';
            var effectiveUrl = senderUrl || tabUrl || '';
            try { if (effectiveUrl && effectiveUrl.indexOf('http') === 0) sOrigin = new URL(effectiveUrl).origin; } catch(e){}
            var senderObj = {
              id: EXT_ID,
              url: effectiveUrl,
              origin: sOrigin,
              frameId: typeof frameId === 'number' ? frameId : 0
            };
            if (sIdx >= 0) {
              senderObj.tab = {
                id: sIdx + 1000,
                windowId: 1,
                index: sIdx,
                active: typeof isTabActive === 'boolean' ? isTabActive : true,
                url: tabUrl || effectiveUrl
              };
            }
            var p = createPortObj(portId, portName, senderObj, true);
            for (var i = 0; i < portListeners.length; i++) {
              try { portListeners[i](p); } catch(e){}
            }
          }
          if (typeof prevOpenPort === 'function') prevOpenPort(targetExtId, portId, fromSlot, portName, senderUrl, frameId, tabUrl, isTabActive);
        };

        var prevOpenContentPort = window.__userExtOpenContentPort;
        window.__userExtOpenContentPort = function(targetExtId, portId, portName, targetFrameId) {
          if (targetExtId === EXT_ID) {
            if (typeof targetFrameId !== 'number' || targetFrameId < 0 || targetFrameId === FRAME_ID) {
              var p = createPortObj(portId, portName, { id: EXT_ID, origin: 'https://ext-' + EXT_ID + '.local' }, false);
              for (var i = 0; i < portListeners.length; i++) {
                try { portListeners[i](p); } catch(e){}
              }
            }
          }
          if (typeof prevOpenContentPort === 'function') prevOpenContentPort(targetExtId, portId, portName, targetFrameId);
        };

        var prevPortMsg = window.__userExtPortMessage;
        window.__userExtPortMessage = function(targetExtId, portId, msgJson) {
          if (targetExtId === EXT_ID && activePorts[portId]) {
            try {
              var parsed = JSON.parse(msgJson || 'null');
              activePorts[portId].__deliverMessage(parsed);
            } catch(e){}
          }
          if (typeof prevPortMsg === 'function') prevPortMsg(targetExtId, portId, msgJson);
        };

        var prevPortDisc = window.__userExtPortDisconnect;
        window.__userExtPortDisconnect = function(targetExtId, portId) {
          if (targetExtId === EXT_ID && activePorts[portId]) {
            activePorts[portId].__deliverDisconnect();
          }
          if (typeof prevPortDisc === 'function') prevPortDisc(targetExtId, portId);
        };

        var prevExecInFrame = window.__userExtExecInFrame;
        window.__userExtExecInFrame = function(targetExtId, payload, mode, targetFrameId) {
          if (targetExtId === EXT_ID) {
            var matchesTarget =
              typeof targetFrameId !== 'number' ||
              targetFrameId === -1 ||
              (targetFrameId === -2 && FRAME_ID > 0) ||
              targetFrameId === FRAME_ID;
            if (matchesTarget) {
              try {
                if (mode === 'css') {
                  var st = document.createElement('style');
                  st.textContent = payload;
                  (document.head || document.documentElement).appendChild(st);
                } else {
                  (0, eval)(payload);
                }
              } catch(e){}
            }
          }
          if (typeof prevExecInFrame === 'function') prevExecInFrame(targetExtId, payload, mode, targetFrameId);
        };

        if (!window['__metaExtMsgRelay_' + EXT_ID]) {
          window['__metaExtMsgRelay_' + EXT_ID] = true;
          window.addEventListener('message', function(ev) {
            var d = ev && ev.data;
            if (!d || !d.__metaExtForward || d.extId !== EXT_ID) return;
            if (d.seq) {
              var seqKey = d.__metaExtForward + ':' + d.seq;
              if (seenForwardSeqs[seqKey]) return;
              seenForwardSeqs[seqKey] = true;
              setTimeout(function(){ delete seenForwardSeqs[seqKey]; }, 15000);
            }
            if (d.__metaExtForward === 'resolve' && pendingMsgs[d.a]) {
              var cb = pendingMsgs[d.a];
              delete pendingMsgs[d.a];
              try {
                var parsed = (d.b === undefined || d.b === '' || d.b === 'null') ? undefined : JSON.parse(d.b);
                cb(parsed);
              } catch(e){ cb(undefined); }
            } else if (d.__metaExtForward === 'storage') {
              if (window.__userExtNotifyStorageChanged) {
                window.__userExtNotifyStorageChanged(EXT_ID, d.a, d.b || 'local');
              }
            } else if (d.__metaExtForward === 'contentMsg') {
              handleContentMsg(d.a, d.b, d.c);
            } else if (d.__metaExtForward === 'portOpen') {
              if (window.__userExtOpenContentPort) window.__userExtOpenContentPort(EXT_ID, d.a, d.b, d.c);
            } else if (d.__metaExtForward === 'portMsg') {
              if (window.__userExtPortMessage) window.__userExtPortMessage(EXT_ID, d.a, d.b);
            } else if (d.__metaExtForward === 'portClose') {
              if (window.__userExtPortDisconnect) window.__userExtPortDisconnect(EXT_ID, d.a);
            } else if (d.__metaExtForward === 'execCode') {
              if (window.__userExtExecInFrame) window.__userExtExecInFrame(EXT_ID, d.a, d.b, d.c);
            }
            for (var k = 0; k < window.frames.length; k++) {
              try { window.frames[k].postMessage(d, '*'); } catch(e){}
            }
          });
        }

        window.__userExtResolve = function(id, json) {
          var cb = pendingFetch[id];
          if (!cb) return;
          delete pendingFetch[id];
          var d = JSON.parse(json);
          if (d.error) cb.reject(new Error(d.error));
          else cb.resolve(d);
        };

        window.__userExtDispatch = function(reqId, fromSlot, msgJson, retryAttempt, senderUrl, frameId, tabUrl) {
          var msg = JSON.parse(msgJson || "{}");
          var attempt = Number(retryAttempt) || 0;
          var replied = false;
          var sendResponse = function(reply) {
            if (replied) return;
            replied = true;
            if (B && typeof B.replyFromBackground === 'function') {
              var outJson = reply === undefined ? 'null' : JSON.stringify(reply);
              B.replyFromBackground(Number(fromSlot), String(reqId), outJson);
            }
          };
          if (listeners.length === 0 && attempt < 8) {
            var delays = [100, 200, 300, 500, 700, 1000, 1200, 1500];
            setTimeout(function() {
              window.__userExtDispatch(reqId, fromSlot, msgJson, attempt + 1, senderUrl, frameId, tabUrl);
            }, delays[attempt] || 500);
            return;
          }
          var sIdx = Number(fromSlot);
          var effectiveUrl = senderUrl || tabUrl || '';
          var sOrigin = '';
          try { if (effectiveUrl && (effectiveUrl.indexOf('http') === 0 || effectiveUrl.indexOf('https://ext-') === 0)) sOrigin = new URL(effectiveUrl).origin; } catch(e){}
          var senderObj = {
            id: EXT_ID,
            url: effectiveUrl,
            origin: sOrigin,
            frameId: typeof frameId === 'number' ? frameId : 0
          };
          if (sIdx >= 0) {
            var activeSlot = (B && typeof B.getActiveSlotIndex === 'function') ? Number(B.getActiveSlotIndex()) : 0;
            senderObj.tab = {
              id: sIdx + 1000,
              windowId: 1,
              index: sIdx,
              active: sIdx === activeSlot,
              url: tabUrl || effectiveUrl
            };
          }
          var anyCallbackAsync = false;
          var promises = [];
          for (var i = 0; i < listeners.length; i++) {
            try {
              var r = listeners[i](msg, senderObj, sendResponse);
              if (r === true) {
                anyCallbackAsync = true;
              } else if (r && typeof r.then === 'function') {
                promises.push(Promise.resolve(r).then(function(val){
                  if (val !== undefined && !replied) sendResponse(val);
                }, function(){}));
              }
            } catch(e){
              if (B && B.logMsg) B.logMsg('onMessage err: ' + (e && e.message || e));
            }
          }
          if (!anyCallbackAsync && promises.length > 0) {
            Promise.all(promises).then(function(){
              if (!replied) {
                replied = true;
                if (B && B.replyFromBackground) B.replyFromBackground(Number(fromSlot), String(reqId), '__NO_HANDLER__');
              }
            });
          } else if (!anyCallbackAsync && promises.length === 0 && !replied) {
            replied = true;
            if (B && B.replyFromBackground) {
              B.replyFromBackground(Number(fromSlot), String(reqId), '__NO_HANDLER__');
            }
          }
        };

        if (${if (isBackground) "true" else "false"} && typeof window.importScripts !== 'function') {
          window.importScripts = function() {
            for (var i = 0; i < arguments.length; i++) {
              var p = String(arguments[i] || '');
              var u = p.indexOf('://') >= 0 ? p : ('https://ext-' + EXT_ID + '.local/' + p.replace(/^(?:\.\/|\/)+/, ''));
              var xhr = new XMLHttpRequest();
              xhr.open('GET', u, false);
              xhr.send(null);
              if (xhr.status >= 200 && xhr.status < 400 && xhr.responseText) {
                (0, eval)(xhr.responseText);
              }
            }
          };
        }

        if (typeof window.Worker === 'function' && location.origin !== ('https://ext-' + EXT_ID + '.local')) {
          var OrigWorker = window.Worker;
          window.Worker = function(scriptURL, options) {
            var u = typeof scriptURL === 'string' ? scriptURL : ((scriptURL && scriptURL.href) || String(scriptURL || ''));
            var extPrefix = 'https://ext-' + EXT_ID + '.local/';
            if (u.indexOf(extPrefix) === 0) {
              try {
                var xhr = new XMLHttpRequest();
                xhr.open('GET', u, false);
                xhr.send(null);
                if (xhr.status >= 200 && xhr.status < 400 && xhr.responseText) {
                  var baseDir = u.substring(0, u.lastIndexOf('/') + 1);
                  var code = xhr.responseText;
                  var isMod = options && options.type === 'module';
                  code = code.replace(/\bimport\s*\.\s*meta\s*\.\s*url\b/g, JSON.stringify(u));
                  if (isMod) {
                    code = code.replace(/(\bfrom\s*)(['"])((?:\.\.?\/|\/)[^'"]+)\2/g, function(m, p1, q, rel) {
                      try { return p1 + q + new URL(rel, rel.charAt(0) === '/' ? extPrefix : baseDir).href + q; } catch(e){ return m; }
                    });
                    code = code.replace(/(\bimport\s*\(\s*)(['"])((?:\.\.?\/|\/)[^'"]+)\2(\s*\))/g, function(m, p1, q, rel, p4) {
                      try { return p1 + q + new URL(rel, rel.charAt(0) === '/' ? extPrefix : baseDir).href + q + p4; } catch(e){ return m; }
                    });
                    code = code.replace(/(\bimport\s+)(['"])((?:\.\.?\/|\/)[^'"]+)\2/g, function(m, p1, q, rel) {
                      try { return p1 + q + new URL(rel, rel.charAt(0) === '/' ? extPrefix : baseDir).href + q; } catch(e){ return m; }
                    });
                  }
                  var prelude = '(function(){\n'
                    + 'var __extUrl = ' + JSON.stringify(u) + ';\n'
                    + 'var __extId = ' + JSON.stringify(EXT_ID) + ';\n'
                    + 'function __resUrl(p){\n'
                    + '  if (typeof p !== "string") return p;\n'
                    + '  if (/^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(p) || p.indexOf("//") === 0) return p;\n'
                    + '  try { return new URL(p, __extUrl).href; } catch(e){ return p; }\n'
                    + '}\n'
                    + 'if (typeof self.chrome === "undefined") self.chrome = {};\n'
                    + 'if (!self.chrome.runtime) self.chrome.runtime = { id: __extId, getURL: function(p){ return "https://ext-" + __extId + ".local/" + String(p || "").replace(/^(?:\\.\\/|\\/)+/, ""); } };\n'
                    + 'if (typeof self.importScripts === "function") {\n'
                    + '  var _origIS = self.importScripts;\n'
                    + '  self.importScripts = function() {\n'
                    + '    var urls = [];\n'
                    + '    for (var i = 0; i < arguments.length; i++) urls.push(__resUrl(String(arguments[i] || "")));\n'
                    + '    try { return _origIS.apply(self, urls); } catch(err) {\n'
                    + '      for (var j = 0; j < urls.length; j++) {\n'
                    + '        var x = new XMLHttpRequest(); x.open("GET", urls[j], false); x.send(null);\n'
                    + '        if (x.status >= 200 && x.status < 400 && x.responseText) (0, eval)(x.responseText);\n'
                    + '      }\n'
                    + '    }\n'
                    + '  };\n'
                    + '}\n'
                    + 'if (typeof self.fetch === "function") {\n'
                    + '  var _origF = self.fetch;\n'
                    + '  self.fetch = function(input, init) {\n'
                    + '    if (typeof input === "string") input = __resUrl(input);\n'
                    + '    else if (typeof URL !== "undefined" && input instanceof URL) input = __resUrl(input.href);\n'
                    + '    return _origF.call(self, input, init);\n'
                    + '  };\n'
                    + '}\n'
                    + 'if (typeof self.XMLHttpRequest === "function") {\n'
                    + '  var _origOpen = self.XMLHttpRequest.prototype.open;\n'
                    + '  self.XMLHttpRequest.prototype.open = function(m, reqUrl) {\n'
                    + '    var args = Array.prototype.slice.call(arguments);\n'
                    + '    if (typeof reqUrl === "string") args[1] = __resUrl(reqUrl);\n'
                    + '    return _origOpen.apply(this, args);\n'
                    + '  };\n'
                    + '}\n'
                    + '})();\n';
                  var blobUrl = URL.createObjectURL(new Blob([prelude + code], { type: 'application/javascript' }));
                  return new OrigWorker(blobUrl, options);
                }
              } catch(e){}
            }
            return new OrigWorker(scriptURL, options);
          };
          window.Worker.prototype = OrigWorker.prototype;
        }

        if (${if (isBackground) "true" else "false"} && B) {
          self.clients = self.clients || {
            matchAll: function(){ return Promise.resolve([]); },
            claim: function(){ return Promise.resolve(); }
          };
          self.skipWaiting = self.skipWaiting || function(){ return Promise.resolve(); };

          var extractHeadersObj = function(hdrs) {
            var out = {};
            if (!hdrs) return out;
            try {
              if (typeof Headers !== 'undefined' && hdrs instanceof Headers) {
                hdrs.forEach(function(v, k){ out[k] = v; });
              } else if (Array.isArray(hdrs)) {
                for (var i = 0; i < hdrs.length; i++) {
                  if (hdrs[i] && hdrs[i].length >= 2) out[hdrs[i][0]] = hdrs[i][1];
                }
              } else if (typeof hdrs === 'object') {
                var ks = Object.keys(hdrs);
                for (var j = 0; j < ks.length; j++) out[ks[j]] = hdrs[ks[j]];
              }
            } catch(e){}
            return out;
          };

          var bytesToB64 = function(bytes) {
            var bin = '';
            var chunk = 8192;
            for (var i = 0; i < bytes.length; i += chunk) {
              bin += String.fromCharCode.apply(null, bytes.subarray(i, Math.min(i + chunk, bytes.length)));
            }
            return btoa(bin);
          };

          var origFetch = window.fetch;
          window.fetch = function(url, init) {
            var isReq = (typeof Request !== 'undefined' && url instanceof Request);
            var u = typeof url === 'string' ? url : (url && (url.url || url.href)) || '';
            if (!u || u.indexOf('http') !== 0 || u.indexOf('https://ext-' + EXT_ID + '.local/') === 0) {
              return origFetch(url, init);
            }
            return new Promise(function(res, rej) {
              var id = 'uf_${safeSuffix}_' + (seq++);
              pendingFetch[id] = {
                resolve: function(r) {
                  var toBytes = function() {
                    var bin = atob(r.bodyBase64 || '');
                    var arr = new Uint8Array(bin.length);
                    for (var i = 0; i < bin.length; i++) arr[i] = bin.charCodeAt(i);
                    return arr;
                  };
                  var respHeaders = r.headers || {};
                  var hdrWrapper = {
                    get: function(name){
                      var k = String(name || '').toLowerCase();
                      return (k in respHeaders) ? respHeaders[k] : null;
                    },
                    has: function(name){ return String(name || '').toLowerCase() in respHeaders; },
                    forEach: function(fn, thisArg){
                      Object.keys(respHeaders).forEach(function(k){ fn.call(thisArg, respHeaders[k], k, hdrWrapper); });
                    },
                    entries: function(){
                      return Object.keys(respHeaders).map(function(k){ return [k, respHeaders[k]]; })[Symbol.iterator]();
                    },
                    keys: function(){ return Object.keys(respHeaders)[Symbol.iterator](); },
                    values: function(){
                      return Object.keys(respHeaders).map(function(k){ return respHeaders[k]; })[Symbol.iterator]();
                    }
                  };
                  var makeResponse = function() {
                    return {
                      ok: r.status >= 200 && r.status < 300,
                      status: r.status,
                      statusText: r.statusText || '',
                      url: u,
                      type: 'cors',
                      redirected: false,
                      bodyUsed: false,
                      headers: hdrWrapper,
                      clone: makeResponse,
                      text: function(){
                        if (r.bodyText) return Promise.resolve(r.bodyText);
                        try { return Promise.resolve(new TextDecoder('utf-8').decode(toBytes())); } catch(e){ return Promise.resolve(''); }
                      },
                      json: function(){
                        var txt = r.bodyText || new TextDecoder('utf-8').decode(toBytes());
                        return Promise.resolve(JSON.parse(txt));
                      },
                      arrayBuffer: function(){ return Promise.resolve(toBytes().buffer); },
                      blob: function(){ return Promise.resolve(new Blob([toBytes()], { type: r.contentType || 'application/octet-stream' })); }
                    };
                  };
                  res(makeResponse());
                },
                reject: rej
              };

              var method = (init && init.method) || (isReq && url.method) || 'GET';
              var hdrObj = extractHeadersObj((init && init.headers) || (isReq && url.headers));
              var rawBody = (init && init.body !== undefined) ? init.body : undefined;
              var dispatchReq = function(bodyText, binaryB64) {
                if (binaryB64 !== null && typeof B.nativeFetchBinary === 'function') {
                  B.nativeFetchBinary(id, u, method, JSON.stringify(hdrObj), binaryB64);
                } else {
                  B.nativeFetch(id, u, method, JSON.stringify(hdrObj), bodyText);
                }
              };

              if (rawBody === undefined || rawBody === null) {
                if (isReq && method !== 'GET' && method !== 'HEAD' && typeof url.clone === 'function') {
                  url.clone().arrayBuffer().then(function(buf){
                    var u8 = new Uint8Array(buf);
                    if (u8.length > 0) dispatchReq('', bytesToB64(u8));
                    else dispatchReq('', null);
                  }, function(){ dispatchReq('', null); });
                  return;
                }
                dispatchReq('', null);
              } else if (typeof rawBody === 'string') {
                dispatchReq(rawBody, null);
              } else if (typeof URLSearchParams !== 'undefined' && rawBody instanceof URLSearchParams) {
                if (!hdrObj['Content-Type'] && !hdrObj['content-type']) {
                  hdrObj['Content-Type'] = 'application/x-www-form-urlencoded;charset=UTF-8';
                }
                dispatchReq(rawBody.toString(), null);
              } else if (typeof FormData !== 'undefined' && rawBody instanceof FormData) {
                (function(fd) {
                  var boundary = '----MetaExtFormBoundary' + Math.random().toString(36).slice(2) + Date.now().toString(36);
                  var enc = new TextEncoder();
                  var entries = [];
                  fd.forEach(function(val, key) { entries.push([key, val]); });
                  Promise.all(entries.map(function(pair) {
                    var k = String(pair[0]).replace(/[\r\n"]/g, '_');
                    var v = pair[1];
                    if (typeof Blob !== 'undefined' && v instanceof Blob) {
                      var fname = String((v.name || 'blob')).replace(/[\r\n"]/g, '_');
                      var ctype = v.type || 'application/octet-stream';
                      var head = '--' + boundary + '\r\nContent-Disposition: form-data; name="' + k + '"; filename="' + fname + '"\r\nContent-Type: ' + ctype + '\r\n\r\n';
                      return v.arrayBuffer().then(function(ab) {
                        return { head: enc.encode(head), body: new Uint8Array(ab), tail: enc.encode('\r\n') };
                      });
                    } else {
                      var headStr = '--' + boundary + '\r\nContent-Disposition: form-data; name="' + k + '"\r\n\r\n' + String(v) + '\r\n';
                      return Promise.resolve({ head: enc.encode(headStr), body: new Uint8Array(0), tail: new Uint8Array(0) });
                    }
                  })).then(function(parts) {
                    var endBytes = enc.encode('--' + boundary + '--\r\n');
                    var total = endBytes.length;
                    for (var pi = 0; pi < parts.length; pi++) {
                      total += parts[pi].head.length + parts[pi].body.length + parts[pi].tail.length;
                    }
                    var out = new Uint8Array(total);
                    var offset = 0;
                    for (var pj = 0; pj < parts.length; pj++) {
                      out.set(parts[pj].head, offset); offset += parts[pj].head.length;
                      if (parts[pj].body.length > 0) { out.set(parts[pj].body, offset); offset += parts[pj].body.length; }
                      if (parts[pj].tail.length > 0) { out.set(parts[pj].tail, offset); offset += parts[pj].tail.length; }
                    }
                    out.set(endBytes, offset);
                    delete hdrObj['content-type'];
                    hdrObj['Content-Type'] = 'multipart/form-data; boundary=' + boundary;
                    dispatchReq('', bytesToB64(out));
                  }, function() { dispatchReq('', null); });
                })(rawBody);
              } else if (typeof ArrayBuffer !== 'undefined' && (rawBody instanceof ArrayBuffer || ArrayBuffer.isView(rawBody))) {
                var viewBytes = rawBody instanceof ArrayBuffer ? new Uint8Array(rawBody) : new Uint8Array(rawBody.buffer, rawBody.byteOffset, rawBody.byteLength);
                dispatchReq('', bytesToB64(viewBytes));
              } else if (typeof Blob !== 'undefined' && rawBody instanceof Blob && typeof rawBody.arrayBuffer === 'function') {
                rawBody.arrayBuffer().then(function(buf){
                  dispatchReq('', bytesToB64(new Uint8Array(buf)));
                }, function(){ dispatchReq('', null); });
              } else {
                dispatchReq(String(rawBody), null);
              }
            });
          };
        }

        function doStorageGet(keys, cb) {
          var r = {};
          try {
            var kArg = keys == null ? 'null' : JSON.stringify(typeof keys === 'string' ? [keys] : keys);
            var raw = B ? B.storageGet(kArg) : (G ? G.storageGet(EXT_ID, kArg) : '{}');
            r = JSON.parse(raw || '{}');
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(r); }, 0);
          return Promise.resolve(r);
        }

        function doStorageSet(obj, cb) {
          try {
            var payload = JSON.stringify(obj || {});
            if (B) B.storageSet(payload);
            else if (G) G.storageSet(EXT_ID, payload);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        function doStorageRemove(keys, cb) {
          try {
            var arr = JSON.stringify(Array.isArray(keys) ? keys : [keys]);
            if (B) B.storageRemove(arr);
            else if (G) G.storageRemove(EXT_ID, arr);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        function doStorageClear(cb) {
          try {
            if (B && typeof B.storageClear === 'function') B.storageClear();
            else if (G && typeof G.storageClear === 'function') G.storageClear(EXT_ID);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        function doSessionGet(keys, cb) {
          var r = {};
          try {
            var kArg = keys == null ? 'null' : JSON.stringify(typeof keys === 'string' ? [keys] : keys);
            var raw = (B && B.storageSessionGet) ? B.storageSessionGet(kArg) : ((G && G.storageSessionGet) ? G.storageSessionGet(EXT_ID, kArg) : '{}');
            r = JSON.parse(raw || '{}');
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(r); }, 0);
          return Promise.resolve(r);
        }

        function doSessionSet(obj, cb) {
          try {
            var payload = JSON.stringify(obj || {});
            if (B && B.storageSessionSet) B.storageSessionSet(payload);
            else if (G && G.storageSessionSet) G.storageSessionSet(EXT_ID, payload);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        function doSessionRemove(keys, cb) {
          try {
            var arr = JSON.stringify(Array.isArray(keys) ? keys : [keys]);
            if (B && B.storageSessionRemove) B.storageSessionRemove(arr);
            else if (G && G.storageSessionRemove) G.storageSessionRemove(EXT_ID, arr);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        function doSessionClear(cb) {
          try {
            if (B && B.storageSessionClear) B.storageSessionClear();
            else if (G && G.storageSessionClear) G.storageSessionClear(EXT_ID);
          } catch(e){}
          if (typeof cb === 'function') setTimeout(function(){ cb(); }, 0);
          return Promise.resolve();
        }

        function makeGetBytesInUse(getter) {
          return function(keysOrCb, maybeCb) {
            var keys = typeof keysOrCb === 'function' ? null : keysOrCb;
            var cb = typeof keysOrCb === 'function' ? keysOrCb : maybeCb;
            return getter(keys).then(function(res) {
              var bytes = JSON.stringify(res || {}).length;
              if (typeof cb === 'function') cb(bytes);
              return bytes;
            });
          };
        }

        var storageArea = {
          QUOTA_BYTES: 10485760,
          get: doStorageGet,
          set: doStorageSet,
          remove: doStorageRemove,
          clear: doStorageClear,
          getBytesInUse: makeGetBytesInUse(doStorageGet),
          onChanged: createEventTarget(localStorageListeners)
        };

        var sessionArea = {
          QUOTA_BYTES: 10485760,
          get: doSessionGet,
          set: doSessionSet,
          remove: doSessionRemove,
          clear: doSessionClear,
          getBytesInUse: makeGetBytesInUse(doSessionGet),
          setAccessLevel: function(o, cb){ if (typeof cb === 'function') cb(); return Promise.resolve(); },
          onChanged: createEventTarget(sessionStorageListeners)
        };

        function sendMsgImpl(a, b, c, d) {
          var msg = a;
          var cb;
          if (typeof a === 'string' && arguments.length >= 2 && typeof b !== 'function') {
            msg = b;
            cb = typeof c === 'function' ? c : (typeof d === 'function' ? d : undefined);
          } else {
            cb = typeof b === 'function' ? b : (typeof c === 'function' ? c : undefined);
          }
          var reqId = 'm_${safeSuffix}_' + (seq++);
          return new Promise(function(resolve) {
            var done = false;
            var pollTimer = null;
            var msgTimer = null;
            var finish = function(val) {
              if (done) return;
              done = true;
              if (pollTimer !== null) {
                clearInterval(pollTimer);
                pollTimer = null;
              }
              if (msgTimer !== null) {
                clearTimeout(msgTimer);
                msgTimer = null;
              }
              if (window.chrome && window.chrome.runtime) {
                window.chrome.runtime.lastError = null;
              }
              resolve(val);
              if (typeof cb === 'function') {
                try { cb(val); } catch(e){}
              }
            };
            pendingMsgs[reqId] = finish;
            if (G && typeof G.takeReply === 'function') {
              pollTimer = setInterval(function() {
                if (done) {
                  clearInterval(pollTimer);
                  pollTimer = null;
                  return;
                }
                try {
                  var rep = G.takeReply(reqId);
                  if (rep !== null && rep !== undefined) {
                    window.__userExtResolvePageMsg(EXT_ID, reqId, String(rep));
                  }
                } catch(e){}
              }, 40);
            }
            msgTimer = setTimeout(function(){
              if (pendingMsgs[reqId]) {
                delete pendingMsgs[reqId];
                finish(undefined);
              }
            }, 45000);

            var payloadJson = JSON.stringify(msg === undefined ? {} : msg);
            if (G && typeof G.sendToBackgroundWithMeta === 'function') {
              G.sendToBackgroundWithMeta(EXT_ID, SLOT_IDX, reqId, payloadJson, String(location.href || ''), FRAME_ID);
            } else if (G && typeof G.sendToBackground === 'function') {
              G.sendToBackground(EXT_ID, SLOT_IDX, reqId, payloadJson);
            } else if (B && typeof B.sendToBackgroundWithMeta === 'function') {
              B.sendToBackgroundWithMeta(reqId, payloadJson, String(location.href || ''), FRAME_ID);
            } else if (B && typeof B.sendToBackground === 'function') {
              B.sendToBackground(reqId, payloadJson);
            } else {
              finish(undefined);
            }
          });
        }

        function noopEvent() {
          return { addListener: function(){}, removeListener: function(){}, hasListener: function(){ return false; }, hasListeners: function(){ return false; } };
        }

        function matchPatternUrl(pattern, targetUrl) {
          if (!pattern || pattern === '<all_urls>' || pattern === '*') return true;
          try {
            var sep = pattern.indexOf('://');
            if (sep <= 0) return targetUrl.indexOf(pattern) >= 0;
            var scheme = pattern.substring(0, sep);
            var rest = pattern.substring(sep + 3);
            var slash = rest.indexOf('/');
            var host = slash >= 0 ? rest.substring(0, slash) : rest;
            var path = slash >= 0 ? rest.substring(slash) : '/*';
            var esc = function(s){ return s.replace(/[.*+?^${'$'}()|[\]\\]/g, '\\$&'); };
            var schemeRe = scheme === '*' ? 'https?' : esc(scheme);
            var hostRe = host === '*' ? '[^/]+' : (host.indexOf('*.') === 0 ? '(?:[^/]+\\.)?' + esc(host.substring(2)) : esc(host));
            var pathRe = '';
            for (var i = 0; i < path.length; i++) {
              pathRe += path.charAt(i) === '*' ? '.*' : esc(path.charAt(i));
            }
            return new RegExp('^' + schemeRe + '://' + hostRe + pathRe + '$', 'i').test(targetUrl);
          } catch(e) {
            return true;
          }
        }

        function resolveSlotFromTabId(tabId) {
          var num = Number(tabId);
          if (num >= 1000) return (num - 1000) % 4;
          return (B && typeof B.getActiveSlotIndex === 'function') ? Number(B.getActiveSlotIndex()) : 0;
        }

        window.chrome = window.chrome || {};
        if (!window.chrome.runtime || !window.chrome.runtime.__isMetaExtShim) {
          window.chrome.runtime = {
            __isMetaExtShim: true,
            id: EXT_ID,
            lastError: null,
            ContextType: { TAB: 'TAB', POPUP: 'POPUP', BACKGROUND: 'BACKGROUND', OFFSCREEN_DOCUMENT: 'OFFSCREEN_DOCUMENT', SIDE_PANEL: 'SIDE_PANEL' },
            getURL: function(p) { return 'https://ext-' + EXT_ID + '.local/' + String(p || '').replace(/^(?:\.\/|\/)+/, ''); },
            getManifest: function() { return ${manifestObj.toString()}; },
            getPlatformInfo: function(cb){
              var info = { os: 'android', arch: 'arm', nacl_arch: 'arm' };
              if (typeof cb === 'function') cb(info);
              return Promise.resolve(info);
            },
            openOptionsPage: function(cb){
              if (typeof cb === 'function') cb();
              return Promise.resolve();
            },
            setUninstallURL: function(u, cb){
              if (typeof cb === 'function') cb();
              return Promise.resolve();
            },
            getContexts: function(filterOrCb, maybeCb){
              var filter = (typeof filterOrCb === 'object' && filterOrCb !== null) ? filterOrCb : {};
              var cb = typeof filterOrCb === 'function' ? filterOrCb : (typeof maybeCb === 'function' ? maybeCb : null);
              var arr = [];
              try {
                if (B && typeof B.getContextsJson === 'function') {
                  var raw = JSON.parse(B.getContextsJson() || '[]');
                  if (Array.isArray(raw)) arr = raw;
                }
              } catch(e){}
              var filtered = arr.filter(function(ctx){
                if (Array.isArray(filter.contextTypes) && filter.contextTypes.length > 0 && filter.contextTypes.indexOf(ctx.contextType) === -1) return false;
                if (Array.isArray(filter.documentUrls) && filter.documentUrls.length > 0 && filter.documentUrls.indexOf(ctx.documentUrl) === -1) return false;
                if (Array.isArray(filter.documentOrigins) && filter.documentOrigins.length > 0 && filter.documentOrigins.indexOf(ctx.documentOrigin) === -1) return false;
                if (Array.isArray(filter.tabIds) && filter.tabIds.length > 0 && filter.tabIds.indexOf(ctx.tabId) === -1) return false;
                return true;
              });
              if (typeof cb === 'function') cb(filtered);
              return Promise.resolve(filtered);
            },
            onMessage: createEventTarget(listeners),
            onMessageExternal: noopEvent(),
            onConnect: createEventTarget(portListeners),
            onConnectExternal: noopEvent(),
            onInstalled: {
              addListener: function(fn) {
                if (typeof fn === 'function') {
                  installedListeners.push(fn);
                  if (${if (isBackground) "true" else "false"}) {
                    setTimeout(function(){
                      try {
                        doStorageGet(null, function(st){
                          var keys = st ? Object.keys(st) : [];
                          var hasOtherKeys = keys.some(function(k){ return k !== '__extInstalledVer'; });
                          if (!st || st.__extInstalledVer !== EXT_VER || !hasOtherKeys) {
                            Promise.resolve(fn({ reason: 'install' })).then(function(){
                              doStorageSet({ __extInstalledVer: EXT_VER });
                            }, function(){});
                          }
                        });
                      } catch(e){}
                    }, 15);
                  }
                }
              },
              removeListener: function(fn){
                var idx = installedListeners.indexOf(fn);
                if (idx >= 0) installedListeners.splice(idx, 1);
              },
              hasListener: function(fn){ return installedListeners.indexOf(fn) >= 0; },
              hasListeners: function(){ return installedListeners.length > 0; }
            },
            onStartup: noopEvent(),
            onSuspend: noopEvent(),
            connect: function(targetIdOrOpts, maybeOpts) {
              var opts = (typeof targetIdOrOpts === 'object' && targetIdOrOpts !== null) ? targetIdOrOpts : (maybeOpts || {});
              var pName = (opts && opts.name) || 'port';
              var portId = 'p_${safeSuffix}_' + (seq++);
              var p = createPortObj(portId, pName, { id: EXT_ID }, Boolean(B && !G));
              if (G && typeof G.openPortFromPage === 'function') {
                G.openPortFromPage(EXT_ID, SLOT_IDX, portId, pName, String(location.href || ''), FRAME_ID);
              } else if (B && typeof B.openPortToTab === 'function') {
                var targetSlot = typeof B.getActiveSlotIndex === 'function' ? Number(B.getActiveSlotIndex()) : 0;
                B.openPortToTab(targetSlot, -1, portId, pName);
              }
              return p;
            },
            sendMessage: sendMsgImpl
          };
        }

        window.chrome.extension = window.chrome.extension || {
          getURL: window.chrome.runtime.getURL,
          getBackgroundPage: function(){ return null; },
          inIncognitoContext: false
        };

        if (!window.chrome.storage || !window.chrome.storage.__isMetaExtShim) {
          window.chrome.storage = {
            __isMetaExtShim: true,
            local: storageArea,
            sync: storageArea,
            managed: storageArea,
            session: sessionArea,
            onChanged: createEventTarget(storageListeners)
          };
        }

        window.chrome.tabs = window.chrome.tabs || {
          query: function(qOrCb, maybeCb){
            var q = (typeof qOrCb === 'object' && qOrCb !== null) ? qOrCb : {};
            var cb = typeof qOrCb === 'function' ? qOrCb : (typeof maybeCb === 'function' ? maybeCb : null);
            var arr = [{ id: 1000, windowId: 1, index: 0, active: true, highlighted: true, selected: true, status: 'complete', url: location.href }];
            try {
              if (B && typeof B.queryTabs === 'function') {
                var raw = JSON.parse(B.queryTabs() || '[]');
                if (Array.isArray(raw) && raw.length > 0) arr = raw;
              }
            } catch(e){}
            var filtered = arr.filter(function(t){
              if (typeof q.active === 'boolean' && Boolean(t.active) !== q.active) return false;
              if (typeof q.highlighted === 'boolean' && Boolean(t.highlighted) !== q.highlighted) return false;
              if (typeof q.windowId === 'number' && t.windowId !== q.windowId) return false;
              if (typeof q.index === 'number' && t.index !== q.index) return false;
              if (typeof q.status === 'string' && t.status !== q.status) return false;
              if (q.url !== undefined) {
                var patterns = Array.isArray(q.url) ? q.url : [q.url];
                var urlMatch = patterns.some(function(pat){ return matchPatternUrl(String(pat), String(t.url || '')); });
                if (!urlMatch) return false;
              }
              return true;
            });
            filtered.sort(function(a, b){ return (b.active ? 1 : 0) - (a.active ? 1 : 0); });
            if (typeof cb === 'function') cb(filtered);
            return Promise.resolve(filtered);
          },
          get: function(tabId, cb){
            var t = { id: Number(tabId) || 1000, windowId: 1, active: true, url: location.href };
            try {
              if (B && typeof B.queryTabs === 'function') {
                var raw = JSON.parse(B.queryTabs() || '[]');
                for (var i = 0; i < raw.length; i++) {
                  if (raw[i] && raw[i].id === Number(tabId)) { t = raw[i]; break; }
                }
              }
            } catch(e){}
            if (typeof cb === 'function') cb(t);
            return Promise.resolve(t);
          },
          sendMessage: function(tabId, msg, optsOrCb, maybeCb){
            var sIdx = resolveSlotFromTabId(tabId);
            var opts = (typeof optsOrCb === 'object' && optsOrCb !== null) ? optsOrCb : null;
            var targetFrameId = (opts && typeof opts.frameId === 'number') ? opts.frameId : -1;
            var cb = typeof optsOrCb === 'function' ? optsOrCb : (typeof maybeCb === 'function' ? maybeCb : null);
            var reqId = 'tm_${safeSuffix}_' + (seq++);
            return new Promise(function(resolve) {
              var done = false;
              var msgTimer = null;
              var finish = function(val) {
                if (done) return;
                done = true;
                if (msgTimer !== null) {
                  clearTimeout(msgTimer);
                  msgTimer = null;
                }
                resolve(val);
                if (typeof cb === 'function') {
                  try { cb(val); } catch(e){}
                }
              };
              pendingMsgs[reqId] = finish;
              msgTimer = setTimeout(function(){
                if (pendingMsgs[reqId]) {
                  delete pendingMsgs[reqId];
                  finish(undefined);
                }
              }, 20000);
              var payloadJson = JSON.stringify(msg === undefined ? {} : msg);
              if (B && typeof B.sendToTabWithFrame === 'function') {
                B.sendToTabWithFrame(sIdx, targetFrameId, reqId, payloadJson);
              } else if (B && typeof B.sendToTab === 'function') {
                B.sendToTab(sIdx, payloadJson);
                delete pendingMsgs[reqId];
                finish(undefined);
              } else {
                delete pendingMsgs[reqId];
                finish(undefined);
              }
            });
          },
          connect: function(tabId, opts) {
            var sIdx = resolveSlotFromTabId(tabId);
            var targetFrameId = (opts && typeof opts.frameId === 'number') ? opts.frameId : -1;
            var pName = (opts && opts.name) || 'port';
            var portId = 'tp_${safeSuffix}_' + (seq++);
            var p = createPortObj(portId, pName, { id: EXT_ID, tab: { id: Number(tabId) || (1000 + sIdx) } }, true);
            if (B && typeof B.openPortToTab === 'function') {
              B.openPortToTab(sIdx, targetFrameId, portId, pName);
            }
            return p;
          },
          executeScript: function(tabIdOrDetails, detailsOrCb, maybeCb){
            var hasTabId = typeof tabIdOrDetails === 'number';
            var details = hasTabId ? (detailsOrCb || {}) : (tabIdOrDetails || {});
            var cb = hasTabId ? (typeof maybeCb === 'function' ? maybeCb : null) : (typeof detailsOrCb === 'function' ? detailsOrCb : null);
            var sIdx = hasTabId ? resolveSlotFromTabId(tabIdOrDetails) : resolveSlotFromTabId(-1);
            var tFrame = typeof details.frameId === 'number' ? details.frameId : (details.allFrames ? -1 : 0);
            try {
              if (B && typeof B.executeScriptInTab === 'function') {
                if (details.file) B.executeScriptInTab(sIdx, tFrame, 'files', JSON.stringify([details.file]));
                else if (details.code) B.executeScriptInTab(sIdx, tFrame, 'code', String(details.code));
              }
            } catch(e){}
            var res = [null];
            if (cb) cb(res);
            return Promise.resolve(res);
          },
          insertCSS: function(tabIdOrDetails, detailsOrCb, maybeCb){
            var hasTabId = typeof tabIdOrDetails === 'number';
            var details = hasTabId ? (detailsOrCb || {}) : (tabIdOrDetails || {});
            var cb = hasTabId ? (typeof maybeCb === 'function' ? maybeCb : null) : (typeof detailsOrCb === 'function' ? detailsOrCb : null);
            var sIdx = hasTabId ? resolveSlotFromTabId(tabIdOrDetails) : resolveSlotFromTabId(-1);
            var tFrame = typeof details.frameId === 'number' ? details.frameId : (details.allFrames ? -1 : 0);
            try {
              if (B && typeof B.executeScriptInTab === 'function') {
                if (details.file) B.executeScriptInTab(sIdx, tFrame, 'cssFiles', JSON.stringify([details.file]));
                else if (details.code) B.executeScriptInTab(sIdx, tFrame, 'css', String(details.code));
              }
            } catch(e){}
            if (cb) cb();
            return Promise.resolve();
          },
          captureVisibleTab: function(wId, opts, cb){
            if (typeof wId === 'function') { cb = wId; }
            else if (typeof opts === 'function') { cb = opts; }
            if (typeof cb === 'function') cb('');
            return Promise.resolve('');
          },
          create: function(opts, cb){ var t = { id: 1000, url: (opts && opts.url) || 'about:blank', active: true }; if (cb) cb(t); return Promise.resolve(t); },
          update: function(id, opts, cb){ var t = { id: id || 1000, url: (opts && opts.url) || location.href, active: true }; if (cb) cb(t); return Promise.resolve(t); },
          remove: function(id, cb){ if (cb) cb(); return Promise.resolve(); },
          reload: function(id, opts, cb){ if (typeof opts === 'function') cb = opts; if (cb) cb(); return Promise.resolve(); },
          onUpdated: noopEvent(),
          onRemoved: noopEvent(),
          onCreated: noopEvent(),
          onActivated: noopEvent()
        };

        window.chrome.offscreen = window.chrome.offscreen || {
          Reason: { DOM_PARSER: 'DOM_PARSER', DOM_SCRAPING: 'DOM_SCRAPING', AUDIO_PLAYBACK: 'AUDIO_PLAYBACK', BLOBS: 'BLOBS', WORKERS: 'WORKERS', CLIPBOARD: 'CLIPBOARD', LOCAL_STORAGE: 'LOCAL_STORAGE' },
          hasDocument: function(cb){
            var has = B && B.hasOffscreen ? Boolean(B.hasOffscreen()) : false;
            if (typeof cb === 'function') cb(has);
            return Promise.resolve(has);
          },
          createDocument: function(opts, cb){
            return new Promise(function(resolve){
              var resolved = false;
              var done = function(){
                if (resolved) return;
                resolved = true;
                if (typeof cb === 'function') { try { cb(); } catch(e){} }
                resolve();
              };
              offscreenWaiters.push(done);
              setTimeout(done, 3500);
              if (B && B.createOffscreen && opts && opts.url) B.createOffscreen(String(opts.url));
              else setTimeout(done, 80);
            });
          },
          closeDocument: function(cb){
            if (B && B.closeOffscreen) B.closeOffscreen();
            if (typeof cb === 'function') cb();
            return Promise.resolve();
          }
        };

        var actionApi = {
          setBadgeText: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          setBadgeBackgroundColor: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          setBadgeTextColor: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          setIcon: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          setTitle: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          getBadgeText: function(o, cb){ if (cb) cb(''); return Promise.resolve(''); },
          enable: function(id, cb){ if (cb) cb(); return Promise.resolve(); },
          disable: function(id, cb){ if (cb) cb(); return Promise.resolve(); },
          onClicked: noopEvent()
        };
        window.chrome.action = window.chrome.action || actionApi;
        window.chrome.browserAction = window.chrome.browserAction || actionApi;
        window.chrome.pageAction = window.chrome.pageAction || actionApi;

        function clearAlarmTimer(name) {
          if (alarmTimers[name]) {
            clearTimeout(alarmTimers[name]);
            clearInterval(alarmTimers[name]);
            delete alarmTimers[name];
          }
          delete alarmsMap[name];
        }

        function fireAlarm(name, periodMs) {
          var alarmObj = { name: name, scheduledTime: Date.now() };
          if (periodMs > 0) alarmObj.periodInMinutes = periodMs / 60000;
          for (var i = 0; i < alarmListeners.length; i++) {
            try { alarmListeners[i](alarmObj); } catch(e){}
          }
        }

        window.chrome.alarms = window.chrome.alarms || {
          create: function(nameOrInfo, maybeInfo){
            var name = typeof nameOrInfo === 'string' ? nameOrInfo : '';
            var info = (typeof nameOrInfo === 'object' && nameOrInfo !== null) ? nameOrInfo : (maybeInfo || {});
            clearAlarmTimer(name);
            var delayMs = info.delayInMinutes ? Math.max(50, info.delayInMinutes * 60000) : (info.when ? Math.max(50, info.when - Date.now()) : 0);
            var periodMs = info.periodInMinutes ? Math.max(100, info.periodInMinutes * 60000) : 0;
            alarmsMap[name] = { name: name, scheduledTime: Date.now() + delayMs, periodInMinutes: info.periodInMinutes };
            if (delayMs > 0) {
              alarmTimers[name] = setTimeout(function(){
                fireAlarm(name, periodMs);
                if (periodMs > 0) {
                  alarmTimers[name] = setInterval(function(){ fireAlarm(name, periodMs); }, periodMs);
                } else {
                  delete alarmsMap[name];
                  delete alarmTimers[name];
                }
              }, delayMs);
            } else if (periodMs > 0) {
              alarmTimers[name] = setInterval(function(){ fireAlarm(name, periodMs); }, periodMs);
            }
          },
          get: function(n, cb){ var a = alarmsMap[n || ''] || null; if (cb) cb(a); return Promise.resolve(a); },
          getAll: function(cb){
            var arr = Object.keys(alarmsMap).map(function(k){ return alarmsMap[k]; });
            if (cb) cb(arr);
            return Promise.resolve(arr);
          },
          clear: function(n, cb){
            var existed = Boolean(alarmsMap[n || '']);
            clearAlarmTimer(n || '');
            if (cb) cb(existed);
            return Promise.resolve(existed);
          },
          clearAll: function(cb){
            Object.keys(alarmsMap).forEach(clearAlarmTimer);
            if (cb) cb(true);
            return Promise.resolve(true);
          },
          onAlarm: createEventTarget(alarmListeners)
        };

        window.chrome.scripting = window.chrome.scripting || {
          executeScript: function(o, cb){
            var results = [];
            try {
              if (B && typeof B.executeScriptInTab === 'function' && o && o.target) {
                var sIdx = resolveSlotFromTabId(o.target.tabId);
                var frameIds = (Array.isArray(o.target.frameIds) && o.target.frameIds.length > 0)
                  ? o.target.frameIds
                  : (o.target.allFrames ? [-1] : [0]);
                for (var fi = 0; fi < frameIds.length; fi++) {
                  var tFrame = Number(frameIds[fi]);
                  if (Array.isArray(o.files) && o.files.length > 0) {
                    B.executeScriptInTab(sIdx, tFrame, 'files', JSON.stringify(o.files));
                  } else if (typeof o.func === 'function') {
                    var argsJson = JSON.stringify(Array.isArray(o.args) ? o.args : []);
                    var code = '(' + o.func.toString() + ').apply(null, ' + argsJson + ');';
                    B.executeScriptInTab(sIdx, tFrame, 'code', code);
                  }
                  results.push({ frameId: tFrame < 0 ? 0 : tFrame, result: null });
                }
              }
            } catch(e){}
            if (results.length === 0) results.push({ frameId: 0, result: null });
            if (cb) cb(results);
            return Promise.resolve(results);
          },
          insertCSS: function(o, cb){
            try {
              if (B && typeof B.executeScriptInTab === 'function' && o && o.target) {
                var sIdx = resolveSlotFromTabId(o.target.tabId);
                var frameIds = (Array.isArray(o.target.frameIds) && o.target.frameIds.length > 0)
                  ? o.target.frameIds
                  : (o.target.allFrames ? [-1] : [0]);
                for (var fi = 0; fi < frameIds.length; fi++) {
                  var tFrame = Number(frameIds[fi]);
                  if (Array.isArray(o.files) && o.files.length > 0) {
                    B.executeScriptInTab(sIdx, tFrame, 'cssFiles', JSON.stringify(o.files));
                  } else if (typeof o.css === 'string' && o.css) {
                    B.executeScriptInTab(sIdx, tFrame, 'css', o.css);
                  }
                }
              }
            } catch(e){}
            if (cb) cb();
            return Promise.resolve();
          },
          registerContentScripts: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          getRegisteredContentScripts: function(o, cb){ if (typeof o === 'function') cb = o; if (cb) cb([]); return Promise.resolve([]); },
          unregisterContentScripts: function(o, cb){ if (cb) cb(); return Promise.resolve(); }
        };

        window.chrome.windows = window.chrome.windows || {
          getCurrent: function(cb){ var w = { id: 1, focused: true }; if (cb) cb(w); return Promise.resolve(w); },
          getLastFocused: function(cb){ var w = { id: 1, focused: true }; if (cb) cb(w); return Promise.resolve(w); },
          getAll: function(o, cb){ if (typeof o === 'function') cb = o; var a = [{ id: 1, focused: true }]; if (cb) cb(a); return Promise.resolve(a); },
          onFocusChanged: noopEvent()
        };

        window.chrome.permissions = window.chrome.permissions || {
          contains: function(p, cb){ if (cb) cb(true); return Promise.resolve(true); },
          request: function(p, cb){ if (cb) cb(true); return Promise.resolve(true); },
          getAll: function(cb){ var r = { origins: ['<all_urls>'], permissions: ['storage'] }; if (cb) cb(r); return Promise.resolve(r); },
          remove: function(p, cb){ if (cb) cb(true); return Promise.resolve(true); }
        };

        window.chrome.notifications = window.chrome.notifications || {
          create: function(a, b, cb){ if (typeof b === 'function') cb = b; if (cb) cb('n1'); return Promise.resolve('n1'); },
          clear: function(id, cb){ if (cb) cb(true); return Promise.resolve(true); },
          onClicked: noopEvent()
        };

        window.chrome.contextMenus = window.chrome.contextMenus || {
          create: function(){ return 'm1'; },
          update: function(id, p, cb){ if (cb) cb(); return Promise.resolve(); },
          remove: function(id, cb){ if (cb) cb(); return Promise.resolve(); },
          removeAll: function(cb){ if (cb) cb(); return Promise.resolve(); },
          onClicked: noopEvent()
        };

        window.chrome.webNavigation = window.chrome.webNavigation || {
          onBeforeNavigate: noopEvent(),
          onCommitted: noopEvent(),
          onCompleted: noopEvent(),
          onDOMContentLoaded: noopEvent(),
          getAllFrames: function(d, cb){
            var arr = [{ frameId: 0, parentFrameId: -1, url: location.href }];
            try {
              if (B && typeof B.getAllFramesJson === 'function') {
                var tabId = (d && typeof d.tabId === 'number') ? d.tabId : -1;
                var raw = JSON.parse(B.getAllFramesJson(tabId) || '[]');
                if (Array.isArray(raw) && raw.length > 0) arr = raw;
              }
            } catch(e){}
            if (typeof cb === 'function') cb(arr);
            return Promise.resolve(arr);
          }
        };

        window.chrome.webRequest = window.chrome.webRequest || {
          onBeforeRequest: noopEvent(),
          onBeforeSendHeaders: noopEvent(),
          onHeadersReceived: noopEvent(),
          onCompleted: noopEvent()
        };

        window.chrome.cookies = window.chrome.cookies || {
          get: function(d, cb){ if (cb) cb(null); return Promise.resolve(null); },
          getAll: function(d, cb){ if (cb) cb([]); return Promise.resolve([]); },
          set: function(d, cb){ if (cb) cb(null); return Promise.resolve(null); },
          remove: function(d, cb){ if (cb) cb(null); return Promise.resolve(null); },
          onChanged: noopEvent()
        };

        window.chrome.declarativeNetRequest = window.chrome.declarativeNetRequest || {
          RuleActionType: { BLOCK: 'block', REDIRECT: 'redirect', ALLOW: 'allow', UPGRADE_SCHEME: 'upgradeScheme', MODIFY_HEADERS: 'modifyHeaders', ALLOW_ALL_REQUESTS: 'allowAllRequests' },
          ResourceType: { MAIN_FRAME: 'main_frame', SUB_FRAME: 'sub_frame', STYLESHEET: 'stylesheet', SCRIPT: 'script', IMAGE: 'image', FONT: 'font', OBJECT: 'object', XMLHTTPREQUEST: 'xmlhttprequest', PING: 'ping', CSP_REPORT: 'csp_report', MEDIA: 'media', WEBSOCKET: 'websocket', OTHER: 'other' },
          updateDynamicRules: function(o, cb){
            try { if (B && typeof B.updateDynamicDnrRules === 'function') B.updateDynamicDnrRules(JSON.stringify(o || {})); } catch(e){}
            if (cb) cb();
            return Promise.resolve();
          },
          updateSessionRules: function(o, cb){
            try { if (B && typeof B.updateDynamicDnrRules === 'function') B.updateDynamicDnrRules(JSON.stringify(o || {})); } catch(e){}
            if (cb) cb();
            return Promise.resolve();
          },
          getDynamicRules: function(filterOrCb, maybeCb){
            var filter = (typeof filterOrCb === 'object' && filterOrCb !== null) ? filterOrCb : null;
            var cb = typeof filterOrCb === 'function' ? filterOrCb : (typeof maybeCb === 'function' ? maybeCb : null);
            var arr = [];
            try {
              if (B && typeof B.getDynamicRules === 'function') {
                arr = JSON.parse(B.getDynamicRules() || '[]');
              }
            } catch(e){}
            if (filter && Array.isArray(filter.ruleIds)) {
              arr = arr.filter(function(r){ return filter.ruleIds.indexOf(r.id) >= 0; });
            }
            if (typeof cb === 'function') cb(arr);
            return Promise.resolve(arr);
          },
          getSessionRules: function(filterOrCb, maybeCb){
            return window.chrome.declarativeNetRequest.getDynamicRules(filterOrCb, maybeCb);
          },
          updateEnabledRulesets: function(o, cb){ if (cb) cb(); return Promise.resolve(); },
          getEnabledRulesets: function(cb){ if (cb) cb([]); return Promise.resolve([]); }
        };

        window.chrome.i18n = window.chrome.i18n || {
          getMessage: function(k){ return k; },
          getUILanguage: function(){ return 'en-US'; },
          getAcceptLanguages: function(cb){ var a = ['en-US', 'en']; if (cb) cb(a); return Promise.resolve(a); }
        };
        if (typeof window.browser === 'undefined') {
          window.browser = window.chrome;
        }
      })();
    """.trimIndent()
  }
}
