package com.example.engine

import java.util.concurrent.TimeUnit
import okhttp3.MediaType.Companion.toMediaTypeOrNull
import okhttp3.OkHttpClient
import okhttp3.Request
import okhttp3.RequestBody.Companion.toRequestBody

object NativeHttpClient {
  val client: OkHttpClient by lazy {
    OkHttpClient.Builder()
      .connectTimeout(15, TimeUnit.SECONDS)
      .readTimeout(30, TimeUnit.SECONDS)
      .writeTimeout(15, TimeUnit.SECONDS)
      .followRedirects(true)
      .followSslRedirects(true)
      .build()
  }

  data class FetchResponse(
    val status: Int,
    val statusText: String,
    val headers: Map<String, String>,
    val bodyText: String,
    val bodyBytes: ByteArray = ByteArray(0),
  )

  fun execute(
    url: String,
    method: String,
    headers: Map<String, String>,
    body: String,
    bodyBytes: ByteArray? = null,
  ): FetchResponse {
    val builder = Request.Builder().url(url)
    var hasUserAgent = false
    for ((k, v) in headers) {
      if (k.isNotBlank() && !k.equals("Accept-Encoding", ignoreCase = true) && !k.equals("Host", ignoreCase = true) && !k.equals("Content-Length", ignoreCase = true)) {
        if (k.equals("User-Agent", ignoreCase = true)) hasUserAgent = true
        builder.header(k, v)
      }
    }
    if (!hasUserAgent) {
      builder.header(
        "User-Agent",
        "Mozilla/5.0 (Linux; Android 14) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Mobile Safari/537.36",
      )
    }

    val upper = method.uppercase()
    if (upper == "GET" || upper == "HEAD") {
      builder.method(upper, null)
    } else {
      val contentType =
        (headers["Content-Type"] ?: headers["content-type"] ?: "application/json")
          .toMediaTypeOrNull()
      val reqBody =
        if (bodyBytes != null) {
          bodyBytes.toRequestBody(contentType)
        } else {
          body.toRequestBody(contentType)
        }
      builder.method(upper, reqBody)
    }

    client.newCall(builder.build()).execute().use { resp ->
      val respHeaders = LinkedHashMap<String, String>()
      for (name in resp.headers.names()) {
        respHeaders[name.lowercase()] = resp.header(name).orEmpty()
      }
      val rawBytes = resp.body?.bytes() ?: ByteArray(0)
      val ct = resp.header("Content-Type").orEmpty().lowercase()
      val isBinary =
        ct.contains("image/") ||
          ct.contains("audio/") ||
          ct.contains("video/") ||
          ct.contains("wasm") ||
          ct.contains("octet-stream")
      val text = if (isBinary) "" else rawBytes.toString(Charsets.UTF_8)
      return FetchResponse(
        status = resp.code,
        statusText = resp.message,
        headers = respHeaders,
        bodyText = text,
        bodyBytes = rawBytes,
      )
    }
  }
}
