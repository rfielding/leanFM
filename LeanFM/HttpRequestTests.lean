import LeanFM.HttpRequest

namespace LeanFM.HttpRequestTests

open LeanFM.HttpRequest

-- Requirement ref: http_dispatch_requires_complete_frame.
def frame (headers body : String) : ByteArray :=
  ("POST /mcp HTTP/1.1\r\nHost: localhost\r\n" ++ headers ++ "\r\n" ++ body).toUTF8

example : ((frameLength? (frame "Content-Length: 5\r\n" "ab")).toOption.bind id).isSome := by native_decide
example : (frameLength? "POST /mcp HTTP/1.1\r\n".toUTF8).toOption == some none := by native_decide
-- bytes after the frame begin the next request on a kept connection: the frame is only the first
-- (selfhost.mcp.keepalive); framing stays strict otherwise (no Transfer-Encoding, one Content-Length)
example : ((frameLength? (frame "Content-Length: 2\r\n" "abc")).toOption.bind id) ==
    some ((frame "Content-Length: 2\r\n" "ab").size) := by native_decide
example : (frameLength? (frame "Content-Length: 2\r\nContent-Length: 2\r\n" "ab")).toOption.isNone := by native_decide
example : (frameLength? (frame "Content-Length: 2\r\nTransfer-Encoding: chunked\r\n" "ab")).toOption.isNone := by native_decide
example : (frameLength? (frame "Content-Length : 2\r\n" "ab")).toOption.isNone := by native_decide
example : (frameLength? (frame "Content-Length: -1\r\n" "")).toOption.isNone := by native_decide
example : (frameLength? (frame "Content-Length: 8388609\r\n" "")).toOption.isNone := by native_decide
example : ((frameLength? (frame "Content-Length: 2\r\n" "é")).toOption.bind id) ==
    some (frame "Content-Length: 2\r\n" "é").size := by native_decide

-- admission (selfhost.server.mcp-only): loopback hosts at the port, or the public origin's host
def req (method host : String) (extra : String := "") : String :=
  method ++ " /mcp HTTP/1.1\r\nHost: " ++ host ++ "\r\n" ++ extra ++ "\r\n"
#guard admitted "8080" "" "GET" (req "GET" "127.0.0.1:8080")
#guard admitted "8080" "" "POST" (req "POST" "localhost:8080")
#guard !admitted "8080" "" "GET" (req "GET" "evil.example:8080")
#guard !admitted "8080" "" "GET" (req "GET" "127.0.0.1:9090")
#guard admitted "8080" "https://fm.example" "GET" (req "GET" "fm.example")
-- a post from another site, or with a foreign Origin, is refused; one from its own origin is admitted
#guard !admitted "8080" "" "POST" (req "POST" "127.0.0.1:8080" "Sec-Fetch-Site: cross-site\r\n")
#guard !admitted "8080" "" "POST" (req "POST" "127.0.0.1:8080" "Origin: https://evil.example\r\n")
#guard admitted "8080" "" "POST" (req "POST" "127.0.0.1:8080" "Origin: http://127.0.0.1:8080\r\n")
#guard headerValue? (req "GET" "x" "content-type: a:b\r\n") "Content-Type" == some "a:b"

end LeanFM.HttpRequestTests
