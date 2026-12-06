import Lean.Data.Json

/-! Every program outside the repository that LeanFM's make targets and scripts need, in one list
(clause selfhost.setup), and the setup script generated from it.

`./setup.sh` is `script`, written by scripts/lean/SetupScript.lean and tracked in git; tool setup_script answers
the same text. Each entry has a shell test that succeeds when the program is present, so the script
installs only what is missing. -/

namespace LeanFM.Deps
open Lean

structure Dep where
  /-- a short identifier, also the shell function's suffix -/
  id : String
  name : String
  purpose : String
  /-- build, book, check, videos -/
  targets : List String
  /-- succeeds when present -/
  test : String
  apt : List String := []
  brew : List String := []
  brewCask : List String := []
  /-- commands to run (after the packages) when no package provides it -/
  run : String := ""
  /-- the programs it provides, as scripts and the Makefile call them -/
  provides : List String := []

def targets : List String := ["build", "book", "check", "videos", "tla", "spectra"]

/-- What a target needs: book and check include build, check includes book. -/
def expand : String → List String
  | "build" => ["build"]
  | "book" => ["build", "book"]
  | "check" => ["build", "book", "check"]
  | "videos" => ["build", "videos"]
  | "tla" => ["build", "tla"]
  | "spectra" => ["build", "spectra"]
  | _ => targets

def deps : List Dep :=
  [ { id := "git", name := "git", purpose := "the repository", targets := ["build"], test := "command -v git",
      apt := ["git"], brew := ["git"], provides := ["git"] }
  , { id := "make", name := "make", purpose := "the make targets", targets := ["build"], test := "command -v make",
      apt := ["make"], brew := ["make"], provides := ["make"] }
  , { id := "flock", name := "flock", purpose := "one make at a time in a checkout", targets := ["build"],
      test := "command -v flock", apt := ["util-linux"], brew := ["flock"], provides := ["flock"] }
  , { id := "curl", name := "curl", purpose := "downloads (elan, Go)", targets := ["build"], test := "command -v curl",
      apt := ["curl", "ca-certificates"], brew := ["curl"], provides := ["curl"] }
  , { id := "python", name := "Python 3 with pip", purpose := "the scripts and checks", targets := ["build"],
      test := "command -v python3 && python3 -m pip --version", apt := ["python3", "python3-pip"], brew := ["python"],
      provides := ["python3"] }
  , { id := "node", name := "Node.js 18 or later", purpose := "the session view's checks (scripts/session_view_smoke.js)", targets := ["check"],
      test := "node -e 'process.exit(+process.versions.node.split(\".\")[0] >= 18 ? 0 : 1)'",
      apt := ["nodejs"], brew := ["node"], provides := ["node"] }
  , { id := "elan", name := "elan (Lean and Lake)", purpose := "builds LeanFM; installs the Lean in lean-toolchain by itself",
      targets := ["build"], test := "command -v lake || test -x \"$HOME/.elan/bin/lake\"",
      run := "curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none",
      provides := ["lake", "lean", "elan"] }
  , { id := "tex", name := "TeX Live", purpose := "the book's PDFs", targets := ["book"],
      test := "command -v pdflatex && command -v bibtex && command -v makeindex && kpsewhich pgfplots.sty tgheros.sty",
      apt := ["texlive-latex-extra", "texlive-pictures", "texlive-science", "texlive-fonts-recommended", "texlive-fonts-extra",
        "texlive-bibtex-extra"], brewCask := ["mactex-no-gui"], provides := ["pdflatex", "bibtex", "makeindex", "kpsewhich"] }
  , { id := "graphviz", name := "Graphviz", purpose := "the book's graphs", targets := ["book"], test := "command -v dot",
      apt := ["graphviz"], brew := ["graphviz"], provides := ["dot"] }
  , { id := "poppler", name := "Poppler utilities", purpose := "the book's pages in the viewer and the PDF checks",
      targets := ["book"], test := "command -v pdftoppm && command -v pdftotext && command -v pdfinfo",
      apt := ["poppler-utils"], brew := ["poppler"], provides := ["pdftoppm", "pdftotext", "pdfinfo"] }
  , { id := "playwright", name := "Playwright with Chromium", purpose := "SVG to PDF for the book, and the viewer checks",
      targets := ["book"], test := "python3 -c 'import playwright' && test -n \"$(ls -d \"$HOME\"/.cache/ms-playwright/chromium-* \"$HOME\"/Library/Caches/ms-playwright/chromium-* 2>/dev/null)\"",
      run := "python3 -m pip install --user playwright 2>/dev/null || python3 -m pip install --user --break-system-packages playwright\npython3 -m playwright install --with-deps chromium" }
  , { id := "pyprotobuf", name := "Python protobuf", purpose := "the generated scenario's protobuf round trip (make validate)", targets := ["check"],
      test := "python3 -c 'import google.protobuf'", apt := ["python3-protobuf"],
      run := "python3 -c 'import google.protobuf' 2>/dev/null || python3 -m pip install --user -r scripts/requirements.txt 2>/dev/null || python3 -m pip install --user --break-system-packages -r scripts/requirements.txt" }
  , { id := "bwrap", name := "bubblewrap", purpose := "the sandbox the checks run generated code in", targets := ["check"],
      test := "command -v bwrap", apt := ["bubblewrap"], provides := ["bwrap"] }
  , { id := "ripgrep", name := "ripgrep", purpose := "the checks' searches", targets := ["check"], test := "command -v rg",
      apt := ["ripgrep"], brew := ["ripgrep"], provides := ["rg"] }
  , { id := "ss", name := "ss", purpose := "finding a running server's port", targets := ["check"],
      test := "command -v ss", apt := ["iproute2"], provides := ["ss"] }
  , { id := "chrome", name := "Google Chrome", purpose := "the headless viewer in make run-log-check and the videos",
      targets := ["check", "videos"], test := "test -x /usr/bin/google-chrome",
      run := "if command -v apt-get >/dev/null; then curl -fsSLo /tmp/leanfm-chrome.deb https://dl.google.com/linux/direct/google-chrome-stable_current_amd64.deb && sudo apt-get install -y /tmp/leanfm-chrome.deb && rm -f /tmp/leanfm-chrome.deb; else echo 'install Google Chrome at /usr/bin/google-chrome'; fi",
      provides := ["google-chrome"] }
  , { id := "go", name := "Go (checksum-pinned, in .toolchains/)", purpose := "the Go example's checks", targets := ["check"],
      test := "test -x .toolchains/go/bin/go", run := "make go-toolchain", provides := ["go"] }
  , { id := "zig", name := "Zig 0.17 (on PATH, or checksum-pinned in .toolchains/)", purpose := "Maqam's Zig port check (skipped without it)",
      targets := ["check"], test := "(command -v zig || test -x .toolchains/zig/zig) && { [ \"$(uname)\" = Darwin ] || test -f /usr/include/alsa/asoundlib.h; }", run := "make zig-toolchain",
      apt := ["libasound2-dev"], brew := ["zig"], provides := ["zig"] }
  , { id := "ffmpeg", name := "FFmpeg", purpose := "the videos", targets := ["videos"], test := "command -v ffmpeg",
      apt := ["ffmpeg"], brew := ["ffmpeg"], provides := ["ffmpeg"] }
  , { id := "videoenv", name := "the video environment (video/.conda: Python with Manim and Piper)",
      purpose := "rendering and narrating the videos", targets := ["videos"],
      test := "video/.conda/bin/python -c 'import manim, piper'",
      apt := ["libcairo2-dev", "libpango1.0-dev", "pkg-config"], brew := ["cairo", "pango", "pkg-config"],
      run := "if command -v conda >/dev/null; then conda create -y -p video/.conda python=3.11 pip && video/.conda/bin/python -m pip install manim piper-tts; else echo 'install conda (Miniforge: https://conda-forge.org/download), then run ./setup.sh videos again'; fi" }
  , { id := "java", name := "Java", purpose := "TLC and Spectra, for the TLA+ and Spectra comparisons (make tla-check, make spectra-check)", targets := ["tla", "spectra"],
      test := "command -v java", apt := ["default-jre-headless"], brew := ["openjdk"], provides := ["java"] }
  , { id := "tlc", name := "TLA+ tools (checksum-pinned, in .toolchains/)", purpose := "the TLA+ comparison",
      targets := ["tla"], test := "test -f .toolchains/tla/tla2tools-1.7.4.jar", run := "make tla-toolchain" }
  , { id := "spectra", name := "Spectra command line tool (checksum-pinned, in .toolchains/)", purpose := "the Spectra comparison: GR(1) realizability",
      targets := ["spectra"], test := "test -f .toolchains/spectra/spectra-cli-2023-07-04.jar", run := "make spectra-toolchain" } ]

def shQuote (s : String) : String := "'" ++ s.replace "'" "'\\''" ++ "'"

/-- The setup script: installs what a target needs and its tests find missing. -/
def script : String := Id.run do
  let mut out := "#!/usr/bin/env bash
# LeanFM's setup (clause selfhost.setup), generated from LeanFM/Deps.lean by scripts/lean/SetupScript.lean: do not edit.
# Usage: ./setup.sh [build|book|check|videos|tla|spectra|all] [--check] [--quiet] [--list]
#   installs what the target needs and is missing (build unless named; book and check include build);
#   --check only reports what is missing, and exits 1 when something is; --quiet says nothing when
#   nothing is; --list prints what the target needs, each with its test and how to install it.
set -o pipefail
cd \"$(dirname \"$0\")\"
target=build; mode=install; quiet=
for a in \"$@\"; do
  case \"$a\" in
    --check) mode=check ;;
    --quiet) quiet=1 ;;
    --list) mode=list ;;
    build|book|check|videos|tla|spectra|all) target=$a ;;
    *) echo \"usage: ./setup.sh [build|book|check|videos|tla|spectra|all] [--check] [--quiet] [--list]\"; exit 2 ;;
  esac
done
case \"$target\" in
  build) want=\" build \" ;; book) want=\" build book \" ;; check) want=\" build book check \" ;;
  videos) want=\" build videos \" ;; tla) want=\" build tla \" ;; spectra) want=\" build spectra \" ;; *) want=\" build book check videos tla spectra \" ;;
esac
if [ \"$(uname)\" = Darwin ]; then os=mac; elif command -v apt-get >/dev/null 2>&1; then os=apt; else os=other; fi
export PATH=\"$HOME/.elan/bin:$PATH\"
needed() { for t in $1; do case \"$want\" in *\" $t \"*) return 0 ;; esac; done; return 1; }
present() { ( eval \"$1\" ) >/dev/null 2>&1; }
missing=(); apt=(); brew=(); cask=(); runs=()
"
  for d in deps do
    out := out ++ s!"if [ \"$mode\" = list ] && needed {shQuote (" ".intercalate d.targets)}; then\n  printf '%s\\n' {shQuote s!"- {d.name}: {d.purpose}"} {shQuote s!"  test: {d.test}"}"
    if !d.apt.isEmpty then out := out ++ s!" {shQuote s!"  apt: sudo apt-get install -y {" ".intercalate d.apt}"}"
    if !(d.brew ++ d.brewCask).isEmpty then
      out := out ++ s!" {shQuote s!"  brew: brew install {" ".intercalate (d.brew ++ d.brewCask.map ("--cask " ++ ·))}"}"
    if !d.run.isEmpty then out := out ++ s!" {shQuote s!"  run: {d.run.replace "\n" "; "}"}"
    out := out ++ "\nfi\n"
  out := out ++ "if [ \"$mode\" = list ]; then exit 0; fi\n"
  for d in deps do
    out := out ++ s!"if needed {shQuote (" ".intercalate d.targets)} && ! present {shQuote d.test}; then\n"
    out := out ++ s!"  missing+=({shQuote d.name}); apt+=({" ".intercalate d.apt}); brew+=({" ".intercalate d.brew}); cask+=({" ".intercalate d.brewCask})\n"
    if !d.run.isEmpty then out := out ++ s!"  runs+=({d.id})\n"
    out := out ++ "fi\n"
  for d in deps do
    if !d.run.isEmpty then
      out := out ++ s!"run_{d.id}() \{\n{"\n".intercalate ((d.run.splitOn "\n").map ("  " ++ ·))}\n}\n"
  out := out ++ "if [ ${#missing[@]} -eq 0 ]; then [ -n \"$quiet\" ] || echo \"ok: everything $target needs is present\"; exit 0; fi
echo \"missing for $target:\"; printf '  %s\\n' \"${missing[@]}\"
if [ \"$mode\" = check ]; then
  echo \"install them with ./setup.sh $target, or have an assistant do it: make setup-help TARGET=$target\"; exit 1
fi
if [ \"$os\" = apt ] && [ ${#apt[@]} -gt 0 ]; then sudo apt-get update && sudo apt-get install -y \"${apt[@]}\"; fi
if [ \"$os\" = mac ]; then
  command -v brew >/dev/null 2>&1 || { echo \"install Homebrew first: https://brew.sh\"; exit 1; }
  [ ${#brew[@]} -gt 0 ] && brew install \"${brew[@]}\"
  [ ${#cask[@]} -gt 0 ] && brew install --cask \"${cask[@]}\"
fi
if [ \"$os\" = other ]; then echo \"no apt-get or Homebrew here: install the programs above, then run ./setup.sh --check\"; fi
for r in \"${runs[@]}\"; do \"run_$r\"; done
exec \"$0\" \"$target\" --check
"
  return out

/-- The list for a target, as JSON for the MCP tool. -/
def listing (target : String) : Json :=
  let ts := expand target
  Json.arr <| (deps.filter (fun d => d.targets.any ts.contains)).toArray.map fun d =>
    Json.mkObj [("name", Json.str d.name), ("purpose", Json.str d.purpose), ("targets", toJson d.targets),
      ("test", Json.str d.test), ("apt", toJson d.apt), ("brew", toJson (d.brew ++ d.brewCask.map ("--cask " ++ ·))),
      ("run", Json.str d.run)]

/-- The README's install table. -/
def table : String :=
  "| Program | For | Needed by |\n|---|---|---|\n" ++
  String.join (deps.map fun d => s!"| {d.name} | {d.purpose} | {", ".intercalate d.targets} |\n")

end LeanFM.Deps
