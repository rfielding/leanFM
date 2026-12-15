import Lean.Data.Json
import LeanFM.ProjectRoots
import LeanFM.OpenSpec

/-! # project_init: the script that makes a directory a LeanFM project (clause selfhost.project.init)

Like git init: one step, safe to repeat. The server computes the script and never runs it. The script
writes each file of a fresh project only where nothing is, says wrote or kept for each, and refuses to
run inside the LeanFM checkout. Each MCP configuration it writes starts this checkout's leanfm-mcp over
stdio with `--through --project .` (a rebuild takes effect at the next request), so the new project is served as an external project without make serve. The
Kiro steering text is the one LeanFM's own `.kiro/steering/leanfm.md` holds. -/

namespace LeanFM.ProjectInit
open Lean

def agentsAllowed : List String := ["claude", "kiro", "codex"]

/-- The here-document delimiter; no written file may contain it. -/
def eof : String := "end-of-leanfm-file"

/-- What Kiro's agent is told; LeanFM's own `.kiro/steering/leanfm.md` is exactly this. -/
def steering : String :=
"# Checking specs with LeanFM

This workspace's MCP server `leanfm` checks requirements deterministically. Write specs so that it can.

- Write acceptance criteria in EARS, and name a protocol's messages in backquotes.
- A feature is event-driven: WHEN `Trigger` THE SYSTEM SHALL `Response`. LeanFM reads it as
  (leadsTo (on Trigger) (on Response)): the trigger must be able to happen.
- A guarantee is unwanted behavior: IF `Trigger` THEN THE SYSTEM SHALL `Response`. LeanFM reads it as
  (weaklyImplies (on Trigger) (inevitably (on Response))): a trigger that never happens is fine.
- A prohibition: WHEN `Trigger` THE SYSTEM SHALL NOT send `Response`. LeanFM reads it as
  (weaklyImplies (on Trigger) (never (on Response))), a guarantee.
- Every backquoted name must be a message of the protocol the spec speaks of. A deadline, a count or an
  exception (within 2 seconds, at least 3 times, unless), or a trigger that is a message not sent, is not
  translated yet: such a criterion stays unproved.
- In tasks.md, end each task with a `_Requirements: N.k_` line naming the criteria it answers.
- After writing or changing a spec, call `kiro_check` with the protocol file the criteria speak of. Do not
  tick a task until kiro_check proves its criteria; a disproved criterion comes back with the path that
  breaks it, and is a reason to change the requirement or the protocol, never to tick the task anyway.
- To ask whether the system could satisfy the criteria at all, call `kiro_check` with `system`, the roles
  that are the system: it names any conflict core and says which failures the system could fix.
"

/-- The command and arguments that serve the project from this checkout. -/
def server (checkout : String) : String × List String :=
  (checkout ++ "/.lake/build/bin/leanfm-mcp", ["--stdio", "--through", "--root", checkout, "--project", "."])

def serverJson (checkout : String) (withType : Bool) : Json :=
  let (cmd, args) := server checkout
  Json.mkObj ((if withType then [("type", Json.str "stdio")] else []) ++
    [("command", Json.str cmd), ("args", toJson args)])

def mcpConfig (checkout : String) (withType : Bool) : String :=
  (Json.mkObj [("mcpServers", Json.mkObj [("leanfm", serverJson checkout withType)])]).pretty ++ "\n"

def protocolFile (name : String) : String := s!"spec/{name}.leanfm"

/-- The files of a fresh project, by path, for the agents named. -/
def files (name checkout : String) (agents : List String) : List (String × String) :=
  let manifest := (Json.mkObj [("display_name", Json.str name), ("root", "."), ("book", "book/main.pdf"),
    ("book_source", "book/main.tex"), ("protocol", Json.str (protocolFile name)), ("source", "source/")]).pretty ++ "\n"
  let book := s!"\\documentclass\{article}
\\title\{{name}}
\\begin\{document}
\\maketitle
\\section\{What {name} is for}
Write here, in plain words, what {name} must do and must never do. The requirements come from this
book; the code comes from the requirements.
\\end\{document}
"
  let protocol := s!"import LeanFM.Session.Syntax

/-- {name}'s first protocol: a client's request, answered. Replace it with the project's own. -/
protocol Requests (Client, Service) \{
  accept \{
    r: Request from Client to Service;
    Reply from Service to Client cause r;
  }
}
"
  let tasks := "# Implementation Plan

- [ ] 1. Answer every request
  - _Requirements: 1.1_
"
  let agentsMd := s!"# {name}

This is a LeanFM project: the book (book/main.tex) comes first, the requirements come from it, and the
code comes from the requirements. LeanFM's MCP server checks them deterministically.

To add the server to Codex, run in this directory:

    codex mcp add leanfm -- {(server checkout).1} {" ".intercalate (server checkout).2}

Call `introduction` first. Write the requirements in openspec/specs as scenarios, naming the messages of
{protocolFile name} in backquotes, and call `openspec_check` with file {protocolFile name} after each change;
make ears writes their EARS to .kiro/specs, which `kiro_check` reads the same way.
"
  let makefile := s!"# {name}: a LeanFM project. Its targets are the ones every LeanFM project answers (make help);
# each checks the programs it needs before it starts (mk/project.mk in the LeanFM checkout).
LEANFM := {checkout}
ifeq ($(wildcard $(LEANFM)/mk/project.mk),)
$(error LeanFM is not at $(LEANFM): set LEANFM in this Makefile to your LeanFM checkout)
endif
include $(LEANFM)/mk/project.mk

check: need-check ears-check
\tpython3 $(LEANFM)/scripts/project_check.py $(LEANFM)

book: need-book
\tcd book && pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null && echo \"wrote book/main.pdf\"

clean:
\trm -f book/main.aux book/main.log book/main.pdf
"
  let openspecSpec := s!"# {name} Specification

## Purpose
{name}'s requirements as OpenSpec scenarios over the protocol in {protocolFile name}. Messages are named
in backquotes.

## Requirements

### Requirement: Answer every request
The service SHALL answer every request.

#### Scenario: A request is answered
- **WHEN** a client sends a `Request`
- **THEN** the service sends a `Reply`
"
  -- the starter EARS is written from the OpenSpec, exactly as make ears writes it (selfhost.requirements.openspec.ears)
  let reqs := Ears.keptEars name ["Request", "Reply"]
    ((OpenSpec.requirementsOf name openspecSpec).map fun r => (r.name, r.scenarios))
  let openspecAgents := s!"# OpenSpec in {name}

Write each requirement with SHALL or MUST and at least one scenario. In a scenario, name the messages of
{protocolFile name} in backquotes: WHEN `Trigger` ... THEN `Response` is a feature, and a THEN whose
clause naming the response says NOT or never is a guarantee. A deadline, a count or an exception
(within 2 seconds, 3 times, unless) is not translated yet: such a scenario stays unproved. After changing a spec or a change, call `openspec_check` with file
{protocolFile name}: every scenario is decided over the protocol, and a disproved one comes back with the
path that breaks it. Do not tick a task until the scenarios of the requirement it names are proved.
"
  -- the pipeline's order (selfhost.build.pipeline): the specifications first, the protocol checked against them after
  let pipeline := s!"\{
  \"about\": \"The order {name}'s pipeline runs in: the Kiro and OpenSpec specifications first, then the protocol they are checked against. make check checks it.\",
  \"stages\": [
    \{\"name\": \"the specifications\", \"files\": [\".kiro/specs\", \"openspec/specs\"]},
    \{\"name\": \"the protocol\", \"files\": [\"{protocolFile name}\"], \"after\": [\"the specifications\"]}
  ]
}
"
  [("manifest.json", manifest), ("Makefile", makefile), ("book/main.tex", book),
   (s!".kiro/specs/{name}/requirements.md", reqs), (s!".kiro/specs/{name}/tasks.md", tasks),
   (s!"openspec/specs/{name}/spec.md", openspecSpec), ("openspec/AGENTS.md", openspecAgents),
   (protocolFile name, protocol), ("pipeline.json", pipeline),
   ("reports/open-questions.md", OpenSpec.agendaMd name [] []),
   (".gitignore", "logs/\n.cache/\nbook/main.aux\nbook/main.log\n")] ++
  (if agents.contains "claude" then [(".mcp.json", mcpConfig checkout true)] else []) ++
  (if agents.contains "kiro" then [(".kiro/settings/mcp.json", mcpConfig checkout false), (".kiro/steering/leanfm.md", steering)] else []) ++
  (if agents.contains "codex" then [("AGENTS.md", agentsMd)] else [])

def quote (s : String) : String := "'" ++ s.replace "'" "'\\''" ++ "'"

/-- The script: idempotent, writing only missing files, refusing the checkout. -/
def script (name checkout : String) (agents : List String) : String :=
  let header := s!"#!/usr/bin/env bash
# LeanFM project_init for {name} (clause selfhost.project.init): writes only files that do not exist.
set -euo pipefail
root=\"$\{1:-.}\"
mkdir -p \"$root\"
cd \"$root\"
here=\"$(pwd -P)\"
checkout={quote checkout}
case \"$here/\" in
  \"$checkout\"/*) echo \"refused: $here is inside the LeanFM checkout $checkout; initialize a project outside it\" >&2; exit 1;;
esac
if [ ! -e .git ] && command -v git >/dev/null 2>&1; then git init -q && echo \"git init $here\"; fi
"
  let one := fun ((path, text) : String × String) =>
    let dir := (System.FilePath.mk path).parent.map (·.toString) |>.getD ""
    s!"if [ -e {quote path} ]; then echo \"kept {path}\"; else\n" ++
    (if dir.isEmpty then "" else s!"  mkdir -p {quote dir}\n") ++
    s!"  cat > {quote path} <<'{eof}'\n{text}{eof}\n  echo \"wrote {path}\"\nfi\n"
  let (cmd, _) := server checkout
  header ++ String.join ((files name checkout agents).map one) ++
    s!"[ -x {quote cmd} ] || echo \"note: {cmd} is not built yet; run make build in {checkout}\"\n"

/-- The tool's answer. -/
def answer (checkout : String) (args : Json) : Except String (String × Json) := do
  let some name := (args.getObjValAs? String "name").toOption
    | throw "project_init needs name, the project's name (letters, digits, _ and -)"
  unless LeanFM.ProjectRoots.safeName name do
    throw s!"name {name}: a project name is letters, digits, _ and - only"
  let agents ← match args.getObjVal? "agents" with
    | .error _ => pure agentsAllowed
    | .ok j => match fromJson? (α := List String) j with
      | .ok l => pure l
      | .error _ => throw s!"agents is a list of {", ".intercalate agentsAllowed}"
  for a in agents do
    unless agentsAllowed.contains a do throw s!"agent {a} is not one of {", ".intercalate agentsAllowed}"
  let fs := files name checkout agents
  if let some (p, _) := fs.find? (fun (_, t) => (t.splitOn eof).length > 1) then
    throw s!"{p} would contain the here-document delimiter {eof}"
  let s := script name checkout agents
  let text := s!"Save as leanfm-init.sh and run: bash leanfm-init.sh DIR (the new project's root; the current directory unless given).\n" ++
    s!"It writes only files that do not exist, so running it again changes nothing. Then open DIR in {", ".intercalate agents}.\n\n{s}"
  return (text, Json.mkObj [("tool", "project_init"), ("name", Json.str name), ("agents", toJson agents),
    ("files", toJson (fs.map (·.1))), ("protocol", Json.str (protocolFile name)), ("script", Json.str s)])

end LeanFM.ProjectInit
