---
name: leanfm
description: Argue a software design into checked LeanFM requirements and implementation specifications, render prompt-derived diagrams and metrics during the conversation, then implement the checked specifications in the actual source tree. Use for requirements discovery, architecture disputes, LeanFM artifact generation, or spec-driven implementation.
---

# LeanFM requirements-to-code workflow

Use LeanFM as the durable memory and visualization engine for a requirements
argument. The conversation is provisional; checked artifacts are authoritative.

The workflow runs left to right, each step checked before the next:

    chat -> book -> OpenSpec -> EARS -> LeanFM -> CTL -> implementation -> code

The book states the system in plain words; OpenSpec (any tool that keeps its
files, such as Spectra's `spxa`) records the requirements and their changes;
each requirement is restated as an EARS criterion (WHEN is a feature, written
with strong implication; IF is a guarantee, written with weak implication);
LeanFM gives the criteria a protocol and decides their CTL over it; then the
implementation specification, then the code. A requirement that will not go
into EARS or CTL is the next question for the person, never a silent guess.

In practice: write `openspec/specs/<area>/spec.md` with one area per protocol
(named for it), naming messages in backquotes or binding phrases to messages in
`openspec/leanfm-terms.json`; run `openspec_check` with the protocol file; then
`make ears` writes the EARS to `.kiro/specs` and the open questions to
`reports/open-questions.md`, and `make check` keeps both current. Those
questions are the agenda for the next conversation.

## Inputs

Every LeanFM project, including the LeanFM repository itself, always contains
`book/main.pdf` as a central Codex input. `book/main-dark.pdf` is an accessible
rendering of the same source, not a different specification. Read
`book/main.pdf` as part of the language and method reference. When source
and rendered book are both available, also call the live language-reference
routes below; report any material disagreement rather than silently choosing.

Preserve these separate inputs:

- `Requirements.lean`: observable behavior, grammars, properties, desired
  outputs, and proof obligations;
- `Requirements.proto`: values that resolve to bytes, without choosing their
  transport;
- `Implementation.lean`: runtime, transport, file, actor, channel, and message
  mappings justified by requirement IDs;
- the existing source tree: code to preserve, revise, or replace once the
  specifications check.

## Keep one project in one directory

At project creation, choose one exclusive project root and record it in the
project manifest. Create or snapshot the exact book at `book/main.pdf` beneath
that root and generate `book/main-dark.pdf` from the same source. Store all
project-owned requirements, implementation
specifications, source, tests, generated views, traces, reports, logs, and
project-specific caches beneath the same root. Reject output paths and symlinks
that escape it.

A LeanFM installation and a content-addressed dependency cache may be shared
outside project roots only when they contain no project-owned mutable state.
Any external project index must be disposable and reconstructible by scanning
project manifests. Deleting the project root must delete the complete project;
never require a user to discover project files elsewhere.

Keep `Requirements.lean`, `Requirements.proto`, and the one canonical accepted
`Implementation.lean` together at stable project-relative paths recorded by the
manifest. Multiple deliberate implementation targets may use explicitly named
sibling files, but each must identify its target and retain full traceability.
Copying the project root must yield a directory ready to initialize or use as a
repository with Codex; it must not require project-owned state from LeanFM's
installation.

Published HTTP conversions are observable interoperability requirements, not
implementation choices. Keep methods, paths, encodings, headers, status
alternatives, authentication, correlation and framing in Requirements.lean;
Implementation.lean selects libraries and runtime machinery that realize them
and must not override the accepted wire contract. A changed released conversion
requires a requirements revision and compatibility evidence. Existing
implementation-owned bindings still need migration; see docs/CRITIQUE.md.

When generating an HTTP adapter, derive OpenAPI from the resolved protobuf
request/response pairs and accepted requirements-owned HTTP contract. A default
mapping is a proposal for requirements acceptance, not permission to change a
released interface. For an otherwise ordinary default mapping, use path or query
parameters only for explicitly bounded URL-safe scalar selectors; use POST with
the protobuf request body for bytes, repeated or nested values, secrets, large
or unbounded strings, or parameters that do not naturally belong in a URL.
Unless an explicit binding selects another codec, encode HTTP bodies with the
protobuf JSON mapping and `Content-Type: application/json`. Publish the resolved
OpenAPI document at `GET /openapi.yaml`. Preserve events as independently
framed messages: every event projected as an HTTP response must set `cause_id`
to the exact corresponding request event ID within the same session and task.
`prior_ids` separately governs predecessor order and legal interleavings; never
use it as the causal pointer. Pair exchanges by `cause_id`, never by adjacency
or a global current request. Validate closure in both directions: every HTTP
request is the cause of exactly one terminal success or error response, and
every HTTP response names one compatible request in the same session and task.
Treat an orphan or multiply answered call as an invalid unchecked HTTP binding.
Do not restrict `cause_id` to HTTP or terminal events. Any intermediate event or
nested task boundary may name one direct cause. Validate that causes exist and
are acyclic, derive causal subtrees for nested interaction boxes, and do not
infer `prior_ids` or a sibling order from causal containment.

## Connect to LeanFM

Use the `leanfm` MCP server, which your client starts as a child process
(`leanfm-mcp --stdio --through`) from the project's MCP configuration and speaks
JSON-RPC with over standard input and output. Call `introduction` first. Before
authoring artifacts, obtain:

- resource `leanfm://language/requirements-reference`
- resource `leanfm://language/implementation-reference`
- tool `requirements_interrogation`

Before writing a protocol or a formula, also read
`leanfm://language/session-reference` and `leanfm://language/logic-reference`.
For the implementation pass also call `code_generation_prompt`.
If the server's tools are missing in this repository, build it with
`make build` and have the client start it again. Do not guess the LeanFM object language when the reference
cannot be obtained; state the limitation.

## Argue toward requirements

Treat disagreement as requirements discovery. On each substantive turn:

1. Identify the claim, boundary, or missing observation under dispute.
2. Update the durable requirements artifacts when the new information changes
   the model.
3. Re-run the relevant Lean elaboration and LeanFM validation.
4. Regenerate the affected views from the specification and event reducers.
5. Show the user the resulting diagram, chart, metric, report, or validation
   result and name the prompt/question it answers.

For every feature request, review stability and security before declaring the
feature complete. Record the desired behavior as a positive invariant (usually
always/AG), then identify applicable forbidden behavior as negative invariants
(usually never or AG not-bad). Consider regression, failure, concurrency,
resource, authorization, isolation, secret, injection, and path-boundary
effects in proportion to the change. Map every material negative invariant to
an implementation control and negative test or proof. An unmitigated material
risk blocks completion.

Do not hand-author a persuasive diagram independently of the model. Every
interaction diagram, state machine, scalar, and 2D function rendering must have
`DesiredOutput` provenance: originating prompt, precise question, observable
event source, reducer, unit, and accounting/scenario boundary.

Plan the complete derived-output catalog before freezing the event schema.
Default to one interaction diagram and one residual state machine per
`(session, scenario)`, adding prior-pointer order graphs for concurrency,
fork/join, and nested task-start/task-complete structure. Include only metrics
and charts that answer an explicit prompt. Compute numeric
event reductions and their charts with `reduce_run`, and draw the other views
with the tool for each (`session_diagram`, `session_explore`, `protocol_view`),
or as another generated artifact named by the requirement.

Continue the argument until the requirements check and say what the user asked
for. The user reviews and accepts changes by committing them with git; do not
stop to ask for an approval.

### Start and resume from the project root

A fresh agent invocation needs only the project-root directory. Load the
manifest, editable and rendered book, canonical requirements and protobuf,
canonical implementation mapping, git history, source tree, generated
views and evidence from their stable project-relative paths. Do not require the
user to paste an earlier transcript or manufacture a bootstrap prompt.

If the project has no durable problem statement, begin by asking: "What problem
are you trying to solve?" Do not begin with framework selection or a proposed
solution. After the answer, identify concrete ambiguities whose resolution can
change observable requirements, derived views, proof obligations, or
implementation choices. Resolve routine choices using existing conventions and
reasonable reversible defaults within recorded requirements and authorization.
Record the decisions; briefly list only those the stakeholder may challenge.
Ask only about a consequential ambiguity that no authorized default resolves. Name its concrete effect on scope,
observable behavior, compatibility, security/privacy, irreversible data or
material spending and the artifact or gate it affects. Compiler syntax,
formatting and already-authorized validation are engineering work: inspect the
logged exit code and diagnostic, narrow and check the correction, and never
repeat an unchanged failure class or ask the stakeholder to approve that work.
A readiness review can report ready with zero questions; it must not manufacture
questions. These defaults never override a recorded requirement. Each subsequent turn should do at least one of:
record a durable decision, update a derived view, ask a blocking ambiguity,
report deterministic validation, or advance to the next layer.

Revise the project book as durable understanding develops. Regenerate
`book/main.pdf` and `book/main-dark.pdf` from the same editable source and link
the prose and diagrams to the requirement, implementation and evidence
revisions they explain. The conversation may disappear; the project directory
must remain sufficient to resume.

## Requirements and implementations are lists that convert to CTL

Every requirements file ends in a map, `requirements { "name" => pointer; }`,
where a pointer is a protocol (it converts to its faithful rules), `P satisfies (φ)` (it
converts to φ) or `sorry` (it does not convert yet). An implementation is a
block `implementation Name of Module.Name { ... }` against those requirements:
evidence for each (`conform "log"`, `test "name"`, `proof "Theorem"`, `conjecture "assumption"`, `sorry`), CTL of its own for
behaviour no client observes, `refines P by Q`, and `hint "..."` for choices
such as the language, which convert to true. Keep frameworks, languages and
unobservable behaviour out of the requirements and in an implementation.

`sorry` works as in Lean: the check passes with a warning, `STRICT=1` makes it
an error, and a requirements conversation has as its goal removing sorries by
writing the protocol or formula, checked with `session_check` or `session_ctl`.
Status is computed from the two lists, never declared. `make requirements-check`
decides every entry; `project_view stage requirements` sections `requirements`
and `implementations` list them, and the session view opens each in its viewer.

## Consolidate the vibecoded book

Treat the working book as an intentionally permissive design notebook during
discovery: it may contain stream-of-consciousness exploration, alternatives,
and ideas that never become requirements. Before a commit the user will
review, or a one-shot implementation, perform a separate conservative cleanup pass:

- classify each normative idea as accepted in `Requirements.lean`, assigned to
  `Implementation.lean`, explicitly deferred, or removed;
- preserve technical claims and necessary qualifications while deleting
  repetition, throat-clearing, and defensive restatement;
- when prose is mainly describing actors, message flow, states, ordering,
  dependencies, or quantities, create the corresponding `DesiredOutput` and
  replace most of that prose with the generated view plus a short interpretation;
- give every generated PDF figure meaningful invisible alt text; for an
  interaction diagram, pronounce each arrow as `Message from A to B: message`
  in diagram order rather than relying on an arrow glyph or implication-like
  notation;
- never promote a speculative book passage into an implementation obligation
  merely because it survived an early draft.

The cleanup phase does not make the book secondary. It makes the relationship
between the central design argument and the accepted typed artifacts explicit.

## Settle the implementation specification

Once the requirements check, resolve implementation choices in
`Implementation.lean`: target language and files, actor instances and
homogeneous clusters, routing, bounded queues and memory, concurrency,
transports, protobuf bindings, failure handling, observability, tests, and
requirement-to-code traceability. Keep implementation choices out of
`Requirements.lean` unless they change observable behavior.

Treat an accepted multi-actor wire grammar as the conformance oracle: complete,
decoded traffic is either legal under that grammar or has a counterexample; an
incomplete capture cannot establish conformance. During implementation, ask
questions until the accepted behavior can be realized. Store answers that do
not change observable behavior in `Implementation.lean`, each mapped to the
requirements it realizes. If an answer changes a message, field, ordering, or
other observable behavior, change the requirements instead. If a later
requirements change makes an implementation answer unnecessary, remove that
implementation detail without preserving it as a requirement.

Validate the requirements and implementation independently and together. Use
recorded choices and reasonable defaults for routine implementation details;
ask only about consequential unresolved choices. Until the implementation
specification checks, do not represent application code as the final
implementation.

## One-shot the actual code

Before generating or editing implementation source, perform an explicit
security critique of the design and implementation mapping. Treat
security requirements primarily as forbidden observable behavior: write
durable `MUST NOT` constraints for unauthorized access, cross-tenant or
cross-project disclosure, secret persistence or logging, path and symlink
escape, injection, unsafe media or executable content, unbounded resource use,
request confusion, replay, privilege expansion, and fail-open behavior wherever
they apply. Name trust boundaries, protected assets, attacker capabilities,
abuse cases, and the intended failure response. Map every applicable negative
requirement to an implementation control and at least one negative test or proof
obligation. If a material threat has no mitigation, add one to the
implementation specification, or ask the user when it is a genuine policy
choice; do not generate unprotected source and do not silently invent policy.

Once both specifications check, perform one implementation
pass using all of these inputs together:

```text
book/main.pdf
Requirements.lean
Requirements.proto
Implementation.lean
existing source tree
```

One-shot means edit the actual project files and tests to completion in the
current turn; it does not mean produce another plan, sample, scaffold, patch
description, or prose implementation. Inspect the existing code first,
preserve conforming behavior, replace conflicting behavior, generate required
bindings and runtime paths, and add deterministic conformance tests and a
traceability manifest. Each generated code unit and test must cite its durable
requirement justification.

Do not ask design questions already settled by the accepted artifacts. If an
essential decision is still absent or contradictory, stop rather than inventing
it, identify the exact durable field or obligation that prevents implementation,
and return to the appropriate specification phase.

Finish only after running the repository's proportional build, tests, LeanFM
artifact validation, and generated trace round trips. Report changed source
files, validation evidence, and any requirement that could not be implemented.

For an application goal, the implementation pass must deliver a working
`source/Makefile` with uniform `build`, `run`, `stop`, `test`, `check`, `clean`,
and `serve` targets. Keep `run` in the foreground and `serve` as its alias;
`stop` affects only the project-owned app. Use relative asset/API URLs and
record `relative_urls: true` for the isolated preview. Launch with the native
Start app control or `workspace_launch`, and return the verified served Open app
link after readiness. The separate terminating smoke test uses `make run`, using a bounded loopback port separate from
LeanFM. Record its fixed launch contract in `spec/runtime.json` (version 1,
kind `http`, directory `source`, command `["make", "run"]`, host `127.0.0.1`,
port, readiness_path and page_path), then use the project-confined runtime
check to observe actual startup and its page. Preserve the original goal,
resolved defaults, exact failure remedies, verification and remaining gaps in
`spec/ProjectMemory.md`, with PR/base-revision context when applicable. These
records and current source/specifications must suffice after every conversation
is deleted. A library-only goal remains a library. Launch evidence must identify
its exact input revision and cannot imply full semantic refinement.
