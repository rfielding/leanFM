[![Lean Action CI](https://github.com/rfielding/leanFM/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/rfielding/leanFM/actions/workflows/lean_action_ci.yml)

# LeanFM

**A programming language whose programs are protocols, checked in CTL, and proved in Lean where
checking runs out.**

Read the book, *Requirements Logic*: [dark PDF](book/main-dark.pdf) · [light PDF](book/main.pdf).
Each project here has its own book as well:
[GoServer](projects/GoServer/book/main-dark.pdf) ·
[PaxosKV](projects/PaxosKV/book/main-dark.pdf) ·
[IslandUploads](projects/IslandUploads/book/main-dark.pdf) ·
[Maqam](projects/Maqam/book/main-dark.pdf).

[Five layers](#five-layers-one-kernel) · [Install](#install) · [Run](#run-it) ·
[Claude Desktop](#leanfm-in-claude-desktop) · [Videos](#videos) · [Projects](#projects-in-this-repository)

CTL is the kernel. Everything else in LeanFM compiles to it or is checked against it. A protocol
names the roles in a conversation, the structured messages they exchange, and the order they come
in, and that protocol is a set of CTL formulas. Two front ends sit on top of the kernel.
Requirements written in OpenSpec and EARS say *what* must happen. Actors written in the style of
TLA+ say *how* it happens. Where the model checker runs out of states, Lean proofs take over.
This README is the short version. The book's first chapter, *Five Layers, One Kernel*, is the
long one, and its parts follow the same five layers.

> **Features need strong implication. Security guarantees need weak implication.**
>
> A feature is required with `(stronglyImplies a b)`, which is `(and (possibly a) (always (implies a b)))`,
> or its usual shape `(leadsTo a b)`, which is `(stronglyImplies a (eventually b))`. The trigger `a` must
> be able to happen, so a system that never lets anyone make the request fails, instead of passing for free.
>
> A security guarantee is required with `(weaklyImplies a b)`, which is `(always (ifEver a b))`. A system
> where `a` can never happen passes, as it should: a door that never opens lets no one in.
>
> The difference is `possibly`: some future reaches `a`. LTL speaks only of every path and cannot say
> that, so requirements need CTL.

---

## Five layers, one kernel

```
   OpenSpec ──► EARS                     Actors (TLA+-style handlers)
   what must happen                      how it happens
          │                                     │ one proof goal per action
          ▼                                     ▼
   ┌──────────────────────────────────────────────────────────────┐
   │  CTL over the protocol's edges: leadsTo · weaklyImplies ·    │
   │  precedes … all made of two untils (EU, AU)                  │
   └──────────────────────────────────────────────────────────────┘
          ▲                                     ▲
   protocol: roles, structured messages,  deployment: HTTP, TLS,
   cause, choice, where                   queues, local calls
```

Each layer uses only what the layers below it set up.

### 1. CTL, from two untils

A model is a set of states and the possible next steps from each. A state that stops repeats
itself forever, so every path goes on. Each temporal operator pairs a quantifier with a path
operator: on *some* path or on *every* path. Only three of them are needed: `someNext`, and the two
untils `someUntil` (EU) and `allUntil` (AU). Over a finite list of next states, "every" is `and` and
"some" is `or`. The two untils are the same recursive definition with a different reducer.
Everything else is one line:

```lean
def possibly   p := someUntil tt p          -- EF
def inevitably p := allUntil  tt p          -- AF
def always     p := neg (possibly (neg p))  -- AG
def stronglyImplies a b := possibly a ∧ always (a → b)
def weaklyImplies   a b := always (a → b)
```

`allUntil` is a *least* fixpoint, so `b` really has to arrive. A path that loops forever in `a`
never counts. Liveness comes from that one fact, and it comes back in layer 5, where a least
fixpoint turns into an induction. With a retry loop, `possibly Ack` holds but `inevitably Ack`
does not. Being able to say both, and to tell them apart, is the reason for a branching logic.

**In depth:** [`book/examples/CtlTiny.lean`](book/examples/CtlTiny.lean) is the whole of CTL in a
page of plain Lean, with `#guard`s that `make check` runs. In the book: *CTL, a Logic of the
Future*, and *Deciding It*, which evaluates CTL over a hash-consed DAG in O(distinct subformulas ×
model).

### 2. The language: putting structured messages in order

A protocol declares two things. Its **values** are ordinary Lean `structure`s. Its **order** says
who sends which value to whom, and why. The checker decides order without looking inside values.
Fields matter only through `where` clauses, which sit on edges. That split between control and
data keeps layers 2 to 4 finite, and in layer 5 it becomes the boundary between checking and
proof.

```lean
structure Pay where
  amount : Nat
  card_secr : String       -- a field ending in _secr is a secret, never logged

protocol PlaceOrder (Client, Shop, Bank) {
  o: CreateOrder from Client to Shop route "POST /orders";
  choice {
    q: Quote from Shop to Client cause o status 201;
    p: Pay from Client to Shop cause q where p.amount = q.price;
    c: Charge from Shop to Bank cause p where c.amount = p.amount;
    choice {
      d: Charged from Bank to Shop cause c;
      Receipt from Shop to Client cause d status 200;
    } or {
      x: Declined from Bank to Shop cause c;
      PaymentDeclined from Shop to Client cause x status 402;
    }
  } or {
    SoldOut from Shop to Client cause o status 409;
  }
}
```

| Construct | Ordering | In CTL |
|---|---|---|
| `;` | sequence | one next state (allNext) |
| `cause o` | happens-before: sent because `o` arrived | `precedes` |
| `choice … or …` | a branch the sender picks | each branch *possible* (someNext) |
| `where p.amount = q.price` | a constraint on the values | a guard on the edge: data, not control |
| `route`, `status` | how the message maps onto HTTP | the shape of the call |

![PlaceOrder as LeanFM draws it](book/generated/ctl-placeorder-dark.svg)

Each message label names one typestate, and `(on M)` holds in the state just after `M` arrives.
`session_ctl` with `faithful: "rules"` turns PlaceOrder into 11 CTL rules: one for the start, and one
per typestate. Each rule says that every next typestate is possible and that nothing else can
happen. For example, `(transition Charge Charged Declined)` and `(final Receipt)`. These rules
hold exactly when a system is bisimilar to the protocol. Projecting the protocol onto one role
gives that role's typestate API, the contract its code is written against.

![PlaceOrder's typestates](book/generated/ctl-placeorder-ts-dark.svg)

**In depth:** the book's Part I (*Global Types*, *Projection*, *Where Clauses, Identity and
Logs*) and Part II (*Faithful CTL*, *Construct by Construct*).
[`examples/sessions/`](examples/sessions) has the protocols used there.

### 3. Specifying software structure in CTL

With layers 1 and 2 in place, a specification is a protocol plus CTL formulas over its atoms
(`on M`, `stop`, `secret`). Every atom is something you can observe on the wire, so the same
formula that the model checker proves also judges a production log, because a log is one path.

```lisp
(and
  ; every order is answered before the session ends
  (always (implies (on CreateOrder)
            (allUntil (not stop) (or (on Receipt) (on PaymentDeclined) (on SoldOut)))))
  ; no receipt without a charge
  (precedes (on Charge) (on Receipt))
  ; and a receipt can actually happen
  (possibly (on Receipt)))
```

`session_ctl` proves this over all 10 reachable states of PlaceOrder. Each requirement in a project
has one of four statuses: **proved**, **tested**, **sorry** (nothing shows it yet) or **failing**.
The status is computed, never typed in.

**The OpenSpec and EARS front end.** Teams write requirements in prose, and LeanFM compiles them
to the same CTL. The translation goes by sentence pattern alone, and no model judges anything:

| Source | Pattern | CTL | Kind |
|---|---|---|---|
| OpenSpec | WHEN `T` … THEN `R` | `(leadsTo (on T) (on R))` | feature |
| OpenSpec | THEN … NOT / never `R` | `(weaklyImplies (on T) (never (on R)))` | guarantee |
| EARS | WHEN `T` THE SYSTEM SHALL `R` | `(leadsTo (on T) (on R))` | feature |
| EARS | IF `T` THEN THE SYSTEM SHALL `R` | `(weaklyImplies (on T) (inevitably (on R)))` | guarantee |
| EARS | … SHALL NOT `R` | `(weaklyImplies (on T) (never (on R)))` | prohibition |
| either | a deadline, a count, "unless", "only if" | none | stays sorry, with the reason |

`openspec_check` with `ears` writes each OpenSpec area out as EARS, and each criterion reads back to
its scenario's formula. Choosing WHEN or IF is choosing strong or weak implication, so the person
writing requirements makes the `possibly` decision without having to know CTL. If a WHEN trigger
can never happen, the scenario is reported as vacuous rather than passing quietly. With
`system: [roles]`, the criteria are also judged as a game: sets of criteria that no strategy for
those roles can satisfy come back as conflict cores.

**In depth:** the book's Part III (*Requirements and Implementations*, *Kiro and OpenSpec,
Checked*, *Measured Requirements*), and the [OpenSpec](video/openspec) and [Kiro](video/kiro) videos.

### 4. Transports: HTTP, TLS, queues and local calls

A `deployment` places each role on an island and a machine, and gives each role interfaces:
`ingress` (anyone can reach it), `peering` (any island), `internal` (the same island) or `local`
(the same machine). Each interface has a kind: `call`, `queue`, `stream`, `http`, `api`,
`ingressHttp`, `ingressHttps` or `datagram`. A deployment adds no messages. It only **labels the
edges** of the protocol's model, so security analysis stays as small as the protocol.

```lean
protocol PlaceOrderDeployed (Client, Shop tls, Bank, Ledger) { ... }

deployment Production of PlaceOrderDeployed {
  outside { Client; Bank { ingress api : ingressHttp; } }
  island us {
    machine m1 { Shop { ingress web : ingressHttps; } }
    machine m2 { Ledger { internal q : queue; } }
  }
}
```

`session_deployment` works out what each link adds: `duplicate`, `reject`, `close`, `timeout`,
`hostile` for ingress, and `readable` for plain HTTP. In the role list, `Shop tls` says every
connection to the Shop is TLS, and `Shop mtls` says the Shop verifies its callers too. Two rules
cover secrets. Both are security guarantees, so both are written with `never`, which a system that
sends no secret passes:

```lisp
; never send a secret to a receiver its sender has not verified
(never (and (secret) (not (identified receiver))))
; never send a secret readable across the network
(never (and (secret) (onNet) (not (sealed))))
```

A call between roles on the same machine passes both rules automatically, because `onNet` is
false and the host verifies both roles. That is why secrets can move freely between internal APIs on one
host. Server TLS verifies the server to the client, never the client to the server, so the
direction of a link matters.

`session_review` runs both rules whenever a text declares a deployment, with three supporting
rules: a message with its own route opens its own connection, so it is never a reply; a link
between two machines without TLS is readable, internal ones included, and a queue between machines
rests at a broker; and the role list and the deployment must agree on TLS, or neither is believed.
On PlaceOrder with its transports declared
([`examples/deployment/PlaceOrderDeployed.leanfm`](examples/deployment/PlaceOrderDeployed.leanfm)),
it reports both rules broken where the Shop charges the card at a Bank reached over plain HTTP:

```text
1. [secret] a secret goes to a receiver its sender has not verified, counterexample: CreateOrder -> Quote -> Pay -> Charge
2. [secret] a secret crosses the network readable, counterexample: CreateOrder -> Quote -> Pay -> Charge:
   Charge (card_secr) from Shop to Bank through outside.Bank.ingress.api (ingressHttp)
```

Declaring the Bank `tls` and reaching it over `ingressHttps` makes the review clean. The rules are
the clauses `selfhost.transport.*` in [`SelfHosting.lean`](LeanFM/LLMGenerated/SelfHosting.lean).
Not built yet: declaring a broker trusted, and the broker as a party in `check_protocol`'s attacker
model.

**In depth:** *Transports and Deployment* (Part IV of the book), whose every verdict and path is
generated by `book/lean/TransportChapterExample.lean`, and *Worked Example: Signing In over HTTP*.

### 5. Actors with state: replacing TLA+

Layers 1 to 4 cover everything you can observe from outside: order, branching, transport, and who
can read what. That part of the model stays small however much data flows through it. What is
left is what the actors *hold*, such as stock, balances and ledgers. TLA+ is the usual tool for
this layer. LeanFM keeps what TLA+ gets right, a system as an initial state plus a next-state
relation with refinement as implication, and changes where each piece comes from:

- **The next-state relation is generated, not written.** Each typestate transition in each role's
  projection becomes one action. You write only the *handler*, a Lean function from local state
  and a message to a new state and the message to send. `where` clauses become the handler's
  preconditions. The actors therefore refine the protocol by construction, and everything proved
  in layers 3 and 4 still holds.
- **The failure model is generated from the deployment.** Each link condition (lost, duplicated,
  timed out, crashed) becomes an environment action, and you choose which ones to allow, as
  `session_ctl allowing: ["(lost Charge)"]` already does.
- **The goals are the requirements someone already wrote.** The OpenSpec scenarios and EARS
  criteria from layer 3 become proof obligations on the handlers: one Lean goal per invariant per
  action, each one proved, sorry or failing. In TLA+, the prose and the spec are separate
  documents.
- **Every property says how far its evidence goes.** *Decided* means checked exhaustively on the
  finite protocol skeleton. *Searched* means checked on bounded instances, which is what TLC does.
  *Proved* means a Lean theorem that holds for every size and every value.

The proofs avoid enumerating states. An invariant is proved by induction over actions:
`Inv init`, and `Inv w → Step w w' → Inv w'`, with one case per action. The amount of work grows
with the length of the spec, not with the product of actor states, message interleavings and
data values. Liveness is proved with a ranking function: a measure that every fair step decreases.
That is `allUntil`'s least fixpoint from layer 1, reached by induction instead of by iteration.

This is already being tested at scale. [`examples/tla`](examples/tla) translates the TLA+ project's
examples into Lean. `make tla-examples` reruns each TLC model with LeanFM's `explore` and requires
it to reach exactly the distinct states TLC reports, or to break the same property TLC breaks.
`TlaExamples/Proofs/` then proves properties for *every* value of a constant that TLC checks only
at the values a config fixes ([HOWTO.md](examples/tla/HOWTO.md) indexes them by construct). What
would settle the argument is a side-by-side port of PaxosKV, comparing lines written and evidence
reached against the TLA+ spec and the largest constants TLC can handle.

**In depth:** Part V of the book. *Below the Protocol: TLA+ vs Lean* writes one move of N-player Go
in both. *Actors, State and Proof* shows the three levels of evidence on the Bank of PlaceOrder,
written in [`book/examples/ActorShop.lean`](book/examples/ActorShop.lean): a bounded search finds a
naive Bank charging twice when the link duplicates a Charge, and a proof shows the idempotent Bank
never does, for any number of orders. The proposed clause is `selfhost.actors.generated`. See also
the [PaxosKV book](projects/PaxosKV/book/main-dark.pdf).

### Why Lean

Every layer above needs something Lean already has: structures for message values, a total
function that decides CTL and can be proved correct against its semantics, indexed types for
typestates, inductive step relations, `omega` and `simp` for routine proof obligations,
well-founded recursion for ranking functions, and `sorry` for "not shown yet". With Lean, "proved
by the checker" and "proved by hand" end up as the same kind of kernel-checked theorem.

![Two real GoServer games at once: four people on 11×11, three on 9×9](book/assets/readme/goserver-games.png)

*Two games of N-player Go running on one server: four people on an 11×11 board, three on a
9×9, each a real browser. LeanFM reads the traffic they make, untangles it into sessions using
nothing but the protocol, and proves what the protocol promises
([video](video/goserver/leanfm-goserver-live.mp4)).*

---

## Install

LeanFM is developed on Linux (x86-64) and runs on macOS. From a fresh checkout:

```sh
git clone https://github.com/rfielding/leanFM.git
cd leanFM
./setup.sh        # installs only what is missing (asks for sudo for system packages)
make build
make serve        # optional: LeanFM's views in a browser; agents do not need it
```

`./setup.sh book` adds what `make book` needs, `./setup.sh check` what `make check` needs, and
`./setup.sh tla` what `make tla-check` needs, `./setup.sh all` everything; `--check` only reports what is missing. Every make target checks
its programs first and stops naming what is missing. When `./setup.sh` cannot install something on
your machine, `make setup-help` writes a prompt for whatever assistant you use (`AGENT=claude` or
`AGENT=codex` runs one with it). The script is generated from
one list, `LeanFM/Deps.lean`, and the MCP tool `setup_script` answers the same script:

<!-- deps: generated from LeanFM/Deps.lean by scripts/lean/SetupScript.lean -->
| Program | For | Needed by |
|---|---|---|
| git | the repository | build |
| make | the make targets | build |
| flock | one make at a time in a checkout | build |
| curl | downloads (elan, Go) | build |
| Python 3 with pip | the scripts and checks | build |
| Node.js 18 or later | the session view's checks (scripts/session_view_smoke.js) | check |
| elan (Lean and Lake) | builds LeanFM; installs the Lean in lean-toolchain by itself | build |
| TeX Live | the book's PDFs | book |
| Graphviz | the book's graphs | book |
| Poppler utilities | the book's pages in the viewer and the PDF checks | book |
| Playwright with Chromium | SVG to PDF for the book, and the viewer checks | book |
| Python protobuf | the generated scenario's protobuf round trip (make validate) | check |
| bubblewrap | the sandbox the checks run generated code in | check |
| ripgrep | the checks' searches | check |
| ss | finding a running server's port | check |
| Google Chrome | the headless viewer in make run-log-check and the videos | check, videos |
| Go (checksum-pinned, in .toolchains/) | the Go example's checks | check |
| Zig 0.17 (on PATH, or checksum-pinned in .toolchains/) | Maqam's Zig port check (skipped without it) | check |
| FFmpeg | the videos | videos |
| the video environment (video/.conda: Python with Manim and Piper) | rendering and narrating the videos | videos |
| Java | TLC and Spectra, for the TLA+ and Spectra comparisons (make tla-check, make spectra-check) | tla, spectra |
| TLA+ tools (checksum-pinned, in .toolchains/) | the TLA+ comparison | tla |
| Spectra command line tool (checksum-pinned, in .toolchains/) | the Spectra comparison: GR(1) realizability | spectra |
<!-- deps: end -->

The videos also need the project-local conda environment `video/.conda` with Manim and Piper; see
`video/README.md`.

## Run it

```sh
make build        # the UI bundle, leanfm-server and leanfm-mcp
make serve        # LeanFM's views in a browser, on http://127.0.0.1:8080 (make stop ends it)
make http-check   # check the running server's routes
make check        # build everything and run every check
make book         # regenerate the book's figures and listings, then book/main.pdf and main-dark.pdf
make claude       # Claude Code with this project's MCP server and its state under .cache/claude/
make spec-video FILE=examples/sessions/Ride.leanfm   # a protocol file narrated: its parts, requirements, gaps and a run
```

The first build downloads the Lean toolchain and compiles Lean's dependencies, which takes a while;
later builds are incremental. An agent does not connect to `make serve`: its client starts
`leanfm-mcp` as a child process and speaks JSON-RPC with it over standard input and output, as
[below](#leanfm-in-claude-desktop) for Claude Desktop. An agent can ask `server_info` which commit
its server was started from and whether it is stale (rebuilt since it started).

---

## Renamed words

LeanFM's words were renamed to say what they mean. The old words are refused, each with an error
naming its replacement, so a formula or protocol written in them fails rather than meaning
something else.

| old | new | meaning |
|---|---|---|
| `par { ... } and { ... }` | `parallel { ... } and { ... }` | branches that run interleaved |
| `rec L { ... continue L; }` | `loop L { ... continue L; }` | a named loop (bounded: `loop L at most N { ... } otherwise { ... }`) |
| JSON steps `"par"`, `"rec"` | `"parallel"`, `"loop"` | the same, in the JSON protocol form |
| `(after M)`, `{"after": "M"}` | `(on M)`, `{"on": "M"}` | on delivery of M: true in the state that delivery reaches, until the next message |
| `terminal`, `"terminal"` | `stop`, `"stop"` | the conversation may stop here |
| diagram tabs `alt`, `par`, `ref` | `choice`, `parallel`, `include` | the language's own keywords |

Words that read as English stand for the CTL operators; each says whether it means some path or
every path: `possibly` (EF), `inevitably` (AF), `always` (AG), `never` (AG not), `someAlways` (EG),
`allNext`/`someNext` (AX/EX), and, infix, `allUntil`/`someUntil` (AU/EU) and `allUnless`/`someUnless`
(AW/EW). `explain_formula` answers any formula `unfolded` into the primitives.

## LeanFM in Claude Desktop

LeanFM's MCP server runs as a child process of Claude Desktop, over standard input and output. It
needs no API key, no port and no account: none of its tools calls a model, and Claude's own turns
belong to your Claude subscription. Every tool is read-only: none changes a file, and none runs
submitted text as code (protocol text is read by a parser for its grammar alone).

### Set it up

```sh
git clone https://github.com/rfielding/leanFM.git && cd leanFM
make build                                  # needs elan (https://github.com/leanprover/elan)
python3 scripts/claude_desktop_config.py --root "$PWD" --install
```

Then quit and reopen Claude Desktop, once. The script adds one `leanfm` entry to
`claude_desktop_config.json` (keeping your other servers and writing a backup first): Claude
Desktop runs `leanfm-mcp --stdio --through --root <this checkout>`, which answers through a child
copy of itself and starts a fresh one when the executable is rebuilt. After a `git pull` and a
rebuild, Claude Desktop keeps running: the next request is answered by the new build. A request
that arrives while the executable is being linked waits for it (up to
`LEANFM_THROUGH_WAIT_SECONDS`, 30 by default).

- **LeanFM on another machine?** Build it there and install with `--ssh HOST`: Claude Desktop then
  runs the server over ssh (`scripts/claude_desktop_config.py --help`).

### Things to ask

- *"Use LeanFM to design a library-lending service as a session type, check it, and animate a
  stream of 20 borrowers."*
- *"Browse the GoServer specification (`example: goserver`) and show me how a move is answered."*
- *"Here is a log from my server. Check it against the protocol with `session_conform` and tell me
  which sessions break it."*
- *"Is it possible that a payment is charged twice? Ask `session_ctl` and show me the path."*

Start from the `design_with_session_types` prompt: it walks from the roles to a checked protocol,
each role's typestate, code that logs its messages, and `session_conform` on those logs.

### The explorer

The session tools declare an MCP Apps view, so Claude Desktop draws their answers inline, and the
view is an explorer as well as a picture, and the conversation happens in your MCP client. The same view opens in a whole browser window from `make serve`, at
<http://127.0.0.1:8080/view?project=LeanFM&stage=requirements> (any project, and stage `book`,
`requirements`, `impl` or `code`); a Claude Code session shows tool answers as text, so open that
address there instead.

![The session view in Claude Desktop: a log of two logins served by one Shop thread](book/assets/readme/explorer-stream.png)

*A real `session_conform` answer as the view draws it: one lifeline per actor (each browser
instance its own), each thread in its own colour with a legend, the sessions LeanFM derived from
the log (two logins and two orders, each order a child of its login), the event log, and the
selected event as JSON.*

- **The protocol in an editor** that LeanFM rechecks after each pause, with a sketch where clicking
  two lifelines adds a message.
- **Generated sequence diagrams**: frames fold and open, an included protocol opens on its own
  diagram, and clicking an actor shows its state machine.
- **Each role's view**: its typestate API, the steps it takes part in, the OpenAPI document it serves
  and its payloads.
- **The event stream, animated**: per-actor lifelines; threads (each actor's own order, its `prev`
  chain) in colour; a highlight that lights one session or thread in the whole mashed-together
  diagram; clicking an event focuses on its thread and frames the sessions it formed, a child inside
  its parent.
- **A walk-through** of one session, one allowed step at a time (`session_next`); **CTL** with
  suggested properties built from the protocol, each decided with its path; **datasets** of up to
  10,000 sessions charted by path, message, role load, length and duration.

### The tools

| Group | Tools |
|---|---|
| Design and check | `session_check`, `session_review`, `session_diagram`, `session_explore`, `session_actor`, `session_types`, `session_openapi`, `session_skeleton`, `session_compat`, `session_deployment`, `session_realizable` |
| Behaviour | `session_simulate`, `session_next`, `session_dataset`, `session_mdp`, `session_sla`, `session_instances` |
| Real runs | `session_conform` (a log against the protocol, sessions derived when the log names none), `session_spans` |
| Questions | `session_ctl` (temporal properties, with witnesses and counterexamples), `check_ctl`, `explain_formula`, `knows` (what an actor can derive) |
| Security | `check_protocol` (attacks on a security protocol), `check_reassembly` (stream-reassembly evasions) |
| Requirements | `openspec_check` and `kiro_check` (OpenSpec's scenarios, Spectra's included, and EARS criteria, decided over the protocol each area or feature is named for; the EARS step written from the OpenSpec, terms binding phrases to messages, and the questions a step that names no message raises; with `system`, judged as a game: conflict cores and blame), `kiro_diagram` and `openspec_diagram` (drawn on the protocol and traced to tasks); `make ears` keeps each project's EARS in `.kiro/specs` and its open questions in `reports/open-questions.md` |
| Projects | `project_init` (makes a directory a LeanFM project, like `git init`), `project_view`, `requirements_interrogation`, `code_generation_prompt`, `validate_generated_artifacts`, `classify_requirement`, `server_logs`, `server_info` |

The full list, with every argument, is generated into the book's appendix *Reference* from the
server's own tool list.

### The language in Python

`python/session_ctl.py` is a second implementation of the session-type language. It is one file
that uses only Python's standard library, and it needs no Lean. It reads a protocol text and
compiles one session to CTL: the state graph, the checker model, and one transition rule per
typestate. It decides formulas as `session_ctl` does.

```sh
python3 -I python/session_ctl.py compile examples/sessions/PlaceOrder.leanfm
python3 -I python/session_ctl.py check examples/sessions/PlaceOrder.leanfm "(never (on SoldOut))"
python3 -I python/session_ctl.py --self-test    # the verdicts recorded from session_ctl
```

---

## Videos

Every frame is drawn from LeanFM's own answers, saved beside each video. The videos themselves are
not kept in git; each folder's README says how its video is made, and the newer ones have a make
target that captures and narrates them from scratch.

- [OpenSpec, checked](video/openspec) (`make video-openspec`): structure from the files alone,
  scenarios decided over a protocol and drawn, the requirements judged as a game, LeanFM checking its
  own `openspec/`, a fresh project passing `make check`, and the ratio test showing that checking is
  linear, measured during the capture.
- [Kiro and the requirements game](video/kiro) (`make video-kiro`): EARS criteria translated by their
  pattern and decided, a counterexample boxed, the trace from requirements to tasks, conflict cores
  and blame drawn, LeanFM's own Kiro spec as a game, and Kiro set up in a new project.
- [TicTacToe, from a prompt to a checked game](video/tictactoe) (`make video-tictactoe`).
- [Vibecoding to Kiro, and to LeanFM](video/kiro-vs-leanfm) (`make video-kiro-vs-leanfm`): the same
  shop both ways, CTL underneath Kiro's EARS criteria, and Kiro, EARS, Spectra, TLA+ and LeanFM compared.
- [Arguing in Diagrams](video/arguing) (`make video-arguing`): LeanFM's own protocol in the protocol
  view, numbered diagrams, a question about a message no requirement names, and a run with service
  times measured from LeanFM's own log, its load curve and timeline.
- [GoServer, live](video/goserver): 930 calls from seven browsers in two games, untangled into
  sessions with no session ids in the log; on first contact 7 of 58 sessions broke the protocol (the
  browsers poll), so the protocol was corrected; then 78 CTL formulas, all proved over a
  10,969-state graph.
- [Diagrams as CTL](video/ctl): every interaction diagram as CTL, decided by a model checker;
  PlaceOrder gives forty formulas, and each broken variant fails a named one.
- [Session separation](video/sessions): `cause`, `Fresh`, `Link` and `given`/`with` separate
  interleaved conversations into sessions, children and threads.
- [A Lean tutorial](video/lean-tutorial): Lean as the programming language LeanFM is written in, then
  the LeanFM language, every snippet compiled.

![Seven people, two games, and the joins between them](book/assets/readme/goserver-untangled.png)

## Projects in this repository

Each is a complete LeanFM project with its own book, requirements, implementation mapping and source:

- [`projects/GoServer`](projects/GoServer): N-player Go with rooms, challenges, bots, teams, claimed
  names and a ranking, a Go server and a React browser app. LeanFM's main example.
- [`projects/Maqam`](projects/Maqam): a live-coding sequencer for just-intonation maqam,
  reverse-engineered from Rust into a specification and implemented again in Zig against it.
- [`projects/PaxosKV`](projects/PaxosKV): a three-replica Paxos key/value database
  (`make paxos-check`).
- [`projects/IslandUploads`](projects/IslandUploads): file uploads across islands that may be
  partitioned for a day.

## A project in its own repository

The quickest start is the `project_init` tool: ask for it by name, and it answers a script that makes
a directory a LeanFM project, like `git init`. The script writes only files that are missing: a
manifest, a book, a starter protocol, a Kiro spec and an OpenSpec spec already proved over it, the
MCP configuration for Claude, Kiro or Codex, and a Makefile with the targets every LeanFM project
answers (`make help`, `deps`, `deps-install`, `deps-help`, `check`, `book`, `all`, `clean`). Each target
tests the programs it needs before it starts and names any that are missing, with how to install it.

A project does not have to live under `projects/`. Name its root with `--project` (repeat it for
several). From an MCP client, start `leanfm-mcp` from the project's own `.mcp.json`; a relative
`--project` is taken from where the client starts it, which is the project:

```json
{
  "mcpServers": {
    "leanfm": {
      "command": "/path/to/leanFM/.lake/build/bin/leanfm-mcp",
      "args": ["--stdio", "--root", "/path/to/leanFM", "--project", "."]
    }
  }
}
```

To open its views in a browser: `make serve PROJECTS="$HOME/code/maqam"`.

The project is then listed by `project_view`, its protocol files work with the session tools'
`project` and `file` arguments, and its `logs/events.log` appears in `server_logs` as
`<Name>/events`, exactly as for a project here. The name is the `display_name` in the project's
`manifest.json`. The server only reads the project. It refuses to start if a root is missing, has
no `manifest.json`, is inside this checkout, overlaps another root, or has a name another project
already uses.

The project runs its own checks from its own root against this checkout, writing only below its
root:

```sh
python3 /path/to/leanFM/scripts/spec_check.py . \
  Project.Requirements.requirements Project.Implementation.implementation
```

`make external-project-check` tests all of this.

## Working on LeanFM

LeanFM is developed with the LeanFM method: a change starts in its own requirements
(`LeanFM/LLMGenerated/SelfHosting.lean`), then the implementation mapping
(`SessionImplementation.lean`, `McpLogicImplementation.lean`), then the source, each checked before
the next. Review and acceptance happen in git. See [`AGENTS.md`](AGENTS.md) and
[`SKILL.md`](SKILL.md).

- **Claude Code**: `make claude` starts Claude with the project's history, memory and configuration
  under `.cache/claude/`; [`.mcp.json`](.mcp.json) starts this checkout's
  `leanfm-mcp --stdio --through` for it.
- **Cursor**: [`.cursor/mcp.json`](.cursor/mcp.json) starts the same server for Cursor Agent
  ([`docs/CURSOR.md`](docs/CURSOR.md)).
- **The sandbox**: `make check` includes `make spec-check-test`, whose project specification check
  compiles in Linux `bwrap` (the `bubblewrap` package) with working user, PID and network
  namespaces. A missing or denied sandbox is an environment failure, never a reason to skip
  isolation tests.

What LeanFM does not yet do is listed in [`docs/CRITIQUE.md`](docs/CRITIQUE.md).
