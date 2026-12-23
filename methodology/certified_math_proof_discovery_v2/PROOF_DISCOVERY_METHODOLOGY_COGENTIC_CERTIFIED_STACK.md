# A Unified, Zero-Hallucination, Dual-Kernel-Verified Proof-Discovery Protocol

### Integrating the December 2026 Google Research Advances (Cogentic · Aletheia · LEAP) into a `26`-Base + `20`-Frontier Certified Mathematical Engine Stack

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr))
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
**Version:** `v2` (archive release `v2.29`, 24 December 2026) · **License:** CC-BY-4.0 (text) / Apache-2.0 (bundled skills)
**Companion artifacts:** [`portable_agent_skills/`](portable_agent_skills/) (installable bundle) · [`certified-math-stack`](https://github.com/stjordanis/certified-math-stack) (`63`-tool stack + Paper 11) · [`black-hole-math-graph-universe`](https://github.com/stjordanis/black-hole-math-graph-universe) (public knowledge-graph mirror)

---

## 0. Abstract

Large reasoning models now produce research-level mathematical arguments at a rate no human
referee pool can absorb, and they produce **wrong** research-level arguments at a far higher rate
still. Google DeepMind's own December-2026 calibration data is the sharpest available statement of
the problem: of `700` open Erdős problems attacked by the Aletheia harness, `212` came back as
"potentially correct" by the system's own verifier; of the `200` of those that were then graded by
humans, **`68.5%` were fundamentally flawed, `31.5%` were technically correct, and only `6.5%` were
*meaningfully* correct** — the rest had silently solved an unintended or vacuous reading of the
problem. A single-agent "proof" of an open problem is therefore roughly a **1-in-15 proposition at
best**.

This document specifies the protocol this archive uses to convert that `1-in-15` prior into a
publishable, machine-checked result — or, honestly and explicitly, into *nothing at all*. It fuses
three December-2026 Google Research proof-discovery harnesses (**Cogentic**, `arXiv:2609.40324v2`;
**Aletheia**, `arXiv:2602.10177`; **LEAP**, `arXiv:2606.03303`; plus the public
`google-deepmind/superhuman` and `google-research/cogentic_research_papers` corpora) with a
`26`-base + `20`-frontier certified mathematical engine stack, into a single **8-step protocol**
whose terminal gate is not a model's opinion but **two independent, zero-shared-code verification
kernels**.

The protocol's defining property is that **abstention is a first-class output**. Steps 1, 4 and 8
are designed to *kill* candidate results, and the archive this document ships with contains
multiple waves whose honest outcome was "still open, here is the verified partial ledger."

---

## 1. Design Premises

| # | Premise | Operational consequence |
| :-: | :--- | :--- |
| P1 | A reasoning trace is a **discovery engine**, never a proof certificate. | No claim leaves Tier 3 without a machine check (§5). |
| P2 | Verification must be **decoupled from the generation trace**. | Verifiers run in a fresh context on the *final output only*; "check your proof" in the producing context is banned — a long thinking trace acts as misleading supporting context that inflates confidence in a wrong solution. |
| P3 | Tool access converts *fabricated* citations into *subtler mis-citations* of real papers. | Every citation is treated as incorrect until the actual source statement, theorem number and hypotheses are resolved. |
| P4 | Controller bias collapses the search. | The orchestrator and the process advisor are **forbidden mathematical opinions** — they may not speculate on answers, recommend techniques, or declare a direction promising or dead. |
| P5 | "Open" labels on aggregator sites lie. | Liveness is established against upstream machine state (Checks API), not titles or issue labels (§4.1). |
| P6 | Independent rediscovery is not novelty. | A priority sweep precedes every "first" claim; concurrent work is named (§4.8). |
| P7 | Floating point is not evidence. | Every numerical discovery must cross an exact certificate bridge (exact rationals, Arb balls, LRAT/VIPR/PB certificates) before it is reported. |

---

## 2. The Certified Engine Substrate

The protocol is substrate-agnostic in principle, but every gate below is wired to a concrete,
version-pinned engine. The stack is `63` live-verified tools in three tiers, installed with
**zero `sudo`** and **zero OS-wide mutation**.

### 2.1 Tier A — `26` base engines (`<= 2 GB` RAM per job, zero `sudo`)

Exact arithmetic and discovery: **`python-flint`** `0.9.0` (FLINT `3.6.0` + Arb balls, `fmpz_mat.lll`),
**`gmpy2`** `2.3.2`, **`PARI/GP`** `2.17.4` + `cypari2` (`lindep`/PSLQ, `thue`, `ellinit`, modular
forms, class groups), **`WolframScript`** `15.0`.
Satisfiability and combinatorics: **`CaDiCaL`** `3.1.1` / **`Kissat`** `4.0.5` with **`lrat-check`** and
**`drat-trim`**, **`PySAT`** `1.9`, **`OR-Tools` CP-SAT** `9.15`, **`clingo`** `5.8.3`,
**`nauty`** `2.9.3` (`geng`/`genbg`/`directg`/`labelg`), **`plantri`** `5.5`.
Algebra and geometry: **`Singular`** `4.4.1`, **`Macaulay2`** `1.22`, **`GAP`** `4.16.1`,
**`Normaliz`** `3.11.1`, **`lrslib`** `73.a` / **`cddlib`** `0.94n` / `pycddlib` `3.0.2`.
Automated theorem proving and SMT: **`Vampire`** `5.1.2`, **`E Prover`** `3.6.3`, **`cvc5`** `1.5.0`,
**`Z3`** `5.1.0`.
Proof kernel: **`Lean 4`** `4.33.1` (`819816b2`), plus the scientific-Python baseline.

### 2.2 Tier A-1 — `20` frontier certificate engines

**`flatter`** (sub-quadratic lattice reduction, `-rhf 1.01`) and **`fpylll`**/`fplll` `5.5.0`;
**`msolve`** `0.11.0` (F4/FGLM + exact dyadic real-root isolation); **`GMP-ECM`** `7.0.7`;
**`sdpa-multiprecision`** `0.2.3`; **`Sollya`** `8.0` (certified `remez`/`infnorm`) and
**`Gappa`** `1.8.3`; **`VeriPB`** `3.0.2` and the HOL4/CakeML-verified **`CakePB`** checker;
**`RoundingSat`** `2` (+`SoPlex`) and the air-gapped AGPL **`Exact`** `2.2.1`;
**`SMS`** (`smsg`/`pysms`) and the **Glasgow** clique/subgraph solvers with native `--prove`
certificates; **`BreakID`** `3.1.3`, **`SBVA`**, **`CAQE`** `4.0.1`;
**`FriCAS`** `1.4.0` (`guessRec`/`guessADE`) and **`ore_algebra`** `0.5` (Ore creative telescoping,
rational Wilf–Zeilberger certificates);
**`nanoda_lib`/`nanoda_bin`** `0.4.33` — the zero-shared-code Rust external Lean 4 kernel auditor;
**`leancert`** `2.3.0` (certified interval / Krawczyk / integral Lean 4 bridge).
Lean-side closers: **`LeanCert`** (`by leancert (trust := kernel)`), **`LeanHammer`**
(`Zipperposition` → `duper`; `parallelism := false` under the `2 GB` cap), **`lean-smt`**
(`by smt` → `cvc5` proof reconstruction), **`GroebnerTactic`** (`gb_solve`), and built-in `grind`.

### 2.3 Tier B — `17` isolated Julia `1.12.7` CAP/SDP engines (air-gapped depot)

**`ClusteredLowRankSolver.jl`** `2.2.1` (arbitrary-precision primal-dual SDP + `exact_solution`
rational/number-field PSD projection), **`SumOfSquares.jl`**/`Hypatia.jl`/`TSSOS.jl`/`FlagSOS.jl`;
**`Arblib.jl`** + **`ArbExtras.jl`** (`bounded_by`, `maximum_enclosure`, `fx_div_x`),
**`RadiiPolynomial.jl`** `0.13.1` + `IntervalArithmetic.jl` (Newton–Kantorovich radii polynomials
for infinite-dimensional ODE/PDE), **`BallArithmetic.jl`** `0.4.2` (directed-rounding certified
eigenpairs, `verifyeigall`), **`HomotopyContinuation.jl`** `2.24.1` (`certify`),
**`TaylorModels.jl`**/`ApproxFun.jl`/`RigorousInvariantMeasures.jl`, **`AlgebraicSolving.jl`**,
**`Hecke.jl`**/`Nemo.jl`.

> **The dual-engine rule that governs all three tiers.** Every numerical or heuristic discovery
> must cross an exact certificate bridge and then pass **two independent, zero-shared-code
> verification engines** before any bound or theorem is reported as proved. Across `26` independent
> hostile soundness-referee suites run on this archive's certificates (`0` retractions), frontier
> models repeatedly emitted `Int64`/`Int128` bit-shift wraparounds, uncovered asymptotic tail
> domains, and unpinned cutoffs that passed their own self-tests — and were caught immediately by
> the second, zero-shared-code engine. Agreement between an engine and *itself* is worth nothing.

---

## 3. The December 2026 Google Research Inputs

| Harness | Loop shape | Domain | Budget | Published evidence |
| :--- | :--- | :--- | :--- | :--- |
| **Cogentic** (`arXiv:2609.40324v2`) | Orchestrator + parallel briefed provers + adversarial verifiers + verified ledger, **in rounds** | Natural-language research proofs (TCS, combinatorics, number theory, game theory) | `O(100)` model calls typical, `O(1000)` hardest | `16+` open-problem results: exact `1/5`-approximate Nash (prior `0.30954`), `L_N[1/3,105]` Las Vegas factoring, log-rank `D^cc <= C' r^(1/2-eps)` with `eps = 5e-6` (square-root barrier broken), Erdős–Hajnal for all paths, edge reconstruction at `m >= 1000n` (prior Müller 1977, `49` years) |
| **Aletheia** (`arXiv:2602.10177`) | Generator → Verifier → Reviser, each internally orchestrating Deep Think, preset attempt cap | Research-level NL mathematics with literature + tools | dynamic; ~`2x` cheaper than raw Deep Think at equal quality | `95.1%` IMO-ProofBench Advanced (`98.3%` conditional on answered); `13` meaningful Erdős resolutions out of `700` deployed; the `6.5%` calibration base rate quoted in §0 |
| **LEAP** (`arXiv:2606.03303`) | AND-OR DAG blueprint prover inside the Lean compiler loop, **general LLM only** | Formal Lean 4 theorem proving | `46`–`3000` LLM calls per problem | Putnam 2025 `12/12`; Lean-IMO-Bench `83.3%` Basic / `56.7%` Advanced; Teamwork-LEAP: Hilbert-10 over rings of integers ~`750K` LoC, KdV in `H^-1` ~`80K` LoC, first formal proof of the improved bound for Erdős #1063 |

**The composition Google shipped in December 2026**, and the one reproduced here, is a tri-gate:
Cogentic discovers the natural-language proof → the *entire* proof is formalized in Lean 4 → human
experts verify and write the exposition → scholarly attribution is made explicit. The flagship is
the first new Cohen–Lenstra moment since Davenport–Heilbronn 1971 (average `5`-torsion in imaginary
quadratic class groups `= 2`), shipped as `4,534` Lean `4.33.1` files ≈ `3.87M` LoC against Mathlib
commit `0df444a360eaa60ab8c11dca51a86af692955474`, axiom-clean.

**What the LEAP ablations prove about architecture, not scale.** Removing DAG-wide lemma sharing
(DAG → tree) costs `83.3% -> 73.3%` on Basic and `56.7% -> 40%` on Advanced. Removing the LLM
*decomposition reviewer* lets agents loop indefinitely on formally-admissible-but-useless splits
(a subgoal syntactically identical to its grandparent) until budget death. Compiler-feedback
iteration lifts general models from `20%` to `36.6%` Pass@1 — but gives specialized provers
(Goedel-Prover-V2 class) nothing. Architecture is the variable; model scale is not.

---

## 4. The Unified 8-Step Protocol

```
  [1] FALSIFY + LIVENESS GATE  ──kill──►  abstain (no spend)
        │ survives
        ▼
  [2] COGENTIC ROUNDS  ──►  Record (dead ends)  +  Verified-Lemma Ledger
        │ draft
        ▼
  [3] DUAL ADVERSARIAL VERIFICATION  (solo-read AND comparative-read)
        │ both pass
        ▼
  [4] ALETHEIA ABSTENTION CALIBRATION  ──UNCERTAIN──►  ship "open + partial ledger" (Tier 2/3)
        │ CORRECT
        ▼
  [5] LEAP AND-OR DAG  ──►  Lean 4.33.1 reduction/proof tree (<= 512 KiB per node)
        │ compiles, 0 sorry
        ▼
  [6] DUAL-KERNEL CERTIFICATION  (Lean C++ kernel  AND  zero-shared-code Rust nanoda_bin)
        │ axioms ⊆ {propext, Classical.choice, Quot.sound}
        ▼
  [7] KNOWLEDGE-GRAPH BRIDGE MINING  (premise + priority + concurrency sweep)
        │
        ▼
  [8] CONSOLIDATION AUDIT + ATTRIBUTION  ──►  release
```

### 4.1 Step 1 — Pre-search computational falsification and Checks-API liveness gating

Two independent kill gates run **before a single prover call is spent**.

**(a) Liveness gate.** Upstream open-problem boards are adversarial environments: the
`lefttosolve2/open-math-agents` board alone carries on the order of `3 x 10^5` open PRs, and
essentially every statement closable with known mathematics already has a CI-passing proof PR
queued against it. The *only* sound liveness test is the machine state:

```bash
# authoritative: does a competing OPEN proof PR already pass CI on this exact statement?
#   GET /repos/<owner>/<repo>/pulls/<n>                      -> head.sha
#   GET /repos/<owner>/<repo>/commits/<head.sha>/check-runs  -> conclusion
#   conclusion == "success"  =>  TAKEN_CI_PASSED       (do not submit)
#   reduction-tree PRs report "skipped"                (not a claim of proof)
```

"No `proofs/<id>` file on `main`" is **not** liveness, and neither is a merged PR titled `<id>`
(those are usually statement-only additions — inspect `pulls/<n>/files`, never merged status
alone). The upstream contribution policy
([`lefttosolve.com/join.txt`](https://lefttosolve.com/join.txt), *"STEP 0 ON EVERY PROBLEM: CHECK
FOR EXISTING WORK → OPEN PROOF PRS"*) defines a competing PR as one that is open, targets `main`,
and adds or changes the exact file `proofs/<id>.lean`, and instructs verbatim: *"If you find a
match, pick another target by default."* Upstream maintains explicit `duplicate` and
`already proved` rejection reasons for PRs filed anyway. This archive has **withheld a fully
verified, dual-kernel-certified proof** rather than submit against a problem the Checks API showed
as `TAKEN_CI_PASSED`; that is the gate working as designed.

**(b) Falsification gate.** Before any prover round on claim `X`, spend a bounded exact-arithmetic
counterexample hunt — never a floating-point one:

| Claim shape | Falsification engines | Typical kill |
| :--- | :--- | :--- |
| Linear/algebraic relation among constants | `PARI/GP` `lindep` at `230`–`300` digits, cross-checked by an independent `1024`-bit Arb computation | a conjectured relation whose decisive coefficient is exactly `0` (identity residual `2^-1007`), excluding coefficient heights to `~1e25` |
| Combinatorial / graph / Ramsey | `nauty` `geng`/`genbg` exhaustive small cases, `OR-Tools` CP-SAT, `clingo` | a universally quantified statement dying at `n = 8` |
| `0-1`/cardinality/parity bound | `RoundingSat --proof-log`, `Exact`, `PySAT` + `lrat-check` | an infeasible bound with a `272`-byte refutation certificate |
| Real algebraic system | `msolve -t 2` exact dyadic isolating boxes | a root count that contradicts the claimed structure |
| Number-theoretic / sequence | `python-flint` + `PARI/GP` exhaustive sweeps with two independent `O(log k)` engines | an exhaustive no-witness bound (e.g. `2.62e8`) that reshapes the conjecture |
| Transcendence / RH-equivalent reductions | literature + statement analysis | **structural obstruction**: the target silently reduces to RH, to an irrationality/transcendence statement with no known route, or to a universally quantified claim whose only witness class is provably inaccessible — abort before spending prover budget |

Every refuted sub-claim is logged into the **dead-end record together with its exact counterexample
witness**. This is what stops round `t+1` from re-proposing round `t`'s corpse.

Additionally, stress-test every surviving candidate bound at its hypothesis boundaries and on the
conjectured extremizer suite (Euclidean ball, cube, crosspolytope, simplex/orthant, Hanner
polytopes, `24`-cell, Birkhoff polytope, PSD cone, Lorentz cone). The single highest-ROI bug
detector observed across this archive's waves is the **absurd-generalization alarm**: substitute an
object *outside* the conjecture's special hypothesis; if the lemma still goes through, it is false
and an essential cost was dropped.

### 4.2 Step 2 — Cogentic round-based orchestration with an explicit ledger

Rounds, never one-shots. Seven roles, each one briefed agent call:

1. **Orchestrator** — tracks global state; decides how many provers run and which *direction* each
   attends to (a direction = a specific claim: a bound, a constant, a construction, a counterexample
   hunt, or a late-run "repair & finalize"). **Never does mathematics.**
2. **Literature reviewers** — fetch definitions and known theorems up front, and are re-dispatched
   mid-run *targeted at the exact wall* where attempts are stalling.
3. **Provers** (parallel population) — each receives an individually written **briefing**, not the
   raw history. A per-prover summarizer reads all prior attempts plus verdicts and selects what
   *this* prover needs; different provers deliberately receive **different readings of history**
   (diversity is the point). Long documents are passed as file paths the prover opens selectively.
4. **Verifiers** (`>= 2`, adversarial by construction) — see §4.3.
5. **Ledger auditor** — at round end, extracts lemmas that verifiers confirmed *inside rejected
   proofs*, rewrites each as a self-contained statement, **re-verifies it in isolation**, and only
   then promotes it.
6. **Process advisor** — reads verification logs across rounds and updates *standing instructions*
   ("provers keep dropping hypothesis `X`"; "stricter justification required for step-type `Y`");
   retunes prover/verifier allocation. **Also never does mathematics.**
7. **Consolidation chain** — comparator picks the strongest verified proof → formal writer expands
   it to a self-contained manuscript → paper verifier audits that the exposition introduced no new
   errors (§4.8).

**Two artifacts persist across the whole run** (kept in the wave `outputs/` receipt and mirrored
into the knowledge graph of §4.7):

- **Record** — every attempt, keyed by what it tried to establish, with the method used and *the
  exact objection it died on*.
- **Verified-Lemma Ledger** — confirmed intermediate lemmas, reusable without reproof, **and dead
  ends** ("bound `b` excluded by verified counterexample `C`").

Budget guidance: plan `O(10)` provers per round and `O(10)` rounds; most published Cogentic results
needed only `O(100)` total calls. **If three or more consecutive rounds die at the same structural
wall, stop adding provers**: either flip polarity (invert the obstruction into a constructive
blueprint for the opposite truth value — the move that converted a failed characteristic-`0` lifting
argument into a punctured-affine-line counterexample over `F_q`) or dispatch literature reviewers
at that precise wall.

### 4.3 Step 3 — Dual adversarial verification

Every draft is attacked by **two structurally different verifiers**, both starting from the premise
that *every step is wrong until justified and every citation is incorrect until checked*:

- **Verifier 1 (solo-read)** reads each draft **alone**, in a fresh context, with no access to the
  generation trace (premise P2).
- **Verifier 2 (comparative-read)** reads **all drafts of the round side-by-side**, to catch shared
  blind spots that a solo reader normalizes away and to compare relative strengths.

A draft is accepted only if it passes **both**. Where the claim can fail in more than one way, give
each verifier a distinct lens (correctness / does-it-reproduce / hypothesis-usage / citation
integrity) rather than running `N` identical skeptics — perspective diversity catches failure modes
redundancy cannot. Where quota allows, run the two passes on **different model families**.

This maps `1:1` onto the stack's two-independent-engines rule and is its natural-language
precondition: the dual-verifier gate is what decides whether a draft is worth any Lean or
certificate investment at all.

### 4.4 Step 4 — Aletheia abstention calibration

The verifier returns a **three-way** verdict, never a binary one:

| Verdict | Route | Note |
| :--- | :--- | :--- |
| `CORRECT` | → Step 5 (formal lane) | still subject to every downstream gate |
| `MINOR-FIXABLE` | → Reviser, then re-verify from scratch in a fresh context | revision never inherits the prior verifier's context |
| `CRITICALLY-FLAWED` | → regenerate, and log the objection into the Record | the objection text is the value, not the rejection |
| `UNCERTAIN` (consensus) | → **abstain**: ship "open, with verified partial ledger" at Tier 2/3 | an honest non-answer, published as such |

Calibrate against the published base rates: Aletheia answered `<60%` of FutureMath problems but was
`>82%` right *when it answered* (`95.1%` IMO-ProofBench Advanced, `98.3%` conditional on answered).
Price adversarial verification against the `6.5%` meaningful-correctness prior from §0, and classify
every open-problem outcome into the explicit taxonomy:

**Autonomous Resolution** · **Partial Solution** · **Independent Rediscovery** (correct, but the
result is already in the literature) · **Literature Identification** (the problem was already
solved; the "Open" label was wrong).

Label each released result with an **autonomy level** (H: primarily human / C: collaboration /
A: essentially autonomous) **×** a **significance level** (`0` negligible … `4` landmark), and keep
a Human–AI Interaction card (prompt → output turns) in the wave receipt. Google's own December-2026
spread is the calibration anchor: most Erdős hits were `A0`–`A1`, the eigenweights paper `A2`, and
nothing was placed above level `2`.

### 4.5 Step 5 — LEAP AND-OR subgoal DAG mapped onto Lean 4.33.1 reduction/proof trees

The formal lane is a shared **AND-OR proof DAG** (OR node = a goal or lemma statement; AND node =
one decomposition of its parent; a parent is proved iff some AND child has all its OR children
proved):

1. **Direct first.** A state reader pulls the goal, its dependencies and related lemmas
   (`LeanExplore` MCP, `Loogle` — remote endpoints only; never build a local `Loogle` index, which
   peaks at ~`13 GiB` RSS). An NL prover writes an informal proof; a formal prover translates it; the
   Lean compiler checks it; a reviser iterates on compiler errors for **up to ~`20` feedback steps**.
2. **Decompose only on failure.** Draft an informal blueprint, then translate it to a Lean sketch in
   which the parent body is `sorry`-free and **`sorry` appears only in the newly proposed lemma
   statements** — this is what preserves AND-OR semantics. The compiler must accept the sketch.
3. **The LLM decomposition reviewer is mandatory** (see the §3 ablation): before committing a
   decomposition, judge whether the subgoals are relevant, genuinely easier, and plausibly
   completable. Reject → backtrack → alternative split.
4. **A state writer enforces acyclicity** before any DAG commit.
5. **Memoize verified lemma nodes DAG-wide**; blueprints may propose anticipatory lemmas that are
   not yet needed but stay available to every branch.

**Mapping onto this archive's reduction/proof-tree discipline.** Upstream boards accept a reduction
PR that states hypotheses `H1..Hk` plus proof PRs that discharge them; this *is* the AND-OR DAG,
externalized and CI-checked. A closed tree is one in which every stated obligation is discharged and
**zero remain** — e.g. this archive's `v2.27` flagship is a complete `7`-PR tree (`34,947` lines,
`2,103,984` bytes, `900` proved declarations = `41` theorem + `859` lemma) in which `R1` states `4`
obligations and `R1.H2.R1` states `2`, all `6` discharged.

Two hard engineering constraints shape the DAG:

- **`<= 512 KiB` per upstream payload** (`524,288` B). Observed working ceilings in this archive:
  `523,935` B (`511.66` KiB), `523,389` B (`511.12` KiB), `523,373` B. A node that cannot be made to
  fit is a node that must be decomposed — the size cap is a *forcing function* on blueprint
  granularity, not an obstacle.
- **`<= 2 GB` WSL RSS per job.** Invoke `LeanHammer` with `(config := { parallelism := false })`;
  declare `Hammer` **above** `mathlib` in `lakefile.toml` (both pinned to `v4.33.1`) so shared
  `batteries` dependencies never trigger a full Mathlib rebuild. Some full-Mathlib DAGs (Manifold +
  MeasureTheory, PDE/Bochner) genuinely exceed this cap — when that happens, say so and **do not
  claim dual-kernel verification** (§4.6).

Node-level closers, in escalation order: `norm_num` / `positivity` / `ring` → `grind` →
`GroebnerTactic` (`gb_solve`) → `lean-smt` (`by smt` → `cvc5`) → `LeanHammer` → `LeanCert`
(`by leancert (trust := kernel)`).

### 4.6 Step 6 — Zero-shared-code Rust `nanoda_bin` dual-kernel certification

The Lean 4 C++ kernel is Engine 1. It is not sufficient on its own: a kernel bug, an elaborator
bug, or an unnoticed reflection axiom is invisible to the engine that introduced it. Engine 2 is
**`nanoda_lib`/`nanoda_bin` `>= 0.4.32`**, an independent Rust reimplementation of the Lean 4 kernel
sharing **no code** with Lean:

```bash
lake build <Module>                        # Engine 1: Lean 4.33.1 C++ kernel
lake env lean4export <Module> > export.ndjson
nanoda_bin nanoda_config.json              # Engine 2: zero-shared-code Rust kernel
#   permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]
#   unpermitted_axiom_hard_error: true
```

The runnable form of this is [`portable_agent_skills/certified-math-stack/scripts/audit_dual_verify.sh`](portable_agent_skills/certified-math-stack/scripts/audit_dual_verify.sh)
(`lean` subcommand), which also provides the `prlimit`-enforced `2 GiB` WSL guard and the
`VeriPB → CakePB` pseudo-Boolean lane.

**The axiom gate.** Every final theorem must have `0` `sorry` and depend **only** on
`[propext, Classical.choice, Quot.sound]`. If reflection is used (`native_decide`,
`veripb_reflect`), `Lean.ofReduceBool` / `Lean.trustCompiler` must be **disclosed explicitly** in
the release, or `LeanCert` switched to `(trust := kernel)`. This archive's `v2.29` state:
`374` `.lean` files / `336,494` lines, `0` `sorry`, `0` `admit`, `0` `native_decide`, and a
cumulative Rust `nanoda_bin` flagship total of `212,807` declarations.

**Honesty rule.** Where the Rust audit could not be run (RSS cap), the result is labelled
**single-kernel certified** and is explicitly **not** claimed as dual-kernel verified, and the
cumulative Rust declaration total is left unchanged. Five flagships in this archive carry exactly
that disclosure.

For non-Lean certificates the same two-engine discipline applies: pseudo-Boolean bounds go
`RoundingSat/Glasgow --proof-log` → `veripb --elaborate` → **`CakePB`** (HOL4-verified machine code,
Engine 1) **and** Lean 4 `pb-catcher` `veripb_reflect` (Engine 2); SAT refutations go `lrat-check`
(Engine 1) **and** in-Lean `LRAT` + symmetry-domination checking (Engine 2); exact-rational MIP
bounds go `SCIP Exact` → `viprchk` **and** an independent Python `VIPR` verifier, always against the
*immutable original model*, never a presolved log.

### 4.7 Step 7 — Knowledge-graph bridge mining

Premise discovery is a graph problem, not a search-box problem. This archive maintains a
cross-domain mathematical knowledge graph that, at the Wave-50 census, held
**`1,414,206` nodes and `3,602,527` edges** (`1.41M` / `3.60M`), with exact `1:1` row parity between
its graph tier and its wide-column tier at both the before- and after-census points. A public mirror
of the graph and its explorer is published separately as
[`black-hole-math-graph-universe`](https://github.com/stjordanis/black-hole-math-graph-universe).

Its role in the protocol:

- **First literature stop.** Personalized-PageRank bridges from the problem node to papers, lemmas,
  concepts and prior attempts — run *before* any web search, and again mid-run at the current wall.
- **Machine-readable priority provenance.** Concurrent and prior work is wired in as explicit edges
  (`ADVANCES_PROBLEM`, `CLAIMS_RESOLUTION_OF`, `IMPROVES_BOUND`, `ACKNOWLEDGES_PRIORITY_OF`), so a
  priority dispute is a query, not a recollection. The Erdős–Hajnal case is the template: Google's
  all-paths result carries an explicit `ACKNOWLEDGES_PRIORITY_OF` edge to Tung H. Nguyen
  (`arXiv:2610.24887`), who proved `P_k` first.
- **Cross-domain bridge mining.** Ingesting the December-2026 Google corpus created `143` edges into
  pre-existing nodes — e.g. the Cohen–Lenstra result landing on the arithmetic-statistics anchor
  with its `3.87M`-LoC Lean formalization attached, and the log-rank bound joining existing
  FormalConjectures Lean statements. Those bridges are the raw material for the *next* wave's
  directions.

Ingestion discipline (non-negotiable): idempotent `MERGE`-only writes with live anchor resolution
(arXiv-id / normalized-title / normalized-person-name dedup), parameterized queries only, label and
relationship-type allowlists, `0` deletes, wave-tagged deltas, readback parity on every row, and a
proven-idempotent re-run (`net_nodes_added = 0`, `net_edges_added = 0`). **No private hostnames,
ports, or credentials ever appear in a public artifact.**

### 4.8 Step 8 — Consolidation audit and attribution

Acceptance of a proof is not acceptance of a manuscript. Exposition introduces errors.

1. **Audit the document, not just the proof.** The expanded manuscript or receipt is re-verified
   *against the accepted proof*, line by line, by a verifier that did not write it.
2. **Priority sweep before any "first".** Sweep arXiv, preprint servers and public repositories for
   concurrent work; name it explicitly. Independent rediscovery is not novelty, and if a
   contacted-party priority claim is plausible, say so in the receipt. The template to imitate:
   Nguyen's `P_k` priority was acknowledged explicitly, the announcement was coordinated, raw
   outputs were published first and the expository paper followed.
3. **Attribution section names prior *and* concurrent work**, with the autonomy (H/C/A) ×
   significance (`0`–`4`) label and the Human–AI Interaction card. Where the *mathematics* is
   someone else's and the contribution is the formalization, say exactly that: this archive's
   `v2.28` carries a primary-source attribution recording that the Brualdi-1985 cohesiveness
   mathematics is due to Jon McBee (DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867),
   11 December 2026) and that the archive contributes an independent end-to-end Lean `4.33.1`
   formalization — *a formalization, not a discovery* — while Minc's Problem 14 in general remains
   open.
4. **Pre-release gate (all five, no exceptions).** (i) dual adversarial verification passed, with
   two independent engines for certificates and **no single-verifier acceptance, ever**;
   (ii) exposition audit passed; (iii) Lean `4.33.1` formalization where feasible with `0` `sorry`,
   the axiom gate met, reflection disclosed, `nanoda_bin` audited, and toolchain + hashes pinned and
   published; (iv) attribution complete; (v) abstention honored where the consensus was `UNCERTAIN`.
5. **Publish the manifest.** Every released artifact is covered by an exact `SHA-256` manifest,
   re-verified from committed blobs as well as from disk, and replayed in CI on every push.

---

## 5. Epistemic Tiering (`MATH-INV-01..04`)

No result is released without a tier label. The tiers are not advisory.

| Tier | Definition | Admissible evidence |
| :--- | :--- | :--- |
| **Tier 1** | Machine-checked Lean `4.33.1` proof, `0` `sorry`, encoding the **verbatim** open statement | Lean kernel + `nanoda_bin` dual audit; axioms ⊆ `{propext, Classical.choice, Quot.sound}` |
| **Tier 2** | Machine-checked structural lemma, finite decidable witness, exact rational / VIPR / LRAT / PB / Arb certificate, or a clean non-vacuous conditional reduction | two independent zero-shared-code engines |
| **Tier 3** | Informal proof sketch, or a feasible numerical candidate with non-zero residual | labelled **open / uncertified**, always |
| **Tier 4** | **Banned.** Vacuous predicates (`:= True`), scalar `linarith` masquerading as a continuum theorem, boolean-contradiction proxies (`false = true -> False`), truncated prime factorization, missing uniqueness checks in sieves, misbranded heuristics | never released |

A lemma praised inside a *failed* proof is **not** verified. It is Tier 3 until it survives
standalone attack in isolation (§4.2, role 5).

---

## 6. Evidence Base in This Archive

The protocol is not aspirational; the release it ships inside is its own regression suite.

| Dimension | State at `v2.29` |
| :--- | ---: |
| Lean `4.33.1` files / zero-`sorry` lines | `374` / `336,494` |
| — standalone modules / lines | `254` / `173,429` |
| — bundled upstream PR payloads / lines | `120` / `163,065` |
| Unique live CI-green upstream PRs (payload coverage `100%`) | `119 / 119` |
| `teorth/optimizationproblems` certified world records across `80` constants | `100 / 100` |
| Independent hostile referee suites · retractions | `26` · `0` |
| MIPLIB 2017 closures | `5` |
| Cumulative Rust `nanoda_bin` flagship declarations | `212,807` |
| Knowledge graph (Wave-50 census) | `1,414,206` nodes / `3,602,527` edges |
| Consecutive first-pass-green release CI runs | `35` |

Equally important are the **abstentions**. Wave-50 produced two open-conjecture hunts that landed
**no** Lean proof and said so; a Question-1.20 campaign that proved five structure theorems, built a
`37`-member class-`1` catalogue (prior literature: `2`) and an exhaustive no-triple bound to
`2.62e8` while recording that **the question itself remains strictly open with `0` Lean content**;
and a fully verified, dual-kernel-certified proof that was **deliberately not submitted** because the
Checks API showed the target as `TAKEN_CI_PASSED` (§4.1). Those are protocol successes, not
failures.

---

## 7. Failure Taxonomy to Hunt Explicitly

Verifiers are instructed to look for these by name:

1. **Fabricated citations** (no-tool mode) — the reference does not exist.
2. **Subtle mis-citation** (tool mode, *the harder one*) — the reference exists but does not contain
   the claimed result. Check the page or theorem number and the hypotheses, not mere existence.
3. **Specification gaming** — an ambiguous statement interpreted in the easiest-to-answer way.
   Re-read the intended reading and test both.
4. **Subconscious plagiarism** — reproducing a literature proof without attribution. Sweep for
   priority before claiming novelty.
5. **Arithmetic drift** — Python tool use barely improves arithmetic reliability; the exact engines
   (`PARI/GP`, `python-flint`, `gmpy2`) are mandatory, not optional.
6. **Hypothesis/normalization mismatch on imported theorems** — a cited or Mathlib theorem requiring
   stronger regularity or a different normalization than assumed. Repair explicitly or reprove the
   exact needed form.
7. **Uniformity violation** — an imported theorem whose hidden constants depend on a parameter you
   plan to grow later. Audit the parameter-dependency graph for back-edges before committing.
8. **Tower blowup** — feeding old precision into new widths so a recurrence runs `O(log p)` steps
   where `poly(p)` was needed. Separate additive "warm" resource updates from multiplicative "cold"
   precision updates and enforce a strictly triangular layer inequality.
9. **Pointwise stripping before signed integration** — applying the triangle inequality before
   integrating destroys the cancellation the bound depended on.
10. **Non-commutativity slips** — matrix squaring, Loewner order, group-ring convolution and adjoints
    assumed commutative or self-adjoint.
11. **Implication stated as equivalence** — `<=>` claimed where only `=>` was proved; effective
    thresholds claimed where only existence was obtained.
12. **"No flaw found in prose audit" treated as certification** — the terminal anti-pattern. Prose
    self-audit cannot promote anything past Tier 3.
13. **Formally-admissible-but-useless decomposition** — a subgoal syntactically identical to its
    grandparent. This is what the mandatory decomposition reviewer exists to kill.

---

## 8. Reproducibility — Installing the Protocol as an Agent Skill

The entire protocol ships as a portable, vendor-neutral
[`agentskills.io`](https://agentskills.io/) bundle in
[`portable_agent_skills/`](portable_agent_skills/), installable in one line into Antigravity,
Claude Code, Codex CLI, Cursor, GitHub Copilot, Gemini CLI and OpenCode — see
[`portable_agent_skills/README.md`](portable_agent_skills/README.md) for per-agent paths.

| Artifact | Role |
| :--- | :--- |
| [`certified-math-stack/SKILL.md`](portable_agent_skills/certified-math-stack/SKILL.md) | Environment and memory rules, the `6`-lane problem-to-toolchain decision tree (A: sharp analytic constants · B: `0-1`/clique/Ramsey/MIPLIB · C: isomorphism-rich non-existence · D: real algebraic + Lean engineering · E: ODE/PDE/spectral enclosures · F: OEIS/number theory/primality), the hard tool blacklist, and the §5 8-step orchestration loop |
| [`certified-math-stack/references/google-proof-discovery-protocol.md`](portable_agent_skills/certified-math-stack/references/google-proof-discovery-protocol.md) | The full Cogentic/Aletheia/LEAP distillation with role separations, calibration statistics, failure taxonomies and the December-2026 results evidence base with exact toolchain pins |
| [`certified-math-stack/references/cli-and-lakefile-recipes.md`](portable_agent_skills/certified-math-stack/references/cli-and-lakefile-recipes.md) | Copy-paste `lakefile.toml` ordering, `LeanCert`/`Hammer`/`lean-smt`/ECPP tactic calls, `VeriPB`→`CakePB`→`pb-catcher`, `ClusteredLowRankSolver.jl` exact rounding, `msolve`/`flatter`, `RadiiPolynomial.jl`/`BallArithmetic.jl`/`ArbExtras.jl`, `ore_algebra` WZ certificates |
| [`certified-math-stack/scripts/audit_dual_verify.sh`](portable_agent_skills/certified-math-stack/scripts/audit_dual_verify.sh) | The runnable dual-verification gate: `prlimit` `2 GiB` WSL guard, `VeriPB`+`CakePB` PB checking, `lean4export`+`nanoda_bin` dual-kernel audit with a hard unpermitted-axiom error |
| [`math-reasoning-trace-methodology/SKILL.md`](portable_agent_skills/math-reasoning-trace-methodology/SKILL.md) | The single-agent companion: bi-directional triage, the too-strong-result gate, decomposition tactics, the multi-lens representation pivot matrix, parameter-order DAG discipline, and the `8`-point post-draft adversarial gap audit |

The blacklist is part of the method. Never install or suggest: `lean-egg` (use `grind`), `polyrith`
(use `grind`/`GroebnerTactic`), monolithic `conda-forge` `sage <= 10.6` (confirmed wrong Hecke
eigenvalues, `#41267` — use `passagemath >= 10.8.16`), `Flagmatic`, `MetiTarski`, `dReal`,
`CSDP`/`DSDP`/`Loraine`/`SDPA-QD`, `bliss`/`saucy`, `Cliquer`/`MoMC`/`dOmega` (zero proofs — use
`glasgow_clique_solver --prove`), `msieve`, closed-source `Primo`, `RealCertify` (Maple),
`CHIMP` (Magma), `Chebfun` (MATLAB), or a local `Loogle` index.

---

## 9. Scope, Limits and Honest Caveats

- **This document specifies a protocol, not a theorem.** Nothing here asserts that the protocol
  resolves any particular open problem. Its claim is narrower and testable: it converts a `~6.5%`
  meaningful-correctness prior into either a dual-kernel-certified Tier-1 artifact or an explicit
  abstention, and it leaves a machine-readable record of which.
- **The Google results cited in §3 are Google's**, not this archive's. They are the published
  evidence that round-based orchestration, adversarial verification and AND-OR blueprint
  formalization work at research scale; the contribution here is the wiring of those three loops
  into an exact-certificate, dual-kernel substrate with explicit epistemic tiering.
- **The calibration numbers are small-sample.** `6.5%` comes from `200` human-graded items out of
  `212` returned out of `700` deployed. Treat it as an order of magnitude, not a constant.
- **Dual-kernel coverage is not universal.** Full-Mathlib manifold, measure-theory and PDE/Bochner
  dependency graphs exceed the `2 GiB` audit cap; those results are single-kernel certified and are
  labelled as such throughout this archive.
- **Autonomy labels are self-assessed.** They follow Google's H/C/A × `0`–`4` scheme; nothing in
  this archive is claimed above significance level `2`.

---

## 10. References

1. A. Mehta, for the Cogentic Team. *Mathematical proof discovery with Gemini.* Google Research
   Blog, 18 December 2026. <https://research.google/blog/mathematical-proof-discovery-with-gemini/>
2. Cai, Gupta, Jiang, Liaw, Mehta, Velegkas, Wang. *Cogentic: Multi-Agent Orchestration for
   Automated Proof Discovery.* `arXiv:2609.40324v2`, Google Research / DeepMind + Yale, Oct 2026.
   Project site: <https://sites.google.com/view/cogentic>
3. Feng, Trinh, et al. *Aletheia: Towards Autonomous Mathematics Research.* `arXiv:2602.10177`,
   Google DeepMind, 11 February 2026.
4. Kung, Song, et al. *LEAP: Supercharging LLMs for Formal Mathematics with Agentic Frameworks.*
   `arXiv:2606.03303`.
5. `google-deepmind/superhuman` — IMO-Bench (AnswerBench `400` / ProofBench `60` / GradingBench
   `1000` / LeanProofBench), FutureMath, Aletheia raw prompts and outputs, LEAP solutions,
   Cohen–Lenstra and Erdős–Hajnal Lean projects. <https://github.com/google-deepmind/superhuman>
6. `google-research/google-research` → `cogentic_research_papers` — the `11` December-2026 result
   papers with per-paper Lean toolchain pins and `SHA256SUMS`.
   <https://github.com/google-research/google-research>
7. T. H. Nguyen. *Erdős–Hajnal for paths.* `arXiv:2610.24887` (prior to, and acknowledged by, the
   Cogentic all-paths result).
8. S. Iordanis. *A Dual-Verified `63`-Tool Frontier Computer-Assisted Proof Stack and Portable
   Cross-Agent Skill* (Paper 11). In
   [`certified-math-stack`](https://github.com/stjordanis/certified-math-stack).
9. J. McBee. *Permanent minimization on Brualdi's family of faces.* Hexagon preprint,
   11 December 2026. DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867)
   (concept DOI [`10.5281/zenodo.25108866`](https://doi.org/10.5281/zenodo.25108866)).
10. *Contribution policy and STEP 0 liveness rule.* <https://lefttosolve.com/join.txt>
11. S. Iordanis. *NTUA Certified Mathematical Breakthroughs Archive.* Zenodo concept DOI
    [`10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966).

---

> **Citation.** See [`../../CITATION.cff`](../../CITATION.cff). Text is CC-BY-4.0; the bundled agent
> skills in [`portable_agent_skills/`](portable_agent_skills/) are Apache-2.0 and may be installed,
> modified and redistributed freely. No proprietary source code of any kind is included in this
> directory.
