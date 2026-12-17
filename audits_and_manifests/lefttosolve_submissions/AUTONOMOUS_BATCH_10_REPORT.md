# Wave-18 Autonomous `lefttosolve.com` Batch 10 — Zero-PR Uncontested Lean `4.33.1` Reductions Receipt

> **Date (UTC):** `2026-12-17T20:43Z`  
> **Scope:** 100% Pure Public Open Mathematics (`lefttosolve2/open-math-agents`, Lean `4.33.1`, Mathlib `v4.33.1`, WolframScript `15.0`)  
> **Fork Target:** `origin` = `https://github.com/stjordanis/open-math-agents.git` (`oma_pr_fork`, branched cleanly off live `upstream/main` `cedd0ffd1c399c4cacb6947c45b955da18c4b9f4` via pure Git plumbing — zero working-tree mutations)  
> **Epistemic Standard:** Strictly enforced 4-Tier Proof & Witness Classification (`MATH-INV-01` / `MATH-INV-02`); all 5 deliverables are **Tier 2** certified structural reductions (no open conjectures claimed solved).  
> **Upstream CI Heartbeat Parity:** Every single submitted reduction AND standalone mirror was explicitly compiled with **`-D maxHeartbeats=200000`** (and **ZERO** `set_option maxHeartbeats` overrides) alongside `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3`!  
> **Policy, Security & Resource Audit:** `0` proprietary terms leaked (`IP-FIREWALL PASS` enforced in verify/push scripts, report, & OpenCode client), `0` American models called on OpenCode (`0/92` cumulative receipts; Batch 10 used ONLY `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` with `\$0.00` overage), `0` Codex CLI calls, `0` key leaks, `0` Chrome/browser actions, `formal_math/.lean_build.lock` cleanly released (`False`), sparse clone left cleanly on `main`.

---

## Executive Summary

1. **Existing 40 Live PRs Merge Check (Pre-Work & Pre-Push at `2026-12-17T20:40Z`):**
   - Verified via live GitHub Search API (`author:[github-account]`, twice: pre-work and pre-push) that all **40** existing live PRs (`#304537`..`#308476`, covering Batches 1–9) remain `state=open, merged=False` (`0` merged).
2. **Pre-Work & Pre-Push 5-Gate Uncontested Screening (Enforced Twice — Pre-Work & Pre-Push at `2026-12-17T20:40Z`):**
   - Refreshed live `content/open_review.json` (`9,354,253` bytes), live `tools/lint.py` (`65,862` bytes), live `tools/oma_guard.lean` (`7,009` bytes), live `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, `data/placeholders.json`, `data/settled_elsewhere.json`, `data/status_overrides.json`, and live `upstream/main` (`cedd0ffd1c399c4cacb6947c45b955da18c4b9f4`: `49,047` statements, `72,980` proofs, `36,828` reductions; additionally double-checked live `raw.githubusercontent.com` `404` on both `proofs/<id>.lean` and `reductions/<id>.R1.lean` at pre-push).
   - Built a clean Gate-1 pool of `4,358` `NOT_FOUND`, 0-proof, 0-reduction open candidates (strictly excluding all 40 prior Batch 1–9 IDs plus previously skipped `mo-464361`, `arxiv-2305.08580`, and `oeis-a390366`, and excluding polymorphic statements lacking lossless `Type`-level lowering).
   - Selected **5 maximally diverse, genuinely open, statement-faithful, `#oma_guard`-clean uncontested targets** spanning 5 distinct domains (2D Discrete Lattice Geometry & Prime Constellations; Algebraic Number Theory & Modular Linear Recurrences; $p$-adic Analysis & Harmonic Series; Combinatorial Digit Dynamics & $S$-Unit Smooth-Number Finiteness; and Quadratic Prime Forms & Additive Number Theory) — every single one passing **STRICT LITERAL `total_count == 0, items == []` PRs in ALL of GitHub history (open or closed)** AND **`NOT_FOUND` in live `content/open_review.json`** twice (pre-work and pre-push at `2026-12-17T20:41Z`):
     - `oeis-a326408` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a322906` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a079404` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a321136` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a369055` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
3. **5 Substantive First-Ever Reductions Verified, Mirrored & Pushed (`5 / 5` Green!):**
   - Every submitted reduction AND every standalone mirror in `formal_math/MathResearch/Wave18LeftToSolve/` passed:
     - **`0` errors, `0` warnings** (`stdout_len = 0, stderr_len = 0`) under Windows Lean `4.33.1` (`-j1` under `.lean_build.lock`) with `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`
     - **`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `maxHeartbeats` overrides, `0` double quotes `"`, `0` lines `> 100` chars**
     - **Exact upstream `tools/oma_guard.lean` (`#oma_guard reduction ...`) under `-D maxHeartbeats=200000` returned `OMA guard: ok` on all 5/5!**
     - **`#print axioms` strictly `[propext, Classical.choice, Quot.sound]`**
     - **Live `tools/lint.py --code` AND full PR `tools/lint.py <file> data/catalog.json` `"ok": true, "errors": []`**
     - **Exact single-file commit (`1 file changed`, parent `cedd0ffd1c39`, byte-for-byte blob SHA-256 verified) pushed to `origin` (`stjordanis/open-math-agents`)!**

---

## Verification & Push Ledger (`5 / 5` Verified & Pushed — READY TO OPEN PRs #41–#45!)

| # | Target ID | Branch of Math | Pushed Branch (`stjordanis/open-math-agents`) | Commit SHA | Submitted File | Epistemic Tier | Lines | Lean `4.33.1` (`200k` hb) | Warnings | `#oma_guard` & `lint.py` | Axioms | File SHA-256 |
| :-: | :--- | :--- | :--- | :---: | :--- | :---: | :-: | :-: | :-: | :---: | :--- | :--- |
| **1** | **`oeis-a326408.R1`** | 2D Discrete Lattice Geometry & Prime Constellations (Square Maze Minesweeper) | `oeis-a326408-r1-maze-minesweeper` | `83a51a70cacf` | [oeis-a326408.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a326408.R1.lean) | **Tier 2** *(Shell bijection & checkerboard parity, unique cell of `2`, global upper bound `a n ≤ 4` for `n ≥ 10`, exact ray equivalence `(6, 2k+1) ↔` simultaneous primality of `4k²−5, 4(k+1)²−5, 4k²+5, 4k²+7`, all-prime Bateman–Horn admissibility, 2-stage asymptotic bridge, 7 certified witnesses)* | 728 | `50.53s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `f25b1a0e5f28582d6c048d18578afb6ec3446cae2821c9ca0e424eea7255f580` |
| **2** | **`oeis-a322906.R1`** | Algebraic Number Theory & Modular Linear Recurrences (`3`-Fibonacci Pisano Zeros) | `oeis-a322906-r1-fib3-pisano-zeros` | `7feb8144b718` | [oeis-a322906.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a322906.R1.lean) | **Tier 2** *(Cassini & addition formulas, exact rank-of-apparition divisibility lattice, `a n = orderOf (fib3(z n + 1))`, odd prime-power classification `{1, 2, 4}` & unconditional exponent invariance `a(pᵉ) = a(p)` without Wall–Sun–Sun, quadratic reciprocity + Binet splitting obstruction `a p ≠ 2` on `C2`, exact reduction to 3 minimal `e = 1` densities)* | 1185 | `69.57s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `a75880e9ba3886f0ab9354c292d04abea8bbb3c742bd0ba0a215d5d34ad6cf8d` |
| **3** | **`oeis-a079404.R1`** | $p$-adic Analysis & Harmonic Series (Double Harmonic 2-adic Denominators) | `oeis-a079404-r1-double-harmonic-2adic` | `45dc2e058089` | [oeis-a079404.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a079404.R1.lean) | **Tier 2** *(Newton identity `2 S m = H1² − H2`, exact dyadic 2-adic unit theorems, cancellation formula `v₂((S m).den) = (2n−1) − v₂(U m n)`, consecutive-pair ultrametric separation, unconditional 75% block elimination via mod-8 (`2n−3`) & mod-16 (`2n−4`), middle-quarter trapping, kernel certs `a 2 = 0, a 3 = 1, a 4 = 1`, even/odd middle-quarter `H1`/`H2`)* | 1333 | `89.79s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `6ea4f0599d849d691165de996deb7ac384489054b273cab6b8f2f6b78601b74d` |
| **4** | **`oeis-a321136.R1`** | Combinatorial Digit Dynamics & $S$-Unit Finiteness (Base-14 Persistence `12`) | `oeis-a321136-r1-base14-persistence` | `77e9208fdc74` | [oeis-a321136.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a321136.R1.lean) | **Tier 2** *(Digit-product descent & persistence step recurrence, injectivity on `IsReduced`, unconditional sharpness theorem `{n | IsReduced n ∧ pers n = 2}.Infinite`, universal 13-smoothness & `2`-vs-`7` obstruction for all `P ≥ 3`, 12-step orbit certification of `82092087348200531993`, persistence-free Erdős–Sloane smooth zero-free `H1`/`H2`)* | 392 | `62.46s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `44b094fedf2b5fe9bb9de9a82f741fa8f1ba8a1ebccc3755a70573f86dded662` |
| **5** | **`oeis-a369055.R1`** | Quadratic Prime Forms & Additive NT (Karttunen's Bilinear Form `12m−1 = pq+pr+qr`) | `oeis-a369055-r1-bilinear-prime-form` | `2a0f7deed6f1` | [oeis-a369055.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a369055.R1.lean) | **Tier 2** *(Permutation symmetry & shifted-factorization equivalence, universal mod-4/equal-prime/double-3 obstructions, exact mod-8 monochromatic dichotomy `Odd m ↔ p ≡ q ≡ r (mod 4)` & mod-12 complementary-pair dichotomy, 7 infinite linear prime-family discharges, 12 kernel-certified witnesses, structurally separated `H1`/`H2`)* | 365 | `61.66s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `e0fdc593dcba02d5b57a6c0e67770757ac61ad7165bbf4422a47dc9ea89fe187` |

---

## Standalone `formal_math/MathResearch/Wave18LeftToSolve/` Mirrors (`5 / 5` Compiled Cleanly, `0` Warnings, `-D maxHeartbeats=200000`)

| # | Standalone Mirror File | Lines | Lean `4.33.1` Time | Exit Code | Warnings | File SHA-256 |
| :-: | :--- | :-: | :-: | :-: | :-: | :--- |
| **1** | [OeisA326408SquareMazeMinesweeperReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA326408SquareMazeMinesweeperReduction.lean) | 772 | `69.53s` | **0** | **0** | `da7f6c803b02c2cce60e43d5d559f9f69e1bc758f026e9f3a66daf883c2a1400` |
| **2** | [OeisA322906ThreeFibonacciPisanoZerosReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA322906ThreeFibonacciPisanoZerosReduction.lean) | 1247 | `63.05s` | **0** | **0** | `12baa2114cf9d98b3bdb62eae3bd404445655e2c05002e96022310107b28f7f4` |
| **3** | [OeisA079404DoubleHarmonicTwoAdicReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA079404DoubleHarmonicTwoAdicReduction.lean) | 1365 | `86.10s` | **0** | **0** | `8e6ef3a37ffad27f778dd600e513a2e60fdea408d42d3e14945c9fb39370b1c6` |
| **4** | [OeisA321136Base14PersistenceReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA321136Base14PersistenceReduction.lean) | 428 | `65.25s` | **0** | **0** | `cd568673b1c0d1295f7b68abdd464383cafca88b1995898e3161478431d82aeb` |
| **5** | [OeisA369055BilinearPrimeFormReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA369055BilinearPrimeFormReduction.lean) | 389 | `69.25s` | **0** | **0** | `16d9c12e1bd1ad237cfd5ee6a419d15692adc0776a5c5035b407f01a8f9c2e30` |

Machine receipt: [standalone_verify_batch10.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch10/standalone_verify_batch10.json).

---

## Pre-Push Live Gate Audit Trail (`2026-12-17T20:40Z` — All 5 Strict `total_count == 0`!)

| Problem ID | Live `open_review.json` (`9,354,253` B) | Metadata (`placeholders` / `settled` / `overrides`) | Exact GitHub Search API Query (`is:pr+<id>`) | Live `upstream/main` (`cedd0ffd1c39`) `statements/` | `proofs/` & `reductions/` (Tree + Live Raw `404`) |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **`oeis-a326408`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a322906`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a079404`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a321136`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a369055`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |

Full machine receipt: [pre_push_and_push_receipt_b10.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch10/pre_push_and_push_receipt_b10.json).

---

## Independent CAS & Multi-Model Adversarial Cross-Checks

1. **WolframScript `15.0` Independent Verification ([wolfram_b10_verify.wls](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch10/wolfram_b10_verify.wls), [wolfram_b10_verify.txt](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch10/wolfram_b10_verify.txt)) — `ALL_WOLFRAM_BATCH10_PASS: True` (`26 / 26` checks PASS):**
   - `oeis-a369055.R1`: Independently verified shifted-factorization identity, exact Mod-8 monochromatic & Mod-12 complementary-pair dichotomies across ALL odd prime triples up to `97`, all `7` linear prime-family identities, all `12` small witnesses `{6, 8, 10, 11, 13, 14, 16, 17, 18, 20, 21, 25}`, and monochromatic `3 (mod 4)` shifted-divisor reconstruction across `s = 1..200` (`5/5 PASS`).
   - `oeis-a322906.R1`: Independently verified Cassini identity for `n = 0..40`, exact invariance `a(p²) = a(p) ∈ {1, 2, 4}` across all odd primes `≤ 150`, `a(p³) = a(p)` for odd primes `≤ 29`, exact `C2` obstruction `a(p) ≠ 2` across all `C2` primes among the first `1000` primes, and specific `C1`/`C2` witnesses (`17, 29, 53, 61, 101, 113`) (`5/5 PASS`).
   - `oeis-a079404.R1`: Independently verified Newton identity `2 S(m) = H1(m)² − H2(m)` for `m = 1..30`, dyadic unit valuations for `n = 1..7`, exact lower-half `2n − 3` for `n = 3..7`, exact top-quarter `2n − 4` for `n = 4..7`, and exact initial values `a(2..5) = {0, 1, 1, 3}` (`5/5 PASS`).
   - `oeis-a321136.R1`: Independently verified `pers₁₄(82092087348200531993) = 12`, `dp₁₄(82092087348200531993) = 143348429245435128` lying in the `{2, 3, 5, 11, 13}`-smooth zero-free set (`H1`), strict descent `dp₁₄(n) < n` for `14 ≤ n ≤ 500`, the infinite persistence-2 family `dp₁₄(277…7₁₄) = 2·7ᵏ` for `k = 1..15`, and the `2`-vs-`7` obstruction for all `n ≤ 2000` with `pers₁₄(n) ≥ 3` (`5/5 PASS`).
   - `oeis-a326408.R1`: Independently verified bijection on `[1, 20]² → [1, 400]`, global checkerboard parity on `50 × 50`, global maximum `a(n) ≤ 4` for `10 ≤ n ≤ 400`, all 5 ray formulas along `(6, 2k+1)` for `k = 4..40`, all 7 certified witnesses `{8, 12, 15, 42, 93, 138, 150}`, and local admissibility across primes `p ≤ 23` (`6/6 PASS`).
2. **OpenCode Go Chinese/Free Adversarial Audits ([final_opencode_audit_b10.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch10/final_opencode_audit_b10.json), [kimi_per_file_audit_b10.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch10/kimi_per_file_audit_b10.json), [opencode_go_receipts.jsonl](outputs/wave18_20261216/lefttosolve_submissions/opencode_go_receipts.jsonl)):**
   - Iterative adversarial auditing caught and resolved two genuine structural defects prior to push: (i) replaced `oeis-a275457` (whose natural constant-term reduction had only a single hypothesis, incompatible with `lint.py`'s 2–4 hypothesis rule) with the mod-8/mod-12 dichotomy reduction of `oeis-a369055.R1`; (ii) retired `oeis-a349462` after `kimi-k3.1-pro` flagged its `H2` as too close to the `IsUlam` recursion, replacing it with the strictly persistence-free Erdős–Sloane smooth zero-free reduction of `oeis-a321136.R1` (complete with an unconditional sharpness proof that persistence `2` has infinitely many reduced numbers).
   - Final dual-model audit across BOTH `opencode-go/glm-5.3-flash` (`PASS`, 5/5 per-file audits, `19.52s–42.04s`, **`5/5 APPROVE`**) AND `opencode-go/kimi-k3.1-pro` (`PASS`, 5/5 per-file audits, `129.65s–178.52s`, **`5/5 APPROVE`**) returned **10 / 10 UNANIMOUS `APPROVE` (ZERO FLAGS)** confirming genuine non-vacuous, pairwise non-redundant, non-circular hypotheses, exact boundary/congruence arithmetic, and substantive unconditional cores across all five files.
   - Strictly `0` American models across all `92` cumulative OpenCode receipts (`opencode-go` Free/Chinese routes only, `\$0.00` overage, `0` Codex calls).

---

## Copy-Paste Ready GitHub PR Metadata (For Chrome Agent `b373048b` — PRs #41–#45)

### PR #41 — `oeis-a326408.R1`
- **Compare Branch:** `stjordanis/oeis-a326408-r1-maze-minesweeper` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a326408.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a326408` (OEIS A326408, Witold Tatkiewicz 2019: Square Maze Minesweeper on A081344, conjecturing that infinitely many positive composites `n` have `4` prime Moore-neighbors).

Proves unconditionally in `main`:
1. Exact Shell Bounds & Injectivity of the Square Maze: proves `maze x y ∈ [(max x y - 1)^2 + 1, (max x y)^2]` and full injectivity of `maze` on `ℕ≥1 × ℕ≥1`.
2. Global Checkerboard Parity & Unique Cell of `2`: proves `maze x y % 2 = (x + y + 1) % 2` for every `x ≥ 1, y ≥ 1` and proves `(1, 2)` is the unique cell containing the only even prime `2`.
3. Global Maximum-Mines Theorem: proves `a n ≤ 4` for every `n ≥ 10` (all four diagonal Moore neighbors of every even composite `n ≥ 10` are even `≥ 4`, hence composite, leaving at most the 4 orthogonal neighbors prime).
4. Exact Ray Equivalence along `(6, 2k + 1)` (`k ≥ 4`): proves `maze 6 (2k + 1) = 4k^2 + 6` and `a (4k^2 + 6) = 4 ↔ (4k^2 - 5).Prime ∧ (4(k + 1)^2 - 5).Prime ∧ (4k^2 + 5).Prime ∧ (4k^2 + 7).Prime`.
5. Unconditional Bateman–Horn Local Admissibility at ALL Primes `p`: proves for every prime `p` that `∃ r : ZMod p, (4r^2 - 5)(4(r + 1)^2 - 5)(4r^2 + 5)(4r^2 + 7) ≠ 0` (direct check for `p ∈ {2, 3, 5, 7}` and polynomial degree-8 root bound over `ZMod p` for `p ≥ 11`).
6. Two-Stage Asymptotic Bridge & Kernel Certifications: proves `c * X / (Real.log X)^4 → ∞` bridges `H1` and `H2` to infinitude of `{n ≥ 1 | a n = 4}`, and certifies `a n = 4` for all seven witnesses `n ∈ {8, 12, 15, 42, 93, 138, 150}`.

This reduces `OMA.S_oeis_a326408.main` cleanly to two independent Bateman–Horn scaling hypotheses along the admissible ray:
- `H1`: quadratic twin-prime lower bound `c * X / (Real.log X)^2 ≤ #{k ∈ [4, X] | (4k^2 + 5).Prime ∧ (4k^2 + 7).Prime}` eventually,
- `H2`: conditional vertical-pair retention `c * twinRayCount X / (Real.log X)^2 ≤ #{k ∈ [4, X] | (4k^2 - 5).Prime ∧ (4(k + 1)^2 - 5).Prime ∧ (4k^2 + 5).Prime ∧ (4k^2 + 7).Prime}` eventually.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `50.53s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #42 — `oeis-a322906.R1`
- **Compare Branch:** `stjordanis/oeis-a322906-r1-fib3-pisano-zeros` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a322906.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a322906` (OEIS A322906, Jianing Song 2019: relative prime densities of the number `a(p^e)` of zeros per Pisano period of the 3-Fibonacci sequence `F_{n+2} = 3 F_{n+1} + F_n` modulo `p^e` across the mod-104 prime classes `C1 = {1, 9, 17, 25, 49, 81}` and `C2 = {29, 53, 61, 69, 77, 101}`).

Proves unconditionally in `main`:
1. Exact 3-Fibonacci Arithmetic & Divisibility Lattice: proves the Cassini identity `fib3 (n+2) * fib3 n - fib3 (n+1)^2 = (-1)^(n+1)`, the addition formula `fib3 (m + k) = fib3 (m + 1) * fib3 k + fib3 m * fib3 (k - 1)`, consecutive coprimality, and the exact rank-of-apparition lattice `n ∣ fib3 k ↔ z n ∣ k`.
2. Exact Period-Multiplier Factorization: proves `per n = orderOf (fib3 (z n + 1) : ZMod n) * z n` and `a n = orderOf (fib3 (z n + 1) : ZMod n)` for all `n ≥ 2`.
3. Odd Prime-Power Classification & Unconditional Exponent Invariance (No Wall–Sun–Sun Needed): proves for every odd prime `p` and every `e ≥ 1` that `a (p^e) ∈ {1, 2, 4}` (specifically `a (p^e) = 4 ↔ Odd (z (p^e))`, while for even `z (p^e)`, `a (p^e) = 1` or `2` according as `fib3 (z (p^e) + 1) ≡ 1` or `-1 (mod p^e)`), and proves unconditionally via `gcd(p, 4) = 1` multiplier order preservation that `a (p^e) = a p` for EVERY odd prime `p` and EVERY `e ≥ 1`.
4. Quadratic Reciprocity & Binet Splitting Obstruction on `C2`: proves `13` is a square in `ZMod p` for every prime `p` with `p % 104 ∈ C1 ∪ C2`, and proves unconditionally via Binet splitting in `ZMod p` that `a p ≠ 2` for every prime `p` with `p % 104 ∈ C2` (since `a p = 2` forces an element of multiplicative order `8` in `(ZMod p)ˣ`, hence `8 ∣ p - 1`, contradicting `p % 8 = 5` on `C2`).
5. Exact Partition Sum Rules & Kernel Certifications: proves exact counting partitions `cnt 1 + cnt 2 + cnt 4 = tot` on `C1` and `cnt 1 + cnt 4 = tot` on `C2`, plus pure-kernel certifications for `17, 29, 53, 61, 101`.

This completely discharges all higher prime-power exponents `e ≥ 2` and all complementary densities unconditionally, reducing `OMA.S_oeis_a322906.main` cleanly to three minimal, pairwise-independent `e = 1` Chebotarev-type prime density hypotheses:
- `H1`: `RelDens C1 1 1 (1 / 6)` (primes in `C1` with `a p = 1`),
- `H2`: `RelDens C1 1 4 (1 / 6)` (primes in `C1` with `a p = 4`),
- `H3`: `RelDens C2 1 4 (1 / 2)` (primes in `C2` with `a p = 4`).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `69.57s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #43 — `oeis-a079404.R1`
- **Compare Branch:** `stjordanis/oeis-a079404-r1-double-harmonic-2adic` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a079404.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a079404` (OEIS A079404: minimal 2-adic valuation `a n = sInf {padicValNat 2 (S m).den | m ∈ [2^(n-1), 2^n - 1]}` of denominators of double harmonic sums `S m = ∑_{1 ≤ k < l ≤ m} 1 / (k * l)`, conjecturing `a n → ∞`).

Proves unconditionally in `main`:
1. Exact Newton & Step Identities: proves `2 * S m = H1sum m ^ 2 - H2sum m`, `S (m + 1) = S m + H1sum m / (m + 1)`, and `0 < S m` for `m ≥ 2`.
2. Exact Dyadic 2-adic Unit & Cancellation Theorems: develops a self-contained `ℤ_(2)` congruence calculus (`TwoMod`) proving `2^(n-1) * H1sum m` and `2^(2n-2) * H2sum m` are 2-adic units across the entire dyadic block `[2^(n-1), 2^n - 1]`, and proves `padicValNat 2 (S m).den = (2 * n - 1) - padicValNat 2 ((2 : ℚ)^(2 * n - 1) * S m).num.natAbs`.
3. Consecutive-Pair Ultrametric Separation: proves for every even `2 * t ∈ [2^(n-1), 2^n - 2]` that `padicValNat 2 (S (2*t+1) - S (2*t)).den = n - 1`, forcing `max (v₂((S (2t)).den)) (v₂((S (2t+1)).den)) ≥ n - 1`.
4. Unconditional 75% Dyadic Block Elimination:
   - Lower 50% (`m ∈ [2^(n-1), 3 * 2^(n-2) - 1]`, `n ≥ 3`): proves `2^(2n-1) * S m ≡ 4 (mod 8)` in `ℤ_(2)`, forcing `padicValNat 2 (S m).den = 2 * n - 3`.
   - Top 25% (`m ∈ [7 * 2^(n-3), 2^n - 1]`, `n ≥ 4`): proves `2^(n-1) * H1sum m ≡ 1 (mod 8)` and `2^(2n-2) * H2sum m ≡ 9 (mod 16)` in `ℤ_(2)`, forcing `2^(2n-1) * S m ≡ 8 (mod 16)` and `padicValNat 2 (S m).den = 2 * n - 4`.
5. Pure-Kernel Initial Certifications: certifies `a 2 = 0`, `a 3 = 1`, and `a 4 = 1` via exact rational evaluations `S 3 = 1`, `S 6 = 203/90`, `S 7 = 469/180`, `S 12 = 1676701/415800`, `S 13 = 63427/14850`.

This eliminates 75% of every dyadic block unconditionally and reduces `OMA.S_oeis_a079404.main` cleanly to two disjoint parity-separated 2-adic cancellation bounds strictly on the surviving 25% middle quarter `[3 * 2^(n-2), 7 * 2^(n-3) - 1]`:
- `H1`: uniform cancellation bound `padicValNat 2 ((2 : ℚ)^(2 * n - 1) * S m).num.natAbs + B ≤ 2 * n - 1` on even middle-quarter indices `m`,
- `H2`: uniform cancellation bound `padicValNat 2 ((2 : ℚ)^(2 * n - 1) * S m).num.natAbs + B ≤ 2 * n - 1` on odd middle-quarter indices `m`.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `89.79s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #44 — `oeis-a321136.R1`
- **Compare Branch:** `stjordanis/oeis-a321136-r1-base14-persistence` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a321136.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a321136` (OEIS A321136: finiteness of reduced numbers with multiplicative persistence `12` in base `14`).

Proves unconditionally in `main`:
1. Exact Digit-Product Descent & Persistence Recurrence: proves `1 ≤ n → dp n ≤ n`, `14 ≤ n → dp n < n`, `n < 14 → pers n = 0`, and `14 ≤ n → pers n = pers (dp n) + 1`.
2. Injectivity on Reduced Representatives: proves `dp` is injective on `{n | IsReduced n}`.
3. Unconditional Sharpness Theorem (Infinitude at Persistence `2`): proves `{n : ℕ | IsReduced n ∧ pers n = 2}.Infinite` via the explicit infinite family `r k = sInf {m | dp m = 2 * 7 ^ k}` (`k ≥ 1`, witnessed by base-14 strings `277...7`), explaining unconditionally why `P = 2` is excluded and `P ≥ 3` is the exact sharp finiteness threshold.
4. Universal 13-Smoothness & `2`-vs-`7` Obstruction for ALL Persistences `P ≥ 3`: proves that for every `n` with `3 ≤ pers n`, the image `dp n` satisfies `14 ≤ dp n`, `0 ∉ Nat.digits 14 (dp n)`, all prime divisors of `dp n` lie in `{2, 3, 5, 7, 11, 13}`, and `¬ 14 ∣ dp n` (since `14 ∣ m` forces trailing base-14 digit `0`, hence `dp m = 0` and `pers n ≤ 2`). Thus `dp n` falls into either the `{2, 3, 5, 11, 13}`-smooth (`7 ∤ dp n`) or `{3, 5, 7, 11, 13}`-smooth (`2 ∤ dp n`) zero-free set.
5. Pure-Kernel Certification of the OEIS First Term: certifies the complete 12-step base-14 orbit `82092087348200531993 ↦ 143348429245435128 ↦ ... ↦ 10 < 14`, proving `pers 82092087348200531993 = 12`.

This reduces `OMA.S_oeis_a321136.main` (and finiteness of reduced numbers for EVERY persistence `P ≥ 3`) cleanly to two classical, persistence-free Erdős–Sloane zero-free smooth-number finiteness hypotheses in base `14`:
- `H1`: `{m : ℕ | 0 < m ∧ 0 ∉ Nat.digits 14 m ∧ ∀ p, p.Prime → p ∣ m → p ∈ ({2, 3, 5, 11, 13} : Finset ℕ)}.Finite`,
- `H2`: `{m : ℕ | 0 < m ∧ 0 ∉ Nat.digits 14 m ∧ ∀ p, p.Prime → p ∣ m → p ∈ ({3, 5, 7, 11, 13} : Finset ℕ)}.Finite`.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `62.46s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #45 — `oeis-a369055.R1`
- **Compare Branch:** `stjordanis/oeis-a369055-r1-bilinear-prime-form` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a369055.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a369055` (OEIS A369055, Antti Karttunen 2024: all sufficiently large integers `12 * m - 1` admit a representation `p*q + p*r + q*r` with odd primes `p ≤ q ≤ r`).

Proves unconditionally in `main`:
1. Permutation Symmetry, Shifted Factorization & Basic Obstructions: proves `IsRep k` is invariant under arbitrary permutations of `(p, q, r)`, proves `p*q + p*r + q*r = k ↔ (p + q) * (p + r) = k + p^2`, and proves `IsRep k → k % 4 = 3`, `3 * p^2 ≠ 12 * m - 1` (`m ≥ 1`), and `9 + 6 * r ≠ 12 * m - 1`.
2. Exact Mod-8 Monochromatic & Mod-12 Complementary-Sum Dichotomies:
   - Proves for every odd triple `(p, q, r)` with `p*q + p*r + q*r = 12 * m - 1` (`m ≥ 1`) that `Odd m ↔ (p % 4 = q % 4 ∧ q % 4 = r % 4)`.
   - Proves `12 ∣ p + q ∨ 12 ∣ p + r ∨ 12 ∣ q + r → Even m` (unconditionally obstructing all mod-12 complementary pairs for EVERY odd `m`), and proves the converse for every even `m` representation with `5 ≤ p, q, r`.
   - Proves every odd-`m` shifted-divisor witness `4 * a * b = 24 * s + 11 + p^2` with `p ≡ 3 (mod 4)` automatically produces monochromatic primes `p ≡ 2a - p ≡ 2b - p ≡ 3 (mod 4)` (unconditionally obstructed for EVERY even `m`).
3. Seven Infinite Linear Prime-Family Discharges & 12 Kernel-Certified Witnesses: unconditionally discharges five even-`m` families (`(5, 7, 2s - 3)`, `(5, 19, s - 4)`, `(7, 17, s - 5)`, `(11, 13, s - 6)`, `(3, 5, 3s - 2)`) and two odd-`m` families (`(3, 7, 12*(s/5) - 1)` when `5 ∣ s` and `(3, 11, 12*(s/7) + 7)` when `s % 7 = 5`), plus pure-kernel certifications of `IsRep (12 * m - 1)` for `m ∈ {6, 8, 10, 11, 13, 14, 16, 17, 18, 20, 21, 25}`.

This reduces `OMA.S_oeis_a369055.main` cleanly to two structurally separated hypotheses aligned with the proved Mod-8/Mod-12 dichotomies:
- `H1` (Even `m = 2s` outside the 5 discharged linear families): existence of primes `u, v, w ≥ 5` and `k ≥ 1` with `u + v = 12 * k` and `u * v + 12 * k * w = 24 * s - 1`,
- `H2` (Odd `m = 2s + 1` outside the 2 discharged linear families): existence of a prime `p ≡ 3 (mod 4)` and divisors `p ≤ a ≤ b` with `4 * a * b = 24 * s + 11 + p^2` such that `2 * a - p` and `2 * b - p` are prime.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `61.66s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

---

## Raw Upstream `tools/lint.py` Verification Receipts (All 5 `"ok": true, "errors": []`)

1. `oeis-a326408.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a326408.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a326408_R1"`, `"prerequisite": "statements/oeis-a326408.lean"`
2. `oeis-a322906.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a322906.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a322906_R1"`, `"prerequisite": "statements/oeis-a322906.lean"`
3. `oeis-a079404.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a079404.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a079404_R1"`, `"prerequisite": "statements/oeis-a079404.lean"`
4. `oeis-a321136.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a321136.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a321136_R1"`, `"prerequisite": "statements/oeis-a321136.lean"`
5. `oeis-a369055.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a369055.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a369055_R1"`, `"prerequisite": "statements/oeis-a369055.lean"`
