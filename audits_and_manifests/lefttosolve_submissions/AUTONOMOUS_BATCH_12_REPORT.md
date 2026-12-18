# Wave-18 Autonomous `lefttosolve.com` Batch 12 — Zero-PR Uncontested Lean `4.33.1` Reductions Receipt (200+ Kernel-Verified Modules Milestone!)

> **Date (UTC):** `2026-12-18T03:18Z`  
> **Scope:** 100% Pure Public Open Mathematics (`lefttosolve2/open-math-agents`, Lean `4.33.1`, Mathlib `v4.33.1`, WolframScript `15.0`, PARI/GP `2.17.4`)  
> **Fork Target:** `origin` = `https://github.com/stjordanis/open-math-agents.git` (`oma_pr_fork`, branched cleanly off live `upstream/main` `ff24dc0597d8206567c5d18c58909f56edf9cf44` via pure Git plumbing — zero working-tree mutations)  
> **Epistemic Standard:** Strictly enforced 4-Tier Proof & Witness Classification (`MATH-INV-01` / `MATH-INV-02`); all 5 deliverables are **Tier 2** certified structural reductions (no open conjectures claimed solved).  
> **Upstream CI Heartbeat Parity:** Every single submitted reduction AND standalone mirror was explicitly compiled with **`-D maxHeartbeats=200000`** (and **ZERO** `set_option maxHeartbeats` overrides) alongside `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3`!  
> **Policy, Security & Resource Audit:** `0` proprietary terms leaked (`IP-FIREWALL PASS` enforced in verify/push scripts, report, & OpenCode client), `0` American models called on OpenCode (`0/118` cumulative receipts; Batch 12 used ONLY `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` with `\$0.00` overage), `0` Codex CLI calls, `0` key leaks, `0` Chrome/browser actions, `formal_math/.lean_build.lock` cleanly released (`False`), sparse clone left cleanly on `main`.

---

## Executive Summary

1. **Existing 50 Live PRs Merge Check (Pre-Work & Pre-Push at `2026-12-18T03:13Z`):**
   - Verified via live GitHub Search API (`author:[github-account]`) that all **50** existing live PRs (`#304537`..`#310229`, covering Batches 1–11 including all 5 Batch-11 PRs `#310087`, `#310089`, `#310152`, `#310223`, `#310229`) remain `state=open, merged=False` (`0` merged). Opening Batch 12 (**PRs #51–#55**) advances the live submission fleet to **55 open PRs** and **`58` standalone Wave-18 Lean `4.33.1` modules (`204` cumulative repo Lean `4.33.1` modules — crossing the 200 kernel-verified modules milestone!)**.
2. **Pre-Work & Pre-Push 5-Gate Uncontested Screening (Enforced Twice — Pre-Work & Pre-Push at `2026-12-18T03:13Z`):**
   - Refreshed live `content/open_review.json` (`9,354,253` bytes), live `tools/lint.py` (`65,862` bytes), live `tools/oma_guard.lean` (`7,009` bytes), live `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, `data/placeholders.json`, `data/settled_elsewhere.json`, `data/status_overrides.json`, and live `upstream/main` (`ff24dc0597d8206567c5d18c58909f56edf9cf44`; additionally double-checked live `raw.githubusercontent.com` `404` on both `proofs/<id>.lean` and `reductions/<id>.R1.lean` at pre-push).
   - Built a clean Gate-1 pool of `4,574` `NOT_FOUND`, 0-proof, 0-reduction open candidates strictly excluding all **55** prior excluded IDs (all 50 prior Batch 1–11 IDs + 5 retired IDs `mo-464361`, `arxiv-2305.08580`, `oeis-a390366`, `oeis-a275457`, `oeis-a349462`) and screening out settled/false literature problems (`oeis-a007030` settled by S. A. Irvine 2017; `mo-390418` provably false for algebraically independent pairs via resultants; `mo-352081` disproved heuristically via exact Jensen integral `log(1 + 1/n) > 0`).
   - Selected **5 maximally diverse, genuinely open, statement-faithful, `#oma_guard`-clean uncontested targets** spanning **5 distinct branches of mathematics** (Discrete Geometry & Space-Filling Curves; Graph Theory & Extremal Combinatorics; Algebraic Combinatorics, Special Functions & Arithmetic Differential Algebra; Harmonic Analysis & Uniform Distribution Theory; and Multiplicative Number Theory & Totient Monoids — zero OEIS density conjectures!) — every single one passing **STRICT LITERAL `total_count == 0, items == []` PRs in ALL of GitHub history (open or closed)** AND **`NOT_FOUND` in live `content/open_review.json`** twice (pre-work and pre-push at `2026-12-18T03:15Z`):
     - `oeis-a326409` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a329425` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a275455` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a332084` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a350086` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
3. **5 Substantive First-Ever Reductions Verified, Mirrored & Pushed (`5 / 5` Green!):**
   - Every submitted reduction (`3,932` total Lean lines) AND every standalone mirror (`4,141` total Lean lines) in `formal_math/MathResearch/Wave18LeftToSolve/` passed:
     - **`0` errors, `0` warnings** (`stdout_len = 0, stderr_len = 0`) under Windows Lean `4.33.1` (`-j1` under `.lean_build.lock`) with `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`
     - **`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `maxHeartbeats` overrides, `0` double quotes `"`, `0` lines `> 100` chars**
     - **Exact upstream `tools/oma_guard.lean` (`#oma_guard reduction ...`) under `-D maxHeartbeats=200000` returned `OMA guard: ok` on all 5/5!**
     - **`#print axioms` strictly `[propext, Classical.choice, Quot.sound]`**
     - **Live `tools/lint.py --code` AND full PR `tools/lint.py <file> data/catalog.json` `"ok": true, "errors": []`**
     - **Exact single-file commit (`1 file changed`, parent `ff24dc0597d8`, byte-for-byte blob SHA-256 verified) pushed to `origin` (`stjordanis/open-math-agents`)!**

---

## Verification & Push Ledger (`5 / 5` Verified & Pushed — READY TO OPEN PRs #51–#55!)

| # | Target ID | Branch of Math | Pushed Branch (`stjordanis/open-math-agents`) | Commit SHA | Submitted File | Epistemic Tier | Lines | Lean `4.33.1` (`200k` hb) | Warnings | `#oma_guard` & `lint.py` | Axioms | File SHA-256 |
| :-: | :--- | :--- | :--- | :---: | :--- | :---: | :-: | :-: | :-: | :---: | :--- | :--- |
| **1** | **`oeis-a326409.R1`** | Discrete Geometry & Space-Filling Curves (2D Hilbert Curve Minesweeper) | `oeis-a326409-r1-hilbert-minesweeper` | `5ae56e7456f0` | [oeis-a326409.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a326409.R1.lean) | **Tier 2** *(Bijectivity, even-level stabilization & checkerboard parity of `hIdx`; universal 4-orientation `4 × 4` block self-similarity forcing all 8 Moore neighbors of `16t+14` inside its tile with 4 composite diagonals and 4 odd orthogonals `{16t+3, 16t+9, 16t+13, 16t+15}`; unconditional Dickson admissibility for all primes `q`; kernel certs `a 9 = 4`, `a 18 = 4`; clean Bateman–Horn reduction `H1`/`H2`)* | 895 | `116.94s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `7275a9a6e51569ba0b1c8ba1d907ced785b902e7831caf45defc5ca4bf9a59e6` |
| **2** | **`oeis-a329425.R1`** | Graph Theory & Extremal Combinatorics (Turán `K_{2,3}` Prime-Sum Permutation) | `oeis-a329425-r1-primesum-turan-k23` | `d87d753e5b54` | [oeis-a329425.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a329425.R1.lean) | **Tier 2** *(Exact Turán/Mantel `K_{2,3}` bipartite extremality characterization `windowPrimeSums w ≤ 6` with equality iff `{2, 3}` parity split & all 6 cross-parity sums prime; exact mod-3 congruence obstruction forbidding 3 same-parity residues covering `{0, 1, 2}`; greedy-extendability stability & prefix certification `a 0..4 = 0..4`; exact 4-suffix gluing bridge; 4 kernel window certs)* | 630 | `81.66s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `04697c05dcdd6ecaf4ebf2c950bb25bdb38261d726bdd256860e4bc1f75fe5f2` |
| **3** | **`oeis-a275455.R1`** | Algebraic Combinatorics, Special Functions & Arithmetic Differential Algebra (Christol's ${}_3F_2$ Diagonal Conjecture) | `oeis-a275455-r1-christol-hypergeometric` | `bee96e119a25` | [oeis-a275455.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a275455.R1.lean) | **Tier 2** *(Exact order-1 recurrence & `0 < a n ≤ 729^n`; full unconditional integrality `a n = aInt n` & `3 ∣ aInt n` for `n ≥ 1` via strong-induction Legendre `2 v_3(n!) + 1 ≤ n` at `p = 3` and exact 6-class `q mod 9` linear witnesses `min(j1, j5, j8) ≤ j3` for `p ≠ 3`; unconditional mod-3 algebraicity `F(x) ≡ 1 (mod 3)` bridging the bad prime `p = 3`; kernel certs `a 0..4`; multivariate rational-diagonal theorem `isRatDiag_geom`)* | 819 | `92.34s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `dcd092f85b138d524912be3da4d2d5f48ad04786a23200c172e0248815ea6a73` |
| **4** | **`oeis-a332084.R1`** | Harmonic Analysis & Uniform Distribution Theory (Base-`n` Digits of $\pi$) | `oeis-a332084-r1-pi-digits-fejer-weyl` | `ba82dfd8fb3b` | [oeis-a332084.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a332084.R1.lean) | **Tier 2** *(Self-contained Fejér kernel `F_M(t)` identity, nonnegativity, Jordan off-peak decay `≤ 1 / (4 M r^2)`, and unconditional Weyl interval-hit theorem with zero measure theory; exact `digitsOf`/`firstPos` certification completely resolving bases `n ∈ {1, 2, 3, 4}` & leading digit `k = 3 % n`; primitive-root base decomposition `n = b^r`; clean reduction to Weyl equidistribution on non-power bases `H1` + Maxfield power-base preservation `H2`)* | 623 | `94.27s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `2f182854c371674d9dfa39acab0b9c56c598584eb4faf6306f7acd9beb07c590` |
| **5** | **`oeis-a350086.R1`** | Multiplicative Number Theory (Nontotients & Totient Multiplier Monoid `A301587`) | `oeis-a350086-r1-nontotient-monoid` | `db890269087d` | [oeis-a350086.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a350086.R1.lean) | **Tier 2** *(`A301587` monoid closure, `2^e ∈ A301587`, prime-multiplier lifting `p(p-1) ∈ A301587` certifying `6, 20, 42`; exact necessity `IsLeast (S r) N → irreducible` & minimal-scale lower bound `k ≥ 10, N ≥ 100`; exact large-prime totient criterion; safe-prime transfer + `(N+2)!`-scaled pigeonhole Dickson–Schinzel admissibility bridge; kernel certs `NonTot 14, 26, 34, 38, ¬Tot 50, ¬Tot 1100`, `IsLeast (S 34) 2, (S 38) 2, (S 86) 6`, & exact minimal non-vacuous `H2` witness `(N=100, k=10, u=110)`)* | 965 | `77.94s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `43fcf0c3223f73956f291f532fee1cb4f4f02829e7749dd2370fba7152b7c1b6` |

---

## Standalone `formal_math/MathResearch/Wave18LeftToSolve/` Mirrors (`5 / 5` Compiled Cleanly, `0` Warnings, `-D maxHeartbeats=200000` — Crossing `204` Cumulative Modules!)

| # | Standalone Mirror File | Lines | Lean `4.33.1` Time | Exit Code | Warnings | File SHA-256 |
| :-: | :--- | :-: | :-: | :-: | :-: | :--- |
| **1** | [OeisA326409HilbertMinesweeperReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA326409HilbertMinesweeperReduction.lean) | 950 | `98.20s` | **0** | **0** | `3a5179529f10e06a3f9e106b77e0c49f2546ddcb0094eb12be15a81c0191d3a1` |
| **2** | [OeisA329425PrimeSumTuranK23Reduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA329425PrimeSumTuranK23Reduction.lean) | 677 | `95.32s` | **0** | **0** | `c1b894365d39283cb42fec9168d4796c01ae6eb9d32a87e8b56f19f784f7a7d0` |
| **3** | [OeisA275455ChristolHypergeometricReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA275455ChristolHypergeometricReduction.lean) | 858 | `93.17s` | **0** | **0** | `6bea0c38d6a19c0e85ae7ee6d925eacb69797971c481dcd993c3eaad537d772` |
| **4** | [OeisA332084PiBaseDigitsFejerWeylReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA332084PiBaseDigitsFejerWeylReduction.lean) | 649 | `93.15s` | **0** | **0** | `820433cf8715185f17ac96d72875522ca8b59046a4c22ce3adb6984ce9434044` |
| **5** | [OeisA350086NontotientMonoidReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA350086NontotientMonoidReduction.lean) | 1007 | `93.27s` | **0** | **0** | `4bd7ff86fc3c59dc42ceb8161f1afbb605b629ecb1d1b6277592032e989dd8a3` |

Machine receipt: [standalone_verify_batch12.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch12/standalone_verify_batch12.json).

---

## Pre-Push Live Gate Audit Trail (`2026-12-18T03:13Z` — All 5 Strict `total_count == 0`!)

| Problem ID | Live `open_review.json` (`9,354,253` B) | Metadata (`placeholders` / `settled` / `overrides`) | Exact GitHub Search API Query (`is:pr+<id>`) | Live `upstream/main` (`ff24dc0597d8`) `statements/` | `proofs/` & `reductions/` (Tree + Live Raw `404`) |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **`oeis-a326409`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a329425`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a275455`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a332084`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a350086`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |

Full machine receipt: [pre_push_and_push_receipt_b12.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch12/pre_push_and_push_receipt_b12.json).

---

## Independent CAS & Multi-Model Adversarial Cross-Checks

1. **WolframScript `15.0` Independent Verification ([wolfram_b12_verify.wls](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch12/wolfram_b12_verify.wls), [wolfram_b12_verify.txt](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch12/wolfram_b12_verify.txt)) — `19 / 19` checks PASS (all wrapped in `TimeConstrained[..., 15]`):**
   - `oeis-a326409.R1`: Independently verified checkerboard parity across levels `k = 1..4`, exact `4 × 4` tile 8-neighbor pattern `{16t+2, 16t+3, 16t+8, 16t+9, 16t+12, 16t+13, 16t+15, 16t+16}` across all `t = 1..4^(k-2)-1` (`k = 3, 4`), first 9 prime quadruples `{124, 133, 148, 1384, 2044, 2653, 3529, 3883, 4669}`, Dickson admissibility for all primes `q ≤ 200`, and Bateman–Horn Euler product `E(1000) = 16.6174025`.
   - `oeis-a329425.R1`: Independently verified all 4 certified windows (`{6, 6, 6, 6}`), exact Turán/Mantel `K_{2,3}` characterization over all `C(14, 5) = 2002` 5-subsets of `{1..14}`, and exact mod-3 obstruction over all `C(15, 5) = 3003` 5-subsets of `{4..18}`.
   - `oeis-a275455.R1`: Independently verified exact first 5 terms `{1, 120, 53550, 28973100, 17036182800}`, exact match with `HypergeometricPFQ[{1/9, 5/9, 8/9}, {1/3, 1}, 729 x]` through `n = 25`, exact integrality + `0 < a(n) ≤ 729^n` + `3 ∣ a(n)` through `n = 100`, Legendre inequality `2 v_3(n!) + 1 ≤ n` (`n = 1..200`), and 6-residue-class witness `min(j1, j5, j8) ≤ j3` across all prime powers `q ≤ 200` (`3 ∤ q`).
   - `oeis-a332084.R1`: Independently verified exact first-appearance digit tables for bases `2, 3, 4` (`{{2, 0}, {1, 0, 5}, {1, 3, 2, 0}}`) and exact Fejér kernel identity + Jordan off-peak bound across 96 test points.
   - `oeis-a350086.R1`: Independently verified `NonTot` for `{14, 26, 34, 38, 86}`, exact `IsLeast (S 34) 2, (S 38) 2, (S 86) 6`, large-prime totient criterion across `1 ≤ m ≤ 15, m + 1 < p ≤ 47`, and `A301587` multiplier closure of `{6, 20, 42}` across all totients `≤ 80`.
2. **WSL PARI/GP `2.17.4` Independent Cross-Check ([pari_b12_verify.gp](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch12/pari_b12_verify.gp), [pari_b12_verify.txt](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch12/pari_b12_verify.txt), `-s 256m`):**
   - Verified `oeis-a275455` exact integrality & `3 ∣ a(n)` through `n = 150` (and mod-2 support `{0, 32}` through `n = 120`), `oeis-a326409` Bateman–Horn singular series `E(5000) = 16.6068251` with `44` exact prime quadruples up to `t = 50,000` (asymptotic ~ `60.59`), and `oeis-a350086` nontotients + exact minimal `H2` witness `(N = 100, k = 10, u = 110)` (`Tot 110`, `NonTot 1100`, `110 / 10 = 11` odd).
3. **OpenCode Go Chinese/Free Adversarial Audits ([final_opencode_audit_b12.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch12/final_opencode_audit_b12.json), [kimi_per_file_audit_b12.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch12/kimi_per_file_audit_b12.json), [opencode_go_receipts.jsonl](outputs/wave18_20261216/lefttosolve_submissions/opencode_go_receipts.jsonl)):**
   - Pre-formalization design audit (`opencode-go/glm-5.3-flash`) + final per-file dual-model audit across BOTH `opencode-go/glm-5.3-flash` (`PASS`, 5/5 per-file audits, `47.83s–102.76s`, **`5/5 APPROVE`**) AND `opencode-go/kimi-k3.1-pro` (`PASS`, 5/5 per-file audits, `10.02s–54.43s`, **`5/5 APPROVE`**) returned **10 / 10 UNANIMOUS `APPROVE` (ZERO FLAGS)** — notably, an initial `FLAG` by `glm-5.3-flash` on `oeis-a350086.R1` drove us to upgrade `H1` to exact standard Dickson–Schinzel admissibility via an unconditional pigeonhole bridge and add a pure-kernel proof of `N ≥ 100` plus full certification of the minimal non-vacuous `H2` witness `(N = 100, k = 10, u = 110)`, turning both reviewers unanimously to `APPROVE`!
   - Strictly `0` American models across all `118` cumulative OpenCode receipts (`opencode-go` Free/Chinese routes only, `\$0.00` overage, `0` Codex calls).

---

## Copy-Paste Ready GitHub PR Metadata (For Chrome Agent `b373048b` — PRs #51–#55)

### PR #51 — `oeis-a326409.R1`
- **Compare Branch:** `stjordanis/oeis-a326409-r1-hilbert-minesweeper` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a326409.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a326409` (OEIS A326409, Witold Tatkiewicz 2019: conjectured infinitude of `n ≥ 1` with `a n = 4` in the 2D Hilbert-curve Minesweeper sequence).

Proves unconditionally in `main`:
1. Bijectivity, Stabilization & Checkerboard Parity of `hIdx`: proves `hIdx k x y < 4 ^ k`, exact injectivity on `[0, 2 ^ k) × [0, 2 ^ k)`, even-level stabilization `hIdx (2 * m) x y = hIdx (2 * k) x y`, global injectivity & coordinate bound `x, y < 4 * hval x y`, `a n = mines x y` for nonprime `hval x y = n`, and exact checkerboard parity invariance `hIdx k x y % 2 = (x + y) % 2`.
2. Universal 4-Orientation `4 × 4` Block Self-Similarity Theorem: proves by induction over all `k, t` (`t < 4 ^ k`) that every `4 × 4` Hilbert tile `[4 * bx, 4 * bx + 4) × [4 * by, 4 * by + 4)` carries values `16 * t + hIdx 2 (applyOrient o u v)` across the 4-element symmetry group `{id, swap, revSwap, revBoth}`.
3. Universal `16 * t + 14` Constellation Reduction: proves for EVERY `t ≥ 1` and every orientation that all 8 Moore neighbors of `16 * t + 14` stay strictly inside its own `4 × 4` tile — its 4 diagonal neighbors are the even composites `{16t + 2, 16t + 8, 16t + 12, 16t + 16}` (`> 2`) and its 4 orthogonal neighbors are `{16t + 3, 16t + 9, 16t + 13, 16t + 15}`, forcing `a (16 * t + 14) = 4` whenever all four are prime.
4. Unconditional Dickson Admissibility & Pure-Kernel Certifications: proves for every prime `q` that `{16t + 3, 16t + 9, 16t + 13, 16t + 15}` avoids complete residue coverage modulo `q`, and certifies `a 9 = 4` and `a 18 = 4` in the Lean kernel.

This reduces `OMA.S_oeis_a326409.main` cleanly to two pairwise-independent Bateman–Horn hypotheses for `{16t + 3, 16t + 9, 16t + 13, 16t + 15}`:
- `H1`: truncated Bateman–Horn Euler product converges to a strictly positive singular series `S > 0`,
- `H2`: normalized prime 4-tuple count `π_Q(N) * (log N)^4 / N` approaches the truncated Euler product `E(N)`.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `116.94s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #52 — `oeis-a329425.R1`
- **Compare Branch:** `stjordanis/oeis-a329425-r1-primesum-turan-k23` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a329425.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a329425` (OEIS A329425: lexicographically earliest sequence `a` of distinct nonnegative integers such that every 5 consecutive terms have exactly 6 prime pairwise sums, conjecturing `Function.Bijective a`).

Proves unconditionally in `main`:
1. Exact Turán / Mantel `K_{2,3}` Bipartite Extremality Theorem: proves for any injective 5-tuple `w : Fin 5 → ℕ` not containing both `0` and `2` that `windowPrimeSums w ≤ 6`, with equality if and only if `w` has a `{2, 3}` even-odd parity split and ALL 6 cross-parity sums are prime (`K_{2,3}`).
2. Exact Mod-3 Congruence Obstruction Theorem: proves that in any injective 5-tuple `w` with `∀ i, 4 ≤ w i` and `windowPrimeSums w = 6`, no three entries of the same parity can cover all three residue classes `{0, 1, 2} (mod 3)`.
3. Greedy-Extendability Stability & Prefix Certification (`a 0..4 = 0..4`): proves unconditionally from `H1` that `Extendable [0, 1, 2, 3, 4]` holds, every greedy prefix `terms k` is extendable, `Valid a` holds (hence `Function.Injective a`), and `a i = i` for all `i < 5` (discharging `{0, 1, 2, 3, 4}` and excluding `{0, 2}` from all windows past index 4).
4. Exact 4-Suffix Gluing Bridge & Pure-Kernel Certifications: proves that any valid `K_{2,2}` compatibility hit at step `k ≥ 5` with `m < a k` yields `Extendable (terms k ++ [m])`, contradicting the `sInf` minimality of `a k`, and certifies `windowPrimeSums = 6` on `[0, 1, 2, 3, 4]`, `[1, 2, 3, 4, 9]`, `[2, 3, 4, 9, 8]`, and `[3, 4, 9, 8, 10]`.

This reduces `OMA.S_oeis_a329425.main` cleanly to two structurally separated, pairwise-independent hypotheses:
- `H1`: every positive injective `K_{2,2}` prime-sum 4-tuple extends to an infinite `Valid` sequence whose tail avoids any prescribed finite set `F`,
- `H2`: every `m ≥ 5` outside `Set.range a` encounters a step `k ≥ 5` with `m < a k` completing a 6-prime-sum 5-window and a positive `K_{2,2}` 4-suffix.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `81.66s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #53 — `oeis-a275455.R1`
- **Compare Branch:** `stjordanis/oeis-a275455-r1-christol-hypergeometric` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a275455.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a275455` (OEIS A275455, Christol's conjecture for the globally bounded hypergeometric series `{}_3F_2([1/9, 5/9, 8/9]; [1/3, 1]; 729 x)`: conjecturing `F(x) = ∑ a(n) x^n` is the diagonal of a multivariate rational power series `A / B`).

Proves unconditionally in `main`:
1. Exact Order-1 Recurrence & Exponential Growth Bound: proves `(n + 1)^2 (3n + 1) a(n + 1) = 3 (9n + 1)(9n + 5)(9n + 8) a(n)` and `0 < a n ≤ 729 ^ n` for all `n : ℕ`.
2. Full Unconditional Integrality & Universal Divisibility by 3 (`a n = aInt n`, `∀ n ≥ 1, 3 ∣ aInt n`):
   - At `p = 3`: proves by strong induction Legendre's bound `2 * (n!).factorization 3 + 1 ≤ n` for all `n ≥ 1`, guaranteeing strict surplus 3-adic valuation `v_3(numA n) ≥ v_3(denA n) + 1` for every `n ≥ 1`.
   - At every prime `p ≠ 3` and prime power `q = p^r`: proves by explicit linear witnesses across all 6 coprime residue classes `q mod 9 ∈ {1, 2, 4, 5, 7, 8}` that `min(j1, j5, j8) ≤ j3`, yielding exact carry domination `v_p(numA n) ≥ v_p(denA n)` for every `n` and every prime `p`.
3. Unconditional Mod-3 Algebraicity Bridging the Unique Bad Prime (`p = 3 = polyQ.leadingCoeff`): proves `PowerSeries.mk (fun n => (aInt n : ZMod 3)) = 1`, hence `F(x) mod 3` is unconditionally algebraic over `(ZMod 3)[X]` (degree 1), bridging `H1` (good primes `p ≠ 3`) cleanly to `H2` (all primes).
4. Pure-Kernel Certifications & Multivariate Rational-Diagonal Toolkit: certifies `a 0 = 1`, `a 1 = 120`, `a 2 = 53550`, `a 3 = 28973100`, `a 4 = 17036182800`, and proves unconditionally that every univariate geometric series `n ↦ c ^ n` is a rational diagonal (`isRatDiag_geom`).

This reduces `OMA.S_oeis_a275455.main` cleanly to two classical arithmetic-differential-algebra hypotheses:
- `H1`: mod-`p` algebraicity over `(ZMod p)[X]` at all good primes `¬ (p ∣ Q.leadingCoeff)` for globally bounded integer order-1 recurrences,
- `H2`: Christol–Denef–Lipshitz all-primes lifting (algebraic mod `p` for every prime `p` implies multivariate rational diagonal over `ℚ`).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `92.34s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #54 — `oeis-a332084.R1`
- **Compare Branch:** `stjordanis/oeis-a332084-r1-pi-digits-fejer-weyl` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a332084.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a332084` (OEIS A332084: first position of every digit `k < n` in the base-`n` expansion of `π`, conjecturing `∀ n k, 1 ≤ n → k < n → T n k ≠ -1`).

Proves unconditionally in `main`:
1. Self-Contained Fejér Kernel & Unconditional Weyl Interval-Hit Theorem (Zero Measure Theory): constructs the trigonometric Fejér kernel `F_M(t) = (1 / M) * ‖∑_{j < M} e(j t)‖^2`, proves its exact double-sum expansion, nonnegativity, peak `F_M(0) = M`, and Jordan off-peak decay `F_M(t) ≤ 1 / (4 * M * r^2)` via `Real.mul_le_sin`, and proves unconditionally that Weyl exponential-sum equidistribution (`∀ h ≥ 1, avg e(h * u m) → 0`) forces `Int.fract (u m)` into every nonempty open subinterval `(a, b) ⊆ (0, 1)`.
2. Exact Base-`n` Digit Bridge & Complete Resolution of Bases `n ∈ {1, 2, 3, 4}`: proves `T n k ≠ -1 ↔ k ∈ digitsOf n ∨ ∃ m ≥ 1, ⌊Int.fract (π * n^(m - 1)) * n⌋₊ = k`, discharges `k = 3 % n` for all `n ≥ 1`, and completely certifies `∀ k < n, T n k ≠ -1` for `n = 1, 2, 3, 4` using Mathlib's `Real.pi_gt_d6`/`Real.pi_lt_d6`.
3. Primitive-Root Base Decomposition: proves by strong induction that every integer base `n ≥ 2` decomposes as `n = b ^ r` with `b ≥ 2` not a perfect power and `r ≥ 1`.

This reduces `OMA.S_oeis_a332084.main` cleanly to two structurally separated harmonic-analysis hypotheses:
- `H1` (Weyl Equidistribution of `π` on Non-Power Bases): for every non-power base `b ≥ 2` and every `h ≥ 1`, `N⁻¹ * ∑_{m < N} e(h * π * b^m) → 0`,
- `H2` (Maxfield 1953 Power-Base Preservation): for any real `x`, base `b ≥ 2`, and exponent `r ≥ 1`, Weyl equidistribution of `x * b^m` implies Weyl equidistribution of `x * (b^r)^m`.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `94.27s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #55 — `oeis-a350086.R1`
- **Compare Branch:** `stjordanis/oeis-a350086-r1-nontotient-monoid` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a350086.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a350086` (OEIS A350086, Jianing Song: two conjectures on nontotients `NonTot r` and the totient multiplier monoid `A301587` — (1) `S r = {k > 1 | Tot k ∧ ¬ Tot (r * k)}` is nonempty for every nontotient `r`, and (2) every irreducible totient `N > 1` is `IsLeast (S r) N` for some nontotient `r`).

Proves unconditionally in `main`:
1. Parity, Multiplicative Monoid Structure & Prime-Multiplier Lifting for `A301587`: proves every totient `k > 1` is even, `A301587` is closed under multiplication and contains `1, 2, 2 ^ e`, and proves `p.Prime → A301587 (p - 1) → A301587 (p * (p - 1))` (certifying `6, 20, 42 ∈ A301587`).
2. Exact Necessity Direction of Conjecture (2) & Minimal-Scale Obstruction (`N ≥ 100`): proves `IsLeast (S r) N` forces `N` to be an irreducible totient `> 1`, and proves that any proper totient factorization `N = k * (N / k)` of an irreducible totient forces `k ∉ A301587`, `N / k ∉ A301587`, `10 ≤ k`, `10 ≤ N / k`, and `100 ≤ N`.
3. Exact Large-Prime Totient Criterion: proves for all `m ≥ 1` and prime `p > m + 1` that `Tot (m * p) ↔ ∃ d ∣ m, (d * p + 1).Prime ∧ Tot (m / d)`.
4. Safe-Prime Transfer (Part 1) & `(N + 2)!`-Scaled Pigeonhole Dickson–Schinzel Admissibility Bridge (Part 2): proves unconditionally that scaling `c = (N + 2)! * ∏ uOf k` forces `Disjoint A B` and full standard Dickson–Schinzel admissibility modulo EVERY prime `q` (via `r = 1` for `q ≤ |A| + 1` and pigeonhole over `{1, ..., q - 1}` for `q > |A| + 1`).
5. Pure-Kernel Certifications (Including Exact Minimal Non-Vacuous `H2` Witness): certifies `NonTot 14, 26, 34, 38`, `¬ Tot 50`, `¬ Tot 1100`, `IsLeast (S 34) 2`, `IsLeast (S 38) 2`, `IsLeast (S 86) 6`, and the exact minimal non-vacuous `H2` instance `(N = 100, k = 10, u = 110)` (proving `100` is irreducible, `10 ∉ A301587`, and `u = 110` satisfies all conclusions of `H2`).

This reduces both parts of `OMA.S_oeis_a350086.main` cleanly to two pairwise-independent number-theoretic hypotheses:
- `H1`: standard Dickson–Schinzel admissible prime `k`-tuples `{d * p + 1 | d ∈ A}` with prescribed composite avoidance on a disjoint finite set `B`,
- `H2`: non-divisible nontotient witness separation for proper totient factorizations `N = k * (N / k)` of an irreducible totient `N > 1`.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `77.94s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

---

## Raw Upstream `tools/lint.py` Verification Receipts (All 5 `"ok": true, "errors": []`)

1. `oeis-a326409.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a326409.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a326409_R1"`, `"prerequisite": "statements/oeis-a326409.lean"`
2. `oeis-a329425.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a329425.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a329425_R1"`, `"prerequisite": "statements/oeis-a329425.lean"`
3. `oeis-a275455.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a275455.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a275455_R1"`, `"prerequisite": "statements/oeis-a275455.lean"`
4. `oeis-a332084.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a332084.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a332084_R1"`, `"prerequisite": "statements/oeis-a332084.lean"`
5. `oeis-a350086.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a350086.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a350086_R1"`, `"prerequisite": "statements/oeis-a350086.lean"`
