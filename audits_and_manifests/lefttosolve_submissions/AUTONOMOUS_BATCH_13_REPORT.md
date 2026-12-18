# Wave-18 Autonomous Uncontested `lefttosolve` Batch-13 Report (PRs #56–#60, Modules #205–#209)

> **Date (UTC):** `2026-12-18`  
> **Target Repository:** `lefttosolve2/open-math-agents` (fork: `stjordanis/open-math-agents`)  
> **Upstream Base Commit:** `2c48c9a106582274bafa577f6f041bfc9b385040` (`upstream/main` live)  
> **Epistemic Tier:** **Tier 2** — 5 certified structural reductions (`reductions/<id>.R1.lean`, 0 `sorry`s, 0 warnings, 0 errors, standard Lean 4 axioms only); all 5 underlying conjectures remain strictly open.  
> **Delivery Scope:** Branches pushed via pure Git plumbing (`1 file changed` per branch, SHA-256 verified, `oma_pr_fork` cleanly on `main`, `.lean_build.lock` absent). **Zero Chrome/browser actions performed** — ready for Chrome agent `b373048b` to open PRs #56–#60 verbatim using the copy-paste templates below.

---

## 1. Executive Summary & Diversity Profile

All 5 Batch-13 submissions were selected from the fresh live uncontested pool (`4,676` Gate-1 candidates after excluding all `68` prior/retired/settled IDs across Batches 1–12), passed **two** full live 5-gate uncontested checks (pre-work and pre-push: `NOT_FOUND` in `content/open_review.json`, `0` hits in upstream metadata exclusions, literal `total_count == 0, items == [], incomplete_results == False` on single-ID GitHub Search API `is:pr+<id>`, `0` proofs / `0` reductions in live `upstream/main`, and live HTTP `404` on both `proofs/<id>.lean` and `reductions/<id>.R1.lean`), and span **5 distinct branches of mathematics**:

| PR | Problem ID | Mathematical Domain | Tier | Branch (`stjordanis/open-math-agents`) | Commit SHA | PR File | Lines | Lean 4.33.1 |
|---|---|---|---|---|---|---|---|---|
| **#56** | `mo-315925` | Algebraic Number Theory & Complex Polynomial Analysis | Tier 2 (`R1`) | `mo-315925-r1-roots-unity-signsum` | `475af36a79aaebc3c67c2f76a5a7d37b212b22f0` | [mo-315925.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/mo-315925.R1.lean) | 1,105 | `68.78s` (0 err / 0 warn) |
| **#57** | `oeis-a262597` | Ergodic Theory & Real Analysis | Tier 2 (`R1`) | `oeis-a262597-r1-luroth-normality` | `646874f74006d0413616cd8bba34a8055df45208` | [oeis-a262597.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a262597.R1.lean) | 855 | `63.61s` (0 err / 0 warn) |
| **#58** | `oeis-a359858` | Combinatorics on Words & Binary Strings | Tier 2 (`R1`) | `oeis-a359858-r1-binary-onescomp` | `9081bb11a5002e04f5ee809fd1219ac235b3742d` | [oeis-a359858.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a359858.R1.lean) | 776 | `51.88s` (0 err / 0 warn) |
| **#59** | `oeis-a398149` | Discrete Geometry & 2D Lattice Spirals | Tier 2 (`R1`) | `oeis-a398149-r1-square-spiral-sums` | `a1113584061a612096f30b9c862159d425c2e9ee` | [oeis-a398149.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a398149.R1.lean) | 925 | `63.57s` (0 err / 0 warn) |
| **#60** | `oeis-a336485` | Multiplicative Number Theory & Arithmetic Functions | Tier 2 (`R1`) | `oeis-a336485-r1-similar-phi-tau-sigma` | `587d4d77e45de4730a480095e5d549c1f0f016cf` | [oeis-a336485.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a336485.R1.lean) | 533 | `57.07s` (0 err / 0 warn) |

**Total Formalized PR Code:** `4,194` lines across 5 reductions (`197,710` bytes).

---

## 2. Verification & Git Push Ledger

Every PR file was compiled sequentially (`-j1`, holding and releasing `formal_math/.lean_build.lock`) on Windows Lean `4.33.1` with exact upstream CI flags:
`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`.

| Problem ID | Blob SHA-256 (Disk = Git Blob) | `lint.py` (`--code` / full) | `#oma_guard` | `#print axioms` | `"` / `>100ch` / Banned | `diff-tree` |
|---|---|---|---|---|---|---|
| `mo-315925` | `ba73323642cd50beef09423906a27e385c684ab1e95b4124605f9171a57db44d` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/mo-315925.R1.lean` |
| `oeis-a262597` | `dcac3fb0ed514cb37791600a3b4f471f5ea3cf82f8ad255c11cf03a17d643742` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a262597.R1.lean` |
| `oeis-a359858` | `7f2fa5a0c1515358f652e7c1b41a2fcc920a023d4aea40c4e78a160ea7c584f2` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a359858.R1.lean` |
| `oeis-a398149` | `9a15104f170e07beef4b25765d3221c0f8f5c16a4f2eb7efb8c9dca3a9d291dd` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a398149.R1.lean` |
| `oeis-a336485` | `7b64696fef2c792437c02298bafee1c39f026de2c73867f5591d66e1a7b1f841` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a336485.R1.lean` |

- **IP Firewall (`check_ip_firewall`):** `5/5 PASS` (100% pure public open math).
- **Clone Cleanliness:** `oma_pr_fork` HEAD remains cleanly on `main`; `formal_math/.lean_build.lock` exists = `False`.
- **Pre-Push Live PR Count (`author:[github-account]`):** `55` open PRs (`0` merged).

---

## 3. Standalone Mirrors (`#205`–`#209`) in `formal_math/MathResearch/Wave18LeftToSolve/`

All 5 self-contained mirrors were generated directly from the final verified PR reductions and compiled sequentially with exact strict CI flags (`-D maxHeartbeats=200000`):

| Module | Mirror File | Lines | SHA-256 | Lean 4.33.1 | Exit / Out / Err |
|---|---|---|---|---|---|
| **#205** | [Mo315925RootsOfUnitySignSumReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/Mo315925RootsOfUnitySignSumReduction.lean) | 1,132 | `1fc945f89be6512efae7de2909e16c2bc7c1278295f9c974ad2cd530dce363cc` | `70.95s` | `0 / 0 / 0` |
| **#206** | [OeisA262597LurothNormalityReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA262597LurothNormalityReduction.lean) | 892 | `6830caa6dbc53b217fe3bd8e0108551d495df917bafbcd05679599a956fdd410` | `72.45s` | `0 / 0 / 0` |
| **#207** | [OeisA359858BinaryOnesCompReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA359858BinaryOnesCompReduction.lean) | 825 | `0aa720483c2d563b4512d178e2e01b02dbb0f5297b5cd3b3a30463ee100d0709` | `48.44s` | `0 / 0 / 0` |
| **#208** | [OeisA398149SquareSpiralSumsReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA398149SquareSpiralSumsReduction.lean) | 983 | `77965e8b9507c40de79c3314a4b2c3454c8dc500059ec7664d5c2d0cc7924ddb` | `59.14s` | `0 / 0 / 0` |
| **#209** | [OeisA336485SimilarPhiTauSigmaReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA336485SimilarPhiTauSigmaReduction.lean) | 564 | `a89bc2d4124161987fc31b8943358cbc6eb751be8025239e528c1615fa9f653d` | `70.50s` | `0 / 0 / 0` |

Receipt: [standalone_verify_batch13.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch13/standalone_verify_batch13.json).

---

## 4. Independent CAS & Dual OpenCode Go Chinese/Free Audit Trail

### 4.1 Independent Dual-CAS Cross-Verification
1. **WolframScript 15.0** ([wolfram_b13_verify.wls](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch13/wolfram_b13_verify.wls), every check wrapped in `TimeConstrained[..., 15]`): **`PASS = 10 / 10, FAIL = 0`** ([wolfram_b13_verify.log](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch13/wolfram_b13_verify.log)).
   - Verified `mo-315925` (`n = 2, 3` exact norm 2; `p = 5, 7` exhaustive Galois Parseval, `Resultant[Cyclotomic[p, X], g, X]`, and AM–GM sharpening; dyadic log bound up to `p = 100003`);
   - Verified `oeis-a262597` (`e - 2` initial Lüroth digits `[2, 3, 2, 5]`, symbolic cylinder lengths `cylR w - cylL w = cylMeasure w`, telescoping `1 - 1 / D`, and Piatetski-Shapiro independence witnesses);
   - Verified `oeis-a359858` (initial terms `[0, 2, 6, 5, 3]`, dyadic half-window injectivity `r = 1..7`, and exact step-word complement identity `binStr[onesComp[2^r + 2^(r-j) - 1]] = 1^j 0^(r-j)` for all `1 ≤ j < r ≤ 9`);
   - Verified `oeis-a398149` (closed-form 4-edge shell coordinates `s = 0..8`, 201-point spiral injectivity, `r0 ≠ c0`, `4*len + 1` bound, and `tab 1..5 = [1, 2, 2, 4, 1]`);
   - Verified `oeis-a336485` (all 5 certified `Similar` instances for `s ∈ {2, 3, 5, 7}` and symbolic hyperbola identity).
2. **Python-FLINT + GMPY2** ([cas_flint_gmpy2_b13.py](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch13/cas_flint_gmpy2_b13.py)): **`5 / 5 PASS`** ([cas_flint_gmpy2_b13.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch13/cas_flint_gmpy2_b13.json)) — 228 sign vectors across `p ∈ {2, 3, 5, 7, 11}` via exact `fmpz_poly.resultant` + 50-digit `arb`, 120-digit `arb` Lüroth digits (30 terms), 40 terms of A359858 (`r = 1..10`), 80 terms + 500-point spiral bijection of A398149, and `gmpy2.is_prime` verification of all 5 A336485 certificates.

### 4.2 Dual OpenCode Go Chinese/Free Adversarial Audit (`10 / 10 APPROVE`)
- **Models Used (STRICTLY Chinese/Free OpenCode Go ONLY):** `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` (`$0.00` overage, `0` American models, `0` Codex CLI; `24` total Batch-13 calls logged in [opencode_go_receipts.jsonl](outputs/wave18_20261216/lefttosolve_submissions/opencode_go_receipts.jsonl), including pre-formalization design audit + iterative remediation + final 10/10 unanimous pass).
- **Substantive Improvements Driven by Adversarial Audits:**
  1. `oeis-a262597`: upgraded from naive Weyl restatement to a genuine infinite-alphabet **Piatetski-Shapiro tightness reduction** (`H1` tail tightness + `H2` one-sided upper cylinder bound) plus a self-contained **Fourier 1815 proof of `Irrational (Real.exp 1)`**.
  2. `oeis-a359858`: iteratively upgraded based on Kimi + GLM flags into the **2-run step-word zero-run boundary barrier reduction** (`binStr_onesComp_stepWord`, `zero_run_boundary_barrier`, `concatStr_terms_prefix_mono`), eliminating truncated `ℕ`-subtraction (`a k + m = 2^r + 2^(r-j) - 1` with `m < 2^r`) and eliminating the adversarial `∀ S` quantifier in favor of the canonical lagging-scale set `L` (`2 ≤ j < r`).
  3. `oeis-a336485`: explicitly documented automatic cofinite non-degeneracy (`m ≥ 2 * t ⟹ 2 * t^2 < S * (S + 1)`) and transparent epistemic framing of exponential-argument `H2`.
  4. `mo-315925`: documented the explicit `1 + ζ₃ + ζ₃² = 0` algebra in the header certifying `‖signSum 3 x‖ = 2`.

| File | `opencode-go/glm-5.3-flash` | `opencode-go/kimi-k3.1-pro` |
|---|---|---|
| `mo-315925.R1.lean` | `VERDICT: APPROVE` (`81.02s`) | `VERDICT: APPROVE` (`16.80s`) |
| `oeis-a262597.R1.lean` | `VERDICT: APPROVE` (`62.58s`) | `VERDICT: APPROVE` (`8.03s`) |
| `oeis-a359858.R1.lean` | `VERDICT: APPROVE` (`50.80s`) | `VERDICT: APPROVE` (`6.93s`) |
| `oeis-a398149.R1.lean` | `VERDICT: APPROVE` (`33.94s`) | `VERDICT: APPROVE` (`12.48s`) |
| `oeis-a336485.R1.lean` | `VERDICT: APPROVE` (`63.63s`) | `VERDICT: APPROVE` (`17.99s`) |
| **Total** | **5 / 5 APPROVE** | **5 / 5 APPROVE** |

---

## 5. Pre-Push Live 5-Gate Uncontested Audit Trail

Receipt: [pre_push_and_push_receipt_b13.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch13/pre_push_and_push_receipt_b13.json) (`upstream/main = 2c48c9a106582274bafa577f6f041bfc9b385040`, `open_review.json = 9,354,253` bytes).

| Problem ID | Gate 1 (`open_review.json`) | Gate 2a (Metadata Exclusions) | Gate 2b (GitHub Search `is:pr+<id>`) | Gate 3 (`upstream/main` + Live Raw 404) | Gate 4 / IP |
|---|---|---|---|---|---|
| `mo-315925` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True` | `ok=True` |
| `oeis-a262597` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True` | `ok=True` |
| `oeis-a359858` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True` | `ok=True` |
| `oeis-a398149` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True` | `ok=True` |
| `oeis-a336485` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True` | `ok=True` |

---

## 6. Copy-Paste Verbatim PR Titles & Bodies (For Chrome Agent `b373048b`)

### PR #56 — `mo-315925.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:mo-315925-r1-roots-unity-signsum?expand=1`
- **Title:**
```text
reduction: mo-315925.R1
```
- **Body:**
```markdown
First structural reduction (`reductions/mo-315925.R1.lean`) for `mo-315925` (MathOverflow 315925: exponential lower bound `exp(-(C * n)) ≤ ‖∑_{k < n} x_k ζ_n^k‖` for nonzero `±1` sums of prime `n`-th roots of unity).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Small-Prime Norms (`n = 2, 3`)**: `norm_signSum_two` and `norm_signSum_three` prove `signSum n x ≠ 0 → ‖signSum n x‖ = 2` for `n ∈ {2, 3}` (discharging `n = 2` unconditionally inside `main`).
2. **Newman `{0, 1}` Polynomial Bridge & Cyclotomic Zero Characterization**: `signSum_eq_two_mul_newman` proves `signSum n x = 2 * f(ζ_n)` for an explicit monic `{0, 1}` polynomial `f` of degree `< n`; `signSum_eq_zero_iff` proves `signSum n x = 0 ↔ (∀ k, x k = 1) ∨ (∀ k, x k = -1)` via irreducibility of `Φ_n`.
3. **Exact Galois-Conjugate Parseval Identity (`galois_parseval`)**: proves `∑_{a = 1}^{n - 1} ‖S(ζ_n^a)‖ ^ 2 = n ^ 2 - (∑ x_k) ^ 2` for every prime `n`.
4. **Exact Cyclotomic Resultant Norm & Unconditional AM–GM Sharpening**: `cyclotomic_norm_ge` uses the integer resultant `Res(Φ_n, g) ∈ ℤ \ {0}` to prove `2 ^ (n - 1) ≤ ∏_{a = 1}^{n - 1} ‖S(ζ_n^a)‖`; `unconditional_amgm_bound` combines this with Parseval and AM–GM to prove `4 ^ (n - 1) ≤ ‖signSum n x‖ ^ 2 * (n ^ 2 / (n - 2)) ^ (n - 2)` for all odd primes `n ≥ 3` (improving the naive `1 / n ^ (n - 1)` bound to `~ (2 / √n) ^ n`).
5. **Exact 3-Shell Root Factorization & Dyadic Fubini Bound**: factors `‖f(ζ_n)‖` into far (`≥ 1/2`, unconditionally `≥ 2 ^ (-n)`), intermediate (`[1/n, 1/2)`, reduced to `H1` via dyadic Fubini counting + `dyadic_log_bound`), and microscopic (`< 1/n`, given by `H2`).

### Hypotheses (Pairwise Independent Radial Regimes)
- `H1`: Annular shifted Erdős–Turán root-concentration bound `≤ C₁ * (n * r + √(n * log n))` in `D(ζ_n, r)` (`1 / n ≤ r ≤ 1 / 2`) for nonzero `{0, 1}` polynomials of degree `< n` (`n ≥ 3` prime).
- `H2`: Microscopic `< 1 / n` root-cluster product separation `exp(-(C₂ * n)) ≤ ∏_{‖ζ_n - w‖ < 1/n} ‖ζ_n - w‖`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/mo-315925.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #57 — `oeis-a262597.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a262597-r1-luroth-normality?expand=1`
- **Title:**
```text
reduction: oeis-a262597.R1
```
- **Body:**
```markdown
First structural reduction (`reductions/oeis-a262597.R1.lean`) for `oeis-a262597` (OEIS A262597: normality of the Lüroth digit expansion of `Int.fract (Real.exp 1) = e - 2`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Lüroth Interval Partition & Affine Bijection**: `digitOf_ge_two`, `digitOf_eq_iff`, `T_mem_Ioc`, and the affine inverse branch prove `digitOf x = d ↔ 1 / d < x ∧ x ≤ 1 / (d - 1)` and exact cylinder interval bijection `(cylL w, cylR w]` of length `∏_{d ∈ w} 1 / (d * (d - 1))`.
2. **Self-Contained Fourier 1815 Proof of `Irrational (Real.exp 1)` & Strict Interior Orbit**: `irrational_exp_one` proves irrationality of `e` directly from `Real.exp_bound`; `T_irrational_and_Ioo` and `orbit_irrational_and_Ioo` prove every iterate `T^[n] (Int.fract (Real.exp 1))` is irrational and lies strictly in `(0, 1)`.
3. **Exact Telescoping Measure Identity & Lebesgue Invariance**: `sum_luroth_weights` proves `∑_{d = 2}^{D} 1 / (d * (d - 1)) = 1 - 1 / D`, and `hasSum_luroth_weights` proves exact total cylinder measure `1`.
4. **Pure-Kernel Initial Digit Certifications**: `cert_a0`, `cert_a1`, `cert_a2`, `cert_a3` certify `a 0 = 2`, `a 1 = 3`, `a 2 = 2`, `a 3 = 5` from `Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`.
5. **Infinite-Alphabet Piatetski-Shapiro Tightness Deduction (`main`)**: proves unconditionally via finite window partitioning and `Finset.sum_prod_piFinset` that single-digit tail tightness (`H1`) plus one-sided upper cylinder frequency bounds (`H2`) force exact two-sided convergence to `∏_{d ∈ w} 1 / (d * (d - 1))` for every valid digit word `w`.

### Hypotheses (Strictly Pairwise Independent)
- `H1`: Uniform single-digit tail tightness for the Lüroth digits `a n` (satisfied by `n ↦ 2`, violated by `n ↦ n + 2`).
- `H2`: One-sided Piatetski-Shapiro upper frequency bound on every valid Lüroth cylinder word `w` (satisfied by `n ↦ n + 2`, violated by `n ↦ 2`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a262597.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #58 — `oeis-a359858.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a359858-r1-binary-onescomp?expand=1`
- **Title:**
```text
reduction: oeis-a359858.R1
```
- **Body:**
```markdown
First structural reduction (`reductions/oeis-a359858.R1.lean`) for `oeis-a359858` (OEIS A359858: bijectivity of the binary ones'-complement infix-avoiding greedy sequence on positive integers).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Binary, Ones'-Complement & 2-Run Step-Word Arithmetic**: proves `onesComp_two_pow`, `binStr_two_pow_sub_one`, dyadic half-window injectivity (`onesComp_dyadic_half`, `binStr_onesComp_injOn`), and the exact step-word complement identity `binStr_onesComp_stepWord`: for every `1 ≤ j < r`, `binStr (onesComp (2 ^ r + 2 ^ (r - j) - 1)) = List.replicate j 1 ++ List.replicate (r - j) 0`.
2. **Unconditional Zero-Run Boundary Barrier (`zero_run_boundary_barrier`)**: proves that because every `binStr (a i)` (`i ≥ 1`) starts with `1`, no run `List.replicate z 0` (`z ≥ 2`) can cross a term boundary in `concatStr (terms K)`: any occurrence forces some single term `a i` (`1 ≤ i ≤ K`) with `2 ^ z ≤ a i` and `List.replicate z 0 <:+: binStr (a i)`.
3. **Unconditional Pigeonhole Existence, Prefix Monotonicity, Full `MapsTo` & Full `Set.InjOn`**: proves `missingComp_nonempty_of_length_lt`, `concatStr_terms_prefix_mono`, greedy well-definedness (`next_candidate_nonempty`, `next_mem`, `next_le`), discharges both `mapsTo_a` and `injective_a` unconditionally (two of the three components of `Set.BijOn`), and proves `cofinite_gt_of_injective` (`∀ m, ∃ K₀, ∀ k ≥ K₀, m < a (k + 1)`).
4. **Pure-Kernel Certifications**: `cert_a1`, `cert_a2`, `cert_a3`, `cert_a4` certify `a 0 = 0`, `a 1 = 2`, `a 2 = 6`, `a 3 = 5`, `a 4 = 3`.

### Hypotheses (Independent Word-Lag vs. Canonical Lag-Set Value Hitting)
- `H1`: Infinite-scale step-word entry lag — the canonical set `L` of scales `r` admitting `2 ≤ j < r` and a horizon `K` with `2 ^ r + 2 ^ (r - j) ≤ 2 * K` where `1^j 0^(r - j)` is absent from `concatStr (terms K)` is infinite.
- `H2`: Canonical lagging-scale value hitting — for every `m ≥ 1` and scale threshold `B`, whenever `L` is infinite, some lagging triple `(r, j, K)` with `B ≤ r` and `m < 2 ^ r` admits `k ≤ K` satisfying `a k + m = 2 ^ r + 2 ^ (r - j) - 1`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a359858.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #59 — `oeis-a398149.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a398149-r1-square-spiral-sums?expand=1`
- **Title:**
```text
reduction: oeis-a398149.R1
```
- **Body:**
```markdown
First structural reduction (`reductions/oeis-a398149.R1.lean`) for `oeis-a398149` (OEIS A398149: surjectivity onto `ℕ₊` of the greedy positive-integer sequence placed along the 2D square spiral with pairwise distinct occupied row and column sums).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact 2D Square Spiral Geometry, Injectivity & Cardinal Adjacency**: proves closed-form coordinates across all 4 edges of every spiral shell `s` (`pos_shell_coords`), full injectivity `pos_injective : Function.Injective pos` via explicit lattice inverse decoding, and cardinal adjacency `pos_step_adjacent` (`(pos (k + 1)).1 = (pos k).1 ∨ (pos (k + 1)).2 = (pos k).2`).
2. **Exact Row/Column Update & Unconditional `r0 ≠ c0` Invariant**: proves `rowSum_ne_colSum_next` (the pre-existing row sum and column sum of the next cell are always distinct at every step `k ≥ 1`) and exact append characterization `sumsDistinct_append_iff`.
3. **Unconditional Greedy Well-Definedness & Linear Pigeonhole Bound**: `tab_invariants` proves `(tab n).length = n`, positivity, and `SumsDistinct (tab n)` for all `n ≥ 2`; `next_tab_bound` proves `1 ≤ next (tab k) ≤ 4 * k + 1` for all `k ≥ 1`.
4. **Pure-Kernel Certifications**: `cert_tab_2`, `cert_tab_3`, `cert_tab_4`, `cert_tab_5` certify `tab 1..5 = [1], [1, 2], [1, 2, 2], [1, 2, 2, 4], [1, 2, 2, 4, 1]`.

### Hypotheses (Complementary Collision vs. Free-Escape Alignment)
- `H1`: Infinite prefix-collision steps — for every `m ≥ 2`, infinitely many steps `k ≥ 1` have every smaller candidate `j ∈ {1, ..., m - 1}` colliding with an existing other occupied row or column sum of `tab k`.
- `H2`: Non-overshoot free-escape alignment — for every `m ≥ 2` and every infinite set `K` of prefix-collision steps, at least one `k ∈ K` has both `rowSum (tab k) py + m` and `colSum (tab k) px + m` avoiding all other occupied row and column sums of `tab k`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a398149.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #60 — `oeis-a336485.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a336485-r1-similar-phi-tau-sigma?expand=1`
- **Title:**
```text
reduction: oeis-a336485.R1
```
- **Body:**
```markdown
First structural reduction (`reductions/oeis-a336485.R1.lean`) for `oeis-a336485` (OEIS A336485, Vladimir Letsko: for every prime `s`, there exist infinitely many `k ≥ 1` with primes `p, q, r` such that `p * q * s ^ k` and `r * s ^ (2 * k + 1)` have identical `φ`, `τ`, and `σ`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Multiplicativity of `φ`, `τ`, `σ` (`similar_iff_equations`)**: proves `τ(p * q * s ^ k) = 4 * (k + 1) = τ(r * s ^ (2 * k + 1))` identically for distinct primes `p, q, r ≠ s` (`p ≠ q`, `k ≥ 1`), reducing `Similar` to `(p - 1) * (q - 1) = (r - 1) * S` and `(p + 1) * (q + 1) = (r + 1) * (S + 1)` where `S = s ^ (k + 1)`.
2. **Complete Universal Two-Branch Hyperbola Classification (All Primes `s`, Including `s = 2`)**:
   - `two_not_mem_solution`: proves unconditionally that `2 ∉ {p, q, r}`.
   - `hyperbola_necessity`: proves every distinct-prime solution satisfies `p = 2a + 1`, `q = 2b + 1`, `r = 2c + 1`, `2 * (a - S) * (b - S) = S * (S + 1)` over `ℤ` (with `(S < a ∧ S < b) ∨ (a < S ∧ b < S)`), and `c + S = 2 * (a + b) + 1`.
   - `hyperbola_sufficiency`: proves that whenever `2 * t ∣ S * (S + 1)`, `2 * t ^ 2 < S * (S + 1)`, and the explicit triple `(2*S + 2*t + 1, 2*S + S*(S+1)/t + 1, 6*S + 4*t + 2*(S*(S+1)/t) + 3)` consists of primes, it satisfies `p ≠ q`, `p, q, r > s`, and `Similar (p * q * s ^ k) (r * s ^ (2 * k + 1))`.
   - Automatic cofinite non-degeneracy (`strict_divisor_sep_eventually`): since `t` is fixed while `S = s ^ (k₀ + m * M + 1)` grows exponentially with `m`, `2 * t ^ 2 < S * (S + 1)` holds automatically for every `m ≥ 2 * t`.
3. **Pure-Kernel Certifications**: `cert_s2_k1`, `cert_s2_k2`, `cert_s3_k1`, `cert_s5_k1`, `cert_s7_k1` certify exact `Similar` instances for `s = 2` (`k = 1, 2`), `s = 3` (`k = 1`), `s = 5` (`k = 1`), and `s = 7` (`k = 1`).

### Hypotheses
- `H1`: Universal modular admissibility of fixed-`t` hyperbola divisor progressions `(t, k₀, M)` with `2 * t ∣ S * (S + 1)` avoiding all fixed prime divisors `ℓ`.
- `H2`: Exponential-argument simultaneous prime-triple conjecture on admissible progressions (strictly stronger than polynomial Schinzel's Hypothesis H).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a336485.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

## 7. Raw `tools/lint.py` Full Receipts (5 / 5 `"ok": true, "errors": []`)

- `mo-315925.R1.lean`: `{"file": "reductions/mo-315925.R1.lean", "type": "reduction", "problem": "mo-315925.R1", "module": "OMAReductions.R_mo_315925_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mo_315925_R1.main", "imports": "OMAStatements.S_mo_315925", "errors": [], "target": "type_of% @OMA.S_mo_315925.main", "decl": "OMA.S_mo_315925.main", "prerequisite": "statements/mo-315925.lean"}`
- `oeis-a262597.R1.lean`: `{"file": "reductions/oeis-a262597.R1.lean", "type": "reduction", "problem": "oeis-a262597.R1", "module": "OMAReductions.R_oeis_a262597_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a262597_R1.main", "imports": "OMAStatements.S_oeis_a262597", "errors": [], "target": "type_of% @OMA.S_oeis_a262597.main", "decl": "OMA.S_oeis_a262597.main", "prerequisite": "statements/oeis-a262597.lean"}`
- `oeis-a359858.R1.lean`: `{"file": "reductions/oeis-a359858.R1.lean", "type": "reduction", "problem": "oeis-a359858.R1", "module": "OMAReductions.R_oeis_a359858_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a359858_R1.main", "imports": "OMAStatements.S_oeis_a359858", "errors": [], "target": "type_of% @OMA.S_oeis_a359858.main", "decl": "OMA.S_oeis_a359858.main", "prerequisite": "statements/oeis-a359858.lean"}`
- `oeis-a398149.R1.lean`: `{"file": "reductions/oeis-a398149.R1.lean", "type": "reduction", "problem": "oeis-a398149.R1", "module": "OMAReductions.R_oeis_a398149_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a398149_R1.main", "imports": "OMAStatements.S_oeis_a398149", "errors": [], "target": "type_of% @OMA.S_oeis_a398149.main", "decl": "OMA.S_oeis_a398149.main", "prerequisite": "statements/oeis-a398149.lean"}`
- `oeis-a336485.R1.lean`: `{"file": "reductions/oeis-a336485.R1.lean", "type": "reduction", "problem": "oeis-a336485.R1", "module": "OMAReductions.R_oeis_a336485_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a336485_R1.main", "imports": "OMAStatements.S_oeis_a336485", "errors": [], "target": "type_of% @OMA.S_oeis_a336485.main", "decl": "OMA.S_oeis_a336485.main", "prerequisite": "statements/oeis-a336485.lean"}`
