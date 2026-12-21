# Wave-18 Autonomous Uncontested `lefttosolve` Batch-21 Report (PRs #96–#100, Modules #245–#249 — HISTORIC `100 / 100` CENTURY MILESTONE)

> **Date (UTC):** `2026-12-18`  
> **Execution Environment:** **100% Windows-Native — ZERO WSL Commands** (Windows Lean `4.33.1`, Windows Python `3.12.1` with `python-flint 0.9.0` + `gmpy2 2.3.2` + `ortools` + `z3` + `cvc5`, Windows `WolframScript 15.0` wrapped in `TimeConstrained[..., 15]`, OpenCode Go Chinese/Free API).  
> **Target Repository:** `lefttosolve2/open-math-agents` (fork: `stjordanis/open-math-agents`)  
> **Upstream Base Commit:** `41f6c9661b6e93ae8f354e1be0578f7ac04a85a5` (`upstream/main` live; all 5 upstream `statements/<id>.lean` blobs verified cryptographically byte-identical to `3abcede9fffd6347daa16624ddaebd8776d1c29c` and `41f6c9661b6e93ae8f354e1be0578f7ac04a85a5`)  
> **Epistemic Tier:** **Tier 2** — 5 certified structural reductions (`reductions/<id>.R1.lean`, 0 `sorry`s, 0 warnings, 0 errors, standard Lean 4 axioms only, ALL 5 strictly **zero-implication** and pairwise independent); all 5 underlying conjectures remain strictly open. *(Honest Phase-0 Tier-1 proof/counterexample screen found 0 uncontested Tier-1 closures; zero vacuous or forced Tier-1 proofs emitted. Notably, `oeis-a217016.R1.lean` proves unconditionally via Fermat's Little Theorem that `(S n).Nonempty` holds for EVERY `n ≥ 1`.)*  
> **Delivery Scope:** Branches pushed via pure Git plumbing (`1 file changed` per branch, live GitHub commit SHA and disk == git blob SHA-256 verified, `oma_pr_fork` cleanly on `main`, `.lean_build.lock` absent, `scratch/batch21` pruned from `53.79 MB` to `0.55 MB < 50 MB`). **Zero Chrome/browser actions performed** — ready for Chrome agent to open **PRs #96–#100** verbatim using the copy-paste templates below to reach **`100 / 100` live CI-green PRs**!

---

## 1. Executive Summary & Diversity Profile

All 5 Batch-21 submissions were selected from the fresh live uncontested pool (`4,648` Gate-1 candidates with `statements/*.lean` after excluding all `130` prior/retired/settled/rejected IDs across Batches 1–20 + dynamic `pr_ready/` scan), passed **two** full live 5-gate uncontested checks (pre-work and pre-push: `NOT_FOUND` in live `content/open_review.json`, `0` hits in upstream metadata exclusions, literal `total_count == 0, items == [], incomplete_results == False` on single-ID GitHub Search API `is:pr+<id>`, `0` proofs / `0` disproofs / `0` reductions in live `upstream/main`, live HTTP `404` on `proofs/<id>.lean`, `disproofs/<id>.lean`, and `reductions/<id>.R1.lean`, and live statement blob byte-identity), and span **5 distinct branches of pure mathematics**:

| PR | Problem ID | Mathematical Domain | Tier | Branch (`stjordanis/open-math-agents`) | Commit SHA | PR File | Lines | Lean 4.33.1 |
|---|---|---|---|---|---|---|---|---|
| **#96** | `mo-67057` | Algebraic Number Theory & Diophantine Geometry (Uniform Thue Equations) | Tier 2 (`R1`) | `mo-67057-r1-uniform-thue-equations` | `60130cc6150149f0a3775c1efe82e9c3c942ac45` | [mo-67057.R1.lean](reductions/mo-67057.R1.lean) | 329 | `65.23s` (0 err / 0 warn) |
| **#97** | `mo-271702` | Analytic Number Theory & Real Analysis (Second-Stage Prime-Gap Density) | Tier 2 (`R1`) | `mo-271702-r1-second-stage-prime-gap-density` | `abeb81dc6d27554a7ef74ecfd31127bb82724c65` | [mo-271702.R1.lean](reductions/mo-271702.R1.lean) | 426 | `60.49s` (0 err / 0 warn) |
| **#98** | `oeis-a216063` | Combinatorics on Words & Base-10 Digit Avoidance (Greathouse Boundedness) | Tier 2 (`R1`) | `oeis-a216063-r1-adjacent-digit-free-powers` | `0b1d45575bcb47de269126da8fe0560045649d6a` | [oeis-a216063.R1.lean](reductions/oeis-a216063.R1.lean) | 312 | `74.35s` (0 err / 0 warn) |
| **#99** | `oeis-a329415` | Combinatorics & Lexicographic Sliding-Window Permutations (7-Window 2-Prime-Sums) | Tier 2 (`R1`) | `oeis-a329415-r1-lex-seven-window-prime-sums` | `8cb052aed4974528c8bbd06dadc12fb44b74e83f` | [oeis-a329415.R1.lean](reductions/oeis-a329415.R1.lean) | 469 | `82.70s` (0 err / 0 warn) |
| **#100** | `oeis-a217016` | Additive Prime Theory & Smooth-Gap Goldbach Partitions (Broadhurst Conjecture) | Tier 2 (`R1`) | `oeis-a217016-r1-smooth-gap-goldbach-broadhurst` | `832b82c3a7f65bf9971de6bf212d0e05585bb610` | [oeis-a217016.R1.lean](reductions/oeis-a217016.R1.lean) | 465 | `80.97s` (0 err / 0 warn) |

**Total Formalized PR Code:** `2,001` lines across 5 reductions (`96,616` bytes).

---

## 2. Verification & Git Push Ledger

Every PR file was compiled sequentially (`-j1`, politely acquiring and releasing `formal_math/.lean_build.lock`) on Windows Lean `4.33.1` with exact upstream CI flags:
`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`.

| Problem ID | Blob SHA-256 (Disk = Git Blob) | `lint.py` (`--code` / full) | `#oma_guard` | `#print axioms` | `"` / `>100ch` / Banned | `diff-tree` |
|---|---|---|---|---|---|---|
| `mo-67057` | `db7c7993149726d5a58a6539022e99818b05626893abdf6375d3d60661fbdd81` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/mo-67057.R1.lean` |
| `mo-271702` | `16c2b8d7792a861300d8324120849aea7746731d4cc44fcd48196aff9ddc9fd4` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/mo-271702.R1.lean` |
| `oeis-a216063` | `cb18c792d02577241a5b2236c389948ec98ac2bd376d9eecb0d4c4f60c0323a0` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a216063.R1.lean` |
| `oeis-a329415` | `06627ac01e37d9fcaee8d88b5288995094cfa3a8df3b622746472bb9b848c6f6` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a329415.R1.lean` |
| `oeis-a217016` | `5ac5a3b7a63ad234bf28278d77918f97c231ef1b2f7251f4d9cf52c1e8a85a00` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a217016.R1.lean` |

- **IP Firewall (`check_ip_firewall`):** `5/5 PASS` (100% pure public open math).
- **Statement Immutability Check:** All 5 upstream `statements/<id>.lean` blobs verified cryptographically byte-identical to live `upstream/main` (`41f6c9661b6e93ae8f354e1be0578f7ac04a85a5`: `57ba45497bf7`, `3919400902b0`, `56dbc0e1fbb9`, `f28e71641528`, `f302b0e864de`).
- **Clone Cleanliness:** `oma_pr_fork` HEAD remains cleanly on `main`; `formal_math/.lean_build.lock` exists = `False`; `scratch/batch21` pruned from `53.79 MB` to `0.55 MB < 50 MB`.
- **Pre-Push Live PR Count (`author:[github-account]`):** `95` open PRs (`0` merged) — opening PRs #96–#100 achieves **`100 / 100`**!
- **Merged Verification Receipt:** `verify_all5_final_b21.json`.

---

## 3. Standalone Mirrors (`#245`–`#249`) in `formal_math/MathResearch/Wave18LeftToSolve/`

All 5 self-contained mirrors (`2,184` total lines; `103` total `.lean` modules now in `Wave18LeftToSolve/`) were generated directly from the final verified PR reductions and compiled sequentially with exact strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`):

| Module | Mirror File | Lines | SHA-256 | Lean 4.33.1 | Exit / Out / Err |
|---|---|---|---|---|---|
| **#245** | [Mo67057UniformThueEquationsReduction.lean](../../lean4_modules/32_wave18_lefttosolve_batch21/Mo67057UniformThueEquationsReduction.lean) | 361 | `6c6f4f60292df711115e60e8742345ade005e5b9023cec05e7495c97195a391b` | `95.86s` | `0 / 0 / 0` |
| **#246** | [Mo271702SecondStagePrimeGapDensityReduction.lean](../../lean4_modules/32_wave18_lefttosolve_batch21/Mo271702SecondStagePrimeGapDensityReduction.lean) | 460 | `f7de62696ac1d4a80a9ef754f6f696fcfbabd987f55fac7c4322d005c6c4071e` | `81.61s` | `0 / 0 / 0` |
| **#247** | [OeisA216063AdjacentDigitFreePowersReduction.lean](../../lean4_modules/32_wave18_lefttosolve_batch21/OeisA216063AdjacentDigitFreePowersReduction.lean) | 343 | `d49e27e13749a38f70df8f3d1674bc78aed5e03c52d4a0e6f8c9379a6518aa38` | `69.91s` | `0 / 0 / 0` |
| **#248** | [OeisA329415LexSevenWindowPrimeSumsReduction.lean](../../lean4_modules/32_wave18_lefttosolve_batch21/OeisA329415LexSevenWindowPrimeSumsReduction.lean) | 513 | `38e7e57fd450d2e6796d33622352bdcc83f45d8cc23cb8214c33891a6e6f0301` | `72.61s` | `0 / 0 / 0` |
| **#249** | [OeisA217016SmoothGapGoldbachBroadhurstReduction.lean](../../lean4_modules/32_wave18_lefttosolve_batch21/OeisA217016SmoothGapGoldbachBroadhurstReduction.lean) | 507 | `ae186aed1640d843f2eb776c22b33cb89baa38c54c6b11b55a460c43ae22abb2` | `75.70s` | `0 / 0 / 0` |

Receipt: `standalone_verify_batch21.json`.

---

## 4. Independent CAS & Dual OpenCode Go Chinese/Free Audit Trail

### 4.1 Independent Dual-CAS Cross-Verification (Windows-Native)
1. **WolframScript 15.0** (`wolfram_b21_verify.wls`, every check wrapped in `TimeConstrained[..., 15]`): **`PASS = 10 / 10, FAIL = 0`** (`wolfram_b21_verify.log`).
   - Verified `mo-67057` (symbolic homogeneity & rational dehomogenization identities for cubic/quartic forms, primitive solutions `(1, 0)` and `(3, 2)` of `x^3 - 2 y^3`, odd-degree axis cap `≤ 2`, squarefreeness of irreducible `x^3 - 2` and reducible `(x^2 - 2)*x`, and bounded-height check `max(|x|, |y|) ≤ h^2`);
   - Verified `mo-271702` (exact prime-gap telescoping up to `k = 150`, small values `gap 0 = 1, gap 1 = 2, gap 2 = 2, priorMean 2 = 1, priorMean 3 = 3/2`, exact symbolic `Integrate[Exp[-t], {t, 0, 1}] === 1 - Exp[-1]`, empirical density + exact `ε = 0.25` sandwich at `N = 4000`, and monotone convergence of `priorMean(i)/log(i)` toward `1`);
   - Verified `oeis-a216063` (exact `9^L` word enumeration for `L = 1..4`, `10 ∣ n → k ≤ 1`, concrete certificates `2^0, 2^17, ¬2^18, ¬10^2`, and OEIS power-reduction records `2^126 = 4^63 = 8^42`, `3^133`, `9^33 = 3^66`, `5^32`, `6^26`, `7^27`);
   - Verified `oeis-a329415` (25-term valid 7-window 2-prime-sums greedy sequence with exact `primeSums == 2`, conservation `outDeg == inDeg ≤ 2`, bipartite even/odd presence per 7-window, unconditional zero-prime-sum one-step extension `(M+1)*(B+3)! + 1`, and exhaustive 6-tuple pigeonhole parity check);
   - Verified `oeis-a217016` (exact `a(1) = 8, a(2) = 24, a(3) = 90, a(4) = 210` all `prime(n)`-smooth, unconditional FLT nonemptiness congruence `P_n^(2*(p_{n+1}-1)) ≡ 1 (mod p_{n+1})` for `n = 1..12` + direct `16 ∈ S 1`, and sieve-blindness verification).
2. **Python-FLINT `0.9.0` (40 dps Arb balls) + GMPY2 `2.3.2`** (`cas_flint_gmpy2_b21.py`): **`5 / 5 PASS`** (`cas_flint_gmpy2_b21.json`):
   - `mo-67057`: 40-dps `flint.arb` roots `2^(1/3)` and `2^(1/2)`, max primitive count `3` for `x^3 - 2 y^3 = h` (`h ≤ 120`), `max(|x|,|y|)/h^2 ≤ 0.555556 ≤ 1.0`, odd axis max `1 ≤ 2` (`0.023s`);
   - `mo-271702`: exact telescoping over first `20,000` primes, `secondStageCount(20000) = 11,209` (`0.56045` vs 40-dps `1 - exp(-1) = 0.6321205588...`), `priorMean/logN = 1.13468` descending toward `1`, and `ε = 0.25` sandwich `True` (`0.035s`);
   - `oeis-a216063`: exact `9^L` enumeration verified through `L = 5` (`100,000` integers), exact records for `n = 2..15`, and 40-dps `flint.arb` word-density tail `∑_{n=11}^{100} (9/10)^(30 log_10 n) = 0.635388 < 1` (`0.126s`);
   - `oeis-a329415`: 80-term valid greedy sequence verified for all 74 windows, exact conservation `outDeg == inDeg ≤ 2`, bipartite parity, and zero-prime-sum extension verified via `gmpy2.is_prime` (`0.002s`);
   - `oeis-a217016`: exact `a(1)..a(7) = [8, 24, 90, 210, 840, 10920, 13650]`, FLT nonemptiness verified for `n = 1..25` via `gmpy2.powmod`, and `H1` (`a(n) ≤ P_n`) verified for `n = 4..7` (`0.114s`).

### 4.2 Dual OpenCode Go Chinese/Free Adversarial Audit (`10 / 10 APPROVE`)
- **Models Used (STRICTLY Chinese/Free OpenCode Go ONLY):** `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` (`\$0.00` overage, `0` American models, `0` Codex CLI; `14` total Batch-21 calls logged in `opencode_go_receipts.jsonl`: `4` early design audit calls + `10` final per-file audit calls, all `status=PASS`, `cost=0`).
- **Early Phase-0 & Design-Audit Rejections (Recommended for Batch-22+ Exclusion):** Screened out `3` candidates before Lean drafting: `oeis-a217729` (contested single-ID `tc=1`), `oeis-a092210` (contested single-ID `tc=1`), and `mo-471120` (retired at early dual design audit because a universal smooth-intertwining `H2` over all topological 7-spheres is implausibly strong for an existential isospectral exotic-sphere conjecture).

| File | `opencode-go/glm-5.3-flash` | `opencode-go/kimi-k3.1-pro` |
|---|---|---|
| `mo-67057.R1.lean` | `VERDICT: APPROVE` (`19.24s`) | `VERDICT: APPROVE` (`9.26s`) |
| `mo-271702.R1.lean` | `VERDICT: APPROVE` (`61.83s`) | `VERDICT: APPROVE` (`9.94s`) |
| `oeis-a216063.R1.lean` | `VERDICT: APPROVE` (`12.50s`) | `VERDICT: APPROVE` (`9.35s`) |
| `oeis-a329415.R1.lean` | `VERDICT: APPROVE` (`24.28s`) | `VERDICT: APPROVE` (`14.94s`) |
| `oeis-a217016.R1.lean` | `VERDICT: APPROVE` (`31.90s`) | `VERDICT: APPROVE` (`11.57s`) |
| **Total** | **5 / 5 APPROVE** | **5 / 5 APPROVE** |

Receipt: `final_opencode_audit_b21.json`.

---

## 5. Pre-Push Live 5-Gate Uncontested Audit Trail

Receipt: `pre_push_and_push_receipt_b21.json` (`upstream/main = 41f6c9661b6e93ae8f354e1be0578f7ac04a85a5`, `excluded_prior_count = 130`).

| Problem ID | Gate 1 (`open_review.json`) | Gate 2a (Metadata Exclusions) | Gate 2b (GitHub Search `is:pr+<id>`) | Gate 3 (`upstream/main` + Live Raw 404) | Gate 5 (Stmt Blob) / IP |
|---|---|---|---|---|---|
| `mo-67057` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, disproofs=0, reds=0, 404=True/True/True` | `57ba45497bf7` byte-id / `ok=True` |
| `mo-271702` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, disproofs=0, reds=0, 404=True/True/True` | `3919400902b0` byte-id / `ok=True` |
| `oeis-a216063` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, disproofs=0, reds=0, 404=True/True/True` | `56dbc0e1fbb9` byte-id / `ok=True` |
| `oeis-a329415` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, disproofs=0, reds=0, 404=True/True/True` | `f28e71641528` byte-id / `ok=True` |
| `oeis-a217016` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, disproofs=0, reds=0, 404=True/True/True` | `f302b0e864de` byte-id / `ok=True` |

---

## 6. Copy-Paste Verbatim PR Titles & Bodies (For Chrome PR Submission — PRs #96–#100)

### PR #96 — `mo-67057.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:mo-67057-r1-uniform-thue-equations?expand=1`
- **Title:**
```text
mo-67057.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/mo-67057.R1.lean`) for `mo-67057` (MathOverflow 67057: C. L. Stewart's 1991 JAMS conjecture on a uniform upper bound `c₀` for the number of primitive solutions `(x, y)` to Thue equations `F(x, y) = h` for `h > C(F)`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Homogeneity Scaling & Sign-Involution Symmetry (`eval_smul_of_isHomogeneous`, `eval_neg_of_isHomogeneous`, `primSols_neg_mem_of_even`)**: proves for every homogeneous binary form `F ∈ ℤ[x, y]` of degree `r` that `F(t*x, t*y) = t^r * F(x, y)`, `F(-x, -y) = (-1)^r * F(x, y)`, and for even `r` that `(x, y) ↦ (-x, -y)` preserves `primSols F h`.
2. **Exact Axis-Solution Bounds (`zero_zero_not_mem_primSols`, `primSols_axis_ncard_le_four`, `primSols_axis_ncard_le_two_of_odd`)**: proves `(0, 0) ∉ primSols F h`, at most `4` primitive solutions satisfy `x = 0 ∨ y = 0` for any `F, h`, and at most `2` when `r` is odd and `0 < h`.
3. **Exact Rational Dehomogenization (`eval_eq_pow_mul_dehomog`)**: proves for every homogeneous `F` of degree `r` and every `y ≠ 0` that `(F(x, y) : ℚ) = y^r * f_F(x / y)` where `f_F(t) = F(t, 1) ∈ ℚ[X]`.
4. **Explicit Box Cardinality Bound (`boundedPrimSols_finite_and_card`)**: embeds `{p ∈ primSols F h | max |p.1| |p.2| ≤ B}` into `[-B, B]^2`, proving finiteness and `.ncard ≤ (2 * B + 1) ^ 2`.
5. **Classical Cubic Thue Witness (`thueCubicForm_witness`)**: certifies that `x^3 - 2*y^3` is homogeneous of degree `3` with primitive solutions `(1, 0)` for `h = 1` and `(3, 2)` for `h = 11`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Uniform bounded-height Thue cap (Stewart 1991 open regime): `∃ c₀, ... ∀ h > C₁, {p ∈ primSols F h | max |p.1| |p.2| ≤ h.natAbs ^ 2}.ncard ≤ c₀` (says nothing about finiteness or solutions with `max(|x|, |y|) > h^2`).
- `H2`: Large-height extinction (per-root Roth 1955 corollary for squarefree degree-`r ≥ 3` binary forms): `∀ r F ..., ∃ C₂, ∀ h > C₂, ∀ p ∈ primSols F h, max |p.1| |p.2| ≤ h.natAbs ^ 2` (gives finiteness and an `O(h^4)` count bound, with zero uniform constant `c₀`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/mo-67057.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #97 — `mo-271702.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:mo-271702-r1-second-stage-prime-gap-density?expand=1`
- **Title:**
```text
mo-271702.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/mo-271702.R1.lean`) for `mo-271702` (MathOverflow 271702: second-stage prime-gap density conjecture asserting that `secondStageCount N / N → 1 - exp(-1)`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Prime-Gap Telescoping & Closed Form for `priorMean` (`sum_gap_nat`, `sum_gap_real`, `priorMean_eq`)**: proves unconditionally that `∑ j ∈ Finset.range k, gap j = Nat.nth Nat.Prime k - 2`, whence `priorMean i = ((p_{i-1} : ℝ) - 2) / ((i - 1 : ℕ) : ℝ)` for every `i ≥ 2`.
2. **Prime-Gap Lower Bounds & Small-Index Certificates (`one_le_gap`, `two_le_gap_of_pos`, `small_gap_and_priorMean_values`)**: proves `gap i ≥ 1` everywhere, `gap i ≥ 2` for `i ≥ 1`, and certifies `gap 0 = 1`, `gap 1 = 2`, `gap 2 = 2`, `priorMean 2 = 1`, `priorMean 3 = 3 / 2`.
3. **Exact Exponential Integral Identity (`integral_exp_neg_zero_one`)**: proves via Mathlib's `intervalIntegral` that `∫ t in (0 : ℝ)..1, Real.exp (-t) = 1 - Real.exp (-1)`.
4. **Asymptotic Normalization Transfer (`log_pred_div_log_tendsto_one`, `priorMean_div_log_tendsto_one`)**: proves `log(i - 1) / log(i) → 1` and deduces `priorMean i / log(i) → 1` directly from the Prime Number Theorem (`H1`).
5. **Exact `ε`-Band Counting Sandwich & Continuity Transfer (`secondStageCount_sandwich`, `main`)**: sandwiches `secondStageCount N` between fixed-threshold counts `gap i < (1 ± ε) * log i` up to `O(I₀)` and passes to the limit via continuity of `t ↦ 1 - exp(-t)` at `t = 1`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Prime Number Theorem for the `i`-th prime: `p_i / (i * log i) → 1` (classical unconditional theorem; zero mention of `gap`, `priorMean`, `secondStageCount`, or `exp`).
- `H2`: Gallagher's 1976 exponential law for normalized prime gaps: for every `t > 0`, `#{i < N | gap i < t * log i} / N → 1 - exp(-t)` (conditional on Hardy-Littlewood prime `k`-tuple hypotheses; zero mention of `priorMean` or `secondStageCount`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/mo-271702.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #98 — `oeis-a216063.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a216063-r1-adjacent-digit-free-powers?expand=1`
- **Title:**
```text
oeis-a216063.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a216063.R1.lean`) for `oeis-a216063` (OEIS A216063: Charles R. Greathouse IV's conjecture that the maximum exponent `k` for which the base-10 expansion of `n ^ k` has no two identical adjacent digits is globally bounded over all `n ≥ 2`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Combinatorics-on-Words Enumeration (`noAdjEqDigits_mul_ten_add_iff`, `card_noAdjEqDigits_exact_nine_pow`)**: proves by induction on digit length `L ≥ 1` via exact `Finset.card_biUnion` fiber decomposition that the count of `L`-digit integers (`10^(L-1) ≤ m < 10^L`) with `NoAdjEqDigits m` equals `9 ^ L` exactly.
2. **Exact Mod-100 Obstruction & `10 ∣ n` Elimination (`not_noAdjEqDigits_of_mod_100`, `noAdjEqDigits_pow_le_one_of_dvd_ten`)**: proves that every `m ≥ 10` with matching last two digits fails `NoAdjEqDigits m`, hence every base `n ≥ 1` divisible by `10` satisfies `NoAdjEqDigits (n ^ k) → k ≤ 1` unconditionally.
3. **Exact Power-Base Reduction (`noAdjEqDigits_pow_mul_iff`, `pow_base_bound_transfer`)**: proves `NoAdjEqDigits ((b ^ a) ^ k) ↔ NoAdjEqDigits (b ^ (a * k))`, collapsing bases `4, 8, 9` and all larger pure powers of `{2, 3, 5, 6, 7}` unconditionally to the five primitive single-digit bases.
4. **Pure-Kernel Concrete Certificates (`small_noAdjEqDigits_certificates`)**: certifies `NoAdjEqDigits (2 ^ 0)`, `NoAdjEqDigits (2 ^ 17)`, `¬ NoAdjEqDigits (2 ^ 18)` (`262144`), and `¬ NoAdjEqDigits (10 ^ 2)` (`100`).

### Hypotheses (Zero-Implication, Disjoint Base Partitions, Pairwise Independent)
- `H1`: Per-base finiteness for the five primitive single-digit bases `b ∈ {2, 3, 5, 6, 7}` (`∃ B, ∀ k, NoAdjEqDigits (b ^ k) → k ≤ B`, no uniform constant assumed; covers `{2, 3, 5, 6, 7}` and all their powers via `pow_base_bound_transfer`).
- `H2`: Uniform exponent bound over all bases `n ≥ 11` with `¬ 10 ∣ n` that are not powers of any `b ∈ {2, 3, 5, 6, 7}` (100% disjoint from `H1` with zero overlap even on composite powers; motivated by the `(9/10)^D` word-density heuristic).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a216063.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #99 — `oeis-a329415.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a329415-r1-lex-seven-window-prime-sums?expand=1`
- **Title:**
```text
oeis-a329415.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a329415.R1.lean`) for `oeis-a329415` (OEIS A329415: M. F. Hasler's conjecture that the lexicographically earliest sequence of distinct positive integers with exactly two prime pairwise sums in every window of seven consecutive terms is a permutation of `ℕ+`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Uniqueness of Lexicographically Earliest Sequence (`isLexEarliest_unique`)**: proves unconditionally via `Nat.find` that at most one lexicographically earliest valid sequence exists.
2. **Exact Sliding-Window Prime-Degree Conservation (`primeSums_split_left`, `primeSums_split_right`, `sliding_window_conservation`)**: proves for every valid sequence `s` and every `i : ℕ` that the outgoing left prime-sum degree at `s i` equals the incoming right prime-sum degree at `s (i + 7)`, and both are at most `2`.
3. **Bipartite Parity Obstruction & Infinitude (`bipartite_parity_window`, `infinite_even_and_odd`)**: proves that every 7-window of a valid sequence contains both an even and an odd term, forcing infinitely many even and infinitely many odd terms.
4. **Pigeonhole Parity Triple & Zero-Prime-Sum Extension (`pigeonhole_same_parity_triple`, `exists_zero_prime_sum_extension`)**: proves that any 6 terms contain at least 3 of the same parity, and constructs `(M + 1) * (B + 3)! + 1` to prove unconditionally that any 6 positive terms admit arbitrarily large extensions forming zero prime sums with all 6 terms.
5. **Exact Prefix-Replacement Validity (`validPrefix_replace_last`)**: proves that replacing `s k` (`k ≥ 6`) by an unused positive `m` matching the left prime-sum degree on `s(k-6)..s(k-1)` preserves validity of all 7-windows in `[0, k]`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Local degree-matching placement window: for every valid sequence `s` and positive `m` omitted from `s`, there exists `k ≥ 6` with `m < s k` such that `m` matches the left prime-sum degree of `s k` against `s(k-6)..s(k-1)` (zero mention of `IsLexEarliest` or `LexLt`).
- `H2`: Finite-to-infinite valid prefix extendability (Dickson-type): every valid `(k + 1)`-prefix (`k ≥ 6`) extends to an infinite valid sequence `t : ℕ → ℕ` (zero mention of `IsLexEarliest`, `LexLt`, or surjectivity).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a329415.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #100 — `oeis-a217016.R1` (CENTURY MILESTONE PR #100!)
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a217016-r1-smooth-gap-goldbach-broadhurst?expand=1`
- **Title:**
```text
oeis-a217016.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a217016.R1.lean`) for `oeis-a217016` (OEIS A217016: David Broadhurst's conjecture that the least `r > 1` without a `prime n`-smooth-difference Goldbach partition of `2 * r` is itself `prime n`-smooth).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Primorial Sieve Criterion & Compositeness (`not_prime_of_mem_S`, `mem_S_of_primorial_dvd`)**: proves every `r ∈ S n` is composite, and proves unconditionally that any composite multiple `r > 1` of the `n`-th primorial `P_n = ∏ k < n, p_k` whose neighbors `(r - 1, r + 1)` are not twin primes lies in `S n` (every `prime n`-smooth offset `d ≥ 2` shares a prime factor `ℓ ≤ prime n` with `r`, forcing `r + d` composite).
2. **Unconditional Nonemptiness Theorem via Fermat's Little Theorem (`S_nonempty_unconditional`)**: proves unconditionally for EVERY `n ≥ 1` that the `prime n`-smooth integer `r = P_n ^ (2 * (p_{n+1} - 1))` satisfies `p_{n+1} ∣ (r - 1)` with `r - 1 > p_{n+1}` (making `r - 1` composite) and hence `r ∈ S n` — establishing `(S n).Nonempty` unconditionally for all `n ≥ 1`.
3. **Sieve-Blindness & Primorial Lower Bound (`sieve_blindness`, `primorial_lt_of_dvd_and_rough`)**: proves any rough prime `q > prime n` dividing `r` never divides `r - d` or `r + d` for positive `prime n`-smooth `d < r`, and any multiple of `P_n` divisible by a rough prime `q > prime n` strictly exceeds `P_n`.
4. **Pure-Kernel Exact Certifications (`small_a_certified`)**: certifies `a 1 = 8`, `a 2 = 24`, `a 3 = 90`, and `210 ∈ S 4`, proving Broadhurst's conjecture unconditionally for `n = 1, 2, 3`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Primorial-scale witness existence for `n ≥ 4`: `∀ n ≥ 4, ∃ r ∈ S n, r ≤ ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k` (consistent with `a 4 = 210 ≤ 210`, `a 5 = 840 ≤ 2310`, `a 6 = 10920 ≤ 30030`, `a 7 = 13650 ≤ 510510`; zero mention of smoothness of `r`).
- `H2`: Descent below incomplete-primorial rough elements for `n ≥ 4`: every `r ∈ S n` not divisible by `P_n` that has a prime factor `q > prime n` admits a strictly smaller `r' ∈ S n` with `r' < r` (zero mention of `a n` or `sInf`; alone leaves rough multiples of `P_n` unconstrained).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a217016.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

## 7. Raw `tools/lint.py` Full Receipts (5 / 5 `"ok": true, "errors": []`)

- `mo-67057.R1.lean`: `{"file": "reductions/mo-67057.R1.lean", "type": "reduction", "problem": "mo-67057.R1", "module": "OMAReductions.R_mo_67057_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mo_67057_R1.main", "imports": "OMAStatements.S_mo_67057", "errors": [], "target": "type_of% @OMA.S_mo_67057.main", "decl": "OMA.S_mo_67057.main", "prerequisite": "statements/mo-67057.lean"}`
- `mo-271702.R1.lean`: `{"file": "reductions/mo-271702.R1.lean", "type": "reduction", "problem": "mo-271702.R1", "module": "OMAReductions.R_mo_271702_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mo_271702_R1.main", "imports": "OMAStatements.S_mo_271702", "errors": [], "target": "type_of% @OMA.S_mo_271702.main", "decl": "OMA.S_mo_271702.main", "prerequisite": "statements/mo-271702.lean"}`
- `oeis-a216063.R1.lean`: `{"file": "reductions/oeis-a216063.R1.lean", "type": "reduction", "problem": "oeis-a216063.R1", "module": "OMAReductions.R_oeis_a216063_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a216063_R1.main", "imports": "OMAStatements.S_oeis_a216063", "errors": [], "target": "type_of% @OMA.S_oeis_a216063.main", "decl": "OMA.S_oeis_a216063.main", "prerequisite": "statements/oeis-a216063.lean"}`
- `oeis-a329415.R1.lean`: `{"file": "reductions/oeis-a329415.R1.lean", "type": "reduction", "problem": "oeis-a329415.R1", "module": "OMAReductions.R_oeis_a329415_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a329415_R1.main", "imports": "OMAStatements.S_oeis_a329415", "errors": [], "target": "type_of% @OMA.S_oeis_a329415.main", "decl": "OMA.S_oeis_a329415.main", "prerequisite": "statements/oeis-a329415.lean"}`
- `oeis-a217016.R1.lean`: `{"file": "reductions/oeis-a217016.R1.lean", "type": "reduction", "problem": "oeis-a217016.R1", "module": "OMAReductions.R_oeis_a217016_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a217016_R1.main", "imports": "OMAStatements.S_oeis_a217016", "errors": [], "target": "type_of% @OMA.S_oeis_a217016.main", "decl": "OMA.S_oeis_a217016.main", "prerequisite": "statements/oeis-a217016.lean"}`
