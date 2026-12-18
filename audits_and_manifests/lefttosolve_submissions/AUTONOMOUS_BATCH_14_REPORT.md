# Wave-18 Autonomous Uncontested `lefttosolve` Batch-14 Report (PRs #61–#65, Modules #210–#214)

> **Date (UTC):** `2026-12-18`  
> **Execution Environment:** **100% Windows-Native — ZERO WSL Commands** (Windows Lean `4.33.1`, Windows Python `3.12.1` with `python-flint 0.9.0` + `gmpy2 2.3.2`, Windows `WolframScript 15.0` wrapped in `TimeConstrained[..., 15]`, OpenCode Go Chinese/Free API).  
> **Target Repository:** `lefttosolve2/open-math-agents` (fork: `stjordanis/open-math-agents`)  
> **Upstream Base Commit:** `c7547cde67dd71237c4661f1e6e8e97c88b9e02a` (`upstream/main` live)  
> **Epistemic Tier:** **Tier 2** — 5 certified structural reductions (`reductions/<id>.R1.lean`, 0 `sorry`s, 0 warnings, 0 errors, standard Lean 4 axioms only); all 5 underlying conjectures remain strictly open.  
> **Delivery Scope:** Branches pushed via pure Git plumbing (`1 file changed` per branch, SHA-256 verified, `oma_pr_fork` cleanly on `main`, `.lean_build.lock` absent, `scratch/batch14` pruned to `22.51 MB < 50 MB`). **Zero Chrome/browser actions performed** — ready for Chrome agent `b373048b` to open PRs #61–#65 verbatim using the copy-paste templates below.

---

## 1. Executive Summary & Diversity Profile

All 5 Batch-14 submissions were selected from the fresh live uncontested pool (`4,571` Gate-1 candidates with `statements/*.lean` after excluding all `73` prior/retired/settled IDs across Batches 1–13), passed **two** full live 5-gate uncontested checks (pre-work and pre-push: `NOT_FOUND` in live `content/open_review.json`, `0` hits in upstream metadata exclusions, literal `total_count == 0, items == [], incomplete_results == False` on single-ID GitHub Search API `is:pr+<id>`, `0` proofs / `0` reductions in live `upstream/main`, and live HTTP `404` on both `proofs/<id>.lean` and `reductions/<id>.R1.lean`), and span **5 distinct branches of mathematics**:

| PR | Problem ID | Mathematical Domain | Tier | Branch (`stjordanis/open-math-agents`) | Commit SHA | PR File | Lines | Lean 4.33.1 |
|---|---|---|---|---|---|---|---|---|
| **#61** | `oeis-a120337` | Analytic & Algebraic Number Theory | Tier 2 (`R1`) | `oeis-a120337-r1-euler-irregular-density` | `4d0037c0653072ae80a47efd460c02e9b684c1ff` | [oeis-a120337.R1.lean](reductions/oeis-a120337.R1.lean) | 681 | `270.15s` (0 err / 0 warn) |
| **#62** | `oeis-a336089` | Continued Fractions & Diophantine Approximation | Tier 2 (`R1`) | `oeis-a336089-r1-harmonic-cf-length` | `d5edf55e585e4bbf1290c63fc67d3d6d92d13992` | [oeis-a336089.R1.lean](reductions/oeis-a336089.R1.lean) | 459 | `80.21s` (0 err / 0 warn) |
| **#63** | `oeis-a396785` | Discrete Arithmetic Dynamical Systems | Tier 2 (`R1`) | `oeis-a396785-r1-divstep-avoid-primes` | `ea352e35bc178c6707ff6416bf0a18a8a7ea1f93` | [oeis-a396785.R1.lean](reductions/oeis-a396785.R1.lean) | 600 | `90.79s` (0 err / 0 warn) |
| **#64** | `oeis-a344448` | Cyclotomic Polynomials & Analytic Sieve Theory | Tier 2 (`R1`) | `oeis-a344448-r1-cyclotomic-prime-cols` | `13bd326822249c2f5389f28ee2aa973ca91f54f3` | [oeis-a344448.R1.lean](reductions/oeis-a344448.R1.lean) | 500 | `80.65s` (0 err / 0 warn) |
| **#65** | `oeis-a387681` | Exponential & Permuted-Power Combinatorics | Tier 2 (`R1`) | `oeis-a387681-r1-permuted-power-sums` | `132a94f9b6836fad1c6d204a665980262b4f5699` | [oeis-a387681.R1.lean](reductions/oeis-a387681.R1.lean) | 790 | `179.77s` (0 err / 0 warn) |

**Total Formalized PR Code:** `3,030` lines across 5 reductions (`134,858` bytes).

---

## 2. Verification & Git Push Ledger

Every PR file was compiled sequentially (`-j1`, holding and releasing `formal_math/.lean_build.lock`) on Windows Lean `4.33.1` with exact upstream CI flags:
`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`.

| Problem ID | Blob SHA-256 (Disk = Git Blob) | `lint.py` (`--code` / full) | `#oma_guard` | `#print axioms` | `"` / `>100ch` / Banned | `diff-tree` |
|---|---|---|---|---|---|---|
| `oeis-a120337` | `8c36fabb051a405a19ca07bd75075db3237ba149970e7f009dc6b888d13cb1ba` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a120337.R1.lean` |
| `oeis-a336089` | `d3f353a5ec6322dfc0e4add94dbbe704f11d6918ddc24159f6c2c5907aed8d2b` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a336089.R1.lean` |
| `oeis-a396785` | `8b32e788a47a81a7a9f890c1f7088d8d70d6e6adff8947de350eea8fa75cc0b1` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a396785.R1.lean` |
| `oeis-a344448` | `9adbd5005f92c7e2870f50ef1a099ba95a7cb3aee6302d898ff8a292a146aa45` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a344448.R1.lean` |
| `oeis-a387681` | `cc1f3a4ee64997d1a9f757d9a578a30f78f5d3119d939bfe0a6fc4092cd6f422` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a387681.R1.lean` |

- **IP Firewall (`check_ip_firewall`):** `5/5 PASS` (100% pure public open math).
- **Clone Cleanliness:** `oma_pr_fork` HEAD remains cleanly on `main`; `formal_math/.lean_build.lock` exists = `False`.
- **Pre-Push Live PR Count (`author:[github-account]`):** `60` open PRs (`0` merged).
- **Merged Verification Receipt:** `verify_all5_final_b14.json`.

---

## 3. Standalone Mirrors (`#210`–`#214`) in `formal_math/MathResearch/Wave18LeftToSolve/`

All 5 self-contained mirrors were generated directly from the final verified PR reductions and compiled sequentially with exact strict CI flags (`-D maxHeartbeats=200000`):

| Module | Mirror File | Lines | SHA-256 | Lean 4.33.1 | Exit / Out / Err |
|---|---|---|---|---|---|
| **#210** | [OeisA120337EulerIrregularDensityReduction.lean](../../lean4_modules/25_wave18_lefttosolve_batch14/OeisA120337EulerIrregularDensityReduction.lean) | 720 | `623e46a14b8efde47cc3fcfda72343a5d6d52e25e4d1358b9f311810adf5acb3` | `94.79s` | `0 / 0 / 0` |
| **#211** | [OeisA336089HarmonicContinuedFractionReduction.lean](../../lean4_modules/25_wave18_lefttosolve_batch14/OeisA336089HarmonicContinuedFractionReduction.lean) | 497 | `311aea7d6b201f094df05f715c80d72b3217bd47bf52f22315ef728dca9aa3f9` | `71.76s` | `0 / 0 / 0` |
| **#212** | [OeisA396785DivStepAvoidPrimesReduction.lean](../../lean4_modules/25_wave18_lefttosolve_batch14/OeisA396785DivStepAvoidPrimesReduction.lean) | 630 | `2dc6b34f692e1c58086a38ce7b8c5058c32df6f28deb036ba3fdd0c2e462a967` | `62.91s` | `0 / 0 / 0` |
| **#213** | [OeisA344448CyclotomicPrimeColumnsReduction.lean](../../lean4_modules/25_wave18_lefttosolve_batch14/OeisA344448CyclotomicPrimeColumnsReduction.lean) | 522 | `65ec816eb6f57c53f9527be709561054f39e8dc3ab6dc78055b04365b5df7da1` | `69.43s` | `0 / 0 / 0` |
| **#214** | [OeisA387681PermutedPowerSumsReduction.lean](../../lean4_modules/25_wave18_lefttosolve_batch14/OeisA387681PermutedPowerSumsReduction.lean) | 819 | `5b862556707ea4aaf72be7dac71801b11247660420c76f8bdb49f9b945d852c4` | `68.68s` | `0 / 0 / 0` |

Receipt: `standalone_verify_batch14.json`.

---

## 4. Independent CAS & Dual OpenCode Go Chinese/Free Audit Trail

### 4.1 Independent Dual-CAS Cross-Verification (Windows-Native)
1. **WolframScript 15.0** (`wolfram_b14_verify.wls`, every check wrapped in `TimeConstrained[..., 15]`): **`PASS = 10 / 10, FAIL = 0`** (`wolfram_b14_verify.log`).
   - Verified `oeis-a120337` (`eulerE 0..5 = [1, -1, 5, -61, 1385, -50521]`, oddness across even indices, small-prime regularity `{2, 3, 5, 7, 11, 13, 17}`, smallest Euler-irregular prime `19`, and finite Bonferroni inequalities);
   - Verified `oeis-a336089` (exact A336089 hits `k = 7, 10, 14` with `L = (6, 12), (8, 16), (9, 18)`, Lamé Fibonacci bounds, and Oresme dyadic lower bounds);
   - Verified `oeis-a396785` (initial terms `b 0..19`, 4-step parity reset, `b n ≤ 4*n` envelope, and exact Divisor-Transfer Theorem across gaps `j ∈ {2, 3, 4}`);
   - Verified `oeis-a344448` (`Cyclotomic[3^(k+1), x] = x^(2*3^k) + x^(3^k) + 1` irreducibility, Nagell prime-divisor congruence `q = 3 ∨ q ≡ 1 [MOD 3^(k+1)]`, and column certificates `k = 0, 1, 2`);
   - Verified `oeis-a387681` (strict power rearrangement inequality, two-term binomial diagonal-dominance bound, `545` 2-way witness, and exponential height bounds).
2. **Python-FLINT `0.9.0` + GMPY2 `2.3.2`** (`cas_flint_gmpy2_b14.py`): **`5 / 5 PASS`** (`cas_flint_gmpy2_b14.json`) — 36 Euler oddness checks + 60-digit `arb` check of `1 - exp(-1/2)` (error `8.56e-61`), 60 harmonic Lamé checks + Oresme to `1024`, `5,765` A396785 divisor-transfer hits up to `N = 100,000`, `5` cyclotomic `fmpz_poly.factor()` irreducibility checks + `83` Nagell divisor checks, and A387681 binomial (`≤ 79`), diagonal (`≤ 34`), and `545` witness checks.

### 4.2 Dual OpenCode Go Chinese/Free Adversarial Audit (`10 / 10 APPROVE`)
- **Models Used (STRICTLY Chinese/Free OpenCode Go ONLY):** `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` (`\$0.00` overage, `0` American models, `0` Codex CLI; `14` total Batch-14 calls logged in `opencode_go_receipts.jsonl`: 2 Round-1 design calls + 2 Round-2 design calls + 10 final per-file audit calls).
- **Substantive Improvements Driven by Adversarial Design Audits:**
  1. Dropped `mo-510733` (`TREE(n)` primality) and `oeis-a333676` (Ulam multiples) after Round-1 GLM audit flagged heuristic Borel–Cantelli fragility and pre-threshold circularity, replacing them with `oeis-a344448` and `oeis-a387681`.
  2. `oeis-a396785`: upgraded from implication-based hypotheses to a zero-implication quantitative prime-density intersection with guarded `ℕ`-subtractions (`j + 1 ≤ k * p`) and documented empirical survivor prime density (`~3.3%–3.8%` across `x ≤ 15,000`) plus explicit hit witnesses (`b 4 = 2`, `b 12 = 3`, `b 14 = 7`).
  3. `oeis-a344448`: patched `H2` to require strict cube-root-rough semiprime factors (`N < q₁^3 ∧ N < q₂^3`) so the semiprime set is an exact subset of the cyclotomic `P_2` rough set in `H1`.

| File | `opencode-go/glm-5.3-flash` | `opencode-go/kimi-k3.1-pro` |
|---|---|---|
| `oeis-a120337.R1.lean` | `VERDICT: APPROVE` (`62.37s`) | `VERDICT: APPROVE` (`10.55s`) |
| `oeis-a336089.R1.lean` | `VERDICT: APPROVE` (`37.68s`) | `VERDICT: APPROVE` (`12.17s`) |
| `oeis-a396785.R1.lean` | `VERDICT: APPROVE` (`35.96s`) | `VERDICT: APPROVE` (`11.00s`) |
| `oeis-a344448.R1.lean` | `VERDICT: APPROVE` (`33.43s`) | `VERDICT: APPROVE` (`13.57s`) |
| `oeis-a387681.R1.lean` | `VERDICT: APPROVE` (`18.08s`) | `VERDICT: APPROVE` (`11.90s`) |
| **Total** | **5 / 5 APPROVE** | **5 / 5 APPROVE** |

Receipt: `final_opencode_audit_b14.json`.

---

## 5. Pre-Push Live 5-Gate Uncontested Audit Trail

Receipt: `pre_push_and_push_receipt_b14.json` (`upstream/main = c7547cde67dd71237c4661f1e6e8e97c88b9e02a`, `open_review.json = 9,354,253` bytes).

| Problem ID | Gate 1 (`open_review.json`) | Gate 2a (Metadata Exclusions) | Gate 2b (GitHub Search `is:pr+<id>`) | Gate 3 (`upstream/main` + Live Raw 404) | Gate 4 / IP |
|---|---|---|---|---|---|
| `oeis-a120337` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True` | `ok=True` |
| `oeis-a336089` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True` | `ok=True` |
| `oeis-a396785` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True` | `ok=True` |
| `oeis-a344448` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True` | `ok=True` |
| `oeis-a387681` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True` | `ok=True` |

---

## 6. Copy-Paste Verbatim PR Titles & Bodies (For Chrome Agent `b373048b`)

### PR #61 — `oeis-a120337.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a120337-r1-euler-irregular-density?expand=1`
- **Title:**
```text
oeis-a120337.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a120337.R1.lean`) for `oeis-a120337` (OEIS A120337: Ernvall–Metsänkylä asymptotic relative density `1 - 1 / √e` of Euler-irregular primes).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact `eulerTable` Recursion & Prefix Stability**: proves `(eulerTable k).length = k + 1`, prefix stability `(eulerTable m).getD k 0 = eulerE k` for `k ≤ m`, and the exact binomial recurrence `∑ j ∈ Finset.range (k + 1), C(2k, 2j) * eulerE j = 0` for all `k ≥ 1`.
2. **Universal Oddness & Non-Vanishing of Euler Numbers**: proves via the exact even-binomial sum `∑ j ∈ Finset.range (k + 1), C(2k, 2j) = 2 ^ (2 * k - 1)` that `Odd (eulerE k)` for every `k : ℕ`, yielding `eulerE k ≠ 0` and `¬ IsEulerIrregular 2`.
3. **Pure-Kernel Certifications**: certifies exact values `eulerE 0..5 = [1, -1, 5, -61, 1385, -50521]`, Euler-regularity for all primes `p ∈ {2, 3, 5, 7, 11, 13, 17}`, and the smallest Euler-irregular prime `IsEulerIrregular 19` (`k = 5`, `19 ∣ -50521`).
4. **Exact Finite Bonferroni Inclusion–Exclusion Inequalities**: defines the Euler-irregularity index `i_E(p)` and its `r`-th factorial moment `M_r(x) = ∑_{p ≤ x prime} Nat.choose (i_E p) r`, proving unconditionally for every truncation depth `m` and every `x` the two-sided Bonferroni bracket `∑_{r=1}^{2m} (-1)^(r-1) M_r(x) ≤ #{p ≤ x : IsEulerIrregular p} ≤ ∑_{r=1}^{2m+1} (-1)^(r-1) M_r(x)`.
5. **Exact Alternating Exponential Limit & Two-Sided Squeeze (`main`)**: proves `∑_{r=1}^M (-1)^(r-1) (1/2)^r / r! → 1 - Real.exp (-1 / 2)` and deduces `main` from `H1` and `H2`.

### Hypotheses (Pairwise Independent)
- `H1`: Asymptotic upper bound `(M_r x : ℝ) / π(x) ≤ (1 / 2) ^ r / r! + ε` for every fixed `r ≥ 1`.
- `H2`: Asymptotic lower bound `(1 / 2) ^ r / r! - ε ≤ (M_r x : ℝ) / π(x)` for every fixed `r ≥ 1`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a120337.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #62 — `oeis-a336089.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a336089-r1-harmonic-cf-length?expand=1`
- **Title:**
```text
oeis-a336089.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a336089.R1.lean`) for `oeis-a336089` (OEIS A336089, Benoit Cloitre: infinitude of `k ≥ 1` such that `L (H k 1 ^ 2) = 2 * L (H k 1)`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Euclidean Continued Fraction Theory**: proves `cf_pos`, scale invariance `cf (d * p) (d * q) = cf p q` (`d > 0`), the exact rational-quotient length bridge `L ((a : ℚ) / (b : ℚ)) = (cf a b).length` (`0 < b`), integer-shift invariance `L (x + m) = L x` (`0 ≤ x`), and exact rational squaring coprimality `(x ^ 2).num.natAbs = x.num.natAbs ^ 2` and `(x ^ 2).den = x.den ^ 2`.
2. **Classical 1844 Lamé Fibonacci Bound**: proves `Nat.fib ((cf p q).length) ≤ q` and `Nat.fib ((cf p q).length + 1) ≤ p` for all `0 < q ≤ p`, yielding `Nat.fib (L (H k 1)) ≤ (H k 1).den` and `Nat.fib (L (H k 1 ^ 2)) ≤ (H k 1).den ^ 2`.
3. **Oresme Dyadic Harmonic Divergence**: proves strict monotonicity of `H · 1`, `1 ≤ H k 1` for all `k ≥ 1`, and `1 + (m : ℚ) / 2 ≤ H (2 ^ m) 1` for every `m : ℕ`.
4. **Pure-Kernel Certifications**: certifies exact OEIS A336089 hits `k = 7` (`L = 6, 12`), `k = 10` (`L = 8, 16`), and `k = 14` (`L = 9, 18`).
5. **Discrete Upward-Crossing & Unit-Step Zero-Capture Theorem (`main`)**: proves unconditionally over `ℤ` that two-sided infinite sign oscillation of `Δ k = L (H k 1 ^ 2) - 2 * L (H k 1)` forces infinitely many adjacent upward crossings `Δ k ≤ 0 ≤ Δ (k + 1)`, and any upward crossing with unit-step bound `Δ (k + 1) ≤ Δ k + 1` captures an exact zero `Δ k = 0 ∨ Δ (k + 1) = 0`.

### Hypotheses (Pairwise Independent)
- `H1`: Unbounded two-sided sign oscillation of `L (H k 1 ^ 2) - 2 * L (H k 1)` (`≤ 0` infinitely often and `≥ 0` infinitely often).
- `H2`: Whenever the canonical upward sign-crossing set is infinite, infinitely many crossings satisfy the unit-step non-overshoot bound `Δ (k + 1) ≤ Δ k + 1` over `ℤ`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a336089.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #63 — `oeis-a396785.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a396785-r1-divstep-avoid-primes?expand=1`
- **Title:**
```text
oeis-a396785.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a396785.R1.lean`) for `oeis-a396785` (OEIS A396785, Sam Chapman: infinitude of primes `p` avoiding every division-step hit `b (k * p) = p`, `k > 1`, in the A381466 recurrence).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Positivity & No Consecutive Division Steps**: proves `0 < b n` for all `n`, `b n ∣ n` and `2 * b n ≤ n` at every division step `n`, and `no_consec_div_step`: two consecutive division steps never occur (since `gcd(n, n + 1) = 1`).
2. **4-Step Parity Reset Theorem (`parity_reset_four`)**: proves unconditionally that among any four consecutive positive integers `n, n + 1, n + 2, n + 3`, at least one is a division step.
3. **Linear Envelope Theorem (`b_le_four_mul`, `b_le_five_mul`)**: proves `b n ≤ 4 * n` for all `n ≥ 4` and `b n ≤ 5 * n` for all `n ≥ 1`.
4. **Exact Division-Step Characterization (`b_mul_eq_prime_iff`)**: proves for every prime `p` and `k > 1` that `b (k * p) = p ↔ Nat.gcd (b (k * p - 1)) (k * p) = k`.
5. **Divisor-Transfer Theorem (`div_step_transfer`)**: proves unconditionally that whenever `p` is an odd prime, `k > 1`, and `b (k * p) = p`, there exists a gap `j ∈ {2, 3, 4}` (`j + 1 ≤ k * p`) such that `d = k * p - j` is a division step with factor `g = Nat.gcd (b (d - 1)) d ≥ 2` satisfying `k ∣ g + 2` (`j = 2`), `k ∣ 3 * g + 3` (`j = 3`), or `2 ∣ k ∧ k ∣ 6 * g + 4` (`j = 4`), hence `k ≤ 6 * g + 4`.
6. **Pure-Kernel Certifications**: certifies `b 0..19` and exclusions `¬ InSeq 2, 3, 5, 7, 19`.

### Hypotheses (Zero-Implication Quantitative Prime-Density Split)
- `H1`: Uniform positive lower prime density `c > 0` for odd primes avoiding all small-multiplier division hits `1 < k ≤ K`.
- `H2`: Vanishing upper prime density `≤ ε` (as transfer factor threshold `B → ∞`) of odd primes admitting any large-transfer division hit (`k > 6 * B + 4`, `j ∈ {2, 3, 4}`, `B < g`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a396785.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #64 — `oeis-a344448.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a344448-r1-cyclotomic-prime-cols?expand=1`
- **Title:**
```text
oeis-a344448.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a344448.R1.lean`) for `oeis-a344448` (OEIS A344448, Martin Becker: infinitude of primes `p` such that `p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1` is prime, for every column `k : ℕ`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Cyclotomic Polynomial Identification & Irreducibility**: proves `Polynomial.cyclotomic (3 ^ (k + 1)) ℤ = X ^ (2 * 3 ^ k) + X ^ (3 ^ k) + 1` and its irreducibility over `ℤ` for every `k : ℕ`.
2. **Exact Mod-3 Obstruction & Universal Local Admissibility**: proves `x ^ (3 ^ k) % 3 = x % 3`, excludes every prime `p ≡ 1 (mod 3)` (`3 ∣ Φ_{3^(k+1)}(p)`), proves `Φ_{3^(k+1)}(p) % 3 = 1` for all `p ≡ 2 (mod 3)`, and proves universal Bunyakovsky local admissibility for every `k` and every prime `ℓ`.
3. **Nagell–Euler Cyclotomic Prime-Divisor Congruence Theorem**: proves via exact multiplicative order `orderOf (p : (ZMod q)ˣ) = 3 ^ (k + 1)` that every prime divisor `q` of `p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1` satisfies `q = 3 ∨ q ≡ 1 [MOD 3 ^ (k + 1)]`.
4. **Cube-Root Roughness Dichotomy**: proves every `N ≥ 2` whose prime divisors all satisfy `N < q ^ 3` is either prime or a `P_2` semiprime `q₁ * q₂` with `N < q₁ ^ 3` and `N < q₂ ^ 3`; hence every `p ≡ 2 (mod 3)` in the cyclotomic `P_2` rough set has `Φ_{3^(k+1)}(p)` either prime or a cube-root-rough semiprime `q₁ * q₂` with `q₁ ≡ q₂ ≡ 1 [MOD 3 ^ (k + 1)]`.
5. **Pure-Kernel Certifications**: certifies `2, 3, 5, 17 ∈ column 0`, `2, 3 ∈ column 1` (`73, 757`), and `2 ∈ column 2` (`262657`).

### Hypotheses (Zero-Implication Quantitative Sieve Split)
- `H1`: Infinitude of primes `p ≡ 2 (mod 3)` whose cyclotomic value `Φ_{3^(k+1)}(p)` is cube-root rough among primes `q ≡ 1 [MOD 3 ^ (k + 1)]`.
- `H2`: Strict upper semiprime share `θ < 1` among those cube-root-rough `P_2` cyclotomic values (sieve parity-barrier breaking).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a344448.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #65 — `oeis-a387681.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a387681-r1-permuted-power-sums?expand=1`
- **Title:**
```text
oeis-a387681.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a387681.R1.lean`) for `oeis-a387681` (OEIS A387681: infinitude of positive integers admitting exactly `7` permuted self-power sum representations `∑ s_i ^ x_i = n` with `1 < s₁ < ... < sₜ` and `{s_i} = {x_i}`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Finiteness & Exponential Height Bounds**: proves every valid representation `(t, s, x)` of `n` satisfies `2 ^ (s i) ≤ n`, `s i ≤ n`, `x i ≤ n`, and `t ≤ n`, establishing `(RepSet n).Finite`.
2. **Strict Power Rearrangement Inequality**: proves `a ^ d + b ^ c < a ^ c + b ^ d` for `1 < a < b` and `1 < c < d`, deducing `∑ i, s i ^ x i ≤ ∑ i, s i ^ s i` by induction on `t`.
3. **Binomial Diagonal-Dominance Bounds**: proves `∑ j ∈ Finset.Icc 2 (M - 1), j ^ j < M ^ M` (`M ≥ 3`), and proves via the elementary two-term binomial bound `2 * (M - 1) ^ (M - 1) ≤ M ^ (M - 1)` that for `M ≥ 4`, any representation with `∀ i, s i ≤ M` omitting the diagonal pair `(M, M)` satisfies `∑ i, s i ^ x i < M ^ M`.
4. **Exact `M ^ M`-Stability Bijection Theorem (`ways_add_pow_self_eq`)**: proves unconditionally for every `n₀ > 0` and `M ≥ max 4 (n₀ + 1)` that appending `(M, M)` gives an exact bijection `RepSet n₀ ≃ {w ∈ RepSet (n₀ + M ^ M) | ∀ i, w.2.1 i ≤ M}`, yielding `ways n₀ ≤ ways (n₀ + M ^ M)` unconditionally and `ways (n₀ + M ^ M) = ways n₀` whenever `n₀ + M ^ M` is alien-free.
5. **Alien-Representation Bipartite Ceiling (`alien_rep_bipartite_ceiling`)**: proves any alien representation of `n₀ + M ^ M` (`n₀ < M ^ M`, `4 ≤ M`) satisfies `∀ i, M < s i → x i < M` and `#{i | M < s i} ≤ #{i | s i < M}`.
6. **Pure-Kernel Certifications**: certifies `1 ≤ ways 4` (`2^2 = 4`) and `2 ≤ ways 545` (`2^6 + 3^2 + 4^4 + 6^3 = 2^7 + 3^5 + 5^3 + 7^2 = 545`).

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Existence of at least one positive base witness `n₀` with `ways n₀ = 7`.
- `H2`: For every positive `n₀`, infinitely many `M` yield an alien-free shift `n₀ + M ^ M` (every representation of `n₀ + M ^ M` uses only bases `≤ M`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a387681.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

## 7. Raw `tools/lint.py` Full Receipts (5 / 5 `"ok": true, "errors": []`)

- `oeis-a120337.R1.lean`: `{"file": "reductions/oeis-a120337.R1.lean", "type": "reduction", "problem": "oeis-a120337.R1", "module": "OMAReductions.R_oeis_a120337_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a120337_R1.main", "imports": "OMAStatements.S_oeis_a120337", "errors": [], "target": "type_of% @OMA.S_oeis_a120337.main", "decl": "OMA.S_oeis_a120337.main", "prerequisite": "statements/oeis-a120337.lean"}`
- `oeis-a336089.R1.lean`: `{"file": "reductions/oeis-a336089.R1.lean", "type": "reduction", "problem": "oeis-a336089.R1", "module": "OMAReductions.R_oeis_a336089_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a336089_R1.main", "imports": "OMAStatements.S_oeis_a336089", "errors": [], "target": "type_of% @OMA.S_oeis_a336089.main", "decl": "OMA.S_oeis_a336089.main", "prerequisite": "statements/oeis-a336089.lean"}`
- `oeis-a396785.R1.lean`: `{"file": "reductions/oeis-a396785.R1.lean", "type": "reduction", "problem": "oeis-a396785.R1", "module": "OMAReductions.R_oeis_a396785_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a396785_R1.main", "imports": "OMAStatements.S_oeis_a396785", "errors": [], "target": "type_of% @OMA.S_oeis_a396785.main", "decl": "OMA.S_oeis_a396785.main", "prerequisite": "statements/oeis-a396785.lean"}`
- `oeis-a344448.R1.lean`: `{"file": "reductions/oeis-a344448.R1.lean", "type": "reduction", "problem": "oeis-a344448.R1", "module": "OMAReductions.R_oeis_a344448_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a344448_R1.main", "imports": "OMAStatements.S_oeis_a344448", "errors": [], "target": "type_of% @OMA.S_oeis_a344448.main", "decl": "OMA.S_oeis_a344448.main", "prerequisite": "statements/oeis-a344448.lean"}`
- `oeis-a387681.R1.lean`: `{"file": "reductions/oeis-a387681.R1.lean", "type": "reduction", "problem": "oeis-a387681.R1", "module": "OMAReductions.R_oeis_a387681_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a387681_R1.main", "imports": "OMAStatements.S_oeis_a387681", "errors": [], "target": "type_of% @OMA.S_oeis_a387681.main", "decl": "OMA.S_oeis_a387681.main", "prerequisite": "statements/oeis-a387681.lean"}`
