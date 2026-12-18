# Wave-18 Autonomous Uncontested `lefttosolve` Batch-16 Report (PRs #71–#75, Modules #220–#224)

> **Date (UTC):** `2026-12-18`  
> **Execution Environment:** **100% Windows-Native — ZERO WSL Commands** (Windows Lean `4.33.1`, Windows Python `3.12` with `python-flint 0.9.0` + `gmpy2 2.3.2`, Windows `WolframScript 15.0` wrapped in `TimeConstrained[..., 15]`, OpenCode Go Chinese/Free API).  
> **Target Repository:** `lefttosolve2/open-math-agents` (fork: `stjordanis/open-math-agents`)  
> **Upstream Base Commit:** `af80145c2fce04d8c037cadddd3e991f0481bae2` (`upstream/main` live)  
> **Epistemic Tier:** **Tier 2** — 5 certified structural reductions (`reductions/<id>.R1.lean`, 0 `sorry`s, 0 warnings, 0 errors, standard Lean 4 axioms only, ALL 5 strictly **zero-implication** and pairwise independent); all 5 underlying conjectures remain strictly open. *(Exhaustive Tier-1 hunt across all `4,590` Gate-1 candidates found 0 uncontested single-ID Gate-2b Tier-1 proof/disproof targets; zero vacuous or forced proofs emitted.)*  
> **Delivery Scope:** Branches pushed via pure Git plumbing (`1 file changed` per branch, live GitHub commit SHA and disk == git blob SHA-256 verified, `oma_pr_fork` cleanly on `main`, `.lean_build.lock` absent, `scratch/batch16` pruned to `6.04 MB < 50 MB`). **Zero Chrome/browser actions performed** — ready for Chrome agent `b373048b` to open PRs #71–#75 verbatim using the copy-paste templates below.

---

## 1. Executive Summary & Diversity Profile

All 5 Batch-16 submissions were selected from the fresh live uncontested pool (`4,590` Gate-1 candidates with `statements/*.lean` after excluding all `83` prior/retired/settled IDs across Batches 1–15), passed **two** full live 5-gate uncontested checks (pre-work and pre-push: `NOT_FOUND` in live `content/open_review.json`, `0` hits in upstream metadata exclusions, literal `total_count == 0, items == [], incomplete_results == False` on single-ID GitHub Search API `is:pr+<id>`, `0` proofs / `0` reductions in live `upstream/main`, and live HTTP `404` on `proofs/<id>.lean`, `disproofs/<id>.lean`, and `reductions/<id>.R1.lean`), and span **5 distinct branches of pure mathematics**:

| PR | Problem ID | Mathematical Domain | Tier | Branch (`stjordanis/open-math-agents`) | Commit SHA | PR File | Lines | Lean 4.33.1 |
|---|---|---|---|---|---|---|---|---|
| **#71** | `oeis-a324965` | Combinatorics & Permutation Stack-Sorting | Tier 2 (`R1`) | `oeis-a324965-r1-stack-sort-fibbinary` | `9546fa2a7c1429eb10eee5d118d9c56c55af006f` | [oeis-a324965.R1.lean](reductions/oeis-a324965.R1.lean) | 384 | `74.28s` (0 err / 0 warn) |
| **#72** | `mo-351120` | Transcendental & Complex Analytic Number Theory | Tier 2 (`R1`) | `mo-351120-r1-zeta-preimage-irrational` | `c60946d01c25c30609d684045807e0558ff2a489` | [mo-351120.R1.lean](reductions/mo-351120.R1.lean) | 518 | `83.77s` (0 err / 0 warn) |
| **#73** | `oeis-a264789` | Arithmetic Dynamical Systems (`√3 x + 1`) | Tier 2 (`R1`) | `oeis-a264789-r1-sqrt3-collatz-drift` | `10945b9df2d6eb74351e3d2022cbfdd5d1c50d84` | [oeis-a264789.R1.lean](reductions/oeis-a264789.R1.lean) | 365 | `56.21s` (0 err / 0 warn) |
| **#74** | `oeis-a365474` | Multiplicative Number Theory & Monotone Subsequences | Tier 2 (`R1`) | `oeis-a365474-r1-totient-lis-threshold` | `6506552a8aaad936ae4d33007a5c95d8fbe6a6be` | [oeis-a365474.R1.lean](reductions/oeis-a365474.R1.lean) | 409 | `57.52s` (0 err / 0 warn) |
| **#75** | `oeis-a187094` | Analytic Sieve Theory & Elliptic-Curve Primes | Tier 2 (`R1`) | `oeis-a187094-r1-cheng-good-primes` | `0dfe74d84da3866e376d115ea3966c60a1b3a615` | [oeis-a187094.R1.lean](reductions/oeis-a187094.R1.lean) | 318 | `72.27s` (0 err / 0 warn) |

**Total Formalized PR Code:** `1,994` lines across 5 reductions (`96,823` bytes).

---

## 2. Verification & Git Push Ledger

Every PR file was compiled sequentially (`-j1`, holding and releasing `formal_math/.lean_build.lock`) on Windows Lean `4.33.1` with exact upstream CI flags:
`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`.

| Problem ID | Blob SHA-256 (Disk = Git Blob) | `lint.py` (`--code` / full) | `#oma_guard` | `#print axioms` | `"` / `>100ch` / Banned | `diff-tree` |
|---|---|---|---|---|---|---|
| `oeis-a324965` | `994e0f810e4c37a6767c45497ad6a00681932414948e3dca39b1fc752bf742ee` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a324965.R1.lean` |
| `mo-351120` | `28388d3491dce8299a4aab57343c9335b69f4da29a8531e181fc01e77927a276` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/mo-351120.R1.lean` |
| `oeis-a264789` | `63ea09a8463c51913f2bed9d27574d9ba486b82d78937f4de2ad50c1f87e622a` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a264789.R1.lean` |
| `oeis-a365474` | `2a8a9eadd6f7411fdc159708e3b53912a56346f2cfa577bc9ac62a79bac677e1` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a365474.R1.lean` |
| `oeis-a187094` | `d95ffb50078e8e7bb9d0ecf8b2c61b213ea24826cc16c9618bac4a6c1f4a3296` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a187094.R1.lean` |

- **IP Firewall (`check_ip_firewall`):** `5/5 PASS` (100% pure public open math).
- **Statement Immutability Check:** All 5 upstream `statements/<id>.lean` blobs verified LF-identical to live `upstream/main` (`af80145c2fce04d8c037cadddd3e991f0481bae2`).
- **Clone Cleanliness:** `oma_pr_fork` HEAD remains cleanly on `main`; `formal_math/.lean_build.lock` exists = `False`; `scratch/batch16` pruned from `53.65 MB` to `6.04 MB < 50 MB`.
- **Pre-Push Live PR Count (`author:[github-account]`):** `70` open PRs (`0` merged).
- **Merged Verification Receipt:** `verify_all5_final_b16.json`.

---

## 3. Standalone Mirrors (`#220`–`#224`) in `formal_math/MathResearch/Wave18LeftToSolve/`

All 5 self-contained mirrors were generated directly from the final verified PR reductions and compiled sequentially with exact strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`):

| Module | Mirror File | Lines | SHA-256 | Lean 4.33.1 | Exit / Out / Err |
|---|---|---|---|---|---|
| **#220** | [OeisA324965StackSortFibbinaryReduction.lean](../../lean4_modules/27_wave18_lefttosolve_batch16/OeisA324965StackSortFibbinaryReduction.lean) | 438 | `64bcbbb4b8c57437ae59331ee1cb1230f3b0b86b37cb28d4dc9a0079f8485622` | `218.41s` | `0 / 0 / 0` |
| **#221** | [Mo351120ZetaPreimageIrrationalReduction.lean](../../lean4_modules/27_wave18_lefttosolve_batch16/Mo351120ZetaPreimageIrrationalReduction.lean) | 541 | `8a6726646ecc39b106cede0a8528e97af8193e25ee9418f584952fae9d811fc7` | `74.76s` | `0 / 0 / 0` |
| **#222** | [OeisA264789SqrtThreeCollatzDriftReduction.lean](../../lean4_modules/27_wave18_lefttosolve_batch16/OeisA264789SqrtThreeCollatzDriftReduction.lean) | 390 | `94b42b6c922fb82087b4c14c59317ed2f14997909f397b182d7b5ba21282f938` | `78.62s` | `0 / 0 / 0` |
| **#223** | [OeisA365474TotientLisThresholdReduction.lean](../../lean4_modules/27_wave18_lefttosolve_batch16/OeisA365474TotientLisThresholdReduction.lean) | 443 | `a2a11b090892d1dd227127af380a4b2ec99f9d6dc6beb7aba7247c13615e536b` | `80.44s` | `0 / 0 / 0` |
| **#224** | [OeisA187094ChengGoodPrimesReduction.lean](../../lean4_modules/27_wave18_lefttosolve_batch16/OeisA187094ChengGoodPrimesReduction.lean) | 365 | `a86bdb5a859e43f7d519fc6030fb77e9cbee44ac7985949b931a140882ff07e1` | `79.34s` | `0 / 0 / 0` |

Receipt: `standalone_verify_batch16.json`.

---

## 4. Independent CAS & Dual OpenCode Go Chinese/Free Audit Trail

### 4.1 Independent Dual-CAS Cross-Verification (Windows-Native)
1. **WolframScript 15.0** (`wolfram_b16_verify.wls`, every check wrapped in `TimeConstrained[..., 15]`): **`PASS = 10 / 10, FAIL = 0`** (`wolfram_b16_verify.log`).
   - Verified `oeis-a324965` (`a(2^m - 1) = Fib(m)` for `m = 1..13`, `Fib(m)^10 ≤ 2^(7m)` for `m = 1..80`, `Fib(k + 10) ≤ 128 Fib(k)` for `k = 3..80`);
   - Verified `mo-351120` (30-digit `Zeta[x] - 1/(x - 1) ∈ (1/2, 2/3)` across `(1, 2]`, `Zeta[2] < 2`, and zero coprime Diophantine solutions for `a ∈ {1, 2, 3, 4, 6, 10}`, `n ∈ [2, 100]`);
   - Verified `oeis-a264789` (exact `751^49 < 4^39 * 250^49`, 40-digit `T x = Floor[Sqrt[3] x + 1] = isqrt(3x^2) + 1`, `250 (T x)^2 ≤ 751 x^2`, and all 4 cycles `T^[2] 1 = 1`, `T^[2] 3 = 3`, `T^[9] 37 = 37`, `T^[18] 19 = 19`);
   - Verified `oeis-a365474` (composite totient deficit `φ(k) + ⌊√k⌋ ≤ k` on `4..20,000` and exact `L(m)` at `m = 1, 2, 3, 4, 5, 10, 100, 1000`);
   - Verified `oeis-a187094` (30-digit `Good 23` certificate via `q = 11 ∣ 22` and Hasse-interval AP union bound at `n = 100,000`).
2. **Python-FLINT `0.9.0` + GMPY2 `2.3.2`** (`cas_flint_gmpy2_b16.py`): **`5 / 5 PASS`** (`cas_flint_gmpy2_b16.json`):
   - `oeis-a324965`: dyadic Fibonacci identity on `m = 1..15`, `(a n)^10 ≤ 128 n^7` on `1..32,767`, `A134664(1..6) = [1, 2, 6, 24, 114, 606]`, and OEIS `A324918(n) ≥ Fib(⌊log₂ n⌋ + 1)` verified on all published `32 ≤ n ≤ 69` (`0.053s`);
   - `mo-351120`: 40-digit ball-arithmetic `flint.acb.zeta()` residual strictly inside `[0.577361, 0.644809] ⊂ (1/2, 2/3)` on `(1, 2)` and zero coprime solutions for `a ∈ {1, 2, 3, 4, 6, 10}` across `n = 2..199` (`0.107s`);
   - `oeis-a264789`: 40-digit `flint.arb` certification of `T x = isqrt(3x^2) + 1` on odd `x ≤ 20,000`, `250 (T x)^2 ≤ 751 x^2` on odd `x ∈ [1001, 200,000]`, exact `751^49 < 4^39 * 250^49`, all 4 cycles, and `H1` (`39 k ≤ 88 E`) verified with `0` failures across all `49,001` integers `n ∈ [1000, 50,000]` (worst stopping time `k = 466` at `n = 8083`, `0.373s`);
   - `oeis-a365474`: composite deficit verified up to `100,000`, `L(31957) - π(31957) = 3492 - 3428 = 64`, `L(100000) - π(100000) = 9656 - 9592 = 64`, and `H2` verified with `0` composite extensions across all composites in `(31957, 100,000]` (`0.459s`);
   - `oeis-a187094`: 30-digit `flint.arb` certification of `Good 23` and union-bound AP counts at `n = 10^4, 10^5, 10^6, 10^7` (`ap_sum_ratio * log log n = 0.2995 < 0.3466 = log 2 / 2` at `n = 10^7`, `0.038s`).

### 4.2 Dual OpenCode Go Chinese/Free Adversarial Audit (`10 / 10 APPROVE`)
- **Models Used (STRICTLY Chinese/Free OpenCode Go ONLY):** `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` (`\$0.00` overage, `0` American models, `0` Codex CLI; `22` total Batch-16 calls logged in `opencode_go_receipts.jsonl`: 2 early design calls + 10 first-pass audit calls + 10 final `10/10 APPROVE` calls).
- **Substantive Epistemic & Mathematical Improvements Driven by Adversarial Audit:**
  1. **Retired `mo-352081` for epistemic integrity:** first-pass `glm-5.3-flash` flagged spike-sum plausibility; exact Jensen's formula on `z = e^{2iθ}` then proved `(1/π) ∫_0^π log|1 + (tan θ + 1)/(n (tan(θ + 1) + 1))| dθ = +log(1 + 1/n) > 0` identically for every `n ≥ 1`, and 10M-term numerical tests showed wild tail oscillations in `[-16.74, +9.68]`. We retired `mo-352081` rather than submit a reduction resting on implausible hypotheses, replacing it with `oeis-a264789` (Arithmetic Dynamical Systems, where the exact contraction threshold `39 / 88 ≈ 0.44318` lies strictly below all 4 cycles `≥ 4/9 ≈ 0.44444` and the `1/2` heuristic drift, verified on `49,001` trajectories with `0` failures).
  2. **Upgraded `oeis-a324965`:** replaced the initial `n^(7/10)` (`0.700 > log₂ φ ≈ 0.69424`) tail hypothesis at `1024` with the sharp exact dyadic-Fibonacci hypothesis `Nat.fib (Nat.log 2 n + 1) ≤ A324918 n` for `n ≥ 32`, matching the exact fibbinary exponent `log₂ φ`, shrinking `H2` from `1,011` cases to `19` cases (`[13, 31]`), and matching all published OEIS A324918 values `32 ≤ n ≤ 69`.
  3. **Clarified `oeis-a187094`:** explicitly documented Mertens' second theorem over primes `q ∈ (X, 2X)` at `X = (log n)^2` (`∑_{q prime} 1/(q - 1) ~ (log 2)/(log X) = (log 2 / 2) / log log n`) so the `log log n` denominator in `H2` is completely transparent.

| File | `opencode-go/glm-5.3-flash` | `opencode-go/kimi-k3.1-pro` |
|---|---|---|
| `oeis-a324965.R1.lean` | `VERDICT: APPROVE` (`29.62s`) | `VERDICT: APPROVE` (`4.93s`) |
| `mo-351120.R1.lean` | `VERDICT: APPROVE` (`26.44s`) | `VERDICT: APPROVE` (`10.90s`) |
| `oeis-a264789.R1.lean` | `VERDICT: APPROVE` (`24.21s`) | `VERDICT: APPROVE` (`15.37s`) |
| `oeis-a365474.R1.lean` | `VERDICT: APPROVE` (`23.40s`) | `VERDICT: APPROVE` (`7.67s`) |
| `oeis-a187094.R1.lean` | `VERDICT: APPROVE` (`44.54s`) | `VERDICT: APPROVE` (`31.96s`) |
| **Total** | **5 / 5 APPROVE** | **5 / 5 APPROVE** |

Receipt: `final_opencode_audit_b16.json`.

---

## 5. Pre-Push Live 5-Gate Uncontested Audit Trail

Receipt: `pre_push_and_push_receipt_b16.json` (`upstream/main = af80145c2fce04d8c037cadddd3e991f0481bae2`, `excluded_prior_count = 83`).

| Problem ID | Gate 1 (`open_review.json`) | Gate 2a (Metadata Exclusions) | Gate 2b (GitHub Search `is:pr+<id>`) | Gate 3 (`upstream/main` + Live Raw 404) | Gate 4 / IP |
|---|---|---|---|---|---|
| `oeis-a324965` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `mo-351120` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a264789` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a365474` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a187094` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |

---

## 6. Copy-Paste Verbatim PR Titles & Bodies (For Chrome Agent `b373048b`)

### PR #71 — `oeis-a324965.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a324965-r1-stack-sort-fibbinary?expand=1`
- **Title:**
```text
oeis-a324965.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a324965.R1.lean`) for `oeis-a324965` (OEIS A324965, Colin Defant 2019: `a n ≤ A324918 n` for all `n ≥ 13`, comparing odd fibbinary partial sums against 3-stack-sortable permutation parity partial sums).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Bitwise Characterization & Shift Invariance of `A324964`**: proves via `Nat.testBit` that `k &&& (k / 2) = 0 ↔ ∀ i, ¬ (k.testBit i = true ∧ k.testBit (i + 1) = true)`, `A324964 k = 0` on `[2^(m+1) + 2^m, 2^(m+2) - 1]`, and `A324964 (2^(m+1) + k) = A324964 k` for all `m ≥ 1` and `k < 2^m`.
2. **Exact Dyadic Fibonacci Identity & Binary-Logarithm Envelope**: proves `a (2 ^ m - 1) = Nat.fib m` for every `m ≥ 1`, `Monotone a`, and `a n ≤ Nat.fib (Nat.log 2 n + 1)` for every `n : ℕ`.
3. **Sharp Pure-Integer Fibonacci & Sublinear Power Envelopes**: proves `3 * Nat.fib (k + 1) ≤ 5 * Nat.fib k` (`k ≥ 4`), `Nat.fib (k + 10) ≤ 128 * Nat.fib k` (`k ≥ 3`), `Nat.fib m ^ 10 ≤ 2 ^ (7 * m)` (`m ≥ 1`), and `(a n) ^ 10 ≤ 128 * n ^ 7` for all `n ≥ 1`.
4. **Pure-Kernel Exact Certifications**: certifies `A134664 k` for `k = 1, 2, 3, 4` (`1, 2, 6, 24`), `A324918 4 = 1`, and `a n` at `n = 0, 1, 5, 9, 13, 15`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Exact dyadic-Fibonacci parity growth bound on 3-stack-sortable permutations for `n ≥ 32`: `∀ n : ℕ, 32 ≤ n → Nat.fib (Nat.log 2 n + 1) ≤ A324918 n`.
- `H2`: Exact finite prefix bound on the 19 integers `[13, 31]`: `∀ n : ℕ, 13 ≤ n → n < 32 → a n ≤ A324918 n`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a324965.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #72 — `mo-351120.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:mo-351120-r1-zeta-preimage-irrational?expand=1`
- **Title:**
```text
mo-351120.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/mo-351120.R1.lean`) for `mo-351120` (MathOverflow 351120: irrationality of every real `x > 1` satisfying `riemannZeta (x : ℂ) = (n : ℂ)` for an integer `n ≥ 2`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Real Dirichlet Series Representation**: proves `HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-x)) (riemannZeta (x : ℂ)).re` for every real `x > 1`.
2. **Elementary Convex-Trapezoid & Mean-Value Step Inequalities**: proves via first and second derivatives (without measure-theoretic integration) that `(a + 1) ^ (-x) < (a ^ (1 - x) - (a + 1) ^ (1 - x)) / (x - 1) < (a ^ (-x) + (a + 1) ^ (-x)) / 2` for all `x > 1` and `a > 0`.
3. **Unconditional Two-Sided Zeta Enclosure**: telescopes the step inequalities and passes to `N → ∞` to prove `1 / (x - 1) + 1 / 2 < (riemannZeta (x : ℂ)).re < 1 / (x - 1) + 1` for every real `x > 1`, and `x < 2` for every preimage of `n ≥ 2`.
4. **Unconditional Diophantine & Stieltjes-Window Elimination**: proves unconditionally that any reduced rational preimage `x = 1 + a / b` (`Nat.Coprime a b`) obeys `3 ≤ a` and `3 * n - 2 ≤ b`, and in the Stieltjes window `(3 * n - 2) * a < 3 * b` and `2 * b < (2 * n - 1) * a` rules out all `a ∈ {1, 2, 3, 4, 6, 10}` (including `a = 10` by parity contradiction on `b = 10 * n - 6`), forcing `5 ≤ a`, `a ≠ 6`, `a ≠ 10`, and `5 * n - 3 ≤ b`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Pure real-analytic Stieltjes upper bound on `(1, 2)`: `∀ x : ℝ, 1 < x → x < 2 → (riemannZeta (x : ℂ)).re < 1 / (x - 1) + 2 / 3`.
- `H2`: Diophantine exclusion restricted to the surviving reduced rational window (`5 ≤ a`, `a ≠ 6`, `a ≠ 10`, `0 < b`, `Nat.Coprime a b`, `(3 * n - 2) * a < 3 * b`, `2 * b < (2 * n - 1) * a`): `riemannZeta ((1 + (a : ℝ) / b : ℝ) : ℂ) ≠ (n : ℂ)`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/mo-351120.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #73 — `oeis-a264789.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a264789-r1-sqrt3-collatz-drift?expand=1`
- **Title:**
```text
oeis-a264789.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a264789.R1.lean`) for `oeis-a264789` (OEIS A264789: eventual periodicity of every positive integer trajectory under the `√3 * x + 1` Collatz-type map `T x = if Even x then x / 2 else ⌊Real.sqrt 3 * x + 1⌋₊`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Integer Square-Root Formula**: proves `T x = Nat.sqrt (3 * x ^ 2) + 1` for every odd `x : ℕ`, eliminating `Real.sqrt` and `Nat.floor`.
2. **Positivity Invariance & Sharp Quadratic Odd-Step Bound**: proves `1 ≤ T^[k] n` for all `n ≥ 1`, `4 * (T x) ^ 2 = x ^ 2` for even `x`, and `250 * (T x) ^ 2 ≤ 751 * x ^ 2` for every odd `x ≥ 1000`.
3. **Pure-Integer Trajectory Lyapunov Contraction Product**: proves by induction on `k` that whenever `∀ j < k, 1000 ≤ T^[j] n`, `4 ^ E * 250 ^ (k - E) * (T^[k] n) ^ 2 ≤ 751 ^ (k - E) * n ^ 2` for `E = evenCount k n`.
4. **Sharp `39 / 88` Strict-Descent Theorem**: certifies `751 ^ 49 < 4 ^ 39 * 250 ^ 49` and proves unconditionally that if `1000 ≤ n`, `1 ≤ k`, `∀ j < k, 1000 ≤ T^[j] n`, and `39 * k ≤ 88 * evenCount k n`, then `T^[k] n < n` (critical ratio `39 / 88 ≈ 0.44318` lies strictly below the `4 / 9 ≈ 0.44444` ratio of all known nontrivial cycles and the `1 / 2` heuristic drift).
5. **Pigeonhole Equivalence, Orbit Shifting & Pure-Kernel Certification of All Four Known Cycles**: proves boundedness implies eventual periodicity, certifies `T^[2] 1 = 1`, `T^[2] 3 = 3`, `T^[9] 37 = 37`, `T^[18] 19 = 19`, and proves unconditional eventual periodicity for all `1 ≤ n ≤ 4`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Asymptotic `39 / 88` even-step frequency stopping-time property on `n ≥ 1000`: `∀ n : ℕ, 1000 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ 39 * k ≤ 88 * ((Finset.range k).filter (fun j => Even (T^[j] n))).card`.
- `H2`: Exact finite prefix eventual periodicity on `[5, 999]`: `∀ n : ℕ, 5 ≤ n → n < 1000 → ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a264789.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #74 — `oeis-a365474.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a365474-r1-totient-lis-threshold?expand=1`
- **Title:**
```text
oeis-a365474.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a365474.R1.lean`) for `oeis-a365474` (OEIS A365474 / Pollack–Pomerance–Treviño & Chai Wah Wu: `a n = L (10 ^ n) = Nat.primeCounting (10 ^ n) + 64` for all `n ≥ 5`, where `L m` is the maximum length of a totient-nondecreasing subsequence of `1..m`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Optimal Witness Attainment & Prime-Counting Finset Representation**: proves `L m` is attained by an optimal witness `W ⊆ Finset.Icc 1 m`, proves `Nat.primeCounting m = ((Finset.Icc 1 m).filter Nat.Prime).card`, and proves `Nat.primeCounting m ≤ L m`.
2. **Unconditional Composite Totient Deficit Theorem**: proves `Nat.totient k + Nat.sqrt k ≤ k` for every composite `k ≥ 4` (tight at `k = 4` and `k = 9`).
3. **Unconditional One-Step Upper Bound & Prime-Tail Lower Gluing**: proves `L k ≤ L (k - 1) + 1` (`k ≥ 1`) and proves for every `M₀ ≤ m` that `L M₀ + (Nat.primeCounting m - Nat.primeCounting M₀) ≤ L m` by gluing any optimal witness on `[1, M₀]` with all primes in `(M₀, m]`.
4. **Composite-Exclusion Induction Bridge**: proves unconditionally that if `∀ k, M₀ < k → ¬ k.Prime → L k ≤ L (k - 1)`, then `L m = L M₀ + (Nat.primeCounting m - Nat.primeCounting M₀)` for every `m ≥ M₀`.
5. **Pure-Kernel Certifications**: proves `L m = m` for all `m ≤ 5` and certifies `a 1 = L 10 = 7` via a 3-pair Dilworth-style cover of `{5, 6, 7, 8, 9, 10}`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Exact finite threshold evaluation at `31957`: `L 31957 = Nat.primeCounting 31957 + 64`.
- `H2`: Pollack–Pomerance–Treviño composite non-extension above `31957`: `∀ k : ℕ, 31957 < k → ¬ k.Prime → L k ≤ L (k - 1)`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a365474.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #75 — `oeis-a187094.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a187094-r1-cheng-good-primes?expand=1`
- **Title:**
```text
oeis-a187094.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a187094.R1.lean`) for `oeis-a187094` (OEIS A187094, Qi Cheng: good primes `p` with a prime factor `q ∣ p - 1` in `((log p)^2, 2 (log p)^2)` inside Hasse intervals `(n - 2 √n + 1, n + 2 √n + 1)` satisfy `(∃ lam > 0, ChengBound lam) ∧ (∀ lam > 0, ChengBound lam → lam ≤ Real.log 2 / 2)`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Hasse-Interval Endpoint Monotonicity & Candidate Window**: proves for every `n ≥ 10` and `p ∈ primesNear n` that `4 < (n : ℝ) - 2 * Real.sqrt n + 1 < p < n + 2 * √n + 1`, so every witness divisor `q ∣ p - 1` of `Good p` belongs to the finite candidate prime set `candPrimes n` bounded by `⌈2 * Real.log (n + 2 * √n + 1) ^ 2⌉₊`.
2. **Unconditional Union-Bound Fiber Inequality**: proves `((primesNear n).filter Good).card ≤ ∑ q ∈ candPrimes n, ((primesNear n).filter (fun p => q ∣ p - 1)).card` for all `n ≥ 10`.
3. **Unconditional Hasse-Interval Arithmetic-Progression Bound**: proves `((primesNear n).filter (fun p => q ∣ p - 1)).card ≤ Nat.floor (4 * Real.sqrt n / q) + 1` for all `n : ℕ` and `q ≥ 1`.
4. **Iterated-Log Positivity & `limsup` Ceiling Transfer**: proves `0 < Real.log (Real.log n)` for `n ≥ 3`, proves `0 < (primesNear n).card` eventually from any `ChengBound lam` (`lam > 0`), and proves that `H2` forces `lam ≤ Real.log 2 / 2` unconditionally (independently of `H1`).
5. **Pure-Kernel Good-Prime Certificate**: certifies `Good 23` via `q = 11 ∣ 22` and explicit exponential-logarithm brackets `3 < Real.log 23 < 13 / 4`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Lower-density bound on good primes in Hasse intervals: `∃ c > 0, ∀ᶠ n, c * (primesNear n).card / Real.log (Real.log n) < ((primesNear n).filter Good).card`.
- `H2`: Mertens-scale fiber-sum upper bound across candidate primes `q ∈ candPrimes n`: `∀ ε > 0, ∀ᶠ n, ∑ q ∈ candPrimes n, ((primesNear n).filter (fun p => q ∣ p - 1)).card ≤ (Real.log 2 / 2 + ε) * (primesNear n).card / Real.log (Real.log n)` (matching `∑_{q prime ∈ (X, 2X)} 1/(q - 1) ~ (log 2)/(log X) = (log 2 / 2) / log log n` at `X = (log n)^2`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a187094.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

## 7. Raw `tools/lint.py` Full Receipts (5 / 5 `"ok": true, "errors": []`)

- `oeis-a324965.R1.lean`: `{"file": "reductions/oeis-a324965.R1.lean", "type": "reduction", "problem": "oeis-a324965.R1", "module": "OMAReductions.R_oeis_a324965_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a324965_R1.main", "imports": "OMAStatements.S_oeis_a324965", "errors": [], "target": "type_of% @OMA.S_oeis_a324965.main", "decl": "OMA.S_oeis_a324965.main", "prerequisite": "statements/oeis-a324965.lean"}`
- `mo-351120.R1.lean`: `{"file": "reductions/mo-351120.R1.lean", "type": "reduction", "problem": "mo-351120.R1", "module": "OMAReductions.R_mo_351120_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mo_351120_R1.main", "imports": "OMAStatements.S_mo_351120", "errors": [], "target": "type_of% @OMA.S_mo_351120.main", "decl": "OMA.S_mo_351120.main", "prerequisite": "statements/mo-351120.lean"}`
- `oeis-a264789.R1.lean`: `{"file": "reductions/oeis-a264789.R1.lean", "type": "reduction", "problem": "oeis-a264789.R1", "module": "OMAReductions.R_oeis_a264789_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a264789_R1.main", "imports": "OMAStatements.S_oeis_a264789", "errors": [], "target": "type_of% @OMA.S_oeis_a264789.main", "decl": "OMA.S_oeis_a264789.main", "prerequisite": "statements/oeis-a264789.lean"}`
- `oeis-a365474.R1.lean`: `{"file": "reductions/oeis-a365474.R1.lean", "type": "reduction", "problem": "oeis-a365474.R1", "module": "OMAReductions.R_oeis_a365474_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a365474_R1.main", "imports": "OMAStatements.S_oeis_a365474", "errors": [], "target": "type_of% @OMA.S_oeis_a365474.main", "decl": "OMA.S_oeis_a365474.main", "prerequisite": "statements/oeis-a365474.lean"}`
- `oeis-a187094.R1.lean`: `{"file": "reductions/oeis-a187094.R1.lean", "type": "reduction", "problem": "oeis-a187094.R1", "module": "OMAReductions.R_oeis_a187094_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a187094_R1.main", "imports": "OMAStatements.S_oeis_a187094", "errors": [], "target": "type_of% @OMA.S_oeis_a187094.main", "decl": "OMA.S_oeis_a187094.main", "prerequisite": "statements/oeis-a187094.lean"}`
