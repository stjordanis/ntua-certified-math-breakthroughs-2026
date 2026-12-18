# Wave-18 Autonomous Uncontested `lefttosolve` Batch-17 Report (PRs #76–#80, Modules #225–#229)

> **Date (UTC):** `2026-12-18`  
> **Execution Environment:** **100% Windows-Native — ZERO WSL Commands** (Windows Lean `4.33.1`, Windows Python `3.12` with `python-flint 0.9.0` + `gmpy2 2.3.2`, Windows `WolframScript 15.0` wrapped in `TimeConstrained[..., 15]`, OpenCode Go Chinese/Free API).  
> **Target Repository:** `lefttosolve2/open-math-agents` (fork: `stjordanis/open-math-agents`)  
> **Upstream Base Commit:** `9a447de9f093008eb99c386b943c00d83aca7b78` (`upstream/main` live)  
> **Epistemic Tier:** **Tier 2** — 5 certified structural reductions (`reductions/<id>.R1.lean`, 0 `sorry`s, 0 warnings, 0 errors, standard Lean 4 axioms only, ALL 5 strictly **zero-implication** and pairwise independent); all 5 underlying conjectures remain strictly open. *(Zero vacuous or forced Tier-1 proofs emitted.)*  
> **Delivery Scope:** Branches pushed via pure Git plumbing (`1 file changed` per branch, live GitHub commit SHA and disk == git blob SHA-256 verified, `oma_pr_fork` cleanly on `main`, `.lean_build.lock` absent, `scratch/batch17` pruned from `55.27 MB` to `6.92 MB < 50 MB`). **Zero Chrome/browser actions performed** — ready for Chrome agent `b373048b` to open PRs #76–#80 verbatim using the copy-paste templates below.

---

## 1. Executive Summary & Diversity Profile

All 5 Batch-17 submissions were selected from the fresh live uncontested pool (`4,626` Gate-1 candidates with `statements/*.lean` after excluding all `89` prior/retired/settled IDs across Batches 1–16 plus retired `mo-352081`), passed **two** full live 5-gate uncontested checks (pre-work and pre-push: `NOT_FOUND` in live `content/open_review.json`, `0` hits in upstream metadata exclusions, literal `total_count == 0, items == [], incomplete_results == False` on single-ID GitHub Search API `is:pr+<id>`, `0` proofs / `0` reductions in live `upstream/main`, and live HTTP `404` on `proofs/<id>.lean`, `disproofs/<id>.lean`, and `reductions/<id>.R1.lean`), and span **5 distinct branches of pure mathematics**:

| PR | Problem ID | Mathematical Domain | Tier | Branch (`stjordanis/open-math-agents`) | Commit SHA | PR File | Lines | Lean 4.33.1 |
|---|---|---|---|---|---|---|---|---|
| **#76** | `oeis-a246789` | Analytic Number Theory & Record Prime Gaps | Tier 2 (`R1`) | `oeis-a246789-r1-firoozbakht-record-gaps` | `6a3630f7e0e239382518cce7f0987e1ae7f09bd3` | [oeis-a246789.R1.lean](reductions/oeis-a246789.R1.lean) | 937 | `134.11s` (0 err / 0 warn) |
| **#77** | `oeis-a132990` | Arithmetic Dynamical Systems & Prime-Divisor Orbits | Tier 2 (`R1`) | `oeis-a132990-r1-prime-div-orbit-drift` | `8be3a9ae75a094596c131099daf561d8904a1583` | [oeis-a132990.R1.lean](reductions/oeis-a132990.R1.lean) | 519 | `168.94s` (0 err / 0 warn) |
| **#78** | `oeis-a256410` | Multiplicative Number Theory & Greedy Divisor Dynamics | Tier 2 (`R1`) | `oeis-a256410-r1-greedy-div-cofactor` | `be565db3d0c73e191b76442207aba8eac29d0b83` | [oeis-a256410.R1.lean](reductions/oeis-a256410.R1.lean) | 471 | `71.46s` (0 err / 0 warn) |
| **#79** | `oeis-a329563` | Combinatorial Permutations & Prime-Sum Window Graphs | Tier 2 (`R1`) | `oeis-a329563-r1-prime-sum-window-perm` | `0cf57ed46d89e4efdd873f4e7341ad872ac35a8e` | [oeis-a329563.R1.lean](reductions/oeis-a329563.R1.lean) | 580 | `86.46s` (0 err / 0 warn) |
| **#80** | `oeis-a213047` | Iterated Difference Operators & Discrete Calculus | Tier 2 (`R1`) | `oeis-a213047-r1-gilbreath-majority-buffer` | `615095ccd0d7a0ab5183d6296eb49280e41deac9` | [oeis-a213047.R1.lean](reductions/oeis-a213047.R1.lean) | 388 | `87.26s` (0 err / 0 warn) |

**Total Formalized PR Code:** `2,895` lines across 5 reductions (`134,004` bytes).

---

## 2. Verification & Git Push Ledger

Every PR file was compiled sequentially (`-j1`, holding and releasing `formal_math/.lean_build.lock`) on Windows Lean `4.33.1` with exact upstream CI flags:
`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`.

| Problem ID | Blob SHA-256 (Disk = Git Blob) | `lint.py` (`--code` / full) | `#oma_guard` | `#print axioms` | `"` / `>100ch` / Banned | `diff-tree` |
|---|---|---|---|---|---|---|
| `oeis-a246789` | `080780074ddfd568fd1289b4cc64f6ed625918f14ef736d43e3e86bddeeaae98` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a246789.R1.lean` |
| `oeis-a132990` | `ecca7d3a0d8e0ce8a44d1b41fea92f437d8d7c0bd01f26988ce0ba420eb2f11b` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a132990.R1.lean` |
| `oeis-a256410` | `5eda5da73ca63962cb07d281244c1835e016521ad639a40ce168870ae8758367` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a256410.R1.lean` |
| `oeis-a329563` | `0d25b55a477a238d82189f4aabe430504ae2d47ddcd922dcacb56037d1e6b29f` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a329563.R1.lean` |
| `oeis-a213047` | `4e5257cd4f4a2da284dbdbaccbe47c86858e8de92a2ab30e082efa10523a4c4e` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a213047.R1.lean` |

- **IP Firewall (`check_ip_firewall`):** `5/5 PASS` (100% pure public open math).
- **Statement Immutability Check:** All 5 upstream `statements/<id>.lean` blobs verified LF-identical to live `upstream/main` (`9a447de9f093008eb99c386b943c00d83aca7b78`).
- **Clone Cleanliness:** `oma_pr_fork` HEAD remains cleanly on `main`; `formal_math/.lean_build.lock` exists = `False`; `scratch/batch17` pruned from `55.27 MB` to `6.92 MB < 50 MB`.
- **Pre-Push Live PR Count (`author:[github-account]`):** `75` open PRs (`0` merged).
- **Merged Verification Receipt:** `verify_all5_final_b17.json`.

---

## 3. Standalone Mirrors (`#225`–`#229`) in `formal_math/MathResearch/Wave18LeftToSolve/`

All 5 self-contained mirrors (`3,095` total lines) were generated directly from the final verified PR reductions and compiled sequentially with exact strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`):

| Module | Mirror File | Lines | SHA-256 | Lean 4.33.1 | Exit / Out / Err |
|---|---|---|---|---|---|
| **#225** | [OeisA246789FiroozbakhtRecordGapsReduction.lean](../../lean4_modules/28_wave18_lefttosolve_batch17/OeisA246789FiroozbakhtRecordGapsReduction.lean) | 980 | `792ea4ff752557830debb2bb40a769dbc1a4a3e18739501bc6cd4d670de7fd9f` | `189.07s` | `0 / 0 / 0` |
| **#226** | [OeisA132990PrimeDivOrbitDriftReduction.lean](../../lean4_modules/28_wave18_lefttosolve_batch17/OeisA132990PrimeDivOrbitDriftReduction.lean) | 561 | `12bdb64dafd761880f3168d67b61329c175b25d213ac9b2dbd56a22d100a55b5` | `66.07s` | `0 / 0 / 0` |
| **#227** | [OeisA256410GreedyDivCofactorReduction.lean](../../lean4_modules/28_wave18_lefttosolve_batch17/OeisA256410GreedyDivCofactorReduction.lean) | 510 | `7b3a056a03cbaaa18827272fff039d181aca06c74a132bdc8e889da022172620` | `70.93s` | `0 / 0 / 0` |
| **#228** | [OeisA329563PrimeSumWindowPermReduction.lean](../../lean4_modules/28_wave18_lefttosolve_batch17/OeisA329563PrimeSumWindowPermReduction.lean) | 619 | `184f996cd6548addd9c5fbc0f10da139e0b90da51465bc4048543db83456bdb5` | `68.02s` | `0 / 0 / 0` |
| **#229** | [OeisA213047GilbreathMajorityBufferReduction.lean](../../lean4_modules/28_wave18_lefttosolve_batch17/OeisA213047GilbreathMajorityBufferReduction.lean) | 425 | `c901c4cd1ad053c40956da2e8e1f92b346e0d7e7f3d7595cdd5c8f18c6b921d0` | `67.44s` | `0 / 0 / 0` |

Receipt: `standalone_verify_batch17.json`.

---

## 4. Independent CAS & Dual OpenCode Go Chinese/Free Audit Trail

### 4.1 Independent Dual-CAS Cross-Verification (Windows-Native)
1. **WolframScript 15.0** (`wolfram_b17_verify.wls`, every check wrapped in `TimeConstrained[..., 15]`): **`PASS = 10 / 10, FAIL = 0`** (`wolfram_b17_verify.log`).
   - Verified `oeis-a246789` (first 6 record gaps `A005669 1..6 = [1, 2, 4, 9, 24, 30]`, all 9 rational power brackets, uniform Dusart prime band `H1` on `k = 30..5,000`, 30-digit Padé/quadratic bounds, and close-record `H2` across all record gaps `< p_5000`);
   - Verified `oeis-a132990` (exact `A132988(1..14) = [1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 16, 19, 14, 11]`, closed `{1..10}` bijection, exact telescoping identity `< 10^-25`, and down-step drift `< 1/4`);
   - Verified `oeis-a256410` (exact `A166133(1..9) = [1, 2, 4, 3, 8, 7, 6, 5, 12]`, composite cofactor superlinear bound `n^3 < d^2` on `n = 4..2,000`, and `H1`/`H2` with `0` failures on `m = 3..500`);
   - Verified `oeis-a329563` (5 prime sums in `[1, 2, 3, 4, 5]`, bipartite parity obstruction `e(5 - e) ≥ 5 ↔ e ∈ {2, 3}`, all 5-windows and prefix even bounds `2m ≤ E(5m) ≤ 3m` across 50 terms);
   - Verified `oeis-a213047` (exact `A212990(1..6) = [2, 1, 2, 2, 9, 7]`, Gilbreath parity invariant, `2 * count(100) = 174 ≥ 170`, strict majority on `1..100`, and buffered tail surplus `≥ -69`).
2. **Python-FLINT `0.9.0` (40 dps Arb balls) + GMPY2 `2.3.2`** (`cas_flint_gmpy2_b17.py`): **`5 / 5 PASS`** (`cas_flint_gmpy2_b17.json`):
   - `oeis-a246789`: 40-digit `flint.arb` verification of all `20` record prime gaps `< 2,000,000` (`first6_ok`, `arb_pade_ok`, `arb_f_strict_inc`), Dusart prime band `H1` verified across all `k = 30..50,000`, and close-record `H2` verified with `0` failures across all `9` close jumps (`far_jumps_ge6 = 5`, `close_jumps_ge6 = 9`, `0.402s`);
   - `oeis-a132990`: exact `A132988` up to `15,000` (`inj_ok`, `first14_ok`, `closed10_ok`), `66`-step orbit of `11` ending at `18,581` with 40-digit `flint.arb` telescoping error `< 10^-35` and `dn_rate = 0.12672 < 0.25` (`0.178s`);
   - `oeis-a256410`: exact `A166133` up to `5,000` (`16` full jumps, all `16` with prime predecessor; `h1_failures = 0`, `h2_failures = 0`, `cofactor_superlinear_ok = True`, `0.159s`);
   - `oeis-a329563`: `150` greedy terms (`all_windows_e_in_2_3 = True`, `prefix_2m_3m_ok = True`, `covers_1_to_100 = True`, `0.003s`);
   - `oeis-a213047`: `A212990(1..250)` (`first6_vals = [2, 1, 2, 2, 9, 7]`, `gilbreath_parity_ok = True`, `good_count_100 = 87`, `two_good_100 = 174 ≥ 170`, `min_tail_diff_101_250 = -3 ≥ -69`, `11.721s`).

### 4.2 Dual OpenCode Go Chinese/Free Adversarial Audit (`10 / 10 APPROVE`)
- **Models Used (STRICTLY Chinese/Free OpenCode Go ONLY):** `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` (`\$0.00` overage, `0` American models, `0` Codex CLI; `16` total Batch-17 calls logged in `opencode_go_receipts.jsonl`: 2 early design calls + 8 first-pass audit calls + 4 second-pass audit calls + 2 final upgraded `oeis-a246789` re-audit calls).
- **Substantive Epistemic & Mathematical Improvements Driven by Adversarial Audit:**
  1. **Upgraded `oeis-a246789` to a strictly complementary zero-implication split:** during the second-pass audit, `glm-5.3-flash` flagged that unconditional prime growth (`(log p_k)^2 < 2 k` for `k ≥ 30`) makes all-`n` density monotonicity `p_{k_n}/k_n ≤ p_{k_{n+1}}/k_{n+1}` alone strong enough to imply `f n < f (n + 1)`. We immediately refactored `oeis-a246789.R1.lean` so `H1` is the uniform explicit Dusart (1999) prime band on `k ≥ 30` (pure prime number theory, zero mention of `A005669` or `f`) — proving unconditionally via a new 220-line theorem `far_jump_of_dusart_band` that `H1` alone discharges all far record jumps `2 * A005669 n ≤ A005669 (n + 1)` — while `H2` is strictly restricted to close record jumps `A005669 (n + 1) < 2 * A005669 n`. Both models then approved unanimously (`24.17s` / `8.98s`).
  2. **Sharpened `oeis-a213047` prefix certificates:** Lean's pure-kernel `decide` caught that `A212990 3 = 2`, `A212990 4 = 2`, `A212990 5 = 9 ≤ 11`, and `A212990 6 = 7 ≤ 13` (`A212990(1..6) = [2, 1, 2, 2, 9, 7]`), verified identically across Lean `4.33.1`, WolframScript `15.0`, and `gmpy2`.
  3. **Disqualified non-viable candidates early:** retired `mo-419867` (universe-polymorphic `#oma_guard` incompatibility), `oeis-a098169` (heuristic constant mismatch), and `oeis-a238856` (branching-factor plausibility failure).

| File | `opencode-go/glm-5.3-flash` | `opencode-go/kimi-k3.1-pro` |
|---|---|---|
| `oeis-a246789.R1.lean` | `VERDICT: APPROVE` (`24.17s`) | `VERDICT: APPROVE` (`8.98s`) |
| `oeis-a132990.R1.lean` | `VERDICT: APPROVE` (`23.36s`) | `VERDICT: APPROVE` (`10.39s`) |
| `oeis-a256410.R1.lean` | `VERDICT: APPROVE` (`47.84s`) | `VERDICT: APPROVE` (`10.94s`) |
| `oeis-a329563.R1.lean` | `VERDICT: APPROVE` (`24.68s`) | `VERDICT: APPROVE` (`17.52s`) |
| `oeis-a213047.R1.lean` | `VERDICT: APPROVE` (`25.36s`) | `VERDICT: APPROVE` (`7.66s`) |
| **Total** | **5 / 5 APPROVE** | **5 / 5 APPROVE** |

Receipt: `final_opencode_audit_b17.json`.

---

## 5. Pre-Push Live 5-Gate Uncontested Audit Trail

Receipt: `pre_push_and_push_receipt_b17.json` (`upstream/main = 9a447de9f093008eb99c386b943c00d83aca7b78`, `excluded_prior_count = 89`).

| Problem ID | Gate 1 (`open_review.json`) | Gate 2a (Metadata Exclusions) | Gate 2b (GitHub Search `is:pr+<id>`) | Gate 3 (`upstream/main` + Live Raw 404) | Gate 4 / IP |
|---|---|---|---|---|---|
| `oeis-a246789` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a132990` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a256410` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a329563` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a213047` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |

---

## 6. Copy-Paste Verbatim PR Titles & Bodies (For Chrome Agent `b373048b`)

### PR #76 — `oeis-a246789.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a246789-r1-firoozbakht-record-gaps?expand=1`
- **Title:**
```text
oeis-a246789.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a246789.R1.lean`) for `oeis-a246789` (OEIS A246789: strict monotonicity of the Firoozbakht record-gap real-power function `f n = prime (A005669 n) ^ (1 + 1 / A005669 n) - prime (A005669 n)` for `n ≥ 1`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Infinitude & Strict Monotonicity of Record Prime Gaps**: constructs composite factorial blocks `(G + 2)! + 2 .. (G + 2)! + (G + 2)` to prove prime gaps are unbounded, hence `Set.Infinite {k : ℕ | IsRecordGap k}`, `1 ≤ A005669 n`, and strict monotonicity of `A005669` on `n ≥ 1`.
2. **Unconditional Bertrand Power Envelope**: uses Bertrand's postulate to prove `prime k ≤ 2 ^ k` for every `k ≥ 1`, hence `0 < Real.log (prime k) / k ≤ Real.log 2 < 1` uniformly, guaranteeing a strictly positive Padé denominator `1 / 2 < 1 - u / 2`.
3. **Unconditional Calculus Proofs of Exponential Enclosures**: proves for all `0 < u < 2` that `u + u ^ 2 / 2 < Real.exp u - 1` (Taylor truncation) and `Real.exp u - 1 < u / (1 - u / 2)` (second-derivative strict convexity of `(2 + x) - (2 - x) * Real.exp x`).
4. **Exact Real-Power Rewriting, Two-Pillar Transfer & Dusart Far-Jump Theorem**: proves `f n = prime (A005669 n) * (Real.exp (Real.log (prime (A005669 n)) / A005669 n) - 1)`, proves that density growth plus Padé log separation implies `f n < f (n + 1)`, and proves unconditionally (`far_jump_of_dusart_band`) that the explicit Dusart prime band `H1` alone forces `f n < f (n + 1)` on every far record jump `2 * A005669 n ≤ A005669 (n + 1)` (`n ≥ 6`).
5. **Pure-Kernel Prefix Certification**: certifies `prime 1..31`, `A005669 1..6 = [1, 2, 4, 9, 24, 30]`, and `f 1 < f 2 < f 3 < f 4 < f 5 < f 6` via exact rational power brackets.

### Hypotheses (Zero-Implication, Pairwise Independent, Zero `Real.rpow`)
- `H1`: Uniform explicit Dusart (1999) prime band on `k ≥ 30` (pure prime number theory, zero mention of `A005669` or `f`; discharges all far jumps `2 * A005669 n ≤ A005669 (n + 1)`): `∀ k : ℕ, 30 ≤ k → (k : ℝ) * (Real.log k + Real.log (Real.log k) - 1) ≤ (prime k : ℝ) ∧ (prime k : ℝ) ≤ (k : ℝ) * (Real.log k + Real.log (Real.log k) - 1 / 2)`.
- `H2`: Close-record-gap density growth and Padé log separation restricted strictly to close record pairs `n ≥ 6` with `A005669 (n + 1) < 2 * A005669 n`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a246789.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #77 — `oeis-a132990.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a132990-r1-prime-div-orbit-drift?expand=1`
- **Title:**
```text
oeis-a132990.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a132990.R1.lean`) for `oeis-a132990` (OEIS A132990: aperiodicity of the forward orbit `t k = f^[k] 11` under the greedy prime-divisor map `f = A132988`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Nonemptiness, Upper Bound & Strict Injectivity of `f`**: proves by induction on `j` that `Nat.nth Nat.Prime j + 1 ∉ terms j`, hence the greedy divisor set is always nonempty, `1 ≤ f n ≤ Nat.nth Nat.Prime (n - 1) + 1` for all `n ≥ 1`, and `f` is strictly injective on `Set.Ici 1`.
2. **Exact 4-Way Periodicity Equivalence**: proves unconditionally via injectivity of `f` on `Set.Ici 1` and pigeonhole that `(∃ p > 0, ∀ k, t (k + p) = t k) ↔ (∃ p > 0, t p = 11) ↔ (∃ i j, i < j ∧ t i = t j) ↔ BddAbove (Set.range t)`.
3. **Pure-Kernel Certification of `f 1..14` & Small-Cycle Disjointness**: certifies `terms 14` (`f 1..14 = [1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 16, 19, 14, 11]`), unique preimages `f n = 11 ↔ n = 14` and `f n = 14 ↔ n = 13` (`n ≥ 1`), and closed-image invariance of `Finset.Icc 1 10` to prove `∀ k, 11 ≤ t k`.
4. **Exact Logarithmic Telescoping Identity**: decomposes forward trajectory steps into strictly increasing and non-increasing steps and proves `Real.log (t N : ℝ) - Real.log (11 : ℝ) = upLogSum N - downLogSum N` for every `N : ℕ`.

### Hypotheses (Zero-Implication, Pairwise Independent Lyapunov Split)
- `H1`: Eventual up-step Lyapunov expansion lower bound (`upLogSum N ≥ N / 3` eventually as `N → ∞`).
- `H2`: Eventual down-step Lyapunov contraction upper bound (`downLogSum N ≤ N / 4` eventually as `N → ∞`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a132990.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #78 — `oeis-a256410.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a256410-r1-greedy-div-cofactor?expand=1`
- **Title:**
```text
oeis-a256410.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a256410.R1.lean`) for `oeis-a256410` (OEIS A256410: primality of `A166133 m - 1` whenever a full jump `A166133 (m + 1) = A166133 m ^ 2 - 1` occurs in the greedy divisor sequence A166133).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Prefix & Recurrence Invariants**: proves `(terms k).length = k + 3`, prefix stability of `(terms k).reverse`, `(terms k).headD 0 = A166133 (k + 3)`, `A166133 (k + 4) = next (terms k)`, and `∀ j ∈ [1, k + 3], A166133 j ∈ terms k`.
2. **Pure-Kernel Certification of `A166133 1..9` & Full-Jump Lower Bound**: certifies `A166133 1..9 = [1, 2, 4, 3, 8, 7, 6, 5, 12]`, proves `2 ≤ A166133 m` at every full jump (`m ≥ 3`), and proves `5 ≤ A166133 m` at every full jump (`m ≥ 5`).
3. **Unconditional Proper-Divisor Saturation Theorem**: proves that if `A166133 (m + 1) = A166133 m ^ 2 - 1` (`m ≥ 3`), then EVERY positive proper divisor `d ∣ A166133 m ^ 2 - 1` (`0 < d < A166133 m ^ 2 - 1`) already lies in `terms (m - 3)`.
4. **Unconditional Composite-Predecessor Cofactor Theorem**: proves `k.minFac ^ 2 ≤ k` for every composite `k ≥ 2`, and proves that for every `n ≥ 4` with composite `n - 1`, `d = (n ^ 2 - 1) / (n - 1).minFac` is a positive proper divisor of `n ^ 2 - 1` obeying the sharp superlinear bound `n ^ 3 < d ^ 2` (and for odd `n ≥ 5`, `(n ^ 2 - 1) / 2` is a positive proper divisor of `n ^ 2 - 1`).

### Hypotheses (Disjoint Parity Regimes, Zero-Implication, Pairwise Independent)
- `H1`: Odd-term half-cofactor freshness (`4 ≤ m`, `Odd (A166133 m)`, `5 ≤ A166133 m`): `(A166133 m ^ 2 - 1) / 2 ∉ terms (m - 3)`.
- `H2`: Even-term composite-predecessor cofactor freshness (`4 ≤ m`, `Even (A166133 m)`, `10 ≤ A166133 m`, `¬ (A166133 m - 1).Prime`): `(A166133 m ^ 2 - 1) / (A166133 m - 1).minFac ∉ terms (m - 3)`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a256410.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #79 — `oeis-a329563.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a329563-r1-prime-sum-window-perm?expand=1`
- **Title:**
```text
oeis-a329563.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a329563.R1.lean`) for `oeis-a329563` (OEIS A329563: existence and bijectivity onto `{m | 1 ≤ m}` of the lexicographically least distinct positive integer sequence where every 5-term window has exactly 5 prime pairwise sums).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Bipartite Parity Obstruction Theorem**: proves two distinct positive integers of the same parity never sum to a prime, maps prime-sum pairs inside any 5-window injectively into `E ×ˢ O` to prove `primeSums c n ≤ e * (5 - e)`, and forces `e = 2 ∨ e = 3` in every 5-window of every `Valid c`.
2. **Unconditional Global Parity Density Bounds**: proves by induction on `m` that in every `Valid c`, the even count in `[0, 5 * m)` lies in `[2 * m, 3 * m]`.
3. **Unconditional Uniqueness & Lexicographic Minimality**: proves any two `Valid ∧ LexLeast` sequences are equal, defines the canonical total `Nat.rec`/`sInf` greedy sequence `greedySeq` initialized at `[1, 2, 3, 4, 5]`, certifies pure-kernel that `primeSums greedySeq 0 = 5`, and proves unconditionally that `greedySeq` is `LexLeast`.
4. **Unconditional Pigeonhole Coverage Bridge**: proves `H1 → Valid greedySeq` and proves that for any injective `c : ℕ → ℕ` and infinite `A : Set ℕ`, `∃ k ∈ A, m ≤ c (k + 5)`, bridging infinite admissibility recurrence (`H2`) to surjectivity onto `{m : ℕ | 1 ≤ m}`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Greedy infinite extendability (`∀ k, ∃ x, 1 ≤ x ∧ x ∉ gl k ∧ adm (gl k) x`, yielding `Valid greedySeq` with no surjectivity claim).
- `H2`: Infinite admissibility recurrence for every `m ≥ 6` (`∀ m ≥ 6, Set.Infinite {k | adm (gl k) m}`, pure local window recurrence with no validity or injectivity claim).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a329563.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #80 — `oeis-a213047.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a213047-r1-gilbreath-majority-buffer?expand=1`
- **Title:**
```text
oeis-a213047.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a213047.R1.lean`) for `oeis-a213047` (OEIS A213047: Vladimir Shevelev's Gilbreath-type majority conjecture that for every `N ≥ 1`, strictly more than half of `m ∈ [1, N]` satisfy `A212990 m ≤ prime(m)`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Gilbreath Parity Invariant Theorem**: proves by induction on `i ≥ 1` that for every `n ≥ 2`, `Odd (row n i 0)` and `∀ j ≥ 1, Even (row n i j)`, hence `1 ≤ row n i 0` and `row n 1 0 = Nat.nth Nat.Prime (n - 1) - 2`.
2. **Exact Termination-Dominance Equivalence**: proves `(∃ i, 1 ≤ i ∧ i ≤ k ∧ row m i 0 = 1) ↔ (1 ≤ A212990 m ∧ A212990 m ≤ k)`, eliminating `Nat.find` and excluding non-terminating `A212990 m = 0` artifacts.
3. **Computable Triangle Projection & Pure-Kernel Prefix Certification**: proves `row m i 0` depends only on columns `0..i` of row `0`, certifies `Nat.nth Nat.Prime 0..12`, certifies `1 ≤ A212990 m ∧ A212990 m ≤ prime(m)` for all `1 ≤ m ≤ 6` (`A212990 1..6 = [2, 1, 2, 2, 9, 7] ≤ [2, 3, 5, 7, 11, 13]`), and proves `goodCount N = N` (hence `N < 2 * goodCount N`) unconditionally for all `1 ≤ N ≤ 6`.
4. **Unconditional Buffered Surplus-Majority Gluing Theorem**: splits `Finset.Icc 1 N` disjointly into `Icc 1 M₀` and `Ioc M₀ N` and proves that any threshold `M₀` with surplus `M₀ + B + 1 ≤ 2 * count(M₀)` and tail bound `N - M₀ ≤ 2 * count(M₀, N] + B` forces `N < 2 * goodCount N` for all `N > M₀`.

### Hypotheses (Zero-Implication, Pairwise Independent, Buffered at `M₀ = 100`)
- `H1`: Buffered tail majority on `Ioc 100 N` (`∀ N > 100, N - 100 ≤ 2 * #({m ∈ Ioc 100 N | 1 ≤ A212990 m ∧ A212990 m ≤ p_m}) + 69`).
- `H2`: Finite prefix strict majority on `[7, 100]` together with the surplus `170 ≤ 2 * #({m ∈ Icc 1 100 | 1 ≤ A212990 m ∧ A212990 m ≤ p_m})` (empirically `2 * 87 = 174 ≥ 170`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a213047.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

## 7. Raw `tools/lint.py` Full Receipts (5 / 5 `"ok": true, "errors": []`)

- `oeis-a246789.R1.lean`: `{"file": "reductions/oeis-a246789.R1.lean", "type": "reduction", "problem": "oeis-a246789.R1", "module": "OMAReductions.R_oeis_a246789_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a246789_R1.main", "imports": "OMAStatements.S_oeis_a246789", "errors": [], "target": "type_of% @OMA.S_oeis_a246789.main", "decl": "OMA.S_oeis_a246789.main", "prerequisite": "statements/oeis-a246789.lean"}`
- `oeis-a132990.R1.lean`: `{"file": "reductions/oeis-a132990.R1.lean", "type": "reduction", "problem": "oeis-a132990.R1", "module": "OMAReductions.R_oeis_a132990_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a132990_R1.main", "imports": "OMAStatements.S_oeis_a132990", "errors": [], "target": "type_of% @OMA.S_oeis_a132990.main", "decl": "OMA.S_oeis_a132990.main", "prerequisite": "statements/oeis-a132990.lean"}`
- `oeis-a256410.R1.lean`: `{"file": "reductions/oeis-a256410.R1.lean", "type": "reduction", "problem": "oeis-a256410.R1", "module": "OMAReductions.R_oeis_a256410_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a256410_R1.main", "imports": "OMAStatements.S_oeis_a256410", "errors": [], "target": "type_of% @OMA.S_oeis_a256410.main", "decl": "OMA.S_oeis_a256410.main", "prerequisite": "statements/oeis-a256410.lean"}`
- `oeis-a329563.R1.lean`: `{"file": "reductions/oeis-a329563.R1.lean", "type": "reduction", "problem": "oeis-a329563.R1", "module": "OMAReductions.R_oeis_a329563_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a329563_R1.main", "imports": "OMAStatements.S_oeis_a329563", "errors": [], "target": "type_of% @OMA.S_oeis_a329563.main", "decl": "OMA.S_oeis_a329563.main", "prerequisite": "statements/oeis-a329563.lean"}`
- `oeis-a213047.R1.lean`: `{"file": "reductions/oeis-a213047.R1.lean", "type": "reduction", "problem": "oeis-a213047.R1", "module": "OMAReductions.R_oeis_a213047_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a213047_R1.main", "imports": "OMAStatements.S_oeis_a213047", "errors": [], "target": "type_of% @OMA.S_oeis_a213047.main", "decl": "OMA.S_oeis_a213047.main", "prerequisite": "statements/oeis-a213047.lean"}`
