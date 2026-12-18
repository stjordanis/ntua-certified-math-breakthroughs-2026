# Wave-18 Autonomous Uncontested `lefttosolve` Batch-20 Report (PRs #91–#95, Modules #240–#244)

> **Date (UTC):** `2026-12-18`  
> **Execution Environment:** **100% Windows-Native — ZERO WSL Commands** (Windows Lean `4.33.1`, Windows Python `3.12.1` with `python-flint 0.9.0` + `gmpy2 2.3.2` + `ortools 9.15.6755` + `z3 5.1.0` + `cvc5 1.5.0`, Windows `WolframScript 15.0` wrapped in `TimeConstrained[..., 15]`, OpenCode Go Chinese/Free API).  
> **Target Repository:** `lefttosolve2/open-math-agents` (fork: `stjordanis/open-math-agents`)  
> **Upstream Base Commit:** `d11d7063496b8708cdac37c03592498770a81eee` (`upstream/main` live; all 5 upstream `statements/<id>.lean` blobs verified cryptographically byte-identical to `06710283ff384b993eb2d7072d756ff3dd5e2a71`)  
> **Epistemic Tier:** **Tier 2** — 5 certified structural reductions (`reductions/<id>.R1.lean`, 0 `sorry`s, 0 warnings, 0 errors, standard Lean 4 axioms only, ALL 5 strictly **zero-implication** and pairwise independent); all 5 underlying conjectures remain strictly open. *(Honest Phase-0 Tier-1 proof/counterexample screen found 0 uncontested Tier-1 closures; zero vacuous or forced Tier-1 proofs emitted.)*  
> **Delivery Scope:** Branches pushed via pure Git plumbing (`1 file changed` per branch, live GitHub commit SHA and disk == git blob SHA-256 verified, `oma_pr_fork` cleanly on `main`, `.lean_build.lock` absent, `scratch/batch20` pruned from `54.69 MB` to `0.56 MB < 50 MB`). **Zero Chrome/browser actions performed** — ready for Chrome agent to open PRs #91–#95 verbatim using the copy-paste templates below.

---

## 1. Executive Summary & Diversity Profile

All 5 Batch-20 submissions were selected from the fresh live uncontested pool (`4,608` Gate-1 candidates with `statements/*.lean` after excluding all `119` prior/retired/settled IDs across Batches 1–19), passed **two** full live 5-gate uncontested checks (pre-work and pre-push: `NOT_FOUND` in live `content/open_review.json`, `0` hits in upstream metadata exclusions, literal `total_count == 0, items == [], incomplete_results == False` on single-ID GitHub Search API `is:pr+<id>`, `0` proofs / `0` disproofs / `0` reductions in live `upstream/main`, live HTTP `404` on `proofs/<id>.lean`, `disproofs/<id>.lean`, and `reductions/<id>.R1.lean`, and live statement blob byte-identity), and span **5 distinct branches of pure mathematics**:

| PR | Problem ID | Mathematical Domain | Tier | Branch (`stjordanis/open-math-agents`) | Commit SHA | PR File | Lines | Lean 4.33.1 |
|---|---|---|---|---|---|---|---|---|
| **#91** | `oeis-a387852` | Combinatorics on Words & Base-`b` Digit Edit-Distance Graph Walks | Tier 2 (`R1`) | `oeis-a387852-r1-base-b-digit-edit-prime-walk` | `4d502db54ccc871402eec382c2c44ed035933b04` | [oeis-a387852.R1.lean](reductions/oeis-a387852.R1.lean) | 402 | `69.54s` (0 err / 0 warn) |
| **#92** | `mo-222646` | Ramsey Theory & Arithmetic Combinatorics (Partition Regularity in Squares) | Tier 2 (`R1`) | `mo-222646-r1-partition-regularity-squares` | `2f6eda150a7f2fe861ca2e2359e25c91e1a6b238` | [mo-222646.R1.lean](reductions/mo-222646.R1.lean) | 398 | `74.06s` (0 err / 0 warn) |
| **#93** | `mo-430497` | Algebraic Number Theory, Galois Theory & Matrix Groups (`GL_2(ZMod p)`) | Tier 2 (`R1`) | `mo-430497-r1-non-geometric-cubic-galois-rep` | `fd7856f3a81d26a5f9c05e3a6a4e10b81e0fcb18` | [mo-430497.R1.lean](reductions/mo-430497.R1.lean) | 297 | `49.77s` (0 err / 0 warn) |
| **#94** | `oeis-a262857` | Diophantine Geometry & Universal Mixed Cubic-Quadratic Forms (Circle Method) | Tier 2 (`R1`) | `oeis-a262857-r1-mixed-cubic-quadratic-circle-method` | `1d3396e02495766e333113045ccea1f67e839f51` | [oeis-a262857.R1.lean](reductions/oeis-a262857.R1.lean) | 410 | `105.41s` (0 err / 0 warn) |
| **#95** | `oeis-a266953` | Additive Prime-Tuple Theory (Simultaneous Twin-Prime Goldbach) | Tier 2 (`R1`) | `oeis-a266953-r1-simultaneous-twin-prime-goldbach` | `c8ec5e557ed148dbcd7877512a406589268fff12` | [oeis-a266953.R1.lean](reductions/oeis-a266953.R1.lean) | 328 | `80.29s` (0 err / 0 warn) |

**Total Formalized PR Code:** `1,835` lines across 5 reductions (`91,602` bytes).

---

## 2. Verification & Git Push Ledger

Every PR file was compiled sequentially (`-j1`, holding and releasing `formal_math/.lean_build.lock`) on Windows Lean `4.33.1` with exact upstream CI flags:
`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`.

| Problem ID | Blob SHA-256 (Disk = Git Blob) | `lint.py` (`--code` / full) | `#oma_guard` | `#print axioms` | `"` / `>100ch` / Banned | `diff-tree` |
|---|---|---|---|---|---|---|
| `oeis-a387852` | `026e2b73a1e00cf9b931363fa45aa56e6069364782a00241a5f148c673070f7d` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a387852.R1.lean` |
| `mo-222646` | `92aa25fc20295f9275fb08d983a0e9bba808cfdfc4d137dea5c093459fd7b9c8` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/mo-222646.R1.lean` |
| `mo-430497` | `ecf6f2914d8453f49bc5173c32ec3f297b1e835f6bab8aad2f5053d2501f32fc` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/mo-430497.R1.lean` |
| `oeis-a262857` | `4bc9a7e3cc7bc3400f0aa04345333b6f2477c9e45c97747f7166838de13e30ca` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a262857.R1.lean` |
| `oeis-a266953` | `e862fd933fbba29e521e1fa22c0850dd79989acbc75624cd405e0824ee53fecd` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a266953.R1.lean` |

- **IP Firewall (`check_ip_firewall`):** `5/5 PASS` (100% pure public open math).
- **Statement Immutability Check:** All 5 upstream `statements/<id>.lean` blobs verified cryptographically byte-identical to live `upstream/main` (`d11d7063496b8708cdac37c03592498770a81eee`: `005e20fb28da`, `c72c10a82c87`, `2810fb3adec5`, `11ca0cff72bd`, `8c58db0220b4`).
- **Clone Cleanliness:** `oma_pr_fork` HEAD remains cleanly on `main`; `formal_math/.lean_build.lock` exists = `False`; `scratch/batch20` pruned from `54.69 MB` to `0.56 MB < 50 MB`.
- **Pre-Push Live PR Count (`author:[github-account]`):** `90` open PRs (`0` merged).
- **Merged Verification Receipt:** `verify_all5_final_b20.json`.

---

## 3. Standalone Mirrors (`#240`–`#244`) in `formal_math/MathResearch/Wave18LeftToSolve/`

All 5 self-contained mirrors (`2,034` total lines; `98` total `.lean` modules now in `Wave18LeftToSolve/`) were generated directly from the final verified PR reductions and compiled sequentially with exact strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`):

| Module | Mirror File | Lines | SHA-256 | Lean 4.33.1 | Exit / Out / Err |
|---|---|---|---|---|---|
| **#240** | [OeisA387852BaseBDigitEditPrimeWalkReduction.lean](../../lean4_modules/31_wave18_lefttosolve_batch20/OeisA387852BaseBDigitEditPrimeWalkReduction.lean) | 451 | `f5141ebef007ec32222af813fa55f7270b804983e726cc569b175b228ece49c4` | `69.62s` | `0 / 0 / 0` |
| **#241** | [Mo222646PartitionRegularitySquaresReduction.lean](../../lean4_modules/31_wave18_lefttosolve_batch20/Mo222646PartitionRegularitySquaresReduction.lean) | 435 | `7bcd03746db225d26d0095f3ae1aaa1b484e3fab07da33b647a866f96df6fe31` | `49.66s` | `0 / 0 / 0` |
| **#242** | [Mo430497NonGeometricCubicGaloisRepReduction.lean](../../lean4_modules/31_wave18_lefttosolve_batch20/Mo430497NonGeometricCubicGaloisRepReduction.lean) | 336 | `c873b6cb62b667d78761b7b8d6453e4c0a8c4c1b6dffe9d80c3109c164850695` | `71.47s` | `0 / 0 / 0` |
| **#243** | [OeisA262857MixedCubicQuadraticCircleMethodReduction.lean](../../lean4_modules/31_wave18_lefttosolve_batch20/OeisA262857MixedCubicQuadraticCircleMethodReduction.lean) | 452 | `83fdd4c057b275212202871f0d6944f03c91a95af5a467d43a9a28ba7eaea3d2` | `118.23s` | `0 / 0 / 0` |
| **#244** | [OeisA266953SimultaneousTwinPrimeGoldbachReduction.lean](../../lean4_modules/31_wave18_lefttosolve_batch20/OeisA266953SimultaneousTwinPrimeGoldbachReduction.lean) | 360 | `bef98aa5bb72ada66be51219d6286cebf742f2cf66aea6dea9bdf06931fe7b81` | `64.00s` | `0 / 0 / 0` |

Receipt: `standalone_verify_batch20.json`.

---

## 4. Independent CAS & Dual OpenCode Go Chinese/Free Audit Trail

### 4.1 Independent Dual-CAS Cross-Verification (Windows-Native)
1. **WolframScript 15.0** (`wolfram_b20_verify.wls`, every check wrapped in `TimeConstrained[..., 15]`): **`PASS = 10 / 10, FAIL = 0`** (`wolfram_b20_verify.log`).
   - Verified `oeis-a387852` (exact base-3 walk `[2, 5, 11, 3]`, base-2 termination at length `43` ending at `103`, base-5 termination at length `23` ending at `947`, and `100%` prime-neighbor degree cap `≤ 4 * b` across `b ∈ {2, 3, 4, 5, 7, 9}`);
   - Verified `mo-222646` (exhaustive 2-adic Pythagorean rigidity + balanced 5-coloring `⌊log_2(x^4)⌋ mod 5` separating `y₂^2` and `y₃^2`, Schur `S(2) = 4`, and explicit nonemptiness witnesses `(5, 12, 13)`, `(12, 35, 37)`, `(3, 4, 5)`);
   - Verified `mo-430497` (`GL_2(F_p)` involution determinant classification `±1` for `p ∈ {7, 11, 13, 19, 23}` with full enumeration at `p = 7`, and explicit mixed-signature `(-, -, +)` element `α = x - 1/2` in the totally real cubic field `ℚ(2 cos(2π/7))`);
   - Verified `oeis-a262857` (all `63` quadruples universal on `0 ≤ n ≤ 100`, local surjectivity modulo `5, 8, 9` for all `63` quadruples, exact symbolic Fourier circle orthogonality integral at `n = 15, q = (1, 2, 1, 2)`, and Brahmagupta-Fibonacci identity);
   - Verified `oeis-a266953` (exact zeros `{0, 1, 16, 86}` on `0 ≤ n ≤ 100`, nonzeros `2..10`, mod-6 collapse eliminating `6n + 4 - p` for all upper twin primes `p ≥ 7`, and 30-digit dyadic `H1`/`H2` inequalities at `n ∈ {5000, 10000, 20000}`).
2. **Python-FLINT `0.9.0` (40 dps Arb balls) + GMPY2 `2.3.2`** (`cas_flint_gmpy2_b20.py`): **`5 / 5 PASS`** (`cas_flint_gmpy2_b20.json`):
   - `oeis-a387852`: exact termination verified across `b ∈ {2, 3, 4, 5, 7, 8, 9, 11, 13}` (up to length `2,771` at `b = 8` and 115-digit terminal prime at `b = 11`), `all_le_4b = True` at every step (`max_deg ≤ 19 ≤ 4 * b`, `10.031s`);
   - `mo-222646`: `2,948` Pythagorean triples checked (`1,128` balanced killed by `Nat.log 2 (n^4) % 5`, `1,128` skew Type-1, `692` skew Type-2), 40-digit `flint.arb` `(5/4)^4 > 2` (`0.005s`);
   - `mo-430497`: exhaustive `GL_2(ZMod 7)` (`58` involutions: `2` det `+1`, `56` det `-1`) and `GL_2(ZMod 11)` (`134` involutions: `2` det `+1`, `132` det `-1`), 40-digit `flint.arb` totally real cubic signature `(-, -, +)` check (`0.013s`);
   - `oeis-a262857`: all `63` quadruples verified universal up to `n = 5,000` (`315,063` representations) and 40-digit `flint.arb` worst-case singular integral coefficient `≥ 0.10969 > 0.10` (`> 1000x` above the `1/10000` circle-method cutoff, `0.377s`);
   - `oeis-a266953`: exact zeros `≤ 5,000` matching Hasler's `{0, 1, 16, 86, 131, 151, 186, 191, 211, 226, 541, 701}`, 40-digit `flint.arb` `log 3 > 1`, and dyadic `H1`/`H2` verified up to `n = 100,000` (`twin_dyad = 1,293`, `good = 107`, `0.071s`).

### 4.2 Dual OpenCode Go Chinese/Free Adversarial Audit (`10 / 10 APPROVE`)
- **Models Used (STRICTLY Chinese/Free OpenCode Go ONLY):** `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` (`\$0.00` overage, `0` American models, `0` Codex CLI; `12` total Batch-20 calls logged in `opencode_go_receipts.jsonl`: `2` early design audit calls + `10` final per-file audit calls, all `status=PASS`, `cost=0`).
- **Early Phase-0 Computational Screening & Rejections (Recommended for Batch-21+ Exclusion):** Screened out `6` uncontested candidates before drafting: `oeis-a388654` (Erdős #380 — settled by Terence Tao, March 2026 `arXiv:2603.27990`, also contested `tc=2`), `oeis-a383650` (heuristically false: `a(n) ~ C n (log n)^4` rather than `b * n^c`), `mo-510733` (`∃ n > 2, (TREE n).Prime` heuristically implausible), `oeis-a180247` (`p ≥ 10^11` finite-range search), `oeis-a394414` (primes in Batch-19-rejected A394413), and `mo-389948` (universe-polymorphic bundled-scheme structure).

| File | `opencode-go/glm-5.3-flash` | `opencode-go/kimi-k3.1-pro` |
|---|---|---|
| `oeis-a387852.R1.lean` | `VERDICT: APPROVE` (`19.64s`) | `VERDICT: APPROVE` (`14.44s`) |
| `mo-222646.R1.lean` | `VERDICT: APPROVE` (`79.43s`) | `VERDICT: APPROVE` (`15.86s`) |
| `mo-430497.R1.lean` | `VERDICT: APPROVE` (`44.00s`) | `VERDICT: APPROVE` (`11.77s`) |
| `oeis-a262857.R1.lean` | `VERDICT: APPROVE` (`71.56s`) | `VERDICT: APPROVE` (`16.33s`) |
| `oeis-a266953.R1.lean` | `VERDICT: APPROVE` (`32.04s`) | `VERDICT: APPROVE` (`6.96s`) |
| **Total** | **5 / 5 APPROVE** | **5 / 5 APPROVE** |

Receipt: `final_opencode_audit_b20.json`.

---

## 5. Pre-Push Live 5-Gate Uncontested Audit Trail

Receipt: `pre_push_and_push_receipt_b20.json` (`upstream/main = d11d7063496b8708cdac37c03592498770a81eee`, `excluded_prior_count = 119`).

| Problem ID | Gate 1 (`open_review.json`) | Gate 2a (Metadata Exclusions) | Gate 2b (GitHub Search `is:pr+<id>`) | Gate 3 (`upstream/main` + Live Raw 404) | Gate 5 (Stmt Blob) / IP |
|---|---|---|---|---|---|
| `oeis-a387852` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, disproofs=0, reds=0, 404=True/True/True` | `005e20fb28da` byte-id / `ok=True` |
| `mo-222646` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, disproofs=0, reds=0, 404=True/True/True` | `c72c10a82c87` byte-id / `ok=True` |
| `mo-430497` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, disproofs=0, reds=0, 404=True/True/True` | `2810fb3adec5` byte-id / `ok=True` |
| `oeis-a262857` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, disproofs=0, reds=0, 404=True/True/True` | `11ca0cff72bd` byte-id / `ok=True` |
| `oeis-a266953` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, disproofs=0, reds=0, 404=True/True/True` | `8c58db0220b4` byte-id / `ok=True` |

---

## 6. Copy-Paste Verbatim PR Titles & Bodies (For Chrome PR Submission)

### PR #91 — `oeis-a387852.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a387852-r1-base-b-digit-edit-prime-walk?expand=1`
- **Title:**
```text
oeis-a387852.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a387852.R1.lean`) for `oeis-a387852` (OEIS A387852: termination conjecture for the greedy base-`b` prime walk by single-digit deletion or insertion).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Edit-Neighborhood Cardinality & Base-`b` Digit-Length Bounds (`card_nbrs_le`, `ofDigits_eraseIdx_le`, `ofDigits_insertIdx_lt`)**: proves for every base `b > 1` and `m : ℕ` that `(nbrs b m).card ≤ L + (L + 1) * b` (where `L = (Nat.digits b m).length`), deleting one digit never exceeds `m`, and inserting one digit stays strictly below `b ^ (L + 1)`.
2. **Deterministic Greedy Walk Invariants & Exact Halting Criterion (`walk_invariants`, `terminates_of_walk_stalls`)**: proves by induction that the iterated greedy walk `step^[k] [2]` is nonempty, starts at `2`, is `Nodup`, consists exclusively of primes, and selects `IsLeast` at every internal step; stalling at any step `k` yields `Terminates b`.
3. **Pigeonhole Boundedness-Implies-Termination (`terminates_of_bounded_walk`)**: proves unconditionally that any uniform upper bound `∀ k, ∀ x ∈ step^[k] [2], x ≤ M` forces `Terminates b` by `Nodup` pigeonhole.
4. **Pure-Kernel Certification of `Terminates 3` (`terminates_three`)**: certifies the exact 4-term base-3 run `[2, 5, 11, 3]` with empty final candidate set.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Sieve upper-degree regularity along active walk steps (`Active b N ≤ 2 * LowDegActive b N + C`, where low-degree active vertices have prime edit-degree `≤ 4 * b`; empirically `100%` of active steps satisfy `pdeg ≤ 4 * b` across `b ∈ {2..13}`; alone allows infinitely many active steps).
- `H2`: Finite low-degree sojourn bound (`LowDegActive b N ≤ B` uniformly in `N`; alone allows infinitely many active steps of high prime degree `> 4 * b`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a387852.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #92 — `mo-222646.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:mo-222646-r1-partition-regularity-squares?expand=1`
- **Title:**
```text
mo-222646.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/mo-222646.R1.lean`) for `mo-222646` (MathOverflow 222646: existence of a partition regular linear equation that is not partition regular in the squares, instantiated via the Pythagorean equation `x₁ + x₂ - x₃ = 0`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Proof of Schur's Theorem (`schur_pr`)**: proves directly via finite-coloring Ramsey induction (without axioms or `sorry`) that `PR 3 ![1, 1, -1]` holds for every finite coloring `χ : ℕ → Fin r`.
2. **Unconditional Structural Necessity Barriers (`not_pr_le_two`, `not_pr_of_sum_eq_zero_counterexample`)**: proves via explicit `p`-adic valuation coloring that no 1- or 2-variable linear equation with nonzero coefficients is partition regular unless `c_0 + c_1 = 0`, establishing that `s = 3` (`x + y = z`) is minimal.
3. **Unconditional 2-Adic Pythagorean Rigidity (`pythagorean_legs_distinct_padicValNat`)**: proves via mod-4 quadratic-residue analysis that every positive Pythagorean triple `y₁ ^ 2 + y₂ ^ 2 = y₃ ^ 2` satisfies `y₁ ≠ y₂` and `padicValNat 2 y₁ ≠ padicValNat 2 y₂`.
4. **Unconditional Balanced-Regime 5-Coloring (`balanced_pythagorean_five_coloring`)**: constructs the explicit 5-coloring `χ_bal(n) = Nat.log 2 (n ^ 4) % 5` and proves unconditionally that NO balanced Pythagorean triple (`y₁ < y₂ ≤ 2 * y₁`) has monochromatic squares (`χ_bal (y₂ ^ 2) ≠ χ_bal (y₃ ^ 2)`).
5. **Product Coloring Composition**: combines `χ_bal` with `H1` and `H2` via `finProdFinEquiv` to kill all positive Pythagorean triples and prove `¬ PRSq 3 ![1, 1, -1]`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Finite coloring avoiding monochromatic Type-1 skew Pythagorean triples (`2 * y₁ < y₂` and `padicValNat 2 y₁ < padicValNat 2 y₂`; e.g. `(5, 12, 13)`).
- `H2`: Finite coloring avoiding monochromatic Type-2 skew Pythagorean triples (`2 * y₁ < y₂` and `padicValNat 2 y₂ < padicValNat 2 y₁`; e.g. `(12, 35, 37)`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/mo-222646.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #93 — `mo-430497.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:mo-430497-r1-non-geometric-cubic-galois-rep?expand=1`
- **Title:**
```text
mo-430497.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/mo-430497.R1.lean`) for `mo-430497` (MathOverflow 430497: existence of an unramified large-prime mod-`p` Galois representation `ρ : Gal(L / K) →* GL_2(ZMod p)` over a totally real cubic field `K` containing `SL_2(ZMod p)` with mixed complex-conjugation determinant signature `(-1, -1, +1)`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact `GL_2(ZMod p)` Involution Algebra (`neg_one_ne_one_zmod`, `det_involution_eq_pm_one`, `exists_gl2_involution_det_neg_one`)**: proves for every prime `p > 5` that `-1 ≠ (1 : ZMod p)`, every involution `A * A = 1` in `GL_2(ZMod p)` has determinant `1` or `-1`, and explicitly constructs `diag(1, -1)` of determinant `-1`.
2. **Real-Embedding Bijection & Reordering (`real_embeddings_equiv_complex_exists`, `exists_real_equiv_at_two`)**: proves for every totally real cubic field `K` that `K →+* ℝ ≃ K →+* ℂ` (cardinality `3`) and builds `e : Fin 3 ≃ (K →+* ℝ)` sending any prescribed real embedding `σ₀` to `2 : Fin 3`.
3. **Complex Conjugation via Galois Normality & Real-Hom Descent (`exists_complex_conj_of_real_ext`, `exists_real_hom_of_fixed_conj`)**: constructs for any finite Galois extension `L / K` and any `v : L →+* ℂ` extending `σ : K →+* ℝ` an involution `c : L ≃ₐ[K] L` with `v (c x) = star (v x)`, and proves that `c` fixing `ι(M)` pointwise descends `v ∘ ι` to a real ring homomorphism `M →+* ℝ` extending `σ`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Existence of a mixed-signature `(-, -, +)` quadratic Galois extension `M / K` splitting over exactly one real embedding `σ₀ : K →+* ℝ` (pure quadratic field theory over `K`; zero mention of `p`, `L`, or `GL_2(ZMod p)`).
- `H2`: Unramified large-prime `GL_2(ZMod p)` Galois embedding problem over any quadratic Galois extension `M / K` (`det(ρ g) = 1 ↔ g` fixes `ι(M)` for involutions `g * g = 1`; pure embedding problem with zero mention of real embeddings or signature).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/mo-430497.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #94 — `oeis-a262857.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a262857-r1-mixed-cubic-quadratic-circle-method?expand=1`
- **Title:**
```text
oeis-a262857.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a262857.R1.lean`) for `oeis-a262857` (OEIS A262857: Zhi-Wei Sun's conjecture that all `63` explicit mixed cubic-quadratic forms `a w^3 + b x^3 + c y^2 + d z^2` are universal over `ℕ`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Hardy-Littlewood Circle Method Orthogonality (`circle_orthogonality_int`, `circle_method_rep_count`)**: proves unconditionally via Mathlib's `intervalIntegral` that for every quadruple `q = (a, b, c, d)` and every `n : ℕ`, the exact representation count `r_q(n)` equals `∫ α in (0 : ℝ)..1, F_q(n, α) * exp(-2 π i n α)`.
2. **Measurable Major/Minor Arc Dissection (`major_minor_arc_split`)**: partitions `Set.Ioc (0 : ℝ) 1` into measurable Farey major arcs `M` (`Q = ⌊n^(1/8)⌋`, radius `Q / n`) and complementary minor arcs `Set.Ioc 0 1 \ M`, proving `(r_q(n) : ℝ) = (∫ α in M, F_q α).re + (∫ α in Ioc 0 1 \ M, F_q α).re`.
3. **Brahmagupta-Fibonacci Closure & Positivity (`brahmagupta_fibonacci_mul`, `quads_length_and_pos`)**: certifies `quads.length = 63`, positivity of all `252` coefficients, and multiplicative closure of `{y^2 + d z^2}`.
4. **Pure-Kernel Local Solvability & Small-`n` Certification (`quads_local_solvable_mod_5_8_9`, `quads_universal_le_30`)**: certifies in pure kernel arithmetic that all `63` quadruples cover every residue modulo `5`, `8`, and `9` and represent every `0 ≤ n ≤ 30` (`1,953` explicit representations).

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Hardy-Littlewood major-arc lower bound `(n : ℝ) ^ (2 / 3 : ℝ) / 10000 ≤ (∫ α in M, F α).re` for all `q ∈ quads` and `n > 10 ^ 11` (pure singular-series / singular-integral lower bound).
- `H2`: Weyl-Hua minor-arc cancellation `‖∫ α in (Set.Ioc 0 1 \ M), F α‖ < (n : ℝ) ^ (2 / 3 : ℝ) / 10000` for all `q ∈ quads` and `n > 10 ^ 11` (pure exponential-sum upper bound).
- `H3`: Effective finite-range verification for `30 < n ≤ 10 ^ 11` (matching Mauro Fiorentini's `10 ^ 11` computation; disjoint index range from `H1`/`H2`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a262857.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #95 — `oeis-a266953.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a266953-r1-simultaneous-twin-prime-goldbach?expand=1`
- **Title:**
```text
oeis-a266953.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a266953.R1.lean`) for `oeis-a266953` (OEIS A266953: M. F. Hasler's conjecture that only finitely many `n : ℕ` have `a n = 0`, i.e. fail to admit an upper twin prime `p` with `6n - p` and either `6n + 2 - p` or `6n + 4 - p` prime).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Zero Characterization (`a_eq_zero_iff`)**: proves unconditionally that `a n = 0 ↔ ¬ ∃ p, Cond n p` (since any witness satisfies `5 ≤ p`).
2. **Unconditional Mod-6 Twin-Prime Collapse (`upperTwin_mod_six`, `six_n_add_four_sub_upperTwin_not_prime`, `cond_iff_twin_goldbach_of_ge_seven`)**: proves every upper twin prime `p ≥ 7` satisfies `p % 6 = 1`, forcing `3 ∣ (6n + 4 - p)` and `6n + 4 - p ≥ 4`, so `6n + 4 - p` is NEVER prime; thus for all `p ≥ 7`, `Cond n p` collapses unconditionally to the simultaneous twin-prime Goldbach condition `(6n - p).Prime ∧ (6n + 2 - p).Prime`.
3. **Local Admissibility & Pigeonhole Obstruction Bound (`local_admissible_mod_prime_ge_five`)**: proves for every prime `q ≥ 5` and every `n : ℕ` that at least `q - 4 ≥ 1` residue classes modulo `q` avoid divisibility of all four shifted linear forms `p, p - 2, 6n - p, 6n + 2 - p`.
4. **Pure-Kernel Certification of Small Zeros & Nonzeros (`a_zero_eq_zero`, `a_one_eq_zero`, `a_sixteen_eq_zero`, `small_nonzeros_two_to_ten`)**: certifies `a 0 = 0`, `a 1 = 0`, `a 16 = 0`, and `a n ≠ 0` for all `2 ≤ n ≤ 10`.
5. **Dyadic Counting Transfer**: proves `1 < Real.log (n : ℝ)` for `n ≥ 4` and combines `H1` and `H2` on `Finset.Ico (3 * n / 2) (3 * n)` to prove `{n : ℕ | a n = 0} ⊆ Finset.range N_cut`, hence `Set.Finite`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Quantitative dyadic upper-twin-prime lower bound on `[3n / 2, 3n)` (`n / (log n)^3 ≤ TwinDyad n`, strictly weaker than Hardy-Littlewood `~ 3 C₂ n / (log n)^2`; zero mention of `6n - p` or `6n + 2 - p`).
- `H2`: Relative Goldbach-failure upper bound on dyadic upper twin primes (`BadDyad n ≤ TwinDyad n * (1 - 1 / (log n)^3)`, strictly weaker than Hardy-Littlewood survival `~ c(n) / (log n)^2`; vacuously satisfied if twin primes are finite since `TwinDyad n = 0` for large `n`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a266953.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

## 7. Raw `tools/lint.py` Full Receipts (5 / 5 `"ok": true, "errors": []`)

- `oeis-a387852.R1.lean`: `{"file": "reductions/oeis-a387852.R1.lean", "type": "reduction", "problem": "oeis-a387852.R1", "module": "OMAReductions.R_oeis_a387852_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a387852_R1.main", "imports": "OMAStatements.S_oeis_a387852", "errors": [], "target": "type_of% @OMA.S_oeis_a387852.main", "decl": "OMA.S_oeis_a387852.main", "prerequisite": "statements/oeis-a387852.lean"}`
- `mo-222646.R1.lean`: `{"file": "reductions/mo-222646.R1.lean", "type": "reduction", "problem": "mo-222646.R1", "module": "OMAReductions.R_mo_222646_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mo_222646_R1.main", "imports": "OMAStatements.S_mo_222646", "errors": [], "target": "type_of% @OMA.S_mo_222646.main", "decl": "OMA.S_mo_222646.main", "prerequisite": "statements/mo-222646.lean"}`
- `mo-430497.R1.lean`: `{"file": "reductions/mo-430497.R1.lean", "type": "reduction", "problem": "mo-430497.R1", "module": "OMAReductions.R_mo_430497_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_mo_430497_R1.main", "imports": "OMAStatements.S_mo_430497", "errors": [], "target": "type_of% @OMA.S_mo_430497.main", "decl": "OMA.S_mo_430497.main", "prerequisite": "statements/mo-430497.lean"}`
- `oeis-a262857.R1.lean`: `{"file": "reductions/oeis-a262857.R1.lean", "type": "reduction", "problem": "oeis-a262857.R1", "module": "OMAReductions.R_oeis_a262857_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a262857_R1.main", "imports": "OMAStatements.S_oeis_a262857", "errors": [], "target": "type_of% @OMA.S_oeis_a262857.main", "decl": "OMA.S_oeis_a262857.main", "prerequisite": "statements/oeis-a262857.lean"}`
- `oeis-a266953.R1.lean`: `{"file": "reductions/oeis-a266953.R1.lean", "type": "reduction", "problem": "oeis-a266953.R1", "module": "OMAReductions.R_oeis_a266953_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a266953_R1.main", "imports": "OMAStatements.S_oeis_a266953", "errors": [], "target": "type_of% @OMA.S_oeis_a266953.main", "decl": "OMA.S_oeis_a266953.main", "prerequisite": "statements/oeis-a266953.lean"}`
