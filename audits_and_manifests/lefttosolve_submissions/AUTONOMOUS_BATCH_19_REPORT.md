# Wave-18 Autonomous Uncontested `lefttosolve` Batch-19 Report (PRs #86–#90, Modules #235–#239)

> **Date (UTC):** `2026-12-18`  
> **Execution Environment:** **100% Windows-Native — ZERO WSL Commands** (Windows Lean `4.33.1`, Windows Python `3.12.1` with `python-flint 0.9.0` + `gmpy2 2.3.2`, Windows `WolframScript 15.0` wrapped in `TimeConstrained[..., 15]`, OpenCode Go Chinese/Free API).  
> **Target Repository:** `lefttosolve2/open-math-agents` (fork: `stjordanis/open-math-agents`)  
> **Upstream Base Commit:** `2242d47273806ee51bd5249820372fdb5eca152e` (`upstream/main` live; all 5 upstream `statements/<id>.lean` blobs verified cryptographically byte-identical to `70459e3ad481f061590ff338c1d2e8a40ebc2066`)  
> **Epistemic Tier:** **Tier 2** — 5 certified structural reductions (`reductions/<id>.R1.lean`, 0 `sorry`s, 0 warnings, 0 errors, standard Lean 4 axioms only, ALL 5 strictly **zero-implication** and pairwise independent); all 5 underlying conjectures remain strictly open. *(Zero vacuous or forced Tier-1 proofs emitted.)*  
> **Delivery Scope:** Branches pushed via pure Git plumbing (`1 file changed` per branch, live GitHub commit SHA and disk == git blob SHA-256 verified, `oma_pr_fork` cleanly on `main`, `.lean_build.lock` absent, `scratch/batch19` pruned from `53.07 MB` to `0.57 MB < 50 MB`). **Zero Chrome/browser actions performed** — ready for Chrome agent `b373048b` to open PRs #86–#90 verbatim using the copy-paste templates below.

---

## 1. Executive Summary & Diversity Profile

All 5 Batch-19 submissions were selected from the fresh live uncontested pool (`4,615` Gate-1 candidates with `statements/*.lean` after excluding all `109` prior/retired/settled IDs across Batches 1–18), passed **two** full live 5-gate uncontested checks (pre-work and pre-push: `NOT_FOUND` in live `content/open_review.json`, `0` hits in upstream metadata exclusions, literal `total_count == 0, items == [], incomplete_results == False` on single-ID GitHub Search API `is:pr+<id>`, `0` proofs / `0` reductions in live `upstream/main`, and live HTTP `404` on `proofs/<id>.lean`, `disproofs/<id>.lean`, and `reductions/<id>.R1.lean`), and span **5 distinct branches of pure mathematics**:

| PR | Problem ID | Mathematical Domain | Tier | Branch (`stjordanis/open-math-agents`) | Commit SHA | PR File | Lines | Lean 4.33.1 |
|---|---|---|---|---|---|---|---|---|
| **#86** | `oeis-a397297` | 2D Combinatorial Grid & Triangular Greedy Arrays (EKG-Pascal) | Tier 2 (`R1`) | `oeis-a397297-r1-ekg-pascal-triangle-surjectivity` | `197cdd86cce92e2b4e0159ecdcaf445b7e526a75` | [oeis-a397297.R1.lean](reductions/oeis-a397297.R1.lean) | 504 | `152.71s` (0 err / 0 warn) |
| **#87** | `oeis-a357432` | Combinatorics on Words & Decimal Concatenation Permutations | Tier 2 (`R1`) | `oeis-a357432-r1-decimal-concat-permutation` | `d1741c16477430f0804ed3670835e648134e0661` | [oeis-a357432.R1.lean](reductions/oeis-a357432.R1.lean) | 296 | `77.01s` (0 err / 0 warn) |
| **#88** | `oeis-a269261` | Analytic Number Theory & Maximal Prime Gaps in Arithmetic Progressions | Tier 2 (`R1`) | `oeis-a269261-r1-kourbatov-mod10-prime-gaps` | `d74ca98ffc3cdeeecd74c7cc76a0ae5ea3b3c2ab` | [oeis-a269261.R1.lean](reductions/oeis-a269261.R1.lean) | 319 | `46.48s` (0 err / 0 warn) |
| **#89** | `oeis-a273995` | Additive Prime Theory & Twin-Prime Difference Representations | Tier 2 (`R1`) | `oeis-a273995-r1-twin-prime-difference-dyadic` | `e17bd0d50747647ca6b400dae3d75cf2590452d8` | [oeis-a273995.R1.lean](reductions/oeis-a273995.R1.lean) | 241 | `67.41s` (0 err / 0 warn) |
| **#90** | `oeis-a104638` | Sieve Theory, Exponential Prime Forms & Parity-Barrier Decomposition | Tier 2 (`R1`) | `oeis-a104638-r1-exp-prime-p2-parity-barrier` | `4ec18d19553aacf66cfafc6099bad13360eb6a4f` | [oeis-a104638.R1.lean](reductions/oeis-a104638.R1.lean) | 351 | `49.25s` (0 err / 0 warn) |

**Total Formalized PR Code:** `1,711` lines across 5 reductions (`81,111` bytes).

---

## 2. Verification & Git Push Ledger

Every PR file was compiled sequentially (`-j1`, holding and releasing `formal_math/.lean_build.lock`) on Windows Lean `4.33.1` with exact upstream CI flags:
`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`.

| Problem ID | Blob SHA-256 (Disk = Git Blob) | `lint.py` (`--code` / full) | `#oma_guard` | `#print axioms` | `"` / `>100ch` / Banned | `diff-tree` |
|---|---|---|---|---|---|---|
| `oeis-a397297` | `0a804f1d5256dda1447053893ff12adabb5b16630270dc1d2431af6b2dca5a00` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a397297.R1.lean` |
| `oeis-a357432` | `f47baf11e4a0d6ad36b58f642c00f668b17e1acf2ee61c2a0c495bf355478814` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a357432.R1.lean` |
| `oeis-a269261` | `3e83a6a53f80a209cd679cbab00858db038eadad5df4bc37eade9ceb90f838e7` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a269261.R1.lean` |
| `oeis-a273995` | `752f0dbdbe6af5b4d89bd1266da30d4709458f0edf3783037b8f335bd125a8e5` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a273995.R1.lean` |
| `oeis-a104638` | `963d9b2fdcf6dedebce6fef7af4b992472145014eda8509ba28986375736c76d` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a104638.R1.lean` |

- **IP Firewall (`check_ip_firewall`):** `5/5 PASS` (100% pure public open math).
- **Statement Immutability Check:** All 5 upstream `statements/<id>.lean` blobs verified cryptographically byte-identical to live `upstream/main` (`2242d47273806ee51bd5249820372fdb5eca152e`: `9e194b9defac`, `e12d1040cfb2`, `a7fa9b78ea96`, `e03e741bcf34`, `598b55231a30`).
- **Clone Cleanliness:** `oma_pr_fork` HEAD remains cleanly on `main`; `formal_math/.lean_build.lock` exists = `False`; `scratch/batch19` pruned from `53.07 MB` to `0.57 MB < 50 MB`.
- **Pre-Push Live PR Count (`author:[github-account]`):** `85` open PRs (`0` merged).
- **Merged Verification Receipt:** `verify_all5_final_b19.json`.

---

## 3. Standalone Mirrors (`#235`–`#239`) in `formal_math/MathResearch/Wave18LeftToSolve/`

All 5 self-contained mirrors (`1,910` total lines; `93` total `.lean` modules now in `Wave18LeftToSolve/`) were generated directly from the final verified PR reductions and compiled sequentially with exact strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`):

| Module | Mirror File | Lines | SHA-256 | Lean 4.33.1 | Exit / Out / Err |
|---|---|---|---|---|---|
| **#235** | [OeisA397297EkgPascalTriangleReduction.lean](../../lean4_modules/30_wave18_lefttosolve_batch19/OeisA397297EkgPascalTriangleReduction.lean) | 556 | `305416914455167a1557f2ffafdfb8f4dc58af88792657622d3fa2ae9e750663` | `151.95s` | `0 / 0 / 0` |
| **#236** | [OeisA357432DecimalConcatPermutationReduction.lean](../../lean4_modules/30_wave18_lefttosolve_batch19/OeisA357432DecimalConcatPermutationReduction.lean) | 340 | `a8a0392b7095316e58a0f58613f0c5679a441ba79e6a5ed2d8f5f64aa19d783f` | `41.26s` | `0 / 0 / 0` |
| **#237** | [OeisA269261KourbatovMod10PrimeGapsReduction.lean](../../lean4_modules/30_wave18_lefttosolve_batch19/OeisA269261KourbatovMod10PrimeGapsReduction.lean) | 366 | `f7ad51ff21962d5a278677a5fb3fdab215d3aee3aee279316aac5bb254f3b06d` | `58.93s` | `0 / 0 / 0` |
| **#238** | [OeisA273995TwinPrimeDifferenceDyadicReduction.lean](../../lean4_modules/30_wave18_lefttosolve_batch19/OeisA273995TwinPrimeDifferenceDyadicReduction.lean) | 269 | `b6a4279a744da3196e6fbbd0360069e58546387a902163447ca09f911d6f74d9` | `58.20s` | `0 / 0 / 0` |
| **#239** | [OeisA104638ExpPrimeP2ParityBarrierReduction.lean](../../lean4_modules/30_wave18_lefttosolve_batch19/OeisA104638ExpPrimeP2ParityBarrierReduction.lean) | 379 | `d2014c7af0eaf23903fa33c5fba95130f73929b93d7eec427c6db141b75039ef` | `58.74s` | `0 / 0 / 0` |

Receipt: `standalone_verify_batch19.json`.

---

## 4. Independent CAS & Dual OpenCode Go Chinese/Free Audit Trail

### 4.1 Independent Dual-CAS Cross-Verification (Windows-Native)
1. **WolframScript 15.0** (`wolfram_b19_verify.wls`, every check wrapped in `TimeConstrained[..., 15]`): **`PASS = 10 / 10, FAIL = 0`** (`wolfram_b19_verify.log`).
   - Verified `oeis-a397297` (exact rows 0–3 `[2, 4, 6, 8, 10, 12, 14, 16, 18, 3]`, distinctness `≥ 2`, linear-growth density `> 99%`, and full-triangle prime-divisible neighborhood share across primes);
   - Verified `oeis-a357432` (first five terms `[1, 2, 9, 17, 62]`, decimal substring conditions, injectivity, and complete small-target coverage `1..50` within 400 steps);
   - Verified `oeis-a269261` (initial primes `P 0..2 = [19, 29, 59]`, records `R 1 = 0, R 2 = 1`, `a 1 = 10, a 2 = 30`, and 30-digit PNT-in-AP + Kourbatov ratio verification);
   - Verified `oeis-a273995` (mod-6 twin-prime rigidity, small even witnesses `4..20`, and 30-digit dyadic `H1`/`H2` verification);
   - Verified `oeis-a104638` (exact modular exclusions `2, 3, 5, 11`, periodicities `7, 13, 17`, decimal digit expansion `3 :: replicate (k-1) 0 ++ [1]`, first four primes `k = 1, 2, 5, 6`, and composite `P_2` semiprime `10^3 + 3 = 17 * 59`).
2. **Python-FLINT `0.9.0` (40 dps Arb balls) + GMPY2 `2.3.2`** (`cas_flint_gmpy2_b19.py`): **`5 / 5 PASS`** (`cas_flint_gmpy2_b19.json`):
   - `oeis-a397297`: `7,260` triangle cells (`reg_ratio = 0.99876`, `prefix10_ok`, `distinct_ge2_ok`, full-triangle prime admissibility rates strictly positive for all primes `p ≤ 29`: `p=2: 0.32772`, ..., `p=29: 0.00579`, `5.711s`);
   - `oeis-a357432`: `802` terms computed (`first5_ok`, `inj_ok`, `cov50_ok`, admissibility recurrence verified on sample targets `3, 4, 5, 7, 10, 15`, `0.574s`);
   - `oeis-a269261`: all `87,055` primes `≡ 9 (mod 10)` up to `5,000,000` (`17` records, `first3_ok`, `mod10_ok`, 40-digit `flint.arb` `pnt_ap_arb_ok` and `arb_kourb_ok`, `max_h1_ratio_n_ge_4 = 0.73103`, `max_main_ratio_n_ge_4 = 0.60853`, `0.070s`);
   - `oeis-a273995`: `mod6_ok`, `small_even_4_to_20_ok`, exact finite exceptions `≤ 5,000` (`21` values ending at `1406`), 40-digit `flint.arb` `log 3 > 1`, and dyadic `H1`/`H2` verified up to `n = 200,000` (`TwinHalf = 1,872`, `good = 38..80`, `0.078s`);
   - `oeis-a104638`: modular exclusions and decimal expansions verified for `k = 1..200`, `small_primes_ok`, `semiprime_k3_ok`, and 40-digit `flint.arb` Buchstab composite share `log(2) / (1 + log(2)) ≈ 0.40938389 < 3/4` (`0.004s`).

### 4.2 Dual OpenCode Go Chinese/Free Adversarial Audit (`10 / 10 APPROVE`)
- **Models Used (STRICTLY Chinese/Free OpenCode Go ONLY):** `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` (`\$0.00` overage, `0` American models, `0` Codex CLI; `12` total Batch-19 calls logged in `opencode_go_receipts.jsonl`: `2` early design audit calls + `10` final per-file audit calls, all `status=PASS`, `cost=0`).
- **Early Phase-0 Computational Screening & Rejections (Recommended for Batch-20+ Exclusion):** Rejected 5 heuristically doubtful or non-clean open candidates before drafting: `oeis-a101045` (extreme-value heuristic `a(n)/n^2 → ∞`, empirical ratio rose `0.44 → 1.07` by `n = 24`), `oeis-a394413` (nearest-neighbor metric traps `a(n) ~ n`, leaving `7` missing after `3,000` terms), `oeis-a355072` (empirical `Small(m, N)/N` oscillates around positive constants `~0.12..0.46` at `N = 30,000`, not `→ 0`), `oeis-a133745` (`59` discrete sign flips vs `15` zeros up to `N = 500`), and `oeis-a329567` (`Extendable` baked into `sInf` creates `H2 → H1` coupling).

| File | `opencode-go/glm-5.3-flash` | `opencode-go/kimi-k3.1-pro` |
|---|---|---|
| `oeis-a397297.R1.lean` | `VERDICT: APPROVE` (`46.34s`) | `VERDICT: APPROVE` (`10.68s`) |
| `oeis-a357432.R1.lean` | `VERDICT: APPROVE` (`29.79s`) | `VERDICT: APPROVE` (`11.84s`) |
| `oeis-a269261.R1.lean` | `VERDICT: APPROVE` (`22.94s`) | `VERDICT: APPROVE` (`9.13s`) |
| `oeis-a273995.R1.lean` | `VERDICT: APPROVE` (`23.26s`) | `VERDICT: APPROVE` (`12.08s`) |
| `oeis-a104638.R1.lean` | `VERDICT: APPROVE` (`33.27s`) | `VERDICT: APPROVE` (`8.99s`) |
| **Total** | **5 / 5 APPROVE** | **5 / 5 APPROVE** |

Receipt: `final_opencode_audit_b19.json`.

---

## 5. Pre-Push Live 5-Gate Uncontested Audit Trail

Receipt: `pre_push_and_push_receipt_b19.json` (`upstream/main = 2242d47273806ee51bd5249820372fdb5eca152e`, `excluded_prior_count = 109`).

| Problem ID | Gate 1 (`open_review.json`) | Gate 2a (Metadata Exclusions) | Gate 2b (GitHub Search `is:pr+<id>`) | Gate 3 (`upstream/main` + Live Raw 404) | Gate 4 / IP |
|---|---|---|---|---|---|
| `oeis-a397297` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a357432` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a269261` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a273995` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a104638` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |

---

## 6. Copy-Paste Verbatim PR Titles & Bodies (For Chrome Agent `b373048b`)

### PR #86 — `oeis-a397297.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a397297-r1-ekg-pascal-triangle-surjectivity?expand=1`
- **Title:**
```text
oeis-a397297.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a397297.R1.lean`) for `oeis-a397297` (OEIS A397297: surjectivity of the 2D greedy EKG-Pascal triangle `A397219` onto `{m : ℕ | 2 ≤ m}`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Triangular Coordinate Bijection (`tri`, `row`)**: proves `tri (n + 1) = tri n + n + 1`, `StrictMono tri`, `tri (row j) ≤ j < tri (row j + 1)`, `row j = n ↔ tri n ≤ j ∧ j < tri (n + 1)`, and `1 ≤ row j` for every `j ≥ 1`.
2. **Unconditional Well-Definedness, Positivity (`≥ 2`), and Global Injectivity**: proves by induction that `(terms j).length = j + 1`, `(terms j).Nodup`, every entry in `terms j` satisfies `2 ≤ x`, the active neighbor product at cell `j + 1` always furnishes an explicit unused admissible multiple, prefix lookups match `A397219`, and `A397219` is strictly injective on `i ≥ 1` with `2 ≤ A397219 i`.
3. **Pure-Kernel Certification of Rows 0..3**: certifies the first ten entries of `A397219` (`[2, 4, 6, 8, 10, 12, 14, 16, 18, 3]`), unconditionally discharging `2, 3, 4, 6, 8, 10, 12, 14, 16, 18`.
4. **Full-Triangle Prime-Admissibility Capture (`exists_A397219_of_infinite_neighborsDiv`)**: proves unconditionally that for any `m ≥ 2` and any prime `p ∣ m`, infinitely many cells whose active triangle neighbors are all divisible by `p` force `m` to appear in `A397219`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Linear-growth positive lower density (`≥ 1 / 2`) across cells of the 2D EKG-Pascal triangle (`N ≤ 2 * countReg N`; empirically `99.88%` on `7,260` cells; zero mention of primes, `gcd`, or triangle neighborhoods).
- `H2`: Prime-divisible neighborhood share on linear-growth cells (`4 * countReg N ≤ 4 * C * countRegAdm p N + N`; empirically `> 1 / p^2` for all primes `p ≤ 29`; vacuously satisfied with `C = 1` whenever `countReg N ≤ N / 4`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a397297.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #87 — `oeis-a357432.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a357432-r1-decimal-concat-permutation?expand=1`
- **Title:**
```text
oeis-a357432.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a357432.R1.lean`) for `oeis-a357432` (OEIS A357432: conjecture that the greedy base-10 concatenation-substring sequence `a` is a bijection on `{n : ℕ | 1 ≤ n}`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Base-10 Word & Concatenation Algebra**: proves `decStr` is injective on `ℕ`, `decStr x ≠ []` for `x > 0`, `concatStr (x :: l) = concatStr l ++ decStr x`, and prefix monotonicity of substring containment (`k₁ ≤ k₂ → w <:+: concatStr (terms k₁) → w <:+: concatStr (terms k₂)`).
2. **Exact Prefix & Indexing Equivalence**: proves `(terms k).length = k + 2`, `(terms k₁).reverse <+: (terms k₂).reverse` for `k₁ ≤ k₂`, `a 1 = 1`, `a 2 = 2`, `a (k + 3) = next (terms k)`, and `x ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k + 2 ∧ a j = x`.
3. **Pure-Kernel Prefix Certification**: certifies `terms 1 = [9, 2, 1]`, `terms 2 = [17, 9, 2, 1]`, and `terms 3 = [62, 17, 9, 2, 1]`, proving unconditionally `a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 9 ∧ a 4 = 17 ∧ a 5 = 62`.
4. **Injectivity & Pigeonhole Surjectivity Bridge**: proves under `H1` that `(terms k).sum` is strictly increasing, `a` maps `{n | 1 ≤ n}` injectively into `{m | 1 ≤ m}`, and `{k | next (terms k) < m}` is finite for every `m ≥ 3`; combines `H1` with `H2` via an explicit membership case split to establish `Set.SurjOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Greedy infinite extendability (`∀ k : ℕ, ∃ m : ℕ, 0 < m ∧ m ∉ terms k ∧ decStr ((terms k).sum + m) <:+: concatStr (terms k)`; yields well-definedness and injectivity without surjectivity).
- `H2`: Infinite decimal-substring admissibility recurrence for every `m ≥ 3` (`Set.Infinite {k : ℕ | decStr ((terms k).sum + m) <:+: concatStr (terms k)}`; pure local recurrence without novelty or injectivity).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a357432.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #88 — `oeis-a269261.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a269261-r1-kourbatov-mod10-prime-gaps?expand=1`
- **Title:**
```text
oeis-a269261.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a269261.R1.lean`) for `oeis-a269261` (OEIS A269261: Alexei Kourbatov's conjecture that maximal prime gaps `a n` among primes congruent to `9 (mod 10)` satisfy `a n < 4 * Real.log (e n) ^ 2` almost always).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Infinitude & Modular Gap Rigidity**: applies Dirichlet's theorem in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`) to prove `{p | p.Prime ∧ p % 10 = 9}` is infinite, yielding `StrictMono P`, `19 ≤ P k`, `10 ∣ gap k`, `10 ≤ gap k`, and `19 + 10 * k ≤ P k`.
2. **Unconditional Infinitude of Record Prime Gaps (`infinite_isRecord`)**: constructs composite factorial blocks `(M + 2)! + 2 .. (M + 2)! + (M + 2)` to prove `gap` is unbounded, hence `Set.Infinite {k | IsRecord k}`, `n ≤ R n + 1` for all `n ≥ 1`, and `Filter.Tendsto R Filter.atTop Filter.atTop`.
3. **Pure-Kernel Certification of Initial Record Gaps**: certifies `P 0 = 19`, `P 1 = 29`, `P 2 = 59`, `R 1 = 0`, `R 2 = 1`, `a 1 = 10`, `e 1 = 29`, `a 2 = 30`, and `e 2 = 59`.
4. **Unconditional Almost-Always Dominance Transfer (`almostAlways_of_eventually_imp`)**: proves natural density `1` is preserved under eventual implication via the squeeze theorem, transferring `H1` and `H2` cleanly to `main`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Kourbatov's almost-always bound in prime-index coordinates `R n + 1` (`a n < 4 * log(2 * (R n + 1) * log(R n + 3)) ^ 2`; zero mention of `e n` or `P (R n + 1)`; does not imply `main` from the unconditional linear bound `19 + 10 * k ≤ P k`).
- `H2`: Brun-Titchmarsh / PNT-in-AP lower bound on primes `≡ 9 (mod 10)` (`∃ K₀, ∀ k ≥ K₀, 2 * k * log(k + 2) ≤ P k`; pure prime-growth bound with zero mention of gaps, records, or `AlmostAlways`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a269261.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #89 — `oeis-a273995.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a273995-r1-twin-prime-difference-dyadic?expand=1`
- **Title:**
```text
oeis-a273995.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a273995.R1.lean`) for `oeis-a273995` (OEIS A273995: T. S. Van Kortryk's conjecture that at most finitely many even integers `n > 2` fail to be the difference `p - q` of two twin-prime members with `q < n`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Mod-6 Rigidity for Twin-Prime Members**: proves `3 ≤ q` for every twin-prime member `q`, `q % 6 = 1 ∨ q % 6 = 5` for every twin-prime member `q ≥ 5`, and `p % 6 = 5` for every lower twin prime `p ≥ 5`.
2. **Unconditional Mod-6 Local Admissibility & Pigeonhole Obstruction Bound (`even_local_admissible_mod_six`)**: proves across all three residue classes `n % 6 ∈ {0, 2, 4}` that an explicit 4-tuple shift avoids all divisibility obstructions modulo `2` and `3`, and proves via pigeonhole that every prime `p ≥ 5` leaves at least `p - 4 ≥ 1` admissible residue classes modulo `p`.
3. **Pure-Kernel Certification of Small Even Witnesses (`small_even_representable`)**: explicitly certifies twin-prime-member difference representations for every even `n ∈ [4, 20]`.
4. **Dyadic Twin-Prime Counting Transfer**: proves `1 < Real.log (n : ℝ)` for every `3 ≤ n` and combines `H1` and `H2` above `N_cut = max N₀ (max N₁ 4)` to force `BadHalf n < TwinHalf n`, extracting `q ∈ [n / 2, n)` (`q < n`) with `IsTwinMember q ∧ IsTwinMember (n + q)` so the exceptional set lies inside `Finset.range N_cut` and is `Set.Finite`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Quantitative dyadic twin-prime lower bound on `[n / 2, n)` (`n / (log n)^3 ≤ TwinHalf n`, strictly weaker than Hardy-Littlewood `~ C₂ n / (log n)^2`; zero mention of shifted pairs `n + q`).
- `H2`: Relative shifted-failure upper bound on dyadic twin-prime members for even `n` (`BadHalf n ≤ TwinHalf n * (1 - 1 / (log n)^3)`, strictly weaker than Hardy-Littlewood survival `~ c(n) / (log n)^2`; vacuously satisfied if twin primes are finite since `TwinHalf n = 0` for `n > 2 * maxTwin`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a273995.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #90 — `oeis-a104638.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a104638-r1-exp-prime-p2-parity-barrier?expand=1`
- **Title:**
```text
oeis-a104638.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a104638.R1.lean`) for `oeis-a104638` (OEIS A104638 / A159352: conjecture that infinitely many primes have the form `10 ^ k + 3`, each contributing `2` odd decimal digits).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Exact Modular Exclusions & Periodicities**: proves for every `k ≥ 1` that `2, 3, 5, 11` never divide `10 ^ k + 3`, and proves exact divisibility laws `7 ∣ 10 ^ k + 3 ↔ k % 6 = 4`, `13 ∣ 10 ^ k + 3 ↔ k % 6 = 1`, and `17 ∣ 10 ^ k + 3 ↔ k % 16 = 3`.
2. **Unconditional Decimal Expansion & Odd-Digit Theorem (`odd_digits_card_eq_two`)**: proves `Nat.digits 10 (10 ^ k + 3) = 3 :: List.replicate (k - 1) 0 ++ [1]` for every `k ≥ 1`, hence every prime `10 ^ k + 3` has exactly `2` odd decimal digits.
3. **Unconditional Chen-Buchstab `P_2` Roughness Classification (`p2_exp_prime_or_semiprime`)**: proves every `k ≥ 1` with no prime divisor `p` satisfying `p ^ 3 ≤ 10 ^ k + 3` yields either a prime or a balanced semiprime `p * q` (`p ^ 3 > M`, `q ^ 3 > M`), and is prime whenever `10 ^ k + 3` avoids prime divisors in `(M ^ (1 / 3), M ^ (1 / 2)]`.
4. **Pure-Kernel Witness Certification**: certifies the first four primes `13, 103, 100003, 1000003` (`k = 1, 2, 5, 6`) in `A159352` and the first composite `P_2` witness `10 ^ 3 + 3 = 17 * 59`.
5. **Parity-Barrier Counting Transfer**: partitions `M ^ (1 / 3)`-rough exponents on `[1, N]` into middle-band-free primes and middle-band semiprimes, combining `H1` and `H2` to force `P2 N ≤ 4 * PrimeP2 N + C` and transferring infinitude into `A159352` via strict monotonicity of `k ↦ 10 ^ k + 3`.

### Hypotheses (Zero-Implication, Pairwise Independent, Pure Sieve-Band Form)
- `H1`: Sieve-theoretic infinitude of `M ^ (1 / 3)`-rough (`P_2`) exponents (`k ≥ 1` with no prime divisor `p ^ 3 ≤ 10 ^ k + 3`; alone allows all rough values to be balanced semiprimes; zero mention of primality or `A159352`).
- `H2`: Buchstab middle-band `(M ^ (1 / 3), M ^ (1 / 2)]` divisor share bound among `P_2` exponents (`4 * MidP2 N ≤ 3 * P2 N + C`, theoretically `(log 2) / (1 + log 2) ≈ 0.409 < 0.75`; trivially satisfied with `C = 4 * K` whenever the `P_2` set is finite of size `K`; zero mention of primality or `A159352`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a104638.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

## 7. Raw `tools/lint.py` Full Receipts (5 / 5 `"ok": true, "errors": []`)

- `oeis-a397297.R1.lean`: `{"file": "reductions/oeis-a397297.R1.lean", "type": "reduction", "problem": "oeis-a397297.R1", "module": "OMAReductions.R_oeis_a397297_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a397297_R1.main", "imports": "OMAStatements.S_oeis_a397297", "errors": [], "target": "type_of% @OMA.S_oeis_a397297.main", "decl": "OMA.S_oeis_a397297.main", "prerequisite": "statements/oeis-a397297.lean"}`
- `oeis-a357432.R1.lean`: `{"file": "reductions/oeis-a357432.R1.lean", "type": "reduction", "problem": "oeis-a357432.R1", "module": "OMAReductions.R_oeis_a357432_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a357432_R1.main", "imports": "OMAStatements.S_oeis_a357432", "errors": [], "target": "type_of% @OMA.S_oeis_a357432.main", "decl": "OMA.S_oeis_a357432.main", "prerequisite": "statements/oeis-a357432.lean"}`
- `oeis-a269261.R1.lean`: `{"file": "reductions/oeis-a269261.R1.lean", "type": "reduction", "problem": "oeis-a269261.R1", "module": "OMAReductions.R_oeis_a269261_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a269261_R1.main", "imports": "OMAStatements.S_oeis_a269261", "errors": [], "target": "type_of% @OMA.S_oeis_a269261.main", "decl": "OMA.S_oeis_a269261.main", "prerequisite": "statements/oeis-a269261.lean"}`
- `oeis-a273995.R1.lean`: `{"file": "reductions/oeis-a273995.R1.lean", "type": "reduction", "problem": "oeis-a273995.R1", "module": "OMAReductions.R_oeis_a273995_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a273995_R1.main", "imports": "OMAStatements.S_oeis_a273995", "errors": [], "target": "type_of% @OMA.S_oeis_a273995.main", "decl": "OMA.S_oeis_a273995.main", "prerequisite": "statements/oeis-a273995.lean"}`
- `oeis-a104638.R1.lean`: `{"file": "reductions/oeis-a104638.R1.lean", "type": "reduction", "problem": "oeis-a104638.R1", "module": "OMAReductions.R_oeis_a104638_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a104638_R1.main", "imports": "OMAStatements.S_oeis_a104638", "errors": [], "target": "type_of% @OMA.S_oeis_a104638.main", "decl": "OMA.S_oeis_a104638.main", "prerequisite": "statements/oeis-a104638.lean"}`
