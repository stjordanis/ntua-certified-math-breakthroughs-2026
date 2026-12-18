# Wave-18 Autonomous Uncontested `lefttosolve` Batch-18 Report (PRs #81–#85, Modules #230–#234)

> **Date (UTC):** `2026-12-18`  
> **Execution Environment:** **100% Windows-Native — ZERO WSL Commands** (Windows Lean `4.33.1`, Windows Python `3.12` with `python-flint 0.9.0` + `gmpy2 2.3.2`, Windows `WolframScript 15.0` wrapped in `TimeConstrained[..., 15]`, OpenCode Go Chinese/Free API).  
> **Target Repository:** `lefttosolve2/open-math-agents` (fork: `stjordanis/open-math-agents`)  
> **Upstream Base Commit:** `83a67f67e94f89662151a83be447c1bde031336b` (`upstream/main` live; all 5 upstream `statements/<id>.lean` blobs verified byte-identical to `9a447de9f093008eb99c386b943c00d83aca7b78`)  
> **Epistemic Tier:** **Tier 2** — 5 certified structural reductions (`reductions/<id>.R1.lean`, 0 `sorry`s, 0 warnings, 0 errors, standard Lean 4 axioms only, ALL 5 strictly **zero-implication** and pairwise independent); all 5 underlying conjectures remain strictly open. *(Zero vacuous or forced Tier-1 proofs emitted.)*  
> **Delivery Scope:** Branches pushed via pure Git plumbing (`1 file changed` per branch, live GitHub commit SHA and disk == git blob SHA-256 verified, `oma_pr_fork` cleanly on `main`, `.lean_build.lock` absent, `scratch/batch18` pruned from `54.69 MB` to `6.26 MB < 50 MB`). **Zero Chrome/browser actions performed** — ready for Chrome agent `b373048b` to open PRs #81–#85 verbatim using the copy-paste templates below.

---

## 1. Executive Summary & Diversity Profile

All 5 Batch-18 submissions were selected from the fresh live uncontested pool (`4,624` Gate-1 candidates with `statements/*.lean` after excluding all `97` prior/retired/settled IDs across Batches 1–17 plus retired `mo-419867`, `oeis-a098169`, `oeis-a238856`), passed **two** full live 5-gate uncontested checks (pre-work and pre-push: `NOT_FOUND` in live `content/open_review.json`, `0` hits in upstream metadata exclusions, literal `total_count == 0, items == [], incomplete_results == False` on single-ID GitHub Search API `is:pr+<id>`, `0` proofs / `0` reductions in live `upstream/main`, and live HTTP `404` on `proofs/<id>.lean`, `disproofs/<id>.lean`, and `reductions/<id>.R1.lean`), and span **5 distinct branches of pure mathematics**:

| PR | Problem ID | Mathematical Domain | Tier | Branch (`stjordanis/open-math-agents`) | Commit SHA | PR File | Lines | Lean 4.33.1 |
|---|---|---|---|---|---|---|---|---|
| **#81** | `oeis-a333676` | Additive Combinatorics & Ulam Sequence Equidistribution | Tier 2 (`R1`) | `oeis-a333676-r1-ulam-prime-equidistribution` | `cfa0a2f2a44ea09e04889e3c443705d0d96f1a91` | [oeis-a333676.R1.lean](reductions/oeis-a333676.R1.lean) | 302 | `73.53s` (0 err / 0 warn) |
| **#82** | `oeis-a283152` | Probabilistic Number Theory & Aliquot Image Densities | Tier 2 (`R1`) | `oeis-a283152-r1-two-untouchable-aliquot-density` | `aa843ee4d65e04dfe71a2622592fe71dfbf49758` | [oeis-a283152.R1.lean](reductions/oeis-a283152.R1.lean) | 394 | `76.67s` (0 err / 0 warn) |
| **#83** | `oeis-a370503` | Combinatorial Permutations & Prime-Factorization Homomorphisms | Tier 2 (`R1`) | `oeis-a370503-r1-sopfr-omega-sum-diff-bijection` | `5c41f7f99741a865216cb4f11dc7b086cce0ce49` | [oeis-a370503.R1.lean](reductions/oeis-a370503.R1.lean) | 514 | `63.51s` (0 err / 0 warn) |
| **#84** | `oeis-a107578` | Analytic Number Theory & Order Statistics of Prime Gaps | Tier 2 (`R1`) | `oeis-a107578-r1-kourbatov-record-gap-galois` | `708af67421113bcec9513d4b25e8174cef58dc82` | [oeis-a107578.R1.lean](reductions/oeis-a107578.R1.lean) | 475 | `91.05s` (0 err / 0 warn) |
| **#85** | `oeis-a259540` | Rational Quotient Sets & Prime-Indexed Twin Primes | Tier 2 (`R1`) | `oeis-a259540-r1-sun-rational-quotient-dickson` | `20dfd34e32fe0362d00c30858f62d81a1f825565` | [oeis-a259540.R1.lean](reductions/oeis-a259540.R1.lean) | 370 | `70.89s` (0 err / 0 warn) |

**Total Formalized PR Code:** `2,055` lines across 5 reductions (`90,711` bytes).

---

## 2. Verification & Git Push Ledger

Every PR file was compiled sequentially (`-j1`, holding and releasing `formal_math/.lean_build.lock`) on Windows Lean `4.33.1` with exact upstream CI flags:
`-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`.

| Problem ID | Blob SHA-256 (Disk = Git Blob) | `lint.py` (`--code` / full) | `#oma_guard` | `#print axioms` | `"` / `>100ch` / Banned | `diff-tree` |
|---|---|---|---|---|---|---|
| `oeis-a333676` | `5b5948071b2f06b35bbd8d05d7cdcb74fdc9c788990ecb81ccb17f6b41ad5807` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a333676.R1.lean` |
| `oeis-a283152` | `b9d0b6c3bd957343757cc7af4c71992c3094d884b9cc5fac510e3f6435347e36` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a283152.R1.lean` |
| `oeis-a370503` | `056991d5b948504e2bfb2507ce5987f935bd79416eaff80b5f9de592b8477ff6` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a370503.R1.lean` |
| `oeis-a107578` | `cdaa9fd1c852b751eab5c7cab617c122cbb9f45201cda6e480d38f174652c352` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a107578.R1.lean` |
| `oeis-a259540` | `a684022ca8678385e7580fe14ae2e874f53b0ed529fb42e52873040279e900af` | `ok` / `ok` | `OMA guard: ok` | `[propext, Classical.choice, Quot.sound]` | `0` / `0` / `0` | `reductions/oeis-a259540.R1.lean` |

- **IP Firewall (`check_ip_firewall`):** `5/5 PASS` (100% pure public open math).
- **Statement Immutability Check:** All 5 upstream `statements/<id>.lean` blobs verified byte-identical to live `upstream/main` (`83a67f67e94f89662151a83be447c1bde031336b`).
- **Clone Cleanliness:** `oma_pr_fork` HEAD remains cleanly on `main`; `formal_math/.lean_build.lock` exists = `False`; `scratch/batch18` pruned from `54.69 MB` to `6.26 MB < 50 MB`.
- **Pre-Push Live PR Count (`author:[github-account]`):** `80` open PRs (`0` merged).
- **Merged Verification Receipt:** `verify_all5_final_b18.json`.

---

## 3. Standalone Mirrors (`#230`–`#234`) in `formal_math/MathResearch/Wave18LeftToSolve/`

All 5 self-contained mirrors (`2,240` total lines) were generated directly from the final verified PR reductions and compiled sequentially with exact strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`):

| Module | Mirror File | Lines | SHA-256 | Lean 4.33.1 | Exit / Out / Err |
|---|---|---|---|---|---|
| **#230** | [OeisA333676UlamPrimeEquidistributionReduction.lean](../../lean4_modules/29_wave18_lefttosolve_batch18/OeisA333676UlamPrimeEquidistributionReduction.lean) | 344 | `110bbeb47699f65311653c5ccd16a0262d5f8e2fb69abe3519be0469e7e8d658` | `201.47s` | `0 / 0 / 0` |
| **#231** | [OeisA283152TwoUntouchableAliquotDensityReduction.lean](../../lean4_modules/29_wave18_lefttosolve_batch18/OeisA283152TwoUntouchableAliquotDensityReduction.lean) | 430 | `d36d496aeb66e8fda01215423176f0f8fb5dbc60c08345ea26670c6fcc250781` | `48.40s` | `0 / 0 / 0` |
| **#232** | [OeisA370503SopfrOmegaSumDiffBijectionReduction.lean](../../lean4_modules/29_wave18_lefttosolve_batch18/OeisA370503SopfrOmegaSumDiffBijectionReduction.lean) | 562 | `30b5c3a619160f78773a3abd864e9eb9017bc2208b741be7f1defb0c1edb82a7` | `67.66s` | `0 / 0 / 0` |
| **#233** | [OeisA107578KourbatovRecordGapGaloisReduction.lean](../../lean4_modules/29_wave18_lefttosolve_batch18/OeisA107578KourbatovRecordGapGaloisReduction.lean) | 508 | `375dfb45579291a77938b0837f163d0f70ffa0bf1fde449e69344354a8677778` | `145.65s` | `0 / 0 / 0` |
| **#234** | [OeisA259540SunRationalQuotientDicksonReduction.lean](../../lean4_modules/29_wave18_lefttosolve_batch18/OeisA259540SunRationalQuotientDicksonReduction.lean) | 396 | `2616afedeaed1f0aa27db50e032de3254ad0d13a2e4e1f8c434b3fbfdd3a2776` | `65.63s` | `0 / 0 / 0` |

Receipt: `standalone_verify_batch18.json`.

---

## 4. Independent CAS & Dual OpenCode Go Chinese/Free Audit Trail

### 4.1 Independent Dual-CAS Cross-Verification (Windows-Native)
1. **WolframScript 15.0** (`wolfram_b18_verify.wls`, every check wrapped in `TimeConstrained[..., 15]`): **`PASS = 10 / 10, FAIL = 0`** (`wolfram_b18_verify.log`).
   - Verified `oeis-a333676` (exact Ulam prefix `[1, 2, 3, 4, 6, 8, 11, 13]`, Fibonacci upper bound `u_{n+1} ≤ u_n + u_{n-1}`, density `> 1/20`, and prime-modulus discrepancy `< N/30`);
   - Verified `oeis-a283152` (exact aliquot identities `s(p) = 1`, `s(p^2) = p + 1`, `s(pq) = p + q + 1`, `s(2^k) = 2^k - 1`, small-value classifications `0, 1, 2, 5`, and exact finite inclusion-exclusion identity `c_2untouch(x) + c_im2(x) = c_im1(x)`);
   - Verified `oeis-a370503` (additive homomorphisms `sopfr`/`Omega`, sharp minimum jump `21 ≤ |x - y|` attained at `(23, 2)` giving `21 = 3 * 7` and `25 = 5^2`, and exact `Omega = 2` algebraic factorization identity `(q - p)^2 - (s - r)^2 = 8 y`);
   - Verified `oeis-a107578` (first 6 record prime gaps `Nat.nth IsRecord 0..5 = [0, 1, 3, 8, 23, 29]`, `a 1..6 = [2, 3, 5, 10, 25, 31]`, exact Galois inversion identities `R(nth m) = m` and `R(nth m + 1) = m + 1`, and 30-digit asymptotic inversion precision);
   - Verified `oeis-a259540` (exact certification `60 ∈ A259539` with `59, 61, 281, 283` prime and `prime(60) = 281`, mod-6 rigidity `6 ∣ m` and `prime(m) ≡ 5 (mod 6)`, global Dickson 4-tuple local admissibility at `t = p`, and `1 < log(100)`).
2. **Python-FLINT `0.9.0` (40 dps Arb balls) + GMPY2 `2.3.2`** (`cas_flint_gmpy2_b18.py`): **`5 / 5 PASS`** (`cas_flint_gmpy2_b18.json`):
   - `oeis-a333676`: `9,054` Ulam numbers `≤ 120,000` (`density = 0.07545 > 0.05`, `prefix8_ok`, `fib_bound_ok`, all `44` primes `5..199` checked with `max_disc_ratio = 0.020083 < 1/30`, `2.998s`);
   - `oeis-a283152`: exact aliquot identities, inclusion `im(s ∘ s) ⊆ im(s)`, small classifications `0, 1, 2, 5`, and exact inclusion-exclusion up to `x = 5,000` (`c1 = 4,067`, `c2 = 3,161`, `c_diff = 906`, `0.090s`);
   - `oeis-a370503`: `self_le_sopfr_Omega_bound`, sharp minimum jump `21` (`witness_23_2_ok`), first 6 terms `[1, 13735, 600, 987, 147, 8517]`, and `Omega = 2` identity (`0.114s`);
   - `oeis-a107578`: all `20` record prime gaps `< 2,000,000` (`first6_ok`, `galois_ok`, 40-digit `flint.arb` log inversion `arb_log_bound_ok`, `last_a = 104,072`, `log(a_20)/10 ≈ 1.1553`, `0.140s`);
   - `oeis-a259540`: `cert60_ok`, all `44` terms of `A259539 ≤ 20,000` (`first5 = [60, 828, 858, 1032, 1050]`, `mod6_ok`), 40-digit `flint.arb` `log(100) > 1`, and ratio `(3, 2)` up to `X = 30,000` (`twins = 116`, `bad = 114`, `good = 2`, `h1_ok`, `h2_ok`, `0.582s`).

### 4.2 Dual OpenCode Go Chinese/Free Adversarial Audit (`10 / 10 APPROVE`)
- **Models Used (STRICTLY Chinese/Free OpenCode Go ONLY):** `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` (`\$0.00` overage, `0` American models, `0` Codex CLI; `12` total Batch-18 calls logged in `opencode_go_receipts.jsonl`: `2` early design audit calls + `10` final per-file audit calls, all `status=PASS`, `cost=0`).
- **Early Phase-0 Computational Screening & Rejections:** Rejected heuristically doubtful or non-viable open candidates before drafting (`oeis-a194217` density falling toward `0.50`, `oeis-a242132` Cramér `limsup = ∞`, `oeis-a277514` Poisson zeros predicted near `50k`, `oeis-a121716` diagonal crossings, `mo-390418`/`mo-391906` uncertain existential polarity, and `oeis-a362105` live raw 404 fail).

| File | `opencode-go/glm-5.3-flash` | `opencode-go/kimi-k3.1-pro` |
|---|---|---|
| `oeis-a333676.R1.lean` | `VERDICT: APPROVE` (`22.34s`) | `VERDICT: APPROVE` (`8.37s`) |
| `oeis-a283152.R1.lean` | `VERDICT: APPROVE` (`19.92s`) | `VERDICT: APPROVE` (`9.87s`) |
| `oeis-a370503.R1.lean` | `VERDICT: APPROVE` (`31.43s`) | `VERDICT: APPROVE` (`10.38s`) |
| `oeis-a107578.R1.lean` | `VERDICT: APPROVE` (`17.01s`) | `VERDICT: APPROVE` (`8.49s`) |
| `oeis-a259540.R1.lean` | `VERDICT: APPROVE` (`50.72s`) | `VERDICT: APPROVE` (`10.95s`) |
| **Total** | **5 / 5 APPROVE** | **5 / 5 APPROVE** |

Receipt: `final_opencode_audit_b18.json`.

---

## 5. Pre-Push Live 5-Gate Uncontested Audit Trail

Receipt: `pre_push_and_push_receipt_b18.json` (`upstream/main = 83a67f67e94f89662151a83be447c1bde031336b`, `excluded_prior_count = 97`).

| Problem ID | Gate 1 (`open_review.json`) | Gate 2a (Metadata Exclusions) | Gate 2b (GitHub Search `is:pr+<id>`) | Gate 3 (`upstream/main` + Live Raw 404) | Gate 4 / IP |
|---|---|---|---|---|---|
| `oeis-a333676` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a283152` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a370503` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a107578` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |
| `oeis-a259540` | `NOT_FOUND` | `[]` | `total_count=0, items=0, incomplete=False` | `stmt=True, proofs=0, reds=0, 404=True/True/True` | `ok=True` |

---

## 6. Copy-Paste Verbatim PR Titles & Bodies (For Chrome Agent `b373048b`)

### PR #81 — `oeis-a333676.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a333676-r1-ulam-prime-equidistribution?expand=1`
- **Title:**
```text
oeis-a333676.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a333676.R1.lean`) for `oeis-a333676` (OEIS A333676: every prime `p` has a positive multiple `k * p` in the Ulam sequence A002858).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Maximum-Sum Uniqueness Theorem (`reps_head_add_second`)**: proves that for every strictly decreasing list `L = a :: b :: rest`, the sum `b + a` of the two largest entries has `reps L (b + a) = 1`.
2. **Unconditional Well-Definedness, Infinitude & Fibonacci Growth Bound**: proves by induction that `terms n` always has length `n + 2`, is strictly decreasing with positive entries, has nonempty admissible next-term set, obeys `(terms n).headD 0 < next (terms n) ≤ a + b`, and generates an infinite strictly increasing Ulam sequence `{u | IsUlam u}`.
3. **Pure-Kernel Prefix Certification**: certifies `terms 0..6` (`[1, 2, 3, 4, 6, 8, 11, 13]`) via bounded decidable verification, unconditionally discharging `p = 2, 3, 11, 13` (and in particular every prime `p < 5`).
4. **Density-Discrepancy Pigeonhole Transfer**: combines positive lower density (`H1`, rate `≥ 1/20`) with prime-modulus equidistribution discrepancy (`H2`, error `≤ N/30`) at `N = max N₀ (max N₁ 60)` to force `p * countDiv p N ≥ N / 60 ≥ 1`, extracting a positive Ulam multiple `k * p`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Positive lower asymptotic density (`≥ 1/20`) of the Ulam sequence on `[1, N]` (empirically `≈ 0.075`; pure global density with zero mention of primes or divisibility).
- `H2`: Prime-modulus equidistribution discrepancy bound (`|p * countDiv p N - countUlam N| ≤ N / 30`) for primes `p ≥ 5` (vacuously satisfied by any zero-density set avoiding multiples of `p`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a333676.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #82 — `oeis-a283152.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a283152-r1-two-untouchable-aliquot-density?expand=1`
- **Title:**
```text
oeis-a283152.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a283152.R1.lean`) for `oeis-a283152` (OEIS A283152: Anton Mosunov's question whether the 2-untouchable numbers — integers in `s(ℕ_{≥ 1}) \ (s ∘ s)(ℕ_{> 1})` — possess a natural asymptotic density).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Aliquot Divisor-Sum Identities**: proves `s 0 = 0`, `s 1 = 0`, `s p = 1` for every prime `p`, `s (p ^ 2) = p + 1` for every prime `p`, `s (p * q) = p + q + 1` for distinct primes `p ≠ q`, and `s (2 ^ k) = 2 ^ k - 1` for every `k ≥ 1`, proving unconditionally that the touchable image `s(ℕ_{≥ 1})` is infinite.
2. **Unconditional Set-Inclusion Theorem (`twoTouchable_subset_touchable`)**: proves that for every `m > 1`, `1 ∈ m.properDivisors`, hence `1 ≤ s m`; therefore every 2-touchable number `n = s (s m)` (`m > 1`) is automatically touchable (`n = s k` with `k = s m ≥ 1`).
3. **Unconditional Small-Value Classification & Untouchability Proofs**: proves `0` and `1` are 2-touchable (`s (s 2) = 0`, `s (s 4) = 1`), and gives complete elementary divisor proofs that `2` and `5` are untouchable (`¬ ∃ m ≥ 1, s m = 2` and `¬ ∃ m ≥ 1, s m = 5`).
4. **Exact Inclusion-Exclusion Density Transfer**: proves pointwise for every `x : ℕ` that `#({n ≤ x | IsTwoUntouchable n}) + #({n ≤ x | ∃ m > 1, s (s m) = n}) = #({n ≤ x | ∃ m ≥ 1, s m = n})`, proves `0 ≤ d₂ ≤ d₁ ≤ 1`, and transfers `H1` and `H2` via `Filter.Tendsto.sub` to `d = d₁ - d₂`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Pollack-Pomerance natural density existence for the 1-step aliquot image `s(ℕ_{≥ 1})`.
- `H2`: Natural density existence for the 2-step aliquot image `(s ∘ s)(ℕ_{> 1})`.

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a283152.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #83 — `oeis-a370503.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a370503-r1-sopfr-omega-sum-diff-bijection?expand=1`
- **Title:**
```text
oeis-a370503.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a370503.R1.lean`) for `oeis-a370503` (OEIS A370503: Scott R. Shannon's conjecture that the greedy sum-difference `sopfr`/`Omega` matching sequence `a` is a bijection on `ℕ_{≥ 1}`).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Exact Additive Homomorphism Properties of `sopfr` and `Omega`**: proves `sopfr (u * v) = sopfr u + sopfr v` and `Omega (u * v) = Omega u + Omega v` for nonzero `u, v`, prime evaluations `sopfr p = p` and `Omega p = 1`, and exact characterizations `Omega k = 0 ↔ k = 1` (`k > 0`) and `Omega k = 1 ↔ k.Prime`.
2. **Unconditional Primality-Obstruction & Sharp Minimum-Jump Theorem**: proves for EVERY positive pair `(x, y)` with `sopfr (Nat.dist x y) = sopfr (x + y)` and `Omega (Nat.dist x y) = Omega (x + y)` that `x ≠ y`, `Nat.dist x y` and `x + y` share parity, neither is prime, `2 ≤ Omega (x + y)`, and `21 ≤ Nat.dist x y` (sharp: attained at `(23, 2)` giving `21 = 3 * 7` and `25 = 5 ^ 2`, both with `sopfr = 10`, `Omega = 2`).
3. **Exact `Omega = 2` Algebraic Factorization Identity**: proves for any `y < x` with `x - y = p * q`, `x + y = r * s`, and `p + q = r + s` that `((q : ℤ) - p) ^ 2 - ((s : ℤ) - r) ^ 2 = 8 * (y : ℤ)`, characterizing how prime quadruplets supply admissible matches for fixed `m ≥ 2`.
4. **Unconditional List-Membership & Bijectivity Pigeonhole Bridge**: proves unconditionally `a 1 = 1` and `x ∈ terms k ↔ ∃ j ≤ k, a (j + 1) = x`; proves under `H1` that `a` is injective on `Set.Ici 1` and `{k | next (terms k) < m}` is finite; and combines `H1` with `H2` to establish `Set.SurjOn a (Set.Ici 1) (Set.Ici 1)`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Greedy infinite extendability (`∀ k, ∃ x > 0, x ∉ terms k ∧ sopfr/Omega sum-difference match with (terms k).headD 0`; yields well-definedness and injectivity without surjectivity).
- `H2`: Infinite admissibility recurrence for every `m ≥ 2` (`Set.Infinite {k | sopfr/Omega match between m and (terms k).headD 0}`; pure local recurrence without well-definedness or injectivity).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a370503.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #84 — `oeis-a107578.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a107578-r1-kourbatov-record-gap-galois?expand=1`
- **Title:**
```text
oeis-a107578.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a107578.R1.lean`) for `oeis-a107578` (OEIS A107578: Alexei Kourbatov's asymptotic law `Real.log (a n) ~ n / 2` for the upper prime index `a n` of the `n`-th maximal prime gap).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Infinitude of Record Prime Gaps**: constructs composite factorial blocks `(G + 2)! + 2 .. (G + 2)! + (G + 2)` to prove prime gaps are unbounded, hence `Set.Infinite {k : ℕ | IsRecord k}`, strict monotonicity of `Nat.nth IsRecord` and `a` on `n ≥ 1`, and `n + 1 ≤ a n`.
2. **Exact Galois-Inversion Identities for the Record-Gap Counting Function**: for `R(X) = ((Finset.range X).filter IsRecord).card`, proves the step recurrence `R (X + 1) = R X + (if IsRecord X then 1 else 0)` and exact inverse identities `R (Nat.nth IsRecord m) = m` and `R (Nat.nth IsRecord m + 1) = m + 1` for every `m : ℕ`.
3. **Pure-Kernel Certification of the First Six Record Prime Gaps**: certifies `Nat.nth Nat.Prime 0..30 = [2, 3, ..., 127]` and proves unconditionally `Nat.nth IsRecord 0..5 = [0, 1, 3, 8, 23, 29]`, hence `a 1..6 = [2, 3, 5, 10, 25, 31]`.
4. **Exact Dual Counting-to-Index Asymptotic Inversion Theorem**: proves that the two-sided counting bounds `R(X) ≤ (2 + ε) * log X` (`H1`) and `(2 - ε) * log X ≤ R(X)` (`H2`) jointly invert to `Filter.Tendsto (fun n => Real.log (a n) / (n / 2)) atTop (nhds 1)` and `Asymptotics.IsEquivalent Filter.atTop (fun n => Real.log (a n)) (fun n => n / 2)`.

### Hypotheses (Zero-Implication, Pairwise Independent Dual Counting Bounds)
- `H1`: Asymptotic upper bound on the record-gap count `R(X)` (`∀ ε > 0, ∀ᶠ X, R(X) ≤ (2 + ε) * log X`; permits `R(X) = o(log X)`).
- `H2`: Asymptotic lower bound on the record-gap count `R(X)` (`∀ ε > 0, ∀ᶠ X, (2 - ε) * log X ≤ R(X)`; permits `R(X) = 10 log X`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a107578.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

### PR #85 — `oeis-a259540.R1`
- **Compare URL:** `https://github.com/lefttosolve2/open-math-agents/compare/main...stjordanis/open-math-agents:oeis-a259540-r1-sun-rational-quotient-dickson?expand=1`
- **Title:**
```text
oeis-a259540.R1
```
- **Body:**
```markdown
Lease: none
Agent: antigravity
Model: antigravity

First structural reduction (`reductions/oeis-a259540.R1.lean`) for `oeis-a259540` (OEIS A259540: Zhi-Wei Sun's conjecture that every positive rational number `r` equals `m / n` for some `m, n ∈ A259539`, where `m - 1`, `m + 1`, and `prime(m) + 2` are all prime).

### Unconditional Core Proved (0 `sorry`, Lean 4.33.1)
1. **Unconditional Mod-6 Rigidity & Prime-Index Twin Characterization**: proves for every `m` satisfying `InA259539 m` that `6 ≤ m`, `6 ∣ m`, and `Nat.nth Nat.Prime (m - 1) % 6 = 5`.
2. **Pure-Kernel Certification of `InA259539 60`**: certifies `Nat.nth Nat.Prime 59 = 281` via chunked counting (`Nat.count Nat.Prime 281 = 59`) and `Nat.nth_count`, proving `InA259539 60` (`59, 61, 281, 283` all prime) and unconditionally discharging `r = 1 = 60 / 60`.
3. **Unconditional Global Dickson Admissibility Theorem**: proves that for EVERY positive pair `(a, b)` and EVERY prime `p`, setting `t = p` makes all four linear forms `6 * t * a - 1`, `6 * t * a + 1`, `6 * t * b - 1`, `6 * t * b + 1` indivisible by `p`, establishing zero local obstructions for every ratio `a / b`.
4. **Symmetry Reduction & Quantitative Counting Transfer**: reduces arbitrary `r > 0` via lowest terms `a / b` and inversion symmetry `r ↔ r⁻¹` to coprime `1 ≤ b < a`, proves `1 < Real.log X` for `100 ≤ X`, and combines the Dickson 4-tuple lower bound (`H1`) with the relative failure upper bound (`H2`) to force `BadCount < TwinCount` and extract a simultaneous witness `t ∈ TwinSet \ BadSet`.

### Hypotheses (Zero-Implication, Pairwise Independent)
- `H1`: Quantitative Dickson twin-prime 4-tuple lower bound (`≥ X / (log X)^5` for coprime `1 ≤ b < a`, strictly below Hardy-Littlewood `c_{a,b} X / (log X)^4`; zero mention of `Nat.nth Nat.Prime` or `InA259539`).
- `H2`: Relative survival bound for prime-indexed twin primes on Dickson 4-tuple witnesses (`BadCount ≤ TwinCount * (1 - 1 / (log X)^3)`, weaker than heuristic survival `~ c / (log X)^2`; vacuously satisfied whenever `TwinCount = 0`).

### Verification
- Lean `4.33.1` with strict CI flags (`-D maxHeartbeats=200000`, `weak.linter.mathlibStandardSet=true`): 0 errors, 0 warnings.
- `#oma_guard`: `OMA guard: ok`; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and `tools/lint.py reductions/oeis-a259540.R1.lean data/catalog.json`: `"ok": true, "errors": []`.
```

---

## 7. Raw `tools/lint.py` Full Receipts (5 / 5 `"ok": true, "errors": []`)

- `oeis-a333676.R1.lean`: `{"file": "reductions/oeis-a333676.R1.lean", "type": "reduction", "problem": "oeis-a333676.R1", "module": "OMAReductions.R_oeis_a333676_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a333676_R1.main", "imports": "OMAStatements.S_oeis_a333676", "errors": [], "target": "type_of% @OMA.S_oeis_a333676.main", "decl": "OMA.S_oeis_a333676.main", "prerequisite": "statements/oeis-a333676.lean"}`
- `oeis-a283152.R1.lean`: `{"file": "reductions/oeis-a283152.R1.lean", "type": "reduction", "problem": "oeis-a283152.R1", "module": "OMAReductions.R_oeis_a283152_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a283152_R1.main", "imports": "OMAStatements.S_oeis_a283152", "errors": [], "target": "type_of% @OMA.S_oeis_a283152.main", "decl": "OMA.S_oeis_a283152.main", "prerequisite": "statements/oeis-a283152.lean"}`
- `oeis-a370503.R1.lean`: `{"file": "reductions/oeis-a370503.R1.lean", "type": "reduction", "problem": "oeis-a370503.R1", "module": "OMAReductions.R_oeis_a370503_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a370503_R1.main", "imports": "OMAStatements.S_oeis_a370503", "errors": [], "target": "type_of% @OMA.S_oeis_a370503.main", "decl": "OMA.S_oeis_a370503.main", "prerequisite": "statements/oeis-a370503.lean"}`
- `oeis-a107578.R1.lean`: `{"file": "reductions/oeis-a107578.R1.lean", "type": "reduction", "problem": "oeis-a107578.R1", "module": "OMAReductions.R_oeis_a107578_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a107578_R1.main", "imports": "OMAStatements.S_oeis_a107578", "errors": [], "target": "type_of% @OMA.S_oeis_a107578.main", "decl": "OMA.S_oeis_a107578.main", "prerequisite": "statements/oeis-a107578.lean"}`
- `oeis-a259540.R1.lean`: `{"file": "reductions/oeis-a259540.R1.lean", "type": "reduction", "problem": "oeis-a259540.R1", "module": "OMAReductions.R_oeis_a259540_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a259540_R1.main", "imports": "OMAStatements.S_oeis_a259540", "errors": [], "target": "type_of% @OMA.S_oeis_a259540.main", "decl": "OMA.S_oeis_a259540.main", "prerequisite": "statements/oeis-a259540.lean"}`
