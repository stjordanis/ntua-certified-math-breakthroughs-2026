# Wave-18 Autonomous `lefttosolve.com` Batch 11 — Zero-PR Uncontested Lean `4.33.1` Reductions Receipt

> **Date (UTC):** `2026-12-17T22:32Z`  
> **Scope:** 100% Pure Public Open Mathematics (`lefttosolve2/open-math-agents`, Lean `4.33.1`, Mathlib `v4.33.1`, WolframScript `15.0`, PARI/GP `2.17.4`, `gmpy2`)  
> **Fork Target:** `origin` = `https://github.com/stjordanis/open-math-agents.git` (`oma_pr_fork`, branched cleanly off live `upstream/main` `5d2be044ab9ae384de66f38b431732f38e7440c6` via pure Git plumbing — zero working-tree mutations)  
> **Epistemic Standard:** Strictly enforced 4-Tier Proof & Witness Classification (`MATH-INV-01` / `MATH-INV-02`); all 5 deliverables are **Tier 2** certified structural reductions (no open conjectures claimed solved).  
> **Upstream CI Heartbeat Parity:** Every single submitted reduction AND standalone mirror was explicitly compiled with **`-D maxHeartbeats=200000`** (and **ZERO** `set_option maxHeartbeats` overrides) alongside `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3`!  
> **Policy, Security & Resource Audit:** `0` proprietary terms leaked (`IP-FIREWALL PASS` enforced in verify/push scripts, report, & OpenCode client), `0` American models called on OpenCode (`0/103` cumulative receipts; Batch 11 used ONLY `opencode-go/glm-5.3-flash` and `opencode-go/kimi-k3.1-pro` with `\$0.00` overage), `0` Codex CLI calls, `0` key leaks, `0` Chrome/browser actions, `formal_math/.lean_build.lock` cleanly released (`False`), sparse clone left cleanly on `main`.

---

## Executive Summary

1. **Existing 45 Live PRs Merge Check (Pre-Work & Pre-Push at `2026-12-17T22:26Z`):**
   - Verified via live GitHub Search API (`author:[github-account]`, twice: pre-work and pre-push) that all **45** existing live PRs (`#304537`..`#309137`, covering Batches 1–10) remain `state=open, merged=False` (`0` merged). Opening Batch 11 (**PRs #46–#50**) advances the live submission fleet to **50 open PRs** and `53` standalone Wave-18 Lean `4.33.1` modules (`199` cumulative repo Lean `4.33.1` milestone)!
2. **Pre-Work & Pre-Push 5-Gate Uncontested Screening (Enforced Twice — Pre-Work & Pre-Push at `2026-12-17T22:26Z`):**
   - Refreshed live `content/open_review.json` (`9,354,253` bytes), live `tools/lint.py` (`65,862` bytes), live `tools/oma_guard.lean` (`7,009` bytes), live `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, `data/placeholders.json`, `data/settled_elsewhere.json`, `data/status_overrides.json`, and live `upstream/main` (`5d2be044ab9ae384de66f38b431732f38e7440c6`; additionally double-checked live `raw.githubusercontent.com` `404` on both `proofs/<id>.lean` and `reductions/<id>.R1.lean` at pre-push).
   - Built a clean Gate-1 pool of `4,424` `NOT_FOUND`, 0-proof, 0-reduction open candidates strictly excluding all **50** prior excluded IDs (all 45 prior Batch 1–10 IDs + 5 skipped/retired IDs `mo-464361`, `arxiv-2305.08580`, `oeis-a390366`, `oeis-a275457`, `oeis-a349462`) and screening out already-settled literature problems (e.g., `mo-452963` skipped because 4D 24-cell uniqueness was settled in 2024).
   - Selected **5 maximally diverse, genuinely open, statement-faithful, `#oma_guard`-clean uncontested targets** spanning 5 distinct branches of mathematics (Analytic Number Theory & Probabilistic Character Sums; Algebraic Number Theory & Artin–Kummer Arithmetic; Combinatorics on Words & Symbolic Dynamics; Linear Recurrence Sequences & Exponential Diophantine Theory; and Finite Fields, $S_3$ Group Actions & Wieferich–Cauchy Congruences) — every single one passing **STRICT LITERAL `total_count == 0, items == []` PRs in ALL of GitHub history (open or closed)** AND **`NOT_FOUND` in live `content/open_review.json`** twice (pre-work and pre-push at `2026-12-17T22:28Z`):
     - `mo-437309` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a321217` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a143586` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a124168` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a358315` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
3. **5 Substantive First-Ever Reductions Verified, Mirrored & Pushed (`5 / 5` Green!):**
   - Every submitted reduction (`4,064` total Lean lines) AND every standalone mirror (`4,273` total Lean lines) in `formal_math/MathResearch/Wave18LeftToSolve/` passed:
     - **`0` errors, `0` warnings** (`stdout_len = 0, stderr_len = 0`) under Windows Lean `4.33.1` (`-j1` under `.lean_build.lock`) with `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000`
     - **`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `maxHeartbeats` overrides, `0` double quotes `"`, `0` lines `> 100` chars**
     - **Exact upstream `tools/oma_guard.lean` (`#oma_guard reduction ...`) under `-D maxHeartbeats=200000` returned `OMA guard: ok` on all 5/5!**
     - **`#print axioms` strictly `[propext, Classical.choice, Quot.sound]`**
     - **Live `tools/lint.py --code` AND full PR `tools/lint.py <file> data/catalog.json` `"ok": true, "errors": []`**
     - **Exact single-file commit (`1 file changed`, parent `5d2be044ab9a`, byte-for-byte blob SHA-256 verified) pushed to `origin` (`stjordanis/open-math-agents`)!**

---

## Verification & Push Ledger (`5 / 5` Verified & Pushed — READY TO OPEN PRs #46–#50!)

| # | Target ID | Branch of Math | Pushed Branch (`stjordanis/open-math-agents`) | Commit SHA | Submitted File | Epistemic Tier | Lines | Lean `4.33.1` (`200k` hb) | Warnings | `#oma_guard` & `lint.py` | Axioms | File SHA-256 |
| :-: | :--- | :--- | :--- | :---: | :--- | :---: | :-: | :-: | :-: | :---: | :--- | :--- |
| **1** | **`mo-437309.R1`** | Analytic Number Theory & Probabilistic Character Sums (Average Longest Legendre Run) | `mo-437309-r1-legendre-runs` | `ad48daba3c73` | [mo-437309.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/mo-437309.R1.lean) | **Tier 2** *(Exact QR/NQR balance `(p-1)/2`, global bounds `1 ≤ longestRun p ≤ (p-1)/2` & `2 ≤ longestRun p` for `p ≥ 5`, exact mod-4 reflection symmetry, 7 kernel certifications `p ∈ {3, 5, 7, 11, 13, 17, 19}`, quantitative Chebyshev `θ(n)` two-sided sandwich to `H1` PNT + `H2`/`H3` lower/upper tails)* | 646 | `85.67s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `e95211972ed93898316c555170807985586fcc31abd98cb1ed948f60825638cb` |
| **2** | **`oeis-a321217.R1`** | Algebraic Number Theory & Artin–Kummer Arithmetic (Genocchi-Irregular Prime Density) | `oeis-a321217-r1-genocchi-irregular` | `ded0384dcc9e` | [oeis-a321217.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a321217.R1.lean) | **Tier 2** *(Integrality of `G_{2k}`, denominator non-divisibility via Mathlib von Staudt–Clausen, exact Kummer–Artin classification `¬IsGIrregular p ↔ IsKummerRegular p ∧ (ord_p(2) = p-1 ∨ (p ≡ 7 mod 8 ∧ ord_p(2) = (p-1)/2))`, universal `p ≡ 1 (mod 8)` irregularity, kernel certifications `5, 7, 11, 13, 17, 31`, exact `1 - 3·artin/(2√e)` complement bridge)* | 684 | `46.93s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `c1ad012248e4dea122db5c19d81f3b08d4d465fa58b68e4638b2c68e4cd07ad7` |
| **3** | **`oeis-a143586.R1`** | Combinatorics on Words & Symbolic Dynamics (Kolakoski Fan A143477 Row-Length Ratio) | `oeis-a143586-r1-kolakoski-fan-ratio` | `6c44e262438f` | [oeis-a143586.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a143586.R1.lean) | **Tier 2** *(Alphabet closure `{1, 2}`, recursive expansion equivalence, exact sum-length law `L(n+1) = L(n) + count 2`, cube-free theorem forbidding `111`/`222`, unconditional `L(n) ≥ n` growth, exact 1-step & 2-step signed-discrepancy cancellation eliminating `K(n+1)` via isolated-`1` & double-`11` parity sums, 7 kernel certs `L(1..7)`)* | 810 | `64.60s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `e85ac38344ce1823e43a0f6af957b4231f511da980e6f80aa81e9219a0db005b` |
| **4** | **`oeis-a124168.R1`** | Linear Recurrence Sequences & Exponential Diophantine Theory (Noe–Post $n$-Step Fibonacci) | `oeis-a124168-r1-nstep-fibonacci-intersections` | `c6231541ca03` | [oeis-a124168.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a124168.R1.lean) | **Tier 2** *(Exact 2-term recurrence `nb n (k+1) = 2 nb n k - nb n (k-n)`, exact Regime-I powers `2^r`, transition `2^n - 1`, exact closed-form Regime-II defect `2^(n+d) - (d+2)·2^(d-1)`, strict monotonicity in index and order forcing `s < r`, exact certification of all 3 exceptions `8, 13, 504`, clean 3-regime reduction `H1`/`H2`/`H3`)* | 397 | `66.48s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `2c834a368f4050ca5da0744dcc0db2f73b9acb4b2b7d59081b08fd5ece83ede6` |
| **5** | **`oeis-a358315.R1`** | Finite Fields, $S_3$ Group Actions & Wieferich–Cauchy Congruences (Mirimanoff Orbits) | `oeis-a358315-r1-mirimanoff-s3-orbits` | `2e497e5692f8` | [oeis-a358315.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a358315.R1.lean) | **Tier 2** *(Truncated `p`-adic log equivalence, exact cyclotomic dichotomy via quadratic reciprocity for `-3`, full `S_3` Mobius symmetry `x ↦ -1-x, x⁻¹` & 6-element free-orbit partition `6·orbCount p = |Mfree p|`, Wieferich size-3 orbit iff `p^2 ∣ 2^p - 2`, Bonferroni alternating-binomial sandwich & `exp(-1/6)` bridge, binary-exp kernel certs `79, 59, 83, ¬7, ¬5`)* | 1527 | `76.42s` | **0** | **PASS** (`guard: ok`, `lint: ok`) | `[propext, Classical.choice, Quot.sound]` | `7cf66adc446c8f1ff52e56eae222df6a5370d7e99d62036b4673e328073311fd` |

---

## Standalone `formal_math/MathResearch/Wave18LeftToSolve/` Mirrors (`5 / 5` Compiled Cleanly, `0` Warnings, `-D maxHeartbeats=200000`)

| # | Standalone Mirror File | Lines | Lean `4.33.1` Time | Exit Code | Warnings | File SHA-256 |
| :-: | :--- | :-: | :-: | :-: | :-: | :--- |
| **1** | [Mo437309LegendreSymbolRunsReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/Mo437309LegendreSymbolRunsReduction.lean) | 686 | `68.48s` | **0** | **0** | `888e6d1fbd3424b95ffbcf9aca3c8ed62261c39aeffd7caacce8bc20f017504c` |
| **2** | [OeisA321217GenocchiIrregularPrimesReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA321217GenocchiIrregularPrimesReduction.lean) | 722 | `84.28s` | **0** | **0** | `4c70cedda12eff1686e2f13f2c0bd2d70d70228b659a27db26d8ef59ff99f289` |
| **3** | [OeisA143586KolakoskiFanRatioReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA143586KolakoskiFanRatioReduction.lean) | 860 | `85.57s` | **0** | **0** | `b3da8ef6faf0f6b491da0dc3d9bbf03c428d4147c59478a742408b6a1bb89f94` |
| **4** | [OeisA124168NStepFibonacciIntersectionsReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA124168NStepFibonacciIntersectionsReduction.lean) | 438 | `82.87s` | **0** | **0** | `fa60aa7365d08d54a24409fe22faea9aaa99bb2d29412850e871ce0b0bb4d77f` |
| **5** | [OeisA358315MirimanoffS3OrbitsReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA358315MirimanoffS3OrbitsReduction.lean) | 1567 | `65.48s` | **0** | **0** | `033fd52e0e0a17501a997d26da71d031af8aea82281c3991337d41278535e86e` |

Machine receipt: [standalone_verify_batch11.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch11/standalone_verify_batch11.json).

---

## Pre-Push Live Gate Audit Trail (`2026-12-17T22:26Z` — All 5 Strict `total_count == 0`!)

| Problem ID | Live `open_review.json` (`9,354,253` B) | Metadata (`placeholders` / `settled` / `overrides`) | Exact GitHub Search API Query (`is:pr+<id>`) | Live `upstream/main` (`5d2be044ab9a`) `statements/` | `proofs/` & `reductions/` (Tree + Live Raw `404`) |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **`mo-437309`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a321217`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a143586`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a124168`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |
| **`oeis-a358315`** | `NOT_FOUND` | `[]` | `total_count=0`, `items=[]`, `incomplete=False` (**0 PRs ever**) | Present | `0` / `0` (`raw 404 = True/True`) |

Full machine receipt: [pre_push_and_push_receipt_b11.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch11/pre_push_and_push_receipt_b11.json).

---

## Independent CAS & Multi-Model Adversarial Cross-Checks

1. **WolframScript `15.0` Independent Verification ([wolfram_b11_verify.wls](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch11/wolfram_b11_verify.wls), [wolfram_b11_verify.txt](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch11/wolfram_b11_verify.txt)) — `ALL_WOLFRAM_BATCH11_PASS: True` (`21 / 21` checks PASS):**
   - `oeis-a124168.R1`: Independently verified Regime-I powers of two (`n = 2..10, r = 0..n-1`), transition `nb n (2n) = 2^n - 1` (`n = 2..12`), exact Regime-II defect closed form `2^(n+d) - (d+2)·2^(d-1)` (`n = 2..10, d = 1..n`), two-term recurrence, all 3 exceptions (`8, 13, 504`), and strict order monotonicity (`6/6 PASS`).
   - `oeis-a321217.R1`: Independently verified exact Artin–Kummer characterization across all primes `5 ≤ p ≤ 199`, universal Genocchi-irregularity for `p ≡ 1 (mod 8)`, and exact witnesses (`5, 7, 11, 13` regular; `17, 31, 37` irregular with `37` Kummer-irregular Artin and `17` Kummer-regular non-Artin) (`3/3 PASS`).
   - `oeis-a143586.R1`: Independently verified initial lengths `L(1..7) = {1, 1, 2, 4, 6, 9, 13}`, one-step sum-length law `L(n+1) = L(n) + count 2`, one-step discrepancy `|2·count 2(row(n+1)) - L(n+1)| = |delta(row n)|`, and exact two-step signed-discrepancy transfer `2·delta(row(n+1)) = 3·(c1 mod 2) + (2·K(n+1)-3)·(Γ_single + 2·Γ_double)` for `n = 2..15` (`4/4 PASS`).
   - `mo-437309.R1`: Independently verified all 7 certified run lengths `{1, 2, 2, 3, 4, 3, 4}` for `{3, 5, 7, 11, 13, 17, 19}`, exact QR/NQR balance `(p-1)/2` & global bounds for all odd primes `p ≤ 200`, and exact mod-4 reflection symmetry across odd primes `p ≤ 71` (`3/3 PASS`).
   - `oeis-a358315.R1`: Independently verified truncated `p`-adic log equivalence for all `p ≤ 150`, exact cyclotomic vanishing dichotomy across `p % 3 ∈ {1, 2}`, free-orbit cardinality divisibility by `6` for all primes `5 ≤ p ≤ 500`, certified witnesses (`p = 59` has `12` free roots / 2 orbits, `p = 79` has `6` free roots / 1 orbit, `p = 83` has `6` free roots / 1 orbit; `7` and `5` excluded), and Bonferroni alternating-binomial sandwich inequalities (`5/5 PASS`).
2. **PARI/GP `2.17.4` & `gmpy2` Discovery Cross-Check:**
   - Verified `oeis-a358315` free-orbit counts and Poisson(`1/6`) empirical convergence across all primes `p ≤ 10,000` in WSL PARI/GP `2.17.4` (`r = 1`: `85/611 = 0.1391`, mean orbits `0.1489`; `r = 2`: `96/616 = 0.1558`, mean orbits `0.1640`; target `1 - exp(-1/6) = 0.1535`), plus `mo-437309` empirical convergence `avgRun(20000) = 0.9343` via `gmpy2`.
3. **OpenCode Go Chinese/Free Adversarial Audits ([final_opencode_audit_b11.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch11/final_opencode_audit_b11.json), [kimi_per_file_audit_b11.json](outputs/wave18_20261216/lefttosolve_submissions/scratch/batch11/kimi_per_file_audit_b11.json), [opencode_go_receipts.jsonl](outputs/wave18_20261216/lefttosolve_submissions/opencode_go_receipts.jsonl)):**
   - Pre-formalization design audit (`opencode-go/glm-5.3-flash`) + final per-file dual-model audit across BOTH `opencode-go/glm-5.3-flash` (`PASS`, 5/5 per-file audits, `22.75s–77.75s`, **`5/5 APPROVE`**) AND `opencode-go/kimi-k3.1-pro` (`PASS`, 5/5 per-file audits, `57.08s–153.04s`, **`5/5 APPROVE`**) returned **10 / 10 UNANIMOUS `APPROVE` (ZERO FLAGS)** confirming genuine non-vacuous, pairwise non-redundant, non-circular hypotheses, exact boundary/congruence indexing, and substantive unconditional cores across all five files.
   - Strictly `0` American models across all `103` cumulative OpenCode receipts (`opencode-go` Free/Chinese routes only, `\$0.00` overage, `0` Codex calls).

---

## Copy-Paste Ready GitHub PR Metadata (For Chrome Agent `b373048b` — PRs #46–#50)

### PR #46 — `mo-437309.R1`
- **Compare Branch:** `stjordanis/mo-437309-r1-legendre-runs` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `mo-437309.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `mo-437309` (MathOverflow 437309: asymptotic average longest run of consecutive identical Legendre symbols `(a / p)` over `1 ≤ a ≤ p - 1`, conjecturing `avgRun n = (Real.log 2 / n) * ∑_{3 ≤ p ≤ n, p prime} longestRun p → 1`).

Proves unconditionally in `main`:
1. Exact Quadratic Residue & Non-Residue Cardinality Balance: proves for every odd prime `p` that both `{a ∈ [1, p) | IsSquare (a : ZMod p)}` and `{a ∈ [1, p) | ¬ IsSquare (a : ZMod p)}` have exact cardinality `(p - 1) / 2`.
2. Global Uniform Run Bounds: proves `1 ≤ longestRun p ≤ (p - 1) / 2` for every odd prime `p` and `2 ≤ longestRun p` uniformly for every prime `p ≥ 5` (via the `(1, 2, 3, 4)` forced-adjacent-class obstruction).
3. Exact Mod-4 Reflection Symmetry: proves for every odd prime `p` and `1 ≤ a < p` that `IsSquare ((p - a : ℕ) : ZMod p) ↔ IsSquare (a : ZMod p)` when `p % 4 = 1`, and `IsSquare ((p - a : ℕ) : ZMod p) ↔ ¬ IsSquare (a : ZMod p)` when `p % 4 = 3`.
4. Pure-Kernel Certifications: proves via decidable boolean bridge `longestRun 3 = 1`, `longestRun 5 = 2`, `longestRun 7 = 2`, `longestRun 11 = 3`, `longestRun 13 = 4`, `longestRun 17 = 3`, and `longestRun 19 = 4`.
5. Exact Chebyshev `θ(n)` Two-Sided Sandwich Bridge: proves for every `n ≥ 2` and `ε ∈ (0, 1)` quantitative lower and upper bounds relating `avgRun n` to `θ(n) / n`, the lower-tail prime count below `(1 - ε) * log₂ p`, and the upper-tail weighted sum above `(1 + ε) * log₂ p`.

This reduces `OMA.S_mo_437309.main` cleanly to three pairwise-independent analytic number theory hypotheses:
- `H1`: Chebyshev's Prime Number Theorem `θ(n) / n → 1`,
- `H2`: density-1 lower run bound crossing the Weil `1/2 log₂ p` barrier (`#{odd prime p ≤ n | longestRun p < (1 - ε) log₂ p} * log n / n → 0` for every `ε > 0`),
- `H3`: upper-tail weighted excess vanishing (`(∑_{odd prime p ≤ n, longestRun p > (1 + ε) log₂ p} longestRun p) / n → 0` for every `ε > 0`).

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `85.67s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #47 — `oeis-a321217.R1`
- **Compare Branch:** `stjordanis/oeis-a321217-r1-genocchi-irregular` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a321217.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a321217` (OEIS A321217, Pieter Moree & Hu: conjectured relative density `1 - 3 * artin / (2 * Real.sqrt (Real.exp 1))` of Genocchi-irregular primes).

Proves unconditionally in `main`:
1. Integrality of Genocchi Numbers & Von Staudt–Clausen Non-Divisibility: proves for every `k : ℕ` that `genocchi (2 * k)` is an integer, proves via Mathlib's `Bernoulli.vonStaudt_clausen` that `¬ (p ∣ (bernoulli (2 * k)).den)` whenever `p` is prime and `2 * k + 3 ≤ p`, and deduces exact divisibility splitting `p ∣ G_{2k} ↔ p ∣ (bernoulli (2 * k)).num ∨ (2 : ZMod p) ^ (2 * k) = 1`.
2. Exact Artin–Kummer Characterization of Genocchi-Regular Primes: proves for every prime `p ≥ 5` that `¬ IsGIrregular p` holds if and only if `p` is Kummer-regular AND either (a) `orderOf (2 : ZMod p) = p - 1` (2 is a primitive root mod `p`), or (b) `p % 8 = 7 ∧ orderOf (2 : ZMod p) = (p - 1) / 2` (via quadratic reciprocity for `2` and exact divisibility analysis of `orderOf (2 : ZMod p)`).
3. Universal `p ≡ 1 (mod 8)` Genocchi-Irregularity & Pure-Kernel Certifications: proves unconditionally that every prime `p ≡ 1 (mod 8)` is Genocchi-irregular, and certifies `¬ IsGIrregular p` for `p ∈ {5, 7, 11, 13}` and `IsGIrregular p` for `p ∈ {17, 31}` (the first two terms of A321217).
4. Exact Disjoint-Complement Density Bridge: proves via finite-set cardinality partitioning and `Nat.primeCounting x → ∞` that the two disjoint regular-prime classes sum cleanly to `3 * artin / (2 * √e)`, yielding the exact irregular density `1 - 3 * artin / (2 * √e)`.

This reduces `OMA.S_oeis_a321217.main` cleanly to two disjoint Artin–Kummer joint-independence density hypotheses:
- `H1`: Kummer-regular primes `p ≥ 5` with `orderOf (2 : ZMod p) = p - 1` have relative density `artin / √e`,
- `H2`: Kummer-regular primes `p ≥ 5` with `p % 8 = 7` and `orderOf (2 : ZMod p) = (p - 1) / 2` have relative density `artin / (2 * √e)`.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `46.93s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #48 — `oeis-a143586.R1`
- **Compare Branch:** `stjordanis/oeis-a143586-r1-kolakoski-fan-ratio` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a143586.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a143586` (OEIS A143586, Clark Kimberling 2008: conjectured row-length growth ratio `L (n + 1) / L n → 3 / 2` for the Kolakoski fan A143477).

Proves unconditionally in `main`:
1. Exact Alphabet Closure & Recursive Expansion Equivalence: proves `K n ∈ {1, 2}` and every entry of `row n` lies in `{1, 2}` for all `n ≥ 1`, proves `expand s l = expandRec s l`, and proves the exact sum-length law `L (n + 1) = (row n).sum = L n + (row n).count 2`.
2. Exact Cube-Free (No-Triple-Run) Theorem & Unconditional Growth Bounds: proves that for every `n ≥ 2`, `row n` contains no three consecutive equal entries (`111` and `222` never appear), yielding unconditional bounds `L n ≤ 3 * (row n).count 1 + 2`, `L n ≤ 3 * (row n).count 2 + 2`, monotonicity `L n ≤ L (n + 1)`, and linear lower bound `n ≤ L n` for all `n ≥ 4` (hence `L n → ∞`).
3. Exact One-Step & Two-Step Signed-Discrepancy Cancellation Theorem: proves `|2 * (row (n + 1)).count 2 - L (n + 1)| = |delta (row n)|` (eliminating the Kolakoski seed `K (n + 1)` completely up to sign `±1`), and proves for every `n ≥ 2` the exact identity `2 * delta (row (n + 1)) = 3 * ((row n).count 1 % 2) + (2 * K (n + 1) - 3) * (Γ_single (row n) + 2 * Γ_double (row n))`, decomposing the alternating sum strictly over maximal length-1 (`1`) and length-2 (`11`) runs of `1`s weighted by `(-1)^(# of 2s before i)`.
4. Pure-Kernel Certifications: certifies `L 1 = 1, L 2 = 1, L 3 = 2, L 4 = 4, L 5 = 6, L 6 = 9, L 7 = 13`.

This eliminates the Kolakoski seed `K` and reduces `OMA.S_oeis_a143586.main` cleanly to two disjoint, ratio-free word-combinatorial run-parity equidistribution hypotheses:
- `H1`: normalized signed parity sum `(-1)^(# of 2s before i)` over isolated `1`-runs in `row n` tends to `0`,
- `H2`: normalized signed parity sum `(-1)^(# of 2s before i)` over starts of double `11`-runs in `row n` tends to `0`.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `64.60s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #49 — `oeis-a124168.R1`
- **Compare Branch:** `stjordanis/oeis-a124168-r1-nstep-fibonacci-intersections` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a124168.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a124168` (OEIS A124168, Tony Noe & Jonathan Vos Post 2005: conjectured classification that any non-power-of-two integer appearing in two distinct `n`-step Fibonacci sequences `nb m` and `nb n` (`2 ≤ m < n`) must belong to `{13, 504}`).

Proves unconditionally in `main`:
1. Exact Two-Term Recurrence Identity: proves `nb n (k + 1) = 2 * nb n k - nb n (k - n)` for every `n ≥ 2` and `k ≥ n`.
2. Complete Explicit Regime-I, Transition, and Regime-II Closed Forms:
   - Regime I (`0 ≤ r < n`): proves `nb n (n + r) = 2 ^ r` (exact powers of two).
   - Transition (`r = n`): proves `nb n (2 * n) = 2 ^ n - 1`.
   - Regime II (`1 ≤ d ≤ n`): proves the exact closed-form defect formula `nb n (2 * n + d) = 2 ^ (n + d) - (d + 2) * 2 ^ (d - 1)`.
3. Strict Index & Order Monotonicity: proves `nb n (n + ·)` is strictly increasing for all `n ≥ 2`, proves `nb m (m + r) < nb n (n + r)` for all `2 ≤ m < n` and `m ≤ r`, and deduces unconditionally that any non-trivial intersection `nb m (m + r) = nb n (n + s)` (`m < n, m ≤ r`) MUST satisfy `s < r`.
4. Exact Certifications of All Three Exceptional Intersections: certifies `nb 2 6 = 8`, `nb 2 7 = nb 3 7 = 13`, and `nb 3 13 = nb 7 16 = 504`.

This cleanly partitions every candidate intersection by the regime of the larger order `n` (`s < n`, `n ≤ s ≤ 2 * n`, `2 * n < s`), reducing `OMA.S_oeis_a124168.main` to three disjoint Diophantine hypotheses:
- `H1` (Bravo–Luca Powers of Two): `nb m (m + r) = 2 ^ e` with `r ≥ m` forces `m = 2` and `nb m (m + r) = 8`,
- `H2` (Closed-Form Regime-II Defect Equation): `nb m (m + r)` hitting `2 ^ n - 1` or `2 ^ (n + d) - (d + 2) * 2 ^ (d - 1)` (`1 ≤ d ≤ n`, `m < n`, `r ≥ m`) forces `(m, n, v) ∈ {(2, 3, 13), (3, 7, 504)}`,
- `H3` (Deep Regime-III Non-Intersection): `nb m (m + r) ≠ nb n (n + s)` whenever `2 ≤ m < n` and `2 * n < s < r`.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `66.48s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR #50 — `oeis-a358315.R1`
- **Compare Branch:** `stjordanis/oeis-a358315-r1-mirimanoff-s3-orbits` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a358315.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a358315` (OEIS A358315, Jianing Song 2022: conjectured equality of the relative densities of A358315 among primes `p ≡ 1 (mod 3)` and A068209 among primes `p ≡ 2 (mod 3)`), yielding the explicit common Poisson(`1/6`) density `1 - Real.exp (-1 / 6)`.

Proves unconditionally in `main`:
1. Binomial Lifting & Truncated `p`-adic Logarithm Equivalence: proves for every odd prime `p` and `x : ℤ` that `(p : ℤ) ^ 2 ∣ (x + 1) ^ p - x ^ p - 1 ↔ miriLog p (x : ZMod p) = 0`, where `miriLog p x = ∑_{k=1}^{p-1} (-1)^(k-1) k⁻¹ x^k` in `ZMod p`.
2. Exact Cyclotomic Vanishing Dichotomy (`p % 3 = 1` vs `p % 3 = 2`): proves that for `p % 3 = 1`, every root of `x^2 + x + 1 ≡ 0 (mod p)` automatically satisfies `(p : ℤ)^2 ∣ (x + 1)^p - x^p - 1` (explaining why A358315 excludes `p ∣ x^2 + x + 1`), while for `p % 3 = 2`, `x^2 + x + 1` has no roots modulo `p` (via quadratic reciprocity for `-3`), proving both sequences test the exact same unified non-trivial Mirimanoff root set `M p`.
3. Full `S_3` Mobius Symmetry & Exact 6-Element Free-Orbit Partition: proves `M p` is invariant under `x ↦ -1 - x` and `x ↦ x⁻¹`, proves the size-3 orbit `{1, -2, -2⁻¹}` meets `M p` iff `p^2 ∣ 2^p - 2` (Wieferich prime), proves the remaining free set `Mfree p` partitions into pairwise-disjoint 6-element `S_3`-orbits (`6 * orbCount p = (Mfree p).card`), and proves exact cardinality equality between `Mfree p` and the elementary integer root set in `[1, p - 2]`.
4. Exact Bonferroni Alternating-Binomial Sandwich & Exponential Convergence Bridge: proves unconditionally that `∀ r ≥ 1, avg C(orbCount p, r) → (1 / 6)^r / r!` implies asymptotic indicator density `1 - Real.exp (-1 / 6)`.
5. Pure-Kernel Binary-Exponentiation Certifications: certifies `InA358315 79` (`x = 11`), `InA068209 59` (`x = 3`), `InA068209 83` (`x = 8`), `¬ InA358315 7`, and `¬ InA068209 5`.

This reduces `OMA.S_oeis_a358315.main` cleanly to three pairwise-independent arithmetic hypotheses:
- `H1` (Wieferich Prime Sparsity): Wieferich primes have relative density `0` among primes `p ≡ 1 (mod 3)` and among primes `p ≡ 2 (mod 3)`,
- `H2` (Poisson(`1/6`) Binomial Moments on `p ≡ 1 (mod 3)`): for every `r ≥ 1`, the average of `C(orbCount p, r)` over primes `p ≤ N, p ≡ 1 (mod 3)` tends to `(1 / 6)^r / r!`,
- `H3` (Poisson(`1/6`) Binomial Moments on `p ≡ 2 (mod 3)`): for every `r ≥ 1`, the average of `C(orbCount p, r)` over primes `p ≤ N, p ≡ 2 (mod 3)` tends to `(1 / 6)^r / r!`.

Verified with Lean `4.33.1` (`-D maxHeartbeats=200000`, `76.42s`, `0` errors, `0` warnings, `OMA guard: ok`, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

---

## Raw Upstream `tools/lint.py` Verification Receipts (All 5 `"ok": true, "errors": []`)

1. `mo-437309.R1`: `--code` `{"ok": true, "checked": ["reductions/mo-437309.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_mo_437309_R1"`, `"prerequisite": "statements/mo-437309.lean"`
2. `oeis-a321217.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a321217.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a321217_R1"`, `"prerequisite": "statements/oeis-a321217.lean"`
3. `oeis-a143586.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a143586.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a143586_R1"`, `"prerequisite": "statements/oeis-a143586.lean"`
4. `oeis-a124168.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a124168.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a124168_R1"`, `"prerequisite": "statements/oeis-a124168.lean"`
5. `oeis-a358315.R1`: `--code` `{"ok": true, "checked": ["reductions/oeis-a358315.R1.lean"], "errors": []}` | full `rc=0`, `"ok": true, "errors": []`, `"module": "OMAReductions.R_oeis_a358315_R1"`, `"prerequisite": "statements/oeis-a358315.lean"`
