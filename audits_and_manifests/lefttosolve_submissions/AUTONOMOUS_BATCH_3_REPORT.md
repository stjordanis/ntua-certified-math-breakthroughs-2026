# Wave-18 Autonomous `lefttosolve.com` Batch 3 — Zero-PR Uncontested Lean `4.33.1` Reductions Receipt

> **Date (UTC):** `2026-12-17T05:35Z`  
> **Scope:** 100% Pure Public Open Mathematics (`lefttosolve2/open-math-agents`, Lean `4.33.1`, Mathlib `v4.33.1`, WolframScript `15.0`)  
> **Fork Target:** `origin` = `https://github.com/stjordanis/open-math-agents.git` (`oma_pr_fork`, author `Stylianos Iordanis <stylianos.iordanis@users.noreply.github.com>`)  
> **Epistemic Standard:** Strictly enforced 4-Tier Proof & Witness Classification (`MATH-INV-01` / `MATH-INV-02`)  
> **Policy, Security & Resource Audit:** `0` proprietary terms leaked (`IP-FIREWALL PASS` enforced in push script & OpenCode client), `0` American models called on OpenCode (`0/30` total receipts; Batch 3 used ONLY `beam-contributor` & `glm-5.3-flash` with `x-opencode-session: ses_ntua_lts_auto_20261217`), `0` Codex CLI calls, `0` key leaks, `0` Chrome touches, `formal_math/.lean_build.lock` cleanly released (`False`).

---

## Executive Summary

1. **Existing 5 Live PRs Merge Check (`2026-12-17T05:23Z`):**
   - Verified via live GitHub API that all 5 live Batch 1 & 2 PRs (`#304537` `oeis-a362006.R1`, `#305030` `oeis-a347009.R1`, `#305035` `oeis-a351261.R1`, `#305040` `oeis-a319116.R1`, `#305048` `oeis-a383047.R1`) remain `state=open, merged=False`.
2. **Pre-Work & Pre-Push 5-Gate Uncontested Screening (100% Enforced Twice — Pre-Work & Pre-Push):**
   - Refreshed live `content/open_review.json` (`9,354,253` bytes pre-work; `9,346,829` bytes live re-fetch at `05:23Z`), live `tools/lint.py`, live `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/placeholders.json`, `data/settled_elsewhere.json`, `data/status_overrides.json`, and full untruncated Git trees (`statements/`: `48,848`, `proofs/`: `72,444`, `reductions/`: `36,500`).
   - Screened `120` concrete non-Waring algebraic/analytic/combinatorial candidates across 3 GitHub Search API rounds, rejecting all contested targets and selecting **5 brand-new genuinely open targets** with **STRICT LITERAL `total_count == 0` PRs in ALL of GitHub history (0 open, 0 closed, 0 merged!)** and **`NOT_FOUND` in live `open_review.json`**:
     - `oeis-a379446` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a241605` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a341685` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a262136` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
     - `oeis-a246055` (`total_count=0`, `items=[]`, `open_review=NOT_FOUND`)
3. **5 Substantive First-Ever Reductions Verified, Mirrored & Pushed (`5 / 5` Green!):**
   - Every submitted reduction AND every standalone mirror in `formal_math/MathResearch/Wave18LeftToSolve/` passed:
     - **`0` errors, `0` warnings** (`stdout_len = 0, stderr_len = 0`) under Windows Lean `4.33.1` with `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3`
     - **`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` double quotes `"`**
     - **`#print axioms` strictly `[propext, Classical.choice, Quot.sound]`**
     - **Live `tools/lint.py --code` AND full PR `tools/lint.py <file> data/catalog.json` `"ok": true, "errors": []`**
     - **Exact single-file commit (`1 file changed`) verified via `git diff-tree` and pushed to `origin` (`stjordanis/open-math-agents`)!**

---

## Verification & Push Ledger (`5 / 5` Verified & Pushed — OPEN ALL 5 PRs NOW!)

| # | Target ID | Pushed Branch (`stjordanis/open-math-agents`) | Commit SHA | Submitted File | Epistemic Tier | Lines | Lean `4.33.1` Time | Warnings | `tools/lint.py` | Axioms | File SHA-256 |
| :-: | :--- | :--- | :---: | :--- | :---: | :-: | :-: | :-: | :---: | :--- | :--- |
| **1** | **`oeis-a379446.R1`** | `oeis-a379446-r1-binary-shift` | `77d926b38f` | [oeis-a379446.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a379446.R1.lean) | **Tier 2** *(First-ever analytic/binary-shift reduction)* | 199 | `51.04s` | **0** | **PASS** (`--code` & full) | `[propext, Classical.choice, Quot.sound]` | `82df6549701332ba46e5257becc87fdec476f139a44ab0eff57317de856ad92f` |
| **2** | **`oeis-a241605.R1`** | `oeis-a241605-r1-qr-mod120` | `78ebb40fac` | [oeis-a241605.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a241605.R1.lean) | **Tier 2** *(First-ever QR mod-120 + Binet reduction)* | 279 | `67.45s` | **0** | **PASS** (`--code` & full) | `[propext, Classical.choice, Quot.sound]` | `cc62b095726e8f97bb85a592c96c2b6d7122c1f179e5c62ee4b0b6da92a68033` |
| **3** | **`oeis-a341685.R1`** | `oeis-a341685-r1-padic-truncation` | `3acede13ad` | [oeis-a341685.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a341685.R1.lean) | **Tier 2** *(First-ever 3-adic UFD/truncation reduction)* | 369 | `48.73s` | **0** | **PASS** (`--code` & full) | `[propext, Classical.choice, Quot.sound]` | `3856bc750a18d90e89bee235438a77bef5e3f0863a7338dec67c97cb278c881e` |
| **4** | **`oeis-a262136.R1`** | `oeis-a262136-r1-harmonic-count` | `f60b0cdc8f` | [oeis-a262136.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a262136.R1.lean) | **Tier 2** *(First-ever combinatorial Part (i)⇒(iii) reduction)* | 604 | `82.25s` | **0** | **PASS** (`--code` & full) | `[propext, Classical.choice, Quot.sound]` | `f9e142e856b2234aeea660266171f5d20c4543ef063c94db309f3465cf4fd440` |
| **5** | **`oeis-a246055.R1`** | `oeis-a246055-r1-affine-corners` | `15febdd5e7` | [oeis-a246055.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a246055.R1.lean) | **Tier 2** *(First-ever affine/reflection/corner reduction)* | 557 | `67.82s` | **0** | **PASS** (`--code` & full) | `[propext, Classical.choice, Quot.sound]` | `628f515d25ad56a88395b9ddcf5c1536c7a7df7371309ab4081f94ae7be288db` |

---

## Standalone `formal_math/MathResearch/Wave18LeftToSolve/` Mirrors (`5 / 5` Compiled Cleanly, `0` Warnings)

| # | Standalone Mirror File | Lines | Lean `4.33.1` Time | Exit Code | Warnings | File SHA-256 |
| :-: | :--- | :-: | :-: | :-: | :-: | :--- |
| **1** | [OeisA379446BinaryPopcountReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA379446BinaryPopcountReduction.lean) | 203 | `68.31s` | **0** | **0** | `7b9a6e58cbc33b1ca6ade9a0793db302f3de80c33222d606e8de384ade676325` |
| **2** | [OeisA241605FibonacciQNRReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA241605FibonacciQNRReduction.lean) | 285 | `90.20s` | **0** | **0** | `cc2aedb5c7fef6c093613b2a4fbf3177b751665e12cdc29482ee72c8617a553f` |
| **3** | [OeisA341685PadicFactorialReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA341685PadicFactorialReduction.lean) | 382 | `52.32s` | **0** | **0** | `0639a93186d262d817056875893b2d33e5902b279ca7797efaf1525c28515470` |
| **4** | [OeisA262136AlternatingHarmonicReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA262136AlternatingHarmonicReduction.lean) | 632 | `70.99s` | **0** | **0** | `f5b35f759b58b2fca30fb58296e5351d6f1787094da9cc711e0bb2c4b81f5aa5` |
| **5** | [OeisA246055MeanMedianReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA246055MeanMedianReduction.lean) | 572 | `80.04s` | **0** | **0** | `a041577d4cd0d810c1154462615b1dc9bde19599f73d2fbadcb32b8ed6805115` |

---

## Pre-Push Live Gate Audit Trail (`2026-12-17T05:23Z` — All 5 Strict `total_count == 0`!)

| Problem ID | Live `open_review.json` (`9,346,829` B) | Exact GitHub Search API Query (`is:pr+<id>`) | Upstream `main` `statements/` | Upstream `main` `proofs/` & `reductions/` |
| :--- | :---: | :--- | :---: | :---: |
| **`oeis-a379446`** | `NOT_FOUND` | `total_count=0`, `items=[]` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a241605`** | `NOT_FOUND` | `total_count=0`, `items=[]` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a341685`** | `NOT_FOUND` | `total_count=0`, `items=[]` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a262136`** | `NOT_FOUND` | `total_count=0`, `items=[]` (**0 PRs ever**) | Present | `0` / `0` |
| **`oeis-a246055`** | `NOT_FOUND` | `total_count=0`, `items=[]` (**0 PRs ever**) | Present | `0` / `0` |

---

## Independent CAS & Multi-Model Adversarial Cross-Checks

1. **WolframScript `15.0` Independent Verification (`wolfram_batch3_verify.wls`):**
   - `oeis-a379446.R1`: Exact binary shift invariance `DigitCount[10^(10^n), 2, 1] == DigitCount[5^(10^n), 2, 1]` (`n = 0..3`, `True`) and `(1/2)(Log[5]/Log[2]) == Log[5]/Log[4]` (`True`).
   - `oeis-a241605.R1`: Exact `FullSimplify[phi^10 == (123 + 55*Sqrt[5])/2]` (`True`), `Log[2, phi] < 7/10` at 30-digit precision (`True`), exact Jacobi-symbol residue screen mod 120 yielding strictly `{1, 49, 71, 119}` (`True`), and `Fibonacci[k] <= phi^k` (`k = 0..60`, `True`).
   - `oeis-a341685.R1`: `Divisible[(3*n)!, 3^n]` (`n = 0..30`, `True`) and exact match of base-3 digit formulas `Mod[Quotient[S, 3^k], 3] == Quotient[Mod[S, 3^(k+1)], 3^k]` (`True`; first 16 digits `{1, 0, 1, 2, 1, 0, 1, 1, 0, 2, 0, 2, 1, 2, 0, 0}`).
   - `oeis-a262136.R1`: All 3 infinite partial-fraction collision families (`j = 2..18`, `True`) and exact Part (iii) counting formula using floor-based `Mod[S[j, k], 1]` (`n = 2..25`, `True`).
   - `oeis-a246055.R1`: Exact corner termination at `x ∈ {0, 1/3, 1/2, 2/3, 1}` (`True`; at `x = 1/3`, medians `{1/3, 1/6, 0, 0, 0, 0, 0}`).
2. **Python Exact Rational & Prime-Sieve Cross-Check (`cas_verify_batch3.py`):**
   - Verified `oeis-a262136` Part (i)/(ii)/(iii) through `n = 40` and disjointness of all collision classes through `n = 100` (`0` mismatches).
   - Verified `oeis-a241605` least Fibonacci QNR index over all primes `7 ≤ p ≤ 50,000` (`max i(p)/log₂(p) = 1.1383` at `p = 71` for split primes, and `f(p) ≤ 5` for every prime outside `{1, 49, 71, 119} mod 120`).
   - Verified `oeis-a246055` affine and reflection equivariance on exact `Fraction` trajectories (`x = -3/5, 7/3, 4/5`).
3. **OpenCode Go Chinese/Free Adversarial Audit (`glm-5.3-flash` & `beam-contributor`, `ses_ntua_lts_auto_20261217`):**
   - `glm-5.3-flash` returned **5/5 SOUND**, and flagged that `oeis-a341685.R1`'s initial `H1` quantified over all nonzero `P : Polynomial ℤ`; we acted on this critique by adding a full degree-minimality + `primPart` + `X`-factor stripping proof inside `oeis-a341685.R1.lean`, discharging all constant, reducible, non-primitive, and `X`-divisible polynomials unconditionally!

---

## Copy-Paste Ready GitHub PR Metadata (For Coordinator Chrome Submission via `b373048b`)

### PR 1 (OPEN IMMEDIATELY) — `oeis-a379446.R1`
- **Compare Branch:** `stjordanis/oeis-a379446-r1-binary-shift` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a379446.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a379446` (OEIS A379446: `a(n) = (Nat.digits 2 (10 ^ (10 ^ n))).count 1`, conjectured `a(n) / 10^n → log 5 / log 4`).

Proves unconditionally in `main`:
1. Exact binary shift invariance `a(n) = (Nat.digits 2 (5 ^ (10 ^ n))).count 1` by proving `Nat.digits 2 (2^k * m) = List.replicate k 0 ++ Nat.digits 2 m` for `m ≠ 0`, completely stripping the `2^(10^n)` factor.
2. Exact bit-length sandwich `10^n * (log 5 / log 2) < L(n) ≤ 10^n * (log 5 / log 2) + 1` where `L(n) = (Nat.digits 2 (5 ^ (10 ^ n))).length`, proving unconditionally `L(n) / 10^n → log 5 / log 2`.
3. Combining `(1/2) * (log 5 / log 2) = log 5 / log 4`, reduces `OMA.S_oeis_a379446.main` cleanly to the two one-sided asymptotic binary-1 density bounds strictly on `5^(10^n)`:
   - `H1`: `∀ ε > 0, ∀ᶠ n, (1/2 - ε) * L(n) ≤ popcount_2(5^(10^n))`
   - `H2`: `∀ ε > 0, ∀ᶠ n, popcount_2(5^(10^n)) ≤ (1/2 + ε) * L(n)`.

Verified with Lean `4.33.1` (`51.04s`, `0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 2 (OPEN IMMEDIATELY) — `oeis-a241605.R1`
- **Compare Branch:** `stjordanis/oeis-a241605-r1-qr-mod120` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a241605.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a241605` (OEIS A241605: Zhi-Wei Sun's two-part conjecture on `f(p)`, the least Fibonacci quadratic nonresidue modulo prime `p`: `f(p) = o(p^(7/10))` and `∀ c > log₂(φ), f(p) = O(p^c)`).

Proves unconditionally in `main`:
1. Exact algebraic proof of `Real.logb 2 Real.goldenRatio < 7 / 10` (from `φ^10 = (123 + 55√5) / 2 < 128 = 2^7`), unconditionally discharging Part (1) (`o(p^(7/10))`) from Part (2).
2. Exact Fibonacci growth bound `∀ k : ℕ, (Nat.fib k : ℝ) ≤ Real.goldenRatio ^ k`, converting logarithmic nonresidue index bounds `i ≤ α * log₂(p)` directly into value bounds `f(p) ≤ p^(α log₂ φ)`.
3. Unconditional Quadratic Reciprocity discharge of 28 of the 32 coprime residue classes modulo `120` (87.5% of all primes): for every prime `p > 5` with `p % 120 ∉ {1, 49, 71, 119}`, one of `F_3 = 2`, `F_4 = 3`, or `F_5 = 5` is already a quadratic nonresidue modulo `p`, proving `f(p) ≤ 5`.

This reduces both conjuncts of `OMA.S_oeis_a241605.main` cleanly to logarithmic Fibonacci-QNR index bounds on the 4 remaining residue classes modulo `120`, split by `p mod 4`:
- `H1`: `p ≡ 1, 49 (mod 120)` (`p ≡ 1 mod 4`)
- `H2`: `p ≡ 71, 119 (mod 120)` (`p ≡ 3 mod 4`).

Verified with Lean `4.33.1` (`67.45s`, `0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 3 (OPEN IMMEDIATELY) — `oeis-a341685.R1`
- **Compare Branch:** `stjordanis/oeis-a341685-r1-padic-truncation` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a341685.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a341685` (OEIS A341685: transcendence over `ℤ` and base-3 normality of the 3-adic integer `c = ∑' k : ℕ, (k.factorial : ℤ_[3])`).

Eliminates all `ℤ_[3]`, `PadicInt.toZModPow`, and `tsum` machinery unconditionally in `main`:
1. Proves `3^m ∣ (3m)!` and `Summable (fun k : ℕ => (k.factorial : ℤ_[3]))`.
2. Proves the exact finite-truncation congruence `PadicInt.toZModPow n c = ∑ k ∈ Finset.range (3 * n), (k.factorial : ZMod (3 ^ n))` and `c ≠ 0` (since `c ≡ 1 mod 3`).
3. Proves the exact algebraic equivalence `Polynomial.aeval c P = 0 ↔ ∀ n, (3^n : ℤ) ∣ P.eval (∑_{k < 3n} k!)`, and via degree-minimality, `primPart`, and `X`-factor stripping discharges all constant, reducible, non-primitive, and `X`-divisible polynomials unconditionally.
4. Proves the exact elementary digit formula `digit k = ((∑ m ∈ Finset.range (3 * (k + 1)), m.factorial) / 3^k) % 3` and unconditionally discharges the empty-string case `s = []`.

This reduces `OMA.S_oeis_a341685.main` cleanly to pure `ℕ`/`ℤ` hypotheses:
- `H1`: non-vanishing modulo some `3^n` of `P.eval (∑_{k < 3n} k!)` for every irreducible, primitive `P : Polynomial ℤ` with `1 ≤ P.natDegree` and `P.coeff 0 ≠ 0`
- `H2`: base-3 normality for nonempty ternary strings `s` over the explicit finite-sum digit sequence.

Verified with Lean `4.33.1` (`48.73s`, `0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 4 (OPEN IMMEDIATELY) — `oeis-a262136.R1`
- **Compare Branch:** `stjordanis/oeis-a262136-r1-harmonic-count` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a262136.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a262136` (OEIS A262136: Zhi-Wei Sun's 3-part conjecture on distinct fractional parts of alternating harmonic segments `S j k = ∑_{i=j}^k (-1)^i / i`).

Proves unconditionally in `main` that Part (i) implies the entire exact counting formula Part (iii) for every `n > 1`:

    (a n : ℤ) = n * (n - 1) / 2 + 2 - ⌊(Real.sqrt (4 * n + 1) - 1) / 2⌋ - ⌊(Real.sqrt (4 * n + 1) - 1) / 4⌋

Specifically proves:
1. Reduction from all `1 ≤ j ≤ k ≤ n` to the `n*(n-1)/2 + 1` admissible pairs via `S 1 k = -1 + S 2 k` (`Int.fract (S 1 k) = Int.fract (S 2 k)`).
2. Exact partial-fraction algebraic verification of all three infinite collision families from `1/j - 1/(j+1) = 1/(j(j+1))` (`Odd j ≥ 3` and two `Even j ≥ 2` families).
3. Pairwise disjointness of the three redundant-partner sets from each other and from all primary pairs, plus injectivity of `Int.fract ∘ S` on the complement given `H1`.
4. Exact quadratic square-root floor bijections counting all odd and even `j ≥ 2` with `j * (j + 1) ≤ n`.

This reduces the 3-part conjecture `OMA.S_oeis_a262136.main` cleanly to `H1` (Part (i)) and `H2` (Part (ii)).

Verified with Lean `4.33.1` (`82.25s`, `0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 5 (OPEN IMMEDIATELY) — `oeis-a246055.R1`
- **Compare Branch:** `stjordanis/oeis-a246055-r1-affine-corners` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a246055.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a246055` (OEIS A246055: Shultz-Shiflett strong terminating conjecture for the mean-median map started at `{0, x, 1}` over all `x : ℝ`).

Proves unconditionally in `main`:
1. Permutation invariance of `median` and `next` (`List.Perm`).
2. Full positive affine-group equivariance (`t ↦ a * t + b`, `a > 0`) of `insertionSort`, `median`, `next`, and `terms`, reducing `x < 0` to `-x / (1 - x) ∈ (0, 1)` and `x > 1` to `1 / x ∈ (0, 1)`.
3. Reflection equivariance (`t ↦ 1 - t`), reducing `x ∈ (1/2, 1]` to `1 - x ∈ [0, 1/2)`.
4. A general fixed-point bracket stability theorem: whenever a state `l` satisfies `l.sum = l.length * m` and permutes to `A ++ List.replicate c m ++ B` with `A ≤ m ≤ B`, `|A| < |B| + c`, and `|B| < |A| + c`, all future iterates preserve `median = m` and `next = m` forever.
5. Exact unconditional termination at the boundary, midpoint, and first A246055 rational corner `1 / 3` (and its reflection `2 / 3`): `x ∈ {0, 1/3, 1/2, 2/3, 1}`.

This reduces `OMA.S_oeis_a246055.main` over all of `ℝ` cleanly to the two open phase intervals separated by the first A246055 corner `1 / 3`:
- `H1`: termination for `0 < x < 1 / 3`
- `H2`: termination for `1 / 3 < x < 1 / 2`.

Verified with Lean `4.33.1` (`67.82s`, `0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

---

## Raw `tools/lint.py` Receipts (`5 / 5` `"ok": true`)

1. **`reductions/oeis-a379446.R1.lean`**:
   - `--code`: `{"ok": true, "checked": ["reductions/oeis-a379446.R1.lean"], "errors": []}`
   - Full PR: `{"file": "reductions/oeis-a379446.R1.lean", "type": "reduction", "problem": "oeis-a379446.R1", "module": "OMAReductions.R_oeis_a379446_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a379446_R1.main", "imports": "OMAStatements.S_oeis_a379446", "errors": [], "target": "type_of% @OMA.S_oeis_a379446.main", "decl": "OMA.S_oeis_a379446.main", "prerequisite": "statements/oeis-a379446.lean"}`
2. **`reductions/oeis-a241605.R1.lean`**:
   - `--code`: `{"ok": true, "checked": ["reductions/oeis-a241605.R1.lean"], "errors": []}`
   - Full PR: `{"file": "reductions/oeis-a241605.R1.lean", "type": "reduction", "problem": "oeis-a241605.R1", "module": "OMAReductions.R_oeis_a241605_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a241605_R1.main", "imports": "OMAStatements.S_oeis_a241605", "errors": [], "target": "type_of% @OMA.S_oeis_a241605.main", "decl": "OMA.S_oeis_a241605.main", "prerequisite": "statements/oeis-a241605.lean"}`
3. **`reductions/oeis-a341685.R1.lean`**:
   - `--code`: `{"ok": true, "checked": ["reductions/oeis-a341685.R1.lean"], "errors": []}`
   - Full PR: `{"file": "reductions/oeis-a341685.R1.lean", "type": "reduction", "problem": "oeis-a341685.R1", "module": "OMAReductions.R_oeis_a341685_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a341685_R1.main", "imports": "OMAStatements.S_oeis_a341685", "errors": [], "target": "type_of% @OMA.S_oeis_a341685.main", "decl": "OMA.S_oeis_a341685.main", "prerequisite": "statements/oeis-a341685.lean"}`
4. **`reductions/oeis-a262136.R1.lean`**:
   - `--code`: `{"ok": true, "checked": ["reductions/oeis-a262136.R1.lean"], "errors": []}`
   - Full PR: `{"file": "reductions/oeis-a262136.R1.lean", "type": "reduction", "problem": "oeis-a262136.R1", "module": "OMAReductions.R_oeis_a262136_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a262136_R1.main", "imports": "OMAStatements.S_oeis_a262136", "errors": [], "target": "type_of% @OMA.S_oeis_a262136.main", "decl": "OMA.S_oeis_a262136.main", "prerequisite": "statements/oeis-a262136.lean"}`
5. **`reductions/oeis-a246055.R1.lean`**:
   - `--code`: `{"ok": true, "checked": ["reductions/oeis-a246055.R1.lean"], "errors": []}`
   - Full PR: `{"file": "reductions/oeis-a246055.R1.lean", "type": "reduction", "problem": "oeis-a246055.R1", "module": "OMAReductions.R_oeis_a246055_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a246055_R1.main", "imports": "OMAStatements.S_oeis_a246055", "errors": [], "target": "type_of% @OMA.S_oeis_a246055.main", "decl": "OMA.S_oeis_a246055.main", "prerequisite": "statements/oeis-a246055.lean"}`
