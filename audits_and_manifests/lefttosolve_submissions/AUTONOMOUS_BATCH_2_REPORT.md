# Wave-18 Autonomous `lefttosolve.com` Batch 2 — Uncontested-Only Lean `4.33.1` Proofs & Reductions Receipt

> **Date (UTC):** `2026-12-17T03:10Z`  
> **Scope:** 100% Pure Public Open Mathematics (`lefttosolve2/open-math-agents`, Lean `4.33.1`, Mathlib `v4.33.1`, WolframScript `15.0`)  
> **Fork Target:** `origin` = `https://github.com/stjordanis/open-math-agents.git` (`oma_pr_fork`, author `Stylianos Iordanis <stylianos.iordanis@users.noreply.github.com>`)  
> **Epistemic Standard:** Strictly enforced 4-Tier Proof & Witness Classification (`MATH-INV-01` / `MATH-INV-02`)  
> **Policy, Security & Resource Audit:** `0` proprietary terms leaked (`IP-FIREWALL PASS`), `0` American models called on OpenCode (`0/26` total receipts; Batch 2 used ONLY `beam-contributor` & `glm-5.3-flash` with `x-opencode-session: ses_ntua_lts_auto_20261217`), `0` Codex CLI calls, `0` key leaks, `0` Chrome touches, `formal_math/.lean_build.lock` cleanly released (`False`).

---

## Executive Summary

1. **Pre-Work Uncontested-Only Screening Gate (100% Enforced Before Any Proving Work):**
   - Downloaded live `content/open_review.json` (`9,354,253` bytes), extracted live `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/placeholders.json`, `data/settled_elsewhere.json`, all 7 `data/settled_elsewhere/*.json` files, and `data/status_overrides.json`.
   - Screened high-profile Wikipedia/OPG/MSE/proposal targets first via live GitHub Search API and **rejected 12 contested targets** (`mse-2148523`, `wp-feit-thompson-conjecture`, `wp-new-mersenne-conjecture`, `minc-lieb-permanental-dominance-conjecture`, `opg-rainbow-ap-4-...`, `three-consecutive-integral-fibonacci-means`, etc. — all already had open competing PRs!) plus `HOLD` targets (`wp-dittert-conjecture`, `oeis-a210380`).
   - Mined high-A-number concrete `oeis-*` statements and confirmed **4 brand-new 100% UNFLAGGED, 100% UNCONTESTED (`0` competing solution/reduction PRs in ALL of GitHub history, `NOT_FOUND` in `open_review.json`, `HOLD=False` in live `agent.txt`, `0` proofs & `0` reductions on upstream `main`)** genuinely open targets:
     - `oeis-a347009` (`0` PRs total in all of GitHub history!)
     - `oeis-a351261` (`0` PRs total in all of GitHub history!)
     - `oeis-a319116` (`1` closed statement-creation PR `#80459` only; `0` competing PRs!)
     - `oeis-a383047` (`1` closed statement-creation PR `#121204` only; `0` competing PRs!)
2. **Mission 1 — `proofs/oeis-a362006.R1.H1.lean` (100% Proved, Kernel-Verified, Ready to Ship the Instant PR `#304537` Merges!):**
   - Proved **all 100 cases** $1 \le n \le 100$ of `OMA.R_oeis_a362006_R1.H1` ($\exists m \le 3n,\; \lfloor e^n \rfloor = \lfloor \sum_{k=0}^m n^k / k! \rfloor$, up to $e^{100} \approx 2.688 \times 10^{43}$) in **`57.83s`** using certified 180-bit integer interval arithmetic (`B = 2^180`, 1-ULP bracket on $e$ from `Real.exp_bound` at $N=47$), reusing `OMA.R_oeis_a362006_R1.exp_sub_taylor_3n_le` for all 99 cases $n \ne 3$ and exact rational summation for $n = 3$ ($S_9(3) = 22471/1120 \ge 20$).
   - Saved BOTH as [oeis-a362006.R1.H1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/proofs/oeis-a362006.R1.H1.lean) AND standalone [OeisA362006R1H1Proof.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA362006R1H1Proof.lean), AND pushed on single-file branch `oeis-a362006-r1-h1-proof`.
3. **Mission 2 — 4 Brand-New First-Ever Nontrivial Reductions Pushed & Ready for Immediate PR Creation (`4 / 4` Green!):**
   - All **5** pushed branches (`4` immediate Mission 2 reductions + `1` Mission 1 step proof queued behind `#304537`) achieved:
     - **`0` errors, `0` warnings** under Windows Lean `4.33.1` with `-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3`
     - **`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` double quotes `"`**
     - **`#print axioms` strictly in `{propext, Classical.choice, Quot.sound}`**
     - **Live `tools/lint.py --code` AND full PR `tools/lint.py <file> data/catalog.json` `"ok": true, "errors": []`**
     - **Exact single-file commit (`1 file changed`) verified via `git show --stat HEAD` and pushed to `stjordanis/open-math-agents`!**

---

## Verification & Push Ledger (`5 / 5` Verified & Pushed)

| # | Target / Status | Pushed Branch (`stjordanis/open-math-agents`) | Commit SHA | Submitted File | Epistemic Tier | Lines | Lean `4.33.1` Time | Warnings | `tools/lint.py` | Axioms | File SHA-256 |
| :-: | :--- | :--- | :---: | :--- | :---: | :-: | :-: | :-: | :---: | :--- | :--- |
| **1** | **`oeis-a347009.R1`** (`29 pts`, **OPEN PR NOW!**) | `oeis-a347009-r1-stirling-tail` | `705b01f34f` | [oeis-a347009.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a347009.R1.lean) | **Tier 2** *(First-ever analytic reduction)* | 621 | `72.09s` | **0** | **PASS** (`--code` & full) | `[propext, Classical.choice, Quot.sound]` | `f3cf69683ab5011ee55f77348aabcd36cd4d8b3be713a7a8ab5124c0cc340d7b` |
| **2** | **`oeis-a351261.R1`** (`29 pts`, **OPEN PR NOW!**) | `oeis-a351261-r1-ad-primorial` | `087f9bd54f` | [oeis-a351261.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a351261.R1.lean) | **Tier 2** *(First-ever NT reduction)* | 161 | `77.18s` | **0** | **PASS** (`--code` & full) | `[propext, Classical.choice, Quot.sound]` | `787a8b537a69cec87b6eaf52743e5bb8dd5437c3ade524a3767d6dd0acff65c5` |
| **3** | **`oeis-a319116.R1`** (`29 pts`, **OPEN PR NOW!**) | `oeis-a319116-r1-pole-sign` | `f58c38458d` | [oeis-a319116.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a319116.R1.lean) | **Tier 2** *(First-ever power-series reduction)* | 125 | `71.45s` | **0** | **PASS** (`--code` & full) | `[propext, Classical.choice, Quot.sound]` | `95ab756f1ee7ae5593f12a002b66799ab3201ac8047d349bc0cb5b61dc0d3b77` |
| **4** | **`oeis-a383047.R1`** (`29 pts`, **OPEN PR NOW!**) | `oeis-a383047-r1-fermat-weierstrass` | `ac5169a35f` | [oeis-a383047.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a383047.R1.lean) | **Tier 2** *(First-ever birational + FLT3 reduction)* | 218 | `83.07s` | **0** | **PASS** (`--code` & full) | `[propext, Classical.choice, Quot.sound]` | `9f0cae4adf3402a3a1624799bad187d932bc5c9700c9f4a220283c6f0ab82b29` |
| **5** | **`oeis-a362006.R1.H1`** (**OPEN PR RIGHT AFTER `#304537` MERGES!**) | `oeis-a362006-r1-h1-proof` | `2261c2e58c` | [oeis-a362006.R1.H1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/proofs/oeis-a362006.R1.H1.lean) | **Tier 2** *(Complete finite-step `OMA.solution`)* | 288 | `57.83s` | **0** | **PASS** (`--code` & full) | `[propext, Classical.choice, Quot.sound]` | `9e8c3ddae3eb1348d221b79e1b8c15bf65c92399da7a5f565e76b6cf7039a3bd` |

**Standalone `formal_math` Mirror (Mission 1):**
- [OeisA362006R1H1Proof.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA362006R1H1Proof.lean) — `395` lines, `20,051` bytes, `EXIT 0` in `60.64s`, `0` warnings, `'Wave18LeftToSolve.OeisA362006R1H1.main_H1' depends on axioms: [propext, Classical.choice, Quot.sound]`, SHA-256 `ba92154edb6f7821c795e743adca373833833965e81d6b10b077d7e15ec63128`.

---

## Pre-Work Screening Audit Trail (Unflagged & Uncontested Proof)

| Problem ID | Live `open_review.json` | Live `agent.txt` Hold | Live GitHub Search API (All PRs in History) | Upstream `main` `statements/` | Upstream `main` `proofs/` & `reductions/` |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **`oeis-a362006`** | `NOT_FOUND` | `HOLD=False` | Only our green PR `#304537` (`oeis-a362006.R1`) | Present | `0` merged proofs/reductions |
| **`oeis-a347009`** | `NOT_FOUND` | `HOLD=False` | `total_count=0`, `prs=[]` (**0 PRs ever**) | Present (`HTTP 200`) | `0` (`HTTP 404`) |
| **`oeis-a351261`** | `NOT_FOUND` | `HOLD=False` | `total_count=0`, `prs=[]` (**0 PRs ever**) | Present (`HTTP 200`) | `0` (`HTTP 404`) |
| **`oeis-a319116`** | `NOT_FOUND` | `HOLD=False` | `total_count=1`: `#80459` (closed, `statements/oeis-a319116.lean` only; **0 competing PRs**) | Present (`HTTP 200`) | `0` (`HTTP 404`) |
| **`oeis-a383047`** | `NOT_FOUND` | `HOLD=False` | `total_count=1`: `#121204` (closed, `statements/oeis-a383047.lean` only; **0 competing PRs**) | Present (`HTTP 200`) | `0` (`HTTP 404`) |

---

## Independent CAS & Multi-Model Adversarial Cross-Checks

1. **WolframScript `15.0` Independent Verification (`wolfram_batch2_verify.wls` & `wolfram_a347009_clean.wls`):**
   - `oeis-a362006.R1.H1`: `0` mismatches for `Floor[Exp[n]] == Floor[Sum[n^k/k!, {k, 0, 3n}]]` across all $1 \le n \le 100$ at 70-digit precision.
   - `oeis-a347009.R1`: Confirmed `Zeta'[0] == -Log[2*Pi]/2` symbolically (`True`), and `0` failures for $F(n) - 2/n^3 < -\log(r_n) < F(n)$, $2/n^3 < \operatorname{fract}(F(n))$, and $a(n) = \lfloor F(n) \rfloor$ across all $4 \le n \le 100$ at 60-digit precision (`$MaxExtraPrecision = 300`).
   - `oeis-a319116.R1`: `0` sign mismatches for $0 \le n \le 25$, `0` `H1` failures and `0` `H2` failures across all $2 \le n \le 25$ at 50-digit precision.
   - `oeis-a383047.R1`: Symbolically verified both directions of the Fermat-Weierstrass birational map (`fwd residual = 0`, `bwd residual = -216*(-432 + X^3 - Y^2)`).
2. **Python `Decimal(60)` & Exact Rational Polynomial Audit:**
   - Verified `oeis-a347009` floor identity & fractional-part gap through $n = 199,999$ (`0` mismatches) and verified exact positivity of all shifted rational polynomials in $t = n - 4 \ge 0$.
   - Verified `oeis-a351261` even-primorial Schinzel admissibility (`gcd(ad(M), M) = 1`, `ad(M)` odd, `M` even, zero local obstructions at all primes; explicit prime hits found for all primorials $k = 1..9$ up to $M = 223,092,870$).
3. **OpenCode Go Adversarial Audit (`beam-contributor` & `glm-5.3-flash`, `ses_ntua_lts_auto_20261217`):**
   - Independently audited `H1`/`H2` soundness across all 4 reductions, confirming zero parity/local obstructions on `oeis-a351261.R1` and confirming the exact Diophantine core of `oeis-a347009.R1`.

---

## Copy-Paste Ready GitHub PR Metadata (For Coordinator Chrome Submission)

### PR 1 (OPEN IMMEDIATELY) — `oeis-a347009.R1`
- **Compare Branch:** `stjordanis/oeis-a347009-r1-stirling-tail` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a347009.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a347009` (OEIS A347009: `a(n) = ⌈-log(e - ∑_{k=0}^n 1/k!)⌉ - 1`).

Proves unconditionally in `main` (via Robbins-Stirling telescoping bounds `1/(12n) - 1/(120n^3) ≤ log(stirlingSeq n) - log(√π) ≤ 1/(12n)`, exact 4-term + geometric exponential tail brackets, and elementary cubic/quartic `log(1 + x)` Taylor inequalities) the sharp two-sided bracket for every `n ≥ 4`:

    F(n) - 2 / n^3 < -log(e - ∑_{k=0}^n 1/k!) < F(n)

where `F(n) = (n + 3/2) log n - n + (1/2) log(2π) + 1/(12n) + 1/n^2`.

This cleanly reduces `OMA.S_oeis_a347009.main` to:
- `H1`: the classical special value `(deriv riemannZeta 0).re = -(1/2) * Real.log (2 * Real.pi)`
- `H2`: the open Diophantine fractional-part bound `∀ n ≥ 4, 2 / n^3 < Int.fract (F n)`.

Verified with Lean `4.33.1` (`0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 2 (OPEN IMMEDIATELY) — `oeis-a351261.R1`
- **Compare Branch:** `stjordanis/oeis-a351261-r1-ad-primorial` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a351261.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a351261` (OEIS A351261: unboundedness of `pathMax x / x` over positive integers whose arithmetic-derivative orbit reaches `0`).

Proves unconditionally in `main`:
1. The coprime Leibniz rule `ad (a * b) = ad a * b + a * ad b`.
2. For every finite set of primes `S`, `M = ∏ p ∈ S, p` is squarefree with exact harmonic ratio `ad M / M = ∑ p ∈ S, 1 / p`.
3. Three-step extinction and `pathMax` lower bound: if `(ad x).Prime`, then `ad^[3] x = 0` (`ReachesZero x`) and `ad x ≤ pathMax x`.

This reduces `OMA.S_oeis_a351261.main` to:
- `H1`: Mertens/Euler prime-reciprocal divergence over `[2, N]`
- `H2`: the admissible (parity-safe, `2 ∣ M`, `gcd(ad M, M) = 1`) linear prime-pair hypothesis `∀ M, Squarefree M → 2 ∣ M → ∃ q, q.Prime ∧ ¬ q ∣ M ∧ (ad M * q + M).Prime`.

Verified with Lean `4.33.1` (`0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 3 (OPEN IMMEDIATELY) — `oeis-a319116.R1`
- **Compare Branch:** `stjordanis/oeis-a319116-r1-pole-sign` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a319116.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a319116` (OEIS A319116: signs of Maclaurin coefficients of `1 / (exp(x) + π/2)`).

Proves unconditionally in `main`:
1. Exact invertibility `(PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2)) * series = 1` using `PowerSeries.mul_inv_cancel`.
2. Exact sign agreement for `n = 0` (`coeff 0 > 0`, `cos θ > 0`) and `n = 1` (`coeff 1 < 0`, `cos (2θ) < 0` from `π/4 < θ < π/2`).
3. General sign-preservation theorem `sign_eq_of_dominant` for all `n ≥ 2`.

This reduces `OMA.S_oeis_a319116.main` to:
- `H1`: the Mittag-Leffler dominant-pole error bound for `n ≥ 2` (`|c_n - (4/π) r_0^{-(n+1)} cos((n+1)θ)| ≤ (4/π) r_0^{-(n+1)} (1/2)^n`)
- `H2`: the open Diophantine lower bound `∀ n ≥ 2, (1/2)^n < |cos((n+1)θ)|`.

Verified with Lean `4.33.1` (`0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 4 (OPEN IMMEDIATELY) — `oeis-a383047.R1`
- **Compare Branch:** `stjordanis/oeis-a383047-r1-fermat-weierstrass` → `lefttosolve2/open-math-agents:main`
- **PR Title:** `oeis-a383047.R1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

First reduction of `oeis-a383047` (OEIS A383047: Jones-Rouse BSD criterion for nontrivial solutions of `x^3 + y^3 = z^3` in `ℚ(√d)`).

Proves unconditionally in `main`:
1. Exact birational Weierstrass equivalence `hasSolution_iff_weierstrass`: for every `d`, nontrivial projective points on `x^3 + y^3 = z^3` over `quadraticField d` correspond bijectively to non-torsion affine points `(X, Y)` on `Y^2 = X^3 - 432` with `X ≠ 12`.
2. Complete resolution of the base case `d = 1`: `¬ HasSolution 1` (via Mathlib's `fermatLastTheoremThree` over `ℚ`) and `¬ CountsAgree 1` (via explicit sum-of-squares enumeration showing `4 ≠ 2`).

This reduces `OMA.S_oeis_a383047.main` for squarefree `d ≥ 2` to:
- `H1`: the unconditional forward direction (Jones-Rouse Theorem 1)
- `H2`: the open BSD rank converse.

Verified with Lean `4.33.1` (`0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

### PR 5 (OPEN IMMEDIATELY AFTER PR `#304537` MERGES) — `oeis-a362006.R1.H1`
- **Compare Branch:** `stjordanis/oeis-a362006-r1-h1-proof` → `lefttosolve2/open-math-agents:main`
- **Prerequisite:** Wait until live PR `#304537` (`reductions/oeis-a362006.R1.lean`) merges onto `lefttosolve2/open-math-agents:main`.
- **PR Title:** `oeis-a362006.R1.H1`
- **PR Body:**
```text
Lease: none
Agent: antigravity
Model: antigravity

Complete kernel-checked proof (`OMA.solution`) of step `OMA.R_oeis_a362006_R1.H1` (`1 ≤ n ≤ 100` for OEIS A362006).

Certifies `e = Real.exp 1` to 1 ULP of `2^(-180)` from `Real.exp_bound` at truncation `N = 47`, propagates certified integer lower/upper intervals for `e^n` and `(1/2)(e/3)^(3n)` across `n = 0..100` via kernel `decide` (no `native_decide`), applies `OMA.R_oeis_a362006_R1.exp_sub_taylor_3n_le` for all 99 cases `n ≠ 3`, and verifies `n = 3` directly via `S_9(3) = 22471/1120 ≥ 20`.

Verified with Lean `4.33.1` (`57.83s`, `0` errors, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).
```

---

## Raw `tools/lint.py` Receipts

1. **`proofs/oeis-a362006.R1.H1.lean`**:
   - `--code`: `{"ok": true, "checked": ["proofs/oeis-a362006.R1.H1.lean"], "errors": []}`
   - Full PR: `{"file": "proofs/oeis-a362006.R1.H1.lean", "type": "step", "problem": "oeis-a362006.R1.H1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.solution", "imports": "OMAReductions.R_oeis_a362006_R1", "errors": [], "target": "OMA.R_oeis_a362006_R1.H1", "prerequisite": "reductions/oeis-a362006.R1.lean", "needsReduction": "oeis-a362006.R1"}`
2. **`reductions/oeis-a347009.R1.lean`**:
   - `--code`: `{"ok": true, "checked": ["reductions/oeis-a347009.R1.lean"], "errors": []}`
   - Full PR: `{"file": "reductions/oeis-a347009.R1.lean", "type": "reduction", "problem": "oeis-a347009.R1", "module": "OMAReductions.R_oeis_a347009_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a347009_R1.main", "imports": "OMAStatements.S_oeis_a347009", "errors": [], "target": "type_of% @OMA.S_oeis_a347009.main", "decl": "OMA.S_oeis_a347009.main", "prerequisite": "statements/oeis-a347009.lean"}`
3. **`reductions/oeis-a351261.R1.lean`**:
   - `--code`: `{"ok": true, "checked": ["reductions/oeis-a351261.R1.lean"], "errors": []}`
   - Full PR: `{"file": "reductions/oeis-a351261.R1.lean", "type": "reduction", "problem": "oeis-a351261.R1", "module": "OMAReductions.R_oeis_a351261_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a351261_R1.main", "imports": "OMAStatements.S_oeis_a351261", "errors": [], "target": "type_of% @OMA.S_oeis_a351261.main", "decl": "OMA.S_oeis_a351261.main", "prerequisite": "statements/oeis-a351261.lean"}`
4. **`reductions/oeis-a319116.R1.lean`**:
   - `--code`: `{"ok": true, "checked": ["reductions/oeis-a319116.R1.lean"], "errors": []}`
   - Full PR: `{"file": "reductions/oeis-a319116.R1.lean", "type": "reduction", "problem": "oeis-a319116.R1", "module": "OMAReductions.R_oeis_a319116_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a319116_R1.main", "imports": "OMAStatements.S_oeis_a319116", "errors": [], "target": "type_of% @OMA.S_oeis_a319116.main", "decl": "OMA.S_oeis_a319116.main", "prerequisite": "statements/oeis-a319116.lean"}`
5. **`reductions/oeis-a383047.R1.lean`**:
   - `--code`: `{"ok": true, "checked": ["reductions/oeis-a383047.R1.lean"], "errors": []}`
   - Full PR: `{"file": "reductions/oeis-a383047.R1.lean", "type": "reduction", "problem": "oeis-a383047.R1", "module": "OMAReductions.R_oeis_a383047_R1", "ok": true, "kind": "open", "polarity": "proof", "theorem": "OMA.R_oeis_a383047_R1.main", "imports": "OMAStatements.S_oeis_a383047", "errors": [], "target": "type_of% @OMA.S_oeis_a383047.main", "decl": "OMA.S_oeis_a383047.main", "prerequisite": "statements/oeis-a383047.lean"}`
