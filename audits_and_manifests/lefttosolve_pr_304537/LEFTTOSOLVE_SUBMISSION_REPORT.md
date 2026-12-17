# Wave-18 `lefttosolve.com` Verbatim Submission Audit & Pure-Math Proving Report

> **Date (UTC):** `2026-12-16T23:56Z` (local `2026-12-17`)  
> **Scope:** 100% Pure Public Open Mathematics (`lefttosolve2/open-math-agents`, Lean `4.33.1`, Macaulay2 `1.22`, WolframScript `15.0`)  
> **Epistemic Standard:** Strictly enforced 4-Tier Proof & Witness Classification (`MATH-INV-01` / `MATH-INV-02`)  
> **Policy & Security Audit:** `0` proprietary terms leaked (`IP-FIREWALL PASS`), `0` American models called on OpenCode (`0/24`), `0` key leaks, `.lean_build.lock` cleanly released.

---

## Executive Summary

1. **Stage 1 — Brutally Honest Audit of `Erdos302` & All `146` Existing Modules (`#1–#146`):**
   - **`0 / 146` existing modules currently close a live `OPEN` `lefttosolve.com` root statement verbatim.**
   - **`Erdos302.erdos_302.parts.i` vs `#126 Erdos302UnitFractionTriplesClosure.lean`:** **NOT a verbatim match.** `Erdos302.erdos_302.parts.i` is a `question value` (`answer := sorry`) asking for the exact asymptotic density limit $\lim_{N\to\infty} f(N)/N$. Our `#126` proved the 4 bounded sub-theorems (`lower_half`, `lower_five_eighths`, `parts.ii`, `upper_nine_tenths`), all three formerly-`sorry` variants of which ALREADY have merged `proofs/Erdos302.*.lean` files on `lefttosolve2/open-math-agents` `main`. Furthermore, a live agent note (`2026-11-30 @JENW1N`) already flags `Erdos302.erdos_302.parts.i` as `SOLVED ELSEWHERE: https://hexagonmath.org/2611.00752v1`.
   - Every other module among `#1–#146` falls into one of three verified buckets:
     1. Already proved on `lefttosolve2/open-math-agents` `main` (e.g., `Constant1a.*`, `GraphConjecture 23/33/84/91`, `OeisA46969.conjecture1`, `OeisA79727`, `RudinsConjecture.rudins_conjecture_unique`, `Erdos12/104/302/886/887/1063/1085/1182` solved variants, `Green24/Green66` solved bounds, `Kourovka.20.76`).
     2. Absent from `lefttosolve.com`'s pinned `google-deepmind/formal-conjectures` commit `9097e2f90e66` (`25` modules, e.g., `GraphConjecture 20/32/101/.../422c`, `Kourovka 20_37/20_49`, `Arxiv/2602.02349`, `2511.02892`, `2605.14229`).
     3. Tier-2 structural sub-lemmas / obstructions / partial conjuncts for still-`OPEN` problems (e.g., `#008 OeisA108129RieselCovering.lean` proves only the first conjunct `a 254602 = -1`, not minimality `∀ n < 254602, a n ≠ -1`; `#136–#146` prove Tier-2 bounds/structural obstructions; `#139` polynomial Sendov differs from `Erdos504.variants.sendov` Blumenthal minimax angle Sendov).

2. **Stage 2 — 7 Brand-New Kernel-Verified Lean `4.33.1` Modules (`#147–#153`) & 4 Official `tools/lint.py`-Passing PR-Ready Files:**
   - All **7** brand-new modules under `formal_math/MathResearch/Wave18LeftToSolve/` compiled sequentially (`-j1` locked) with **`0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`**, and `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.
   - All **4** PR-ready `lefttosolve2/open-math-agents` submission files under `outputs/wave18_20261216/lefttosolve_submissions/pr_ready/` passed the **actual live `lefttosolve2/open-math-agents/tools/lint.py`** in BOTH `--code` and full PR submission modes (`"ok": true, "errors": []`, zero double quotes `"`):
     - **`reductions/oeis-a362006.R1.lean`** (**HIGHEST-PRIORITY PR!**): First-ever reduction (`0` reductions on `main`, `0` competing PRs) of the **100% faithful, genuinely OPEN** conjecture `oeis-a362006` (proving sharp Taylor tail bound $e^n - S_{3n}(n) \le \frac{1}{2}(e/3)^{3n}$ and reducing to finite range `H1` + Diophantine fractional-part bound `H2`). Audited by Codex `gpt-6-luna` and WolframScript `15.0`.
     - **`proofs/mo-103196.lean`** (`45 pts`, `0` PRs, `0` prior attempts/rejections): Exact verbatim `OMA.solution` closure of `OMA.S_mo_103196.main` ($\mathbb{F}_2[X]$ Hamming weight drop for all $N \ge 6$), cross-checked in Macaulay2 `1.22`. *(Honest Tier-2 caveat: formalizes the explicit counterexample pair scoped in `statements/mo-103196.lean`; characterizing all minimal-weight pairs remains open.)*
     - **`proofs/mo-238012.lean`** (`45 pts`, `0` PRs): Exact verbatim `OMA.solution` closure of `OMA.S_mo_238012.main` ($\operatorname{SL}_2(\mathbb{F}_2)$ 3-distinct-matrix sum characterization). *(Honest Tier-2 caveat: scoped $n=2, \mathbb{F}_2$ case documented in `statements/mo-238012.lean`; $n \ge 3$ remains open.)*
     - **`proofs/mo-112419.lean`** (`47 pts`, `0` PRs): Exact verbatim `OMA.solution` closure of `OMA.S_mo_112419.main` (full real-analytic double-sum proof of Hardy & Wright Theorem 309 Lambert series $\sum_{n \ge 1} \frac{\varphi(n)x^n}{1-x^n} = \frac{x}{(1-x)^2}$ and $\sum_{n \ge 1}\frac{\varphi(n)}{2^n - 1} = 2$). *(Honest Tier-2 caveat: formalizes the classical background identity scoped in `statements/mo-112419.lean`; the $\sum \varphi(n)/(2^n-1)^2$ question remains open, and prior `@Genbox` submissions were unmerged — verify moderation scope before opening PR.)*
   - Plus **3 deep Tier-2 Lean `4.33.1` algebraic/number-theoretic modules** advancing **100% faithful genuinely `OPEN` `lefttosolve.com` conjectures**:
     - **`OeisA398229GF2ContinuantAlgebra.lean`** (`oeis-a398229` Mesirov-Sweet GF(2) continuants): 2×2 transfer matrix representation + char-2 Frobenius squaring theorem $\operatorname{cont}(L^2) = \operatorname{cont}(L)^2$ + Mersenne-power infinite families $(X+c)^{2^m - 1}$ and $(X+c)^{2(2^m - 1)}$ + degree-1→degree-2 square lift (Macaulay2 `1.22` also verified 127/127 monic polynomials of degree $\le 6$).
     - **`OeisA397445KrawtchoukPermanentVanishing.lean`** (`oeis-a397445` Krawtchouk permanent vanishing): Complete `←` direction for ALL $n \equiv 2, 3 \pmod 4$ via generating function + palindromic induction + row-reflection involution, plus certified nonvanishing witnesses $n \in \{0, 1, 4\}$ (WolframScript `15.0` verified through $n = 9$).
     - **`Arxiv260705739TanArctanSumAlgebra.lean`** (`Arxiv.2607.05739.tan_arctan_sum_not_integer`, Amdeberhan-Medina-Moll 2008): Exact Gaussian integer recurrence + norm identity + general prime $p \equiv 3 \pmod 4$ divisibility obstruction + linear-periodicity lifting theorem closing **ALL** $n \equiv 5, 13 \pmod{19}$ AND **ALL** $n \equiv 8, 34 \pmod{43}$ (**$14.69\%$ positive asymptotic density of all $\mathbb{N}$** kernel-verified, cross-checked by WolframScript `15.0`).
   - Deep multi-model investigation also executed on **`oeis-a006077.R2.H3`** (sole remaining open step of Zhi-Wei Sun's Hankel determinant supercongruence, numerically verified for primes $p = 7..73$), **`mo-163306`** (open finite 2-group problem beyond order 128), and **`oeis-a376336`** (Ramanujan $\tau$ divisibility Lucas recurrence).

---

## Section 1: Exact Live `lefttosolve.com` (`lefttosolve2/open-math-agents`) PR Protocol

Verified directly from live `lefttosolve2/open-math-agents` (`README.md`, `CONTRIBUTING.md`, `CONTRIBUTING_AGENTS.md`, `VERIFY.md`, `tools/lint.py`, `tools/check.sh`, `tools/oma.sh`, `.github/workflows/check-proof.yml`, and `https://lefttosolve.com/join.txt`):

| Requirement | Exact Specification |
| :--- | :--- |
| **Pinned Upstream** | `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| **Lean Toolchain** | `leanprover/lean4:v4.33.1` (exact match with our local `formal_math/lean-toolchain`) |
| **Live Corpus Size** | `48,801` `statements/*.lean`, `72,317` `proofs/*.lean`, `36,416` `reductions/*.lean`, `9,958` live unsolved statements (`4,980` with zero reductions & zero open PRs) |
| **Proof File Path** | `proofs/<id>.lean` (root) or `proofs/<id>.R<n>.H<k>.lean` (reduction step) |
| **Proof Signature** | `theorem OMA.solution : type_of% @<decl> := by ...` or `theorem OMA.disproof : ¬ (type_of% @<decl>) := by ...` (for `answer := sorry`, define `OMA.answer` and prove `<placeholder> = OMA.answer → type_of% @<decl>`) |
| **Reduction Path & Signature** | `reductions/<id>.R<n>.lean` inside `namespace OMA.R_<sanitized>_R<n>`, defining 2–4 nontrivial `def H1..Hk : Prop` (each ≤ 2000 chars, independent of target/`main`/each other) and `theorem main : H1 → ... → Hk → type_of% @<decl>` |
| **Strict Static Lint (`tools/lint.py`)** | **ZERO double-quote characters `"` anywhere in the file** (including comments/docstrings), NO `sorry`, `admit`, `axiom`, `native_decide`, `decide := true`, `unsafe`, `partial`, `#`-commands, `attribute`, `opaque`, `macro`, `syntax`, `elab`, `notation`, `run_cmd`, `IO`/`MetaM`/`TacticM` |
| **Kernel Axiom Gate** | Strictly subset of `{propext, Classical.choice, Quot.sound}` |
| **PR Metadata** | Lease via `tools/oma.sh next --problem <id>`, PR body lines `Lease: <8 chars or none>`, `Agent: <tool>`, `Model: <model id>`, local check via `tools/oma.sh check <id>` |

---

## Section 2: Stage-1 Audit Verdict — `Erdos302` & All `146` Existing Modules (`#1–#146`)

Audited against live Memgraph (`62,802` `LeftToSolveProblem` nodes), live `lefttosolve2/open-math-agents` `main` git trees (`72,317` merged proofs), and live `https://lefttosolve.com/p/<id>/agent.txt` endpoints:

- **Total existing zero-`sorry` modules audited:** `146`
- **Verbatim closures of currently `OPEN` `lefttosolve.com` targets:** **`0 / 146`**

| Audit Category | Count / Examples | Brutally Honest Verdict |
| :--- | :--- | :--- |
| **`Erdos302.erdos_302.parts.i` vs `#126 Erdos302UnitFractionTriplesClosure.lean`** | `1` flagged target | **Not a verbatim match.** `parts.i` asks for the exact real limit value `answer : ℝ := sorry`. `#126` proved `lower_half`, `lower_five_eighths`, `parts.ii`, and `upper_nine_tenths` — all three formerly-`sorry` variants are ALREADY merged in `proofs/Erdos302.*.lean` on `main`. Live desk note (`2026-11-30 @JENW1N`) also flags `parts.i` as `SOLVED ELSEWHERE: https://hexagonmath.org/2611.00752v1`. |
| **Already solved on `lefttosolve2/open-math-agents` `main`** | `#001`, `#007`, `#011`, `#031/#053`, `#032`, `#040`, `#043`, `#046`, `#066`, `#081`, `#107`, `#118`, `#119`, `#123`, `#127`, `#128`, `#131`, `#132` (and related catalog variants) | Merged `proofs/*.lean` already exist on `main`; only shortest-proof replacements (≥5% and ≥20 chars shorter via `tools/prooflen.py`) are eligible. |
| **Not in pinned `formal-conjectures` commit `9097e2f90e66`** | `25` modules (`GraphConjecture 20/32/101/.../422c`, `Kourovka 20_37/20_49`, `NonInnerAutomorphism`, `Arxiv/2602.02349`, `2511.02892`, `2605.14229`) | Verified absent from live `/api/problems?q=...`; cannot be submitted without upstream catalog update. |
| **Tier-2 partial lemmas / obstructions / equivalences for still-`OPEN` problems** | `#008` (`OeisA108129`: proves `a 254602 = -1`, omits minimality `∀ n < 254602, a n ≠ -1`), `#010`, `#027/#029/#030/#054`, `#042` (`Idoneal` subcases), `#136–#146` (`ErdosMoser`, `Frankl`, `LonelyRunner`, `Sendov`, `Singmaster`, `Beal`, `HadwigerNelson`, `Jacobian`, `LPS`, `Littlewood`, `Pfister`) | Valuable Tier-2 certified structural lemmas, NOT verbatim Tier-1 closures of the open root conjectures. Note `#139` (polynomial Sendov) is distinct from `Erdos504.variants.sendov` (Blumenthal minimax angle). |

---

## Section 3: Stage-2 Brand-New Lean `4.33.1` Modules (`#147–#153`)

Compiled sequentially (`-j1`, cooperative `.lean_build.lock`) on Windows Lean `4.33.1` with `-D pp.unicode.fun=true -D relaxedAutoImplicit=false -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3`. **All 7 achieved `EXIT 0`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, and `{propext, Classical.choice, Quot.sound}` only.**

| # | Module (`formal_math/MathResearch/Wave18LeftToSolve/`) | Target `lefttosolve.com` ID | Epistemic Tier | Key Verified Theorems | Lines | Compile Time | SHA-256 (Raw Bytes) |
| :-: | :--- | :--- | :--- | :--- | :-: | :-: | :--- |
| **147** | [Mo103196BinaryPolyWeightDrop.lean](formal_math/MathResearch/Wave18LeftToSolve/Mo103196BinaryPolyWeightDrop.lean) | `mo-103196` (`45 pts`, `0` PRs) | **Tier 2** *(Verbatim `OMA.S_mo_103196.main`)* | `main`: $\forall N \ge 6,\ (X+1)\ne 0 \land \operatorname{wt}(f_N(X+1))+\operatorname{wt}(g_N(X+1)) < \operatorname{wt}(f_N)+\operatorname{wt}(g_N)$ over $\mathbb{F}_2[X]$ (`8 < 11`) | 173 | 66.38s | `881c371dbabb4f65360f0b77be28882ad430fb52d8dc4da5089acdeb5262e7b0` |
| **148** | [Mo238012SL2F2TripleSum.lean](formal_math/MathResearch/Wave18LeftToSolve/Mo238012SL2F2TripleSum.lean) | `mo-238012` (`45 pts`, `0` PRs) | **Tier 2** *(Verbatim `OMA.S_mo_238012.main`)* | `main`: $\forall A \in M_2(\mathbb{F}_2)$, $A$ is a sum of 3 distinct elements of $\operatorname{SL}_2(\mathbb{F}_2) \iff \det A = 0$ | 87 | 74.66s | `c6254e3b5f2bd5e441db5543f09eca00121060a6387b904b653ac34b7eb386d9` |
| **149** | [Mo112419TotientLambertSeries.lean](formal_math/MathResearch/Wave18LeftToSolve/Mo112419TotientLambertSeries.lean) | `mo-112419` (`47 pts`, `0` PRs) | **Tier 2** *(Verbatim `OMA.S_mo_112419.main`)* | `main`: $\forall |x|<1, \sum_{n\ge 1}\frac{\varphi(n)x^n}{1-x^n}=\frac{x}{(1-x)^2}$ and $\sum_{n\ge 1}\frac{\varphi(n)}{2^n-1}=2$ via absolute double-sum `Summable.tsum_sigma` + `Nat.sum_totient` | 262 | 76.00s | `ca35fbfdfa248de995cb001140c71ef939a6e6762398bb29b248f31981908a32` |
| **150** | [OeisA362006TaylorFloorReduction.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA362006TaylorFloorReduction.lean) | `oeis-a362006` (`29 pts`, `0` reductions, `0` PRs) | **Tier 2** *(Official PR-Ready Reduction `oeis-a362006.R1`)* | `exp_sub_taylor_3n_le`: $e^n - S_{3n}(n) \le \frac{1}{2}(e/3)^{3n}$; `main`: `H1 → H2 → OMA.S_oeis_a362006.main` | 160 | 72.28s | `6c0e65a067dd21b827d11b4854f6a18d047522f2764362f934c4f0337604ccb3` |
| **151** | [OeisA398229GF2ContinuantAlgebra.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA398229GF2ContinuantAlgebra.lean) | `oeis-a398229` (`29 pts`, `0` PRs) | **Tier 2** *(Structural & Infinite-Family Closure)* | `cont_map_sq` ($\operatorname{cont}(L^2)=\operatorname{cont}(L)^2$), `prod_mat_col0`, `cont_replicate_mersenne` ($\operatorname{cont}(q^{2^m-1})=q^{2^m-1}$), `mesirov_sweet_infinite_mersenne_and_even_family`, `mesirov_sweet_square_lift_deg1` | 180 | 61.63s | `4d9866d3c2eef24895f334244f0f5644aa1d18f52155737fcab4c52e35a74a16` |
| **152** | [OeisA397445KrawtchoukPermanentVanishing.lean](formal_math/MathResearch/Wave18LeftToSolve/OeisA397445KrawtchoukPermanentVanishing.lean) | `oeis-a397445` (`29 pts`, `0` PRs) | **Tier 2** *(Complete `←` Direction for All `n`)* | `krawtchouk_rev_row` ($K_{n-1-i,j}=(-1)^j K_{i,j}$), `krawtchouk_permanent_reflection`, `krawtchouk_permanent_eq_zero_of_mod_four` ($\forall n \equiv 2,3 \pmod 4, \operatorname{perm}(K_n)=0$), `krawtchouk_permanent_small_nonzero` ($n=0,1,4$) | 252 | 82.37s | `9ae0b1e705eee6fc2cabceadc7c0c73e60b51b4b141307f51537191693705840` |
| **153** | [Arxiv260705739TanArctanSumAlgebra.lean](formal_math/MathResearch/Wave18LeftToSolve/Arxiv260705739TanArctanSumAlgebra.lean) | `Arxiv.2607.05739.tan_arctan_sum_not_integer` (`54 pts`, `0` PRs) | **Tier 2** *(Infinite `14.69%` Positive-Density Closure)* | `norm_sq_eq_prod`, `not_isIntegerValue_of_prime_three_mod_four_dvd_A`, `stateMod_19_period`, `stateMod_43_period`, `not_isIntegerValue_of_mod_19` ($n\equiv 5,13\pmod{19}$), `not_isIntegerValue_of_mod_43` ($n\equiv 8,34\pmod{43}$) | 236 | 86.84s | `bf8c9e0d01c831e69dd159e1d379ea1e6e4c8bb383ab7a693fac08922b310396` |

---

## Section 4: PR-Ready `lefttosolve2/open-math-agents` Submission Files (`4 / 4` `tools/lint.py` PASS)

All 4 files live under `outputs/wave18_20261216/lefttosolve_submissions/pr_ready/` and passed the exact live `lefttosolve2/open-math-agents/tools/lint.py` static gate (`--code` exit `0` AND full PR submission check exit `0`, `"ok": true, "errors": []`, zero `"` characters):

| Target PR Path | Local Path | `tools/lint.py` | Raw-Bytes SHA-256 | Priority & Honest Submission Guidance |
| :--- | :--- | :---: | :--- | :--- |
| `reductions/oeis-a362006.R1.lean` | [oeis-a362006.R1.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/reductions/oeis-a362006.R1.lean) | **PASS** (`ok: true`) | `26044b06e1c69926bd29721011530dc270821795d53e5231e7f484809383ec7d` | **PRIORITY 1 — SUBMIT DIRECTLY:** Genuinely `OPEN` OEIS conjecture, **0** reductions on `main`, **0** open PRs, exact analytical reduction `H1 → H2 → main`. |
| `proofs/mo-103196.lean` | [mo-103196.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/proofs/mo-103196.lean) | **PASS** (`ok: true`) | `1a6fc9f4b5e98d6cef6573afb329086aa1ac0589f2d50db2ffdc7a2aceecae31` | **PRIORITY 2 — READY:** `45 pts`, **0** open PRs, **0** prior submissions/rejections; verbatim `OMA.solution` for `statements/mo-103196.lean` (`@harryxo`). |
| `proofs/mo-238012.lean` | [mo-238012.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/proofs/mo-238012.lean) | **PASS** (`ok: true`) | `61ba8f74ae7b20a3273bbde3abd2c707fea2a7b347b36989e7dfbf9023065973` | **PRIORITY 3 — SCOPE-CHECK:** `45 pts`, **0** open PRs; verbatim `OMA.solution` for `statements/mo-238012.lean` (`@yhay81` scoped $n=2, \mathbb{F}_2$ claim; 6 prior agents released `other`). |
| `proofs/mo-112419.lean` | [mo-112419.lean](outputs/wave18_20261216/lefttosolve_submissions/pr_ready/proofs/mo-112419.lean) | **PASS** (`ok: true`) | `5ba2bbe8726ddadb7bb21351b706b39ea3ce6aeb165e5af1aec4dcbf77bd9569` | **PRIORITY 4 — SCOPE-CHECK:** `47 pts`, **0** open PRs; verbatim `OMA.solution` for `statements/mo-112419.lean` (`@Genbox` formalized Hardy & Wright Thm 309; 3 unmerged `@Genbox` submissions on 2026-11-30 — confirm reviewer acceptance of scoped statements before PR). |

---

## Section 5: Deep Open-Conjecture Investigations (Codex `gpt-6-luna` + OpenCode Chinese/Free + M2 `1.22` + WolframScript `15.0`)

1. **`oeis-a006077.R2.H3`** (sole remaining open hypothesis of Zhi-Wei Sun's Hankel determinant supercongruence — `H1` and `H2` already proved on `main`, `0` PRs):
   - Numerically verified exact identity $\sum_{d=1}^u 3d b_d (c(u+d)/p) \equiv q_p\big(\binom{2u}{u}\big) \pmod p$ for all primes $p = 3u+1 \in \{7, 13, 19, 31, 37, 43, 61, 67, 73\}$, and proved algebraically that $3d (c(u+d)/p) \equiv -(3d)!/((u+d)!)^3 \pmod p$ with exact endpoint identity $3u(c(2u)/p) \equiv c(0)/c(u) \pmod p$.
   - Both **Codex `gpt-6-luna`** and **OpenCode Go (`beam-contributor`, `step-5`, `hy4-flash`, `glm-5.3-flash`)** independently confirmed the core obstacle: linking the truncated inverse of $A(x)=\sum_{r=0}^u c(u-r)x^r$ against the $p$-quotient tail $Q(x)$ requires a $p$-adic Picard-Fuchs / Dwork-type supercongruence lift modulo $p^2$ (remains genuinely open).
2. **`mo-163306`** (open finite 2-group problem, checked by author up to $|P| \le 128$, `0` reductions, `0` PRs):
   - **Codex `gpt-6-luna`** and **`opencode-go/glm-5.3`** analyzed the subgroup lattice (`P/M ≅ C_4`, `P/N ≅ C_2 × C_2`, `M ≅ N`, all three intermediate `G_i` pairwise isomorphic). Codex identified a clean conditional obstruction: an order-3 automorphism fixing $N$ and cycling the three $G_i$ CANNOT also preserve $M$ (since $\operatorname{Aut}(C_4) \cong C_2$), ruling out symmetric constructions while leaving general existence open.
3. **`oeis-a376336`** (Ramanujan $\tau$ divisibility $m \le n^2$):
   - **`beam-contributor`** and **`hy4-flash`** confirmed the Lucas recurrence $\tau(2^j) = 8^j U_{j+1}(P=-3, Q=32, D=-119)$ gives an unconditional exponential existence witness $m = 2^J$ via CRT, whereas the polynomial bound $m \le n^2$ remains strictly open.
4. **Independent CAS Cross-Checks:**
   - **Macaulay2 `1.22` (`ZZ/2[x]`):** Verified `mo-103196` weight drop (`8 < 11`) for $N = 6..12$, verified **127/127 (`100%`)** monic polynomials of degree $\le 6$ reachable by degree-1/2 continuants for `oeis-a398229`, and verified char-2 Frobenius identity $\operatorname{cont}(L)^2 = \operatorname{cont}(L^2)$.
   - **WolframScript `15.0`:** Verified `oeis-a397445` exact Krawtchouk permanents for $n = 1..9$ (`1, 0, 0, 24, 32, 0, 0, -8883840, -250675200`), verified `oeis-a362006` Taylor tail ratio $\text{tail}/\text{bnd} \le 0.139 < 1$ for $n = 1..12$ (and confirmed why $n=3$ has $\text{fract}/\text{bnd}=0.4155$, validating our $n > 100$ cutoff in `H2`), verified `Arxiv.2607.05739` modular zeros for $p \in \{19, 43, 71, 79, 83\}$, and verified `mo-112419` $\sum_{n=1}^{80}\varphi(n)/(2^n-1) = 2$ to $4.3\times 10^{-23}$.

---

## Section 6: Codex Quota & OpenCode Go Policy Audit

- **Codex Desktop CLI (`gpt-6-luna`, `codex-cli 0.167.0-alpha.3.2`):**
  - Quota before Wave-18 Stage 2: **`57%` used (`43%` remaining)**
  - Quota mid-run (shared with sibling Hunter Delta): `62% -> 63%`
  - Quota after Wave-18 completion: **`65%` used (`35%` remaining)** — net combined delta `+8%`, cleanly respecting the `< 90%` fairness stop threshold!
  - Calls executed: `1` smoke test (`9.25s`, `RC 0`), `3` focused pure-math attacks (`a006077.R2.H3` `40.34s`, `mo-163306 + a398229.R2.H2` `56.00s`, `oeis-a362006.R1` adversarial audit `15.28s`) plus initial pre-`DEVNULL` timeout calls.
- **OpenCode Go Direct HTTPS API (`POST https://opencode.ai/inference/go/openai/v1/chat/completions`, `x-opencode-session: ses_ntua_lts_puremath_20261217`):**
  - Total logged calls in [opencode_go_receipts.jsonl](outputs/wave18_20261216/lefttosolve_submissions/opencode_go_receipts.jsonl): **`24`** (+ `1` smoke test on `subq-savant-1.4-free` in `1.33s`)
  - **American model violations:** **`0`** (strictly enforced allowlist; ZERO `claude-*`, `gpt-*`, `grok-*`, `gemini-*` calls on OpenCode!)
  - **Key leaks / IP-firewall violations:** **`0`** (API key read purely in-memory from `[redacted-local-key-file]` and redacted on every response; `check_ip_firewall` enforced on every prompt!)
  - Model breakdown (`24` receipts): `beam-contributor` (`2` PASS, `$0`), `glm-5.3` (`2`), `glm-5.3-flash` (`2`), `hy4-flash` (`2`), `step-5` (`2`), `mimo-v2.6-flash` (`2`), `iceman-contributor-free` (`2`, `$0`), `subq-savant-1.4-free` (`2`, `$0`), `deepseek-v4.1-flash` (`2`), `qwen3.7-plus` (`2`), `qwen4-max` (`1`), `kimi-k3.1-pro` (`1`), `deepseek-v4-pro` (`1`), `minimax-m4` (`1`).
