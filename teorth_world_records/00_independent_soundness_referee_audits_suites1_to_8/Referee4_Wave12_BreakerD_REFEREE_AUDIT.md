# Wave-12 Independent Adversarial Mathematical Soundness Audit — Breaker D (`C_{93a}`, `C_{97a}`, `C_{51a}`)

**Date:** 2026-12-13  
**Referee:** Wave-12 Independent Adversarial Mathematical Soundness Referee D  
**Audited Directory (read-only, zero mutations verified):** [`outputs/wave12_20261213/teorth_analytic_breaker_d/`](outputs/wave12_20261213/teorth_analytic_breaker_d/)  
**Machine-Readable Audit Receipt:** [`audit_receipt.json`](outputs/wave12_20261213/breaker_d_soundness_audit/audit_receipt.json)  
**Clean-Room Methodology:** Zero shared code with Breaker D. All clean-room verifiers were designed from first principles against canonical definitions in `corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/{93a,97a,51a}.md` and compiled/executed *prior* to inspecting Breaker D's verification scripts.

---

## 1. Executive Referee Verdicts

| Constant | Direction | Claimed Exact Rational Bound | Live Dec 12, 2026 SOTA | Independent Clean-Room Margin | Clean-Room Verifier Engines | Negative Controls Rejected | Final Referee Verdict |
| :--- | :---: | :--- | :--- | :---: | :--- | :---: | :---: |
| **`C_{93a}`** ($A_+(1)^2$) | **UB** | `303464231402064859 / 10^18` (`0.303464231402064859`) | `60695981701005691 / 2e17` (`[Du2026-93a]`) | **`-3919275740899 / 2.5e17`** (`-1.567710e-5`, **2.5445×** gain below `[BCK2026]` vs `[Du2026-93a]`) | Python exact `Fraction` + `mpmath.iv` + WolframScript 15.0 `CountRoots` + C99 `libmpfr 4.2.1` (2048-bit prefix + 256-bit Order-5 6-jet Block-16 tree) | **4/4 REJECTED** | **`SOUND_VERIFIED`** (**Tier 2**) |
| **`C_{97a}`** ($1/\mathcal{C}^+(4)$) | **LB** | `10^10 / 11750175499` ($\mathcal{C}^+(4) \le 1.1750175499$) | `10^10 / 11750175505` (`[Du2026-97a]`) | **`+12000000000 / 27613324865560190399`** (`+4.345728e-10`; $\Delta\mathcal{C}^+(4) = -6\times 10^{-10}$) | Python exact `Fraction` + 80-dps `mpmath.iv` + 21-digit Parseval check + Primal controls + C99 `libmpfr 4.2.1` (320-bit synthetic-division Order-12 Taylor-Model) | **3/3 C99 + Admissibility REJECTED** | **`SOUND_VERIFIED`** (**Tier 2**) |
| **`C_{51a}`** (Erdős #513) | **LB** | `2925394098372567965912019 / 5e24` (`0.5850788196745135931824038`) | `0.5850788196744` (`[R2026b]`, actual fn $\le 0.58507881967451347703$) | **`+567965912019 / 5e24`** (`+1.135932e-13`) vs table; **`+1.161540e-16`** strictly above `[R2026b]`'s actual function | Python 120-dps `mpmath.iv` direct trigonometric angle $\theta \in [0, 79/50] \supset [0, \pi/2]$ (Order-2 + concave peak bound, cross-checked $N=16$ & $N=20$) | **4/4 REJECTED** | **`SOUND_VERIFIED`** (**Tier 2**) |

**Overall Verdict:** **3/3 `SOUND_VERIFIED`**, **0 mathematical soundness defects**, **100% SHA-256 integrity**, **0 PII/email/Colab leaks**, **0 shared-code circularity**. (Three minor non-soundness editorial/metadata nits are logged transparently in Section 6.)

---

## 2. Clean-Room Audit of `C_{93a}` (1D Positive Sign Uncertainty Constant $A_+(1)^2$, UB)

- **Canonical Definition Checked:** [`93a.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/93a.md) & upstream `[BCK2026]` Lean 4 specification [`NextProof/Spec.lean`](outputs/wave12_20261213/teorth_analytic_breaker_d/scripts/bck2026/repo/NextProof/Spec.lean).
- **Clean-Room Verifiers Written & Executed:**
  - Stage 1 exact rational / Descartes / Parseval verifier: [`verify_93a_stage1_exact.py`](outputs/wave12_20261213/breaker_d_soundness_audit/verify_93a_stage1_exact.py) ([receipt](outputs/wave12_20261213/breaker_d_soundness_audit/c93a_stage1_receipt.json))
  - Independent symbolic tail verifier: [`verify_93a_tail_wl.wl`](outputs/wave12_20261213/breaker_d_soundness_audit/verify_93a_tail_wl.wl)
  - 2048-bit degree-640 Taylor-shifted prefix verifier: [`verify_93a_prefix.c`](outputs/wave12_20261213/breaker_d_soundness_audit/verify_93a_prefix.c)
  - 256-bit Block-16 Binary-Tree Order-5 (6-jet) main-region verifier: [`verify_93a_cleanroom.c`](outputs/wave12_20261213/breaker_d_soundness_audit/verify_93a_cleanroom.c)

### Hypothesis-by-Hypothesis Verification of 1D BCK Theorem
1. **Hash & Coefficient Provenance:** Verified `c93a_ub_K250_cert.json` (`f7a327e6...`) and pinned `[BCK2026]` `BCK-degree-16384.json` (`ae71adf6...`, matching `[BCK2026]` `README.md` and `93a.md`). All 8,193 combined coefficients $q_j = b_j + n_j / 2^{60}$ ($n_j = 0$ for $j \ge 250$) are exact dyadic rationals (`max_den = 2^76`).
2. **Real, Even, Continuous, Integrable, Self-Fourier:** $F(x) = Q(2\pi x^2) e^{-\pi x^2}$ lies in $\mathcal{S}(\mathbb{R}) \subset L^1(\mathbb{R})$, is real, even, smooth, and satisfies $\widehat{F} = F$ identically because every even generalized Laguerre-Gaussian mode $L_{2j}^{(-1/2)}(2\pi x^2) e^{-\pi x^2}$ has Fourier eigenvalue $(-i)^{4j} = +1$ under $\int f(x) e^{-2\pi i x \xi} dx$ (independently confirmed from Hermite eigenfunctions and `NextProof/ExteriorSeries.lean`). Hence $A(\widehat{F}) = A(F)$ and $\widehat{F}(0) = F(0)$.
3. **Origin Sign & Non-Zero Condition:** 150-dps `mpmath.iv` evaluation gives $P(0) = -9.61892459278679\times 10^{-6}$, $D(0) = +9.21899923251334\times 10^{-6}$, and $F(0) = \widehat{F}(0) = Q(0) = -3.99925360273451\times 10^{-7} < 0$, establishing $F(0), \widehat{F}(0) \le 0$ and $F \ne 0$.
4. **Exact Parseval + Cauchy–Schwarz Derivative Bounds:** Via exact 3-term multiplication by $t = 2\pi\xi^2$ on $L_n^{(-1/2)}$ in 100-dps `mpmath.iv`:
   - Linear-weight bound: $M_4 \le 1.6265054329\times 10^{10}$ (reproducing Breaker D's `1.626505433e+10` to all 10 significant digits!).
   - Tighter quadratic-weight bounds used in our clean-room Order-5 engine: $M_4 \le 1.2995520459\times 10^{10}$ and $M_6 = \sup |F^{(6)}(x)| \le 2.0200895980\times 10^{15}$ ($M_6/720 \le 2.805680\times 10^{12}$).
5. **Gapless Non-Negativity Across ALL $[t_1, \infty)$ ($t_1 = 953361 / 500000 = 1.906722$):**
   - **Piece 1 — Prefix $[t_1, 2]$:** Certified in 2048-bit MPFR via degree-640 power-series truncation (elementary Laguerre tail majorant $\le 3.267\times 10^{-149}$ on $[0, 2]$) with per-cell Taylor shifts: **37** exact dyadic leaves (`max_depth = 8`), `min_lb = 1.505163e-6 > 0`, exact `__uint128_t` measure conservation = 100% zero gaps.
   - **Piece 2 — Main Region $x \in [56/100, 1787/100]$ ($t \in [1.9704069, 2006.4529]$):**
     * Verified strict outward overlap with both Piece 1 ($2\pi(0.56)^2 \le 1.970407 < 2$) and Piece 3 ($2\pi(17.87)^2 \ge 2006.4529 > 2000$).
     * Cross-checked Piece 1 (1024-bit deg-640 monomial series) vs Piece 2 (256-bit Block-16 Binary-Tree 6-jet) at $x = 0.56$: exact intersection (`F(0.56) = 3.818714455444296e-2`, tree width `1.016e-53`; width at $x = 17.87$ is `4.165e-70`).
     * Certified $F(x) > 0$ across ALL of $[0.56, 17.87]$ using **5,249** exact dyadic Order-5 cells (`max_depth = 7`, `min_lb = 3.019981e-7 > 0` near $x = 1.002681$, exact `__uint128_t` measure conservation = 100% zero gaps, wall time `332.3s`).
   - **Piece 3 — Tail $[2000, \infty)$:**
     * Base $P(t) \ge 0$ for all $t \ge 1.906884279970892581$ by `[BCK2026]` Lean 4 `NextProof.projected_rational_upper` (with independent monic Laguerre exterior dominance re-verified for $t \ge 65536$).
     * Perturbation $D(t) > 0$ for all $t \ge 2000$: our exact rational Taylor shift $D(2000 + u) = \sum_{m=0}^{498} c_m u^m$ has **all 499 exact rational coefficients strictly positive** (`D(2000) = 3.81159858236936e+428 > 0`, minimum shifted coefficient `2.3489e-1133 > 0`, 0 Descartes sign changes), independently confirmed by WolframScript 15.0 `CountRoots[D, {t, 2000, Infinity}] == 0` and `AllShifted2000Pos == True`.
6. **Exact Rational Bound:** 150-dps `mpmath.iv` proves $t_1 / (2\pi) \in [0.3034642314020648584079, 0.3034642314020648584080] < 303464231402064859 / 10^{18}$.
7. **Adversarial Negative Controls (4/4 REJECTED):**
   - `NC1` (prefix shifted left to $t_1 - 2\times 10^{-6} = 1.906720$): **REJECTED** (`Q(1.906720) <= -1.120380e-5 < 0`).
   - `NC2` (unperturbed `[BCK2026]` $P$ at $t_1 = 1.906722$): **REJECTED** (`P(1.906722) <= -8.509448e-3 < 0`).
   - `NC3` (main region shifted inward to $x_{\text{lo}} = 0.55$): **REJECTED** (`F(0.550220) <= -1.016585e-1 < 0`).
   - `NC4` (perturbing coefficient $q_0$ by $-10^{-4}$): **REJECTED** (`F(0.575376) <= -1.929636e-5 < 0`).

**Verdict for `C_{93a}`:** **`SOUND_VERIFIED`**

---

## 3. Clean-Room Audit of `C_{97a}` (Reciprocal Fourier Extremal Constant $1/\mathcal{C}^+(4)$, Dual LB)

- **Canonical Definition Checked:** [`97a.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/97a.md) (`[CMS2019]`, `[BR2026]`, `[Lin2026]`, `[Abd2026b]`, `[Du2026-97a]`).
- **Clean-Room Verifiers Written & Executed:**
  - Stage 1 exact rational admissibility, elementary tail proof, global $M_{12}$, Parseval identity cross-check, and primal control verifier: [`verify_97a_prep_and_primal.py`](outputs/wave12_20261213/breaker_d_soundness_audit/verify_97a_prep_and_primal.py) ([receipt](outputs/wave12_20261213/breaker_d_soundness_audit/c97a_stage1_receipt.json))
  - Stage 2 standalone 320-bit C99 `libmpfr 4.2.1` synthetic-division Order-12 Taylor-Model prover on $[0, 72]$: [`verify_97a_cleanroom.c`](outputs/wave12_20261213/breaker_d_soundness_audit/verify_97a_cleanroom.c)

### Verification Summary
1. **Dual Lemma & Exact Rational Admissibility:** Independently re-derived the $L^1 + L^2$ dual inequality via Gaussian mollification $G_\delta = G * \gamma_\delta$, Fubini + Plancherel, and $0 \le 1 - \psi(t) \le 4$ a.e. on $|t| > 1$ (discontinuous split knots on $[1, T]$ are fully admissible since $\psi_1 \in L^1([-T, T])$ is bounded measurable). Verified in exact Python `Fraction` arithmetic on raw `c97a_lb_cert.json` (`sha256 = 9463ba27...`):
   - `1,060` knots strictly increasing from `1` to `T = 20` (`M = 1,059` segments, `30` split knots, all `left_idx`/`right_idx`/`split_mask` consistent).
   - Every single rational height $p_i \in [-3, 1]$ exactly (`min = -2.99999999999`, `max = 0.99999999975`), hence $-3 \le \psi(t) \le 1$ on all of $(1, 20)$.
   - All `18` sine-tail jumps strictly sorted in $(0, 72)$ (`max y_k = 4.801739122`), and $\sum_{k=1}^{18} |a_k| = 33.58530379446 < 20\pi = 62.8318530717959$, strictly proving $|\psi(t)| < 1$ (hence $\psi(t) \in [-3, 1]$) for all $|t| > 20$ and $\psi_2 \in L^2(\mathbb{R})$.
2. **End-to-End Parseval Cross-Check (`raw psi` vs `closed-form h`):**
   - Gaussian $c = 100$ (probes both compact split-knot $\psi_1$ and sine-tail $\psi_2$ on $t > 20$): `LHS = 0.1175017549593130433737`, `RHS = 0.1175017549593130433748`, `|LHS - RHS| = 1.08e-21` (**21-digit match**).
   - Gaussian $c = 2$ (spans 6 jump discontinuities $y_1, \dots, y_6$ in $h(x)$): `LHS = 0.7997691140434194`, `RHS = 0.7997691140434196`, `|LHS - RHS| = 1.38e-16` (**16-digit match**).
3. **Independent Elementary Tail Proof ($x \ge 72$):** Using 1-step IBP on $\int_A^B \frac{\sin s}{s} ds$ ($\le 2/A$) and exact $\sum |\Delta_j| = 70.9659$, $\sum |\kappa_j| = 38357.2947$:
   $$|h(x)| \le 0.6885844671 + 0.0024651936 = 0.6910496607 < 1.1750175499 \quad (\forall x \ge 72).$$
4. **Gapless 320-bit C99 `libmpfr` Proof on $[0, 72] \setminus \{y_1, \dots, y_{18}\}$:**
   - Independent global derivative bound $M_{12} \le 4.0762497940\times 10^{25}$ (matching Breaker D's `4.076250e+25`).
   - Exact synthetic power-series division + independent outward-interval $\operatorname{Si}(u)$ (Taylor for $|u| \le 180$, integral-remainder asymptotic series for $|u| > 180$) certified ALL 19 jump-free macro-intervals across $[0, 72]$ in **2,784** exact dyadic cells (`max_depth = 12`, exact `__uint128_t` measure conservation = 100% zero gaps, wall time `58.7s`).
   - Worst enclosure UB at target `B = 11750175499 / 10^10`: **`1.175017549795832 < 1.1750175499`** (and an additional test at tightened `B = 11750175497 / 10^10` also passed with `worst_ub = 1.1750175496887`, confirming extra certified margin!).
5. **Adversarial Primal Control & Negative Controls:**
   - Feasible primal controls: zero-positive-tail Gaussian-polynomial witnesses $Q(G_1) = 0.964799 \le B$, $Q(G_2) = 1.010584 \le B$, and published 50-digit `[Abd2026c]` witness $1.175017548189162 < B$ (gap `1.711e-9`).
   - `NC1` (tightened $B = 11750175496 / 10^{10}$, strictly below $h(0) = 1.1750175496267$): **REJECTED** (`|h(0.010358)|_lo = 1.1750175496121 > B`).
   - `NC2` (perturb knot jump $\Delta_0$ by $+10^{-6}$): **REJECTED** (`|h(2.042470)|_lo = 1.1750175684028 > B`).
   - `NC3` (perturb split knot jump $\Delta_{16}$ by $-10^{-6}$): **REJECTED** (`|h(2.042470)|_lo = 1.1750175565351 > B`).

**Verdict for `C_{97a}`:** **`SOUND_VERIFIED`**

---

## 4. Clean-Room Audit of `C_{51a}` (Erdős Maximum-Term Constant / Erdős #513, LB)

- **Canonical Definition Checked:** [`51a.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/51a.md) (`[CH1964]`, `[HT2026]` Theorem 2.8, `[R2026b]`, `[Can2026d]`).
- **Clean-Room Verifier Written & Executed:** [`verify_51a_cleanroom.py`](outputs/wave12_20261213/breaker_d_soundness_audit/verify_51a_cleanroom.py) ([receipt](outputs/wave12_20261213/breaker_d_soundness_audit/c51a_cleanroom_receipt.json))

### Verification Summary
1. **`[HT2026]` Theorem 2.8 Hypotheses Checked from First Principles:** Verified via bilateral Laurent scaling identity $k(Kz/\varepsilon) = z\,k(z)$ and Hadamard three-circles log-convexity on $1 \le |z| \le K$ (where $\mu(r, k) \equiv 1$ and $M(K, k) = M(1, k)$) that $\beta(f_{K,\varepsilon}) = 1 / \max_{\theta \in [0, \pi/2]} |P(\theta)|$ holds unconditionally for every $K > 1$ and $\alpha \in \mathbb{R}$. Here $K = 17840927211168413477696287 / 5\times 10^{24} \approx 3.5681854422 > 1$ and $\alpha = 39615431118102280804564879 / 10^{25} \approx 3.9615431118$.
2. **Exact Truncation Tail & 120-dps Gapless Direct Trigonometric Proof:**
   - Exact tail at $N_{\text{trunc}} = 16$: $2 K^{-153} / (1 - K^{-18}) \le 5.9782654107805856912\times 10^{-85}$ (exact match to certificate; cross-checked at $N = 20$ with identical 45-digit bound).
   - Gapless exact rational partition of $[0, 79/50] = [0, 1.58] \supset [0, \pi/2]$ using 120-dps `mpmath.iv` 2nd-order Taylor + concave quadratic peak bound + global $M_3 \le 255.7332$: **131** exact cells (`max_depth = 23`, 3.90s), certifying:
     $$\max_{\theta \in \mathbb{R}} |P(\theta)| \le 1.70917142506767219121106947907164042132870951,$$
     $$C_{51a} \ge \beta(f_{K, \alpha}) \ge 0.585078819674513593182403851974949933326085955 > \frac{2925394098372567965912019}{5\times 10^{24}}$$
     (strict margin over claimed exact rational LB: `+5.1975e-26`).
3. **Strict Beat Over BOTH `[R2026b]` Table & `[R2026b]` Actual Specified Function:**
   - Evaluating `[R2026b]`'s exact parameters ($K_{\text{old}} = 3.5681854310698435$, $\alpha_{\text{old}} = 3.9615431126097391$) at explicit rational witness angle $\theta_w = 32277077725912980643 / 5\times 10^{19}$ yields the certified upper bound $\beta(f_{\text{old}}) \le 0.585078819674513477028434145441180119540047415$ (matching `[Can2026d]` to all 30 published digits).
   - Strict margin vs `[R2026b]` table (`0.5850788196744`): **`+567965912019 / 5e24 = +1.135931824038e-13`**.
   - Strict margin vs `[R2026b]` actual specified function: **`+1.161539697065e-16`**.
4. **Adversarial Negative Controls (4/4 REJECTED):**
   - `NC1` (target inflated by $+10^{-18}$): **REJECTED** (counterexample point found).
   - `NC2` (`[R2026b]` old parameters tested at Breaker D's new target): **REJECTED**.
   - `NC3` ($K$ perturbed by $+10^{-8}$): **REJECTED**.
   - `NC4` ($\alpha$ perturbed by $-10^{-8}$): **REJECTED**.

**Verdict for `C_{51a}`:** **`SOUND_VERIFIED`**

---

## 5. Hash Registry, Leak Scan, & Anti-Circularity Audit

- **SHA-256 Registry Verification:** All 11 hashes in [`world_records_receipt.json`](outputs/wave12_20261213/teorth_analytic_breaker_d/world_records_receipt.json) (3 canonical certificates, 1 pinned `[BCK2026]` base witness, and 7 verifier receipts) match the byte contents on disk both before and after our audit (`ALL_BREAKER_D_HASHES_INTACT: True`).
- **PII / Email / Colab Leak Scan:** Zero email addresses, usernames, local paths (`[REDACTED_LOCAL_PATH]`, `/home/`), tokens, or Colab URLs found in `REPORT.md` or `world_records_receipt.json` (the only occurrences of the string `colab` are explicit compliance statements: `"0 external Colab sessions used or left open"` / `"colab_sessions_used": 0`).
- **Zero Shared-Code Circularity Audit:** Post-verification inspection of Breaker D's scripts (`certify_51a_mpmath.py`, `verify_51a_wolfram.wl`, `certify_97a_engine1_julia.jl`, `verify_97a_engine2_c99.c`, `verify_97a_engine2_wolfram.wl`, `certify_93a_engine1_julia.jl`, `verify_93a_engine2_c99.c`, `verify_93a_wolfram_engine2.wl`) confirms genuine zero-shared-code diversity across independent languages/engines (Python `mpmath`, Julia GMP+MPFR, standalone C99 `libmpfr`, and WolframScript 15.0). Moreover, our clean-room verifiers used independent mathematical formulations (e.g., Order-5 6-jet with quadratic-weight $M_6$ for `C_{93a}` vs Breaker D's Order-3 with 4 separate Laguerre derivative calls; synthetic power-series division + integral-remainder $\operatorname{Si}$ for `C_{97a}` vs Breaker D's Leibniz IBP; direct trigonometric $\theta \in [0, 79/50]$ for `C_{51a}` vs Breaker D's Wolfram Chebyshev $Q(x)$).

---

## 6. Minor Non-Soundness Editorial / Metadata Notes (Informational Only)

None of the following affect mathematical validity, but are documented for full audit transparency:
1. **`C_{51a}` Engine 1 Label (`world_records_receipt.json` line 155):** Describes `certify_51a_mpmath.py` as `"algebraic Chebyshev Q(x) on [0, 1]"`, whereas `certify_51a_mpmath.py` actually verifies in the direct trigonometric angle $\theta \in [0, \pi/2]$ (while Engine 2 `verify_51a_wolfram.wl` uses algebraic Chebyshev $Q(x)$ on $[0, 1]$). This actually strengthens cross-formulation diversity.
2. **`C_{93a}` Candidate Metadata Field (`c93a_ub_K250_cert.json`):** Contains search-stage metadata `"T0": 1650` (where $D(t)$ still has 10 real roots in $(1650, 2000)$). All Breaker D verifiers, `REPORT.md`, and `world_records_receipt.json` correctly prove the theorem at `T_0 = 2000` (where $D(t)$ has 0 roots and all 499 shifted coefficients of $D(2000+u)$ are strictly positive).
3. **`C_{93a}` Engine 1 Float64 Print String (`c93a_K250_engine1_julia_receipt.json`):** Prints `"U_bound_decimal": "0.303464231402064855"` (IEEE `Float64` rendering of exact rational `303464231402064859 / 10^18`), whereas exact integer fields `U_bound_num / U_bound_den` and `REPORT.md` / `world_records_receipt.json` report the exact decimal `0.303464231402064859`.
4. **`C_{97a}` Extra Hidden Margin (`c97a_lb_cert.json`):** The diagnostic field `rounded_f64_sup = 1.1750175497455781` at `x = 0.00625` included minor `float64` $1/w^2$ cancellation noise; exact 50-dps evaluation gives `h(0.00625) = 1.17501754962101756`, and our clean-room 320-bit C99 engine verified $\operatorname{ess\,sup}|h| \le 1.1750175496887 < 1.1750175497$, giving Breaker D's published bound `11750175499 / 10^10` over `3.1e-10` of extra certified safety margin.
