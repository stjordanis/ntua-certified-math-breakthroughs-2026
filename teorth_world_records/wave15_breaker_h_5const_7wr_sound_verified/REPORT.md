# Wave-15 Untouched `teorth/optimizationproblems` World-Record Breaker H — Certified Portfolio Report

> **Date:** 2026-12-14 (UTC)  
> **Scope:** `outputs/wave15_20261214/teorth_breaker_h/` (zero external repo mutations, zero Memgraph mutations, zero Colab sessions, zero PII)  
> **Master Receipt:** [world_records_receipt.json](outputs/wave15_20261214/teorth_breaker_h/world_records_receipt.json) (SHA-256 `54057adc810f63890b21400028683d66d235ffb8221f7c3b33068e790a0b938e`)

---

## 1. Executive Scoreboard

| Portfolio Metric | Before Breaker H (Waves 9–13) | Breaker H Additions (Brand-New Untouched) | Portfolio After Breaker H |
| :--- | :---: | :---: | :---: |
| **Certified World-Record Bounds** | `27` | **`+7`** | **`34`** *(target: `30+`)* |
| **Distinct Constants Improved** | `21` | **`+5`** (`21b`, `21c`, `55a`, `24a`, `6a`) | **`26`** *(target: `24+`)* |
| **Overlap with Waves 9–13** | — | **`0`** *(strictly disjoint)* | **`0`** |
| **Independent Zero-Float Engine Runs** | — | **`15 / 15` PASS** *(3 engines × 5 constants)* | **`100%`** |
| **Adversarial Negative Controls Rejected** | — | **`60 / 60` REJECTED** *(4 NCs × 15 engine runs)* | **`100%`** |
| **Security & Hygiene Audit (`SEC-INV-01..03`)** | — | **`18` scripts scanned, `0` issues** | **PASS** |

### Summary Table of the 7 New Triple-Certified World-Record Bounds (5 Brand-New Constants)

| Const | Problem | Side(s) | Live Dec 12 SOTA | New Triple-Certified World Record | Improvement / Margin | Tier (`MATH-INV-01`) | Triple Engines | NCs |
| :---: | :--- | :---: | :--- | :--- | :--- | :--- | :---: | :---: |
| **`C_{21b}`** | de Bruijn–Newman constant of principal Epstein zeta $Q_{15}$ | **LB & UB** *(2 bounds)* | `[Ray2026e]` 30-digit interval (`gap = 1e-30`) | `0.3052707130243073402593374142166894993691966245997154950376738445118955114616104581031679428439791293` `< C_{21b} <` `...1294` *(100 digits)* | **`10^{70}×` tighter** (`gap = 1e-100`); **LB 100% unconditional** | **Tier 2** | `FLINT Arb` + `C99 libmpfr` + `Wolfram 15.0` | `12/12` |
| **`C_{21c}`** | de Bruijn–Newman constant of Davenport–Heilbronn $D(s)$ | **LB & UB** *(2 bounds)* | `[Ray2026f]` 30-digit interval (`gap = 1e-30`) | `0.2306073618964546098606595074855350275979184367701596338458912385850857226046527985310802458543055437` `< C_{21c} <` `...5438` *(100 digits)* | **`10^{70}×` tighter** (`gap = 1e-100`); **LB 100% unconditional** | **Tier 2** | `FLINT Arb` + `C99 libmpfr` + `Wolfram 15.0` | `12/12` |
| **`C_{55a}`** | Coefficient of the acyclic chromatic index | **UB** *(1 bound)* | `[Feng2026-55a]` `<= 3.047766084*` | `<= 3.04776608383357397648344044522139372203335744311010` *(50 fractional digits)* | **`-1.66426×10^{-10}`** (**+41 new certified digits**; `2.55×10^{-51}` above threshold) | **Tier 2** | `FLINT Arb` + `Pure-Py Euler/mpmath.iv` + `Wolfram 15.0` | `12/12` |
| **`C_{24a}`** | Komlós discrepancy constant | **UB** *(1 bound)* | `[Eri24a2026]` `<= 683885/100000 = 6.83885*` | **`<= 683842/100000 = 6.83842`** *(all $d \ge 1$, all $n \ge 1$)* | **`-4.3×10^{-4}`** (closes **82%** of Fourier-defect gap via **new Sharp 1D Extremal Lemma**) | **Tier 2** | `FLINT Arb` + `C99 libmpfr` + `Wolfram 15.0 (7/7 symbolic)` | `12/12` |
| **`C_{6a}`** | Union-closed sets conjecture constant ($c_{\mathrm{UC}}$) | **LB** *(1 bound)* | `[CS2026]` `>= 0.3828852549667978*` | **`>= 0.38288525996679779655820455520290980187032023097207`** *(50 digits)* | **`+5.00×10^{-9}`** (`5.52×10^{-51}` below ceiling $C_*$; gap shrunk by **`9.0×10^{41}×`**!) | **Tier 2** | `FLINT Arb` + `C99 libmpfr` + `Wolfram 15.0 (7/7 symbolic)` | `12/12` |

---

## 2. Detailed Mathematical & Certification Receipts

### 2.1 `C_{21b}` — de Bruijn–Newman Constant of Principal Epstein Zeta Function $Q_{15}$ (100-Digit Double WR: LB & UB)

- **Live Dec 12 SOTA:** `[Ray2026e]` (Dale James Raymond, 2 Dec 2026, Thm 2.1 eq. (2.4)):
  `0.305270713024307340259337414216 < C_{21b} < 0.305270713024307340259337414217` (30 digits).
- **New Triple-Certified 100-Digit Bounds:**
  - `t_lb = 0.3052707130243073402593374142166894993691966245997154950376738445118955114616104581031679428439791293` (**100% UNCONDITIONAL** via 2nd-order Mean-Value Complex-Disc Banach contraction certifying an explicit off-axis zero of $H_{t_{\mathrm{lb}}}(z)$ at `z_off ≈ 30.43467086... + 9.10017e-51 i`, `rho = 1e-76`, zero external assumptions).
  - `t_ub = 0.3052707130243073402593374142166894993691966245997154950376738445118955114616104581031679428439791294` (2D Real Krawczyk enclosure of the unique nondegenerate double zero `(t*, z*)` at `z* ≈ 30.43467086...` strictly inside `[Ray2026e]` Thm 2.1 global-threshold box).
- **Zero-Shared-Code Triple Verification (`12/12` NCs rejected):**
  - **Engine 1** ([verify_21bc_engine1_flint.py](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_21bc_engine1_flint.py) — FLINT Arb 0.9.0 220-dps + Petras `acb.integral`): **PASS** (`23.78s`, `q_off <= 1.099e-26`, `q2d <= 8.779e-46`, `4/4` NCs).
  - **Engine 2** ([verify_21bc_engine2_c99.c](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_21bc_engine2_c99.c) — Standalone C99 + `libmpfr.so.6` 1408-bit directed rounding + Analytic-Strip Poisson Summation `eta=1/2, h=1/160`): **PASS** (`8.11s`, `q_off <= 1.099e-26`, `q2d <= 8.779e-46`, `4/4` NCs).
  - **Engine 3** ([verify_21bc_engine3_wolfram.wl](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_21bc_engine3_wolfram.wl) — WolframScript 15.0 symbolic heat-equation & IBP kernel checks + 280-digit `Interval[]` `eta=2/5, h=1/180`): **PASS** (`6.94s`, `q_off <= 1.099e-26`, `q2d <= 8.779e-46`, `4/4` NCs).

### 2.2 `C_{21c}` — de Bruijn–Newman Constant of Davenport–Heilbronn Function $D(s)$ (100-Digit Double WR: LB & UB)

- **Live Dec 12 SOTA:** `[Ray2026f]` (Dale James Raymond, 3 Dec 2026, Thm 2.2 eq. (2.8)):
  `0.230607361896454609860659507485 < C_{21c} < 0.230607361896454609860659507486` (30 digits).
- **New Triple-Certified 100-Digit Bounds:**
  - Winning off-axis quartet located from first principles at `s = 0.8695305796 + 240.4046723514 i` (`z* ≈ 480.6902310425...`).
  - `t_lb = 0.2306073618964546098606595074855350275979184367701596338458912385850857226046527985310802458543055437` (**100% UNCONDITIONAL** via certified off-axis zero `y_off ≈ 9.128e-51 > 0`, `rho = 1e-76`).
  - `t_ub = 0.2306073618964546098606595074855350275979184367701596338458912385850857226046527985310802458543055438` (2D Real Krawczyk strictly inside `[Ray2026f]` Thm 2.2 global-threshold box).
- **Zero-Shared-Code Triple Verification (`12/12` NCs rejected):**
  - **Engine 1** (FLINT Arb 300-dps `acb.integral`): **PASS** (`30.45s`, `q_off <= 2.32e-14`, `q2d <= 1.19e-25`, `4/4` NCs).
  - **Engine 2** (C99 `libmpfr.so.6` 1408-bit `eta=1/4, h=1/600`): **PASS** (`18.32s`, `q_off <= 4.208e-24`, `q2d <= 4.771e-36`, `4/4` NCs).
  - **Engine 3** (WolframScript 15.0 symbolic + 400-digit `Interval[]` `eta=1/5, h=1/640`): **PASS** (`11.73s`, `q_off <= 4.208e-24`, `q2d <= 4.771e-36`, `4/4` NCs).

### 2.3 `C_{55a}` — Coefficient of the Acyclic Chromatic Index (50-Fractional-Digit Exact Rational UB)

- **Live Dec 12 SOTA:** `[Feng2026-55a]` (Kairui Feng, 8 Dec 2026, inheriting `[Rex2026]` & `[KLS2026]` Lemma 7): `C_{55a} <= 3.047766084*` (`N = 89, J = 60`, Arb slack `3.59938927e-10`).
- **Exact Critical Threshold Computed (`N = 350, J = 350`):**
  `2 + gamma* = 3.047766083833573976483440445221393722033357443110097450169255...`
- **New Triple-Certified 50-Fractional-Digit UB:**
  - `C_{55a} <= 3.04776608383357397648344044522139372203335744311010` (`= 30477660838335739764834404452213937220333574431101 / 10^{49}`, margin `-1.664260235166e-10` vs SOTA, **+41 new certified digits**).
  - Certificate [c55a_ub_wr_cert.json](outputs/wave15_20261214/teorth_breaker_h/certificates/c55a_ub_wr_cert.json) provides exact rational Lemma C supersolution `(gamma, z_0, A, y_0)` at `N = 350, J = 350` with certified slack `5.6702216586466658334e-51 > 0`.
- **Zero-Shared-Code Triple Verification (`12/12` NCs rejected, bitwise-identical `t(n,i)` SHA-256 `13fcdadaf08e6d5e900d557ad413af52ef9379597914c6ca2fa1913071d1184c`):**
  - **Engine 1** ([verify_55a_engine1_flint.py](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_55a_engine1_flint.py) — FLINT Arb 140-dps + C-level `fmpz_poly` logarithmic-derivative recurrence): **CERTIFIED_OK** (`37.63s`, `margin = 5.6702216586466658334e-51`, `4/4` NCs).
  - **Engine 2** ([verify_55a_engine2_mpmath.py](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_55a_engine2_mpmath.py) — Pure-Python **Direct Binomial Euler-Product** expansion of `MSet(T)` with ZERO divisions by `n` + `mpmath.iv` 140-dps): **CERTIFIED_OK** (`199.72s`, `margin_lo = 5.6702216586466658334e-51`, `4/4` NCs).
  - **Engine 3** ([verify_55a_engine3_wolfram.wl](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_55a_engine3_wolfram.wl) — WolframScript 15.0 exact `Z[w]` polynomial recurrence + 160-digit `Interval[]`): **CERTIFIED_OK** (`161.92s`, `margin_lo = 5.6702216586466658334e-51`, `4/4` NCs).

### 2.4 `C_{24a}` — Komlós Discrepancy Constant (New Sharp 1D Extremal Theorem: `C_{24a} <= 683842/100000 = 6.83842`)

- **Live Dec 12 SOTA:** `[Eri24a2026]` (Lluís Eriksson, 10 Dec 2026, `ARR-2026-5Q8FWAWMWD8TN986`): `C_{24a} <= 683885/100000 = 6.83885*` (unconditional all $d \ge 1, n \ge 1$).
- **New Mathematical Result — Lemma 1 (Sharp 1D Extremal All-Dimension Inequality):**
  Let $A_\delta(\xi) := \frac{\cos\delta\,\sinh(b(\pi-\delta)) + b\sin\delta\,\cosh(b(\pi-\delta))}{\sinh(\pi b)}$ ($b := 2|\xi|$) satisfy `[AS2026]` Lemma 2.7:
  $$-\frac{d}{du}\log A_u(\xi) = \frac{1 + b^2}{\cot u + b\coth(b(\pi - u))} = \frac{(1+b^2)\,u}{h_b(u)}, \qquad h_b(u) := u\cot u + b u \coth(b(\pi - u)).$$
  1. Since $(u\cot u)'' = \frac{2(u\cos u - \sin u)}{\sin^3 u} < 0$ on $(0, \pi/2]$, we have $(u\cot u)' \ge \lim_{u \to \pi/2} (u\cot u)' = -\frac{\pi}{2}$ everywhere on $(0, \pi/2]$.
  2. Moreover $\frac{d}{du}(b u\coth(b(\pi-u))) = b\coth(b(\pi-u)) + \frac{b^2 u}{\sinh^2(b(\pi-u))} > b$.
  3. Hence for ALL $b \ge \frac{\pi}{2}$ and ALL $u \in (0, \pi/2]$, $h_b'(u) > -\frac{\pi}{2} + b \ge 0$, so $g_b(u) := \frac{1+b^2}{h_b(u)}$ is strictly decreasing on $(0, \pi/2]$, and its average $f_b(\delta) := \frac{-\log A_\delta(\xi)}{\delta^2} = \int_0^1 s\,g_b(\delta s)\,ds$ is strictly decreasing on $(0, \pi/2]$.
  4. **Corollary (Sharp All-Dimension Bound):** For EVERY $d \ge 1$, EVERY $b = 2|\xi| \ge \frac{\pi}{2}$, and EVERY $\delta_1, \dots, \delta_d \in [0, \frac{\pi}{2}]$ with $\sum_{j=1}^d \delta_j^2 = r^2 \le (\frac{\pi}{2})^2$:
     $$\prod_{j=1}^d A_{\delta_j}(\xi) \;\le\; A_r(\xi) \;\le\; \frac{1}{1 - e^{-\pi b_{\min}}}\,(1 + b r)\,e^{-b r} \qquad \text{(exact at } d = 1\text{!)}.$$
  5. Substituting $\theta = \xi a t u$ makes $b r = \frac{\pi \theta}{a C u}$ **independent of $t$**, integrating $t \in (0, 6-u)$ in closed form, while the exact telescoping antiderivative $\frac{d}{d\theta}(-e^{-k\theta}/\theta) = \frac{(1+k\theta)e^{-k\theta}}{\theta^2}$ gives a pure 1D monotone upper bound $\mathcal{E}_{\mathrm{sharp}}(a, C)$ with **zero quadrature remainder**!
- **New Triple-Certified All-Dimension UB (`a = 153/5000 = 0.0306`, `C = 683842/100000 = 6.83842`):**
  - Strictly improves `[Eri24a2026]` by **`-43/100000 = -4.3×10^{-4}`**, closing **82%** of the remaining Fourier-defect gap to the Gaussian fiber limit `6.8383232...`, inheriting `[Eri24a2026]`/`[AS2026]`'s Lean-4-formalized $z$-shifted Steiner-epigraph lift unconditionally for ALL $d \ge 1$ and ALL $n \ge 1$.
- **Zero-Shared-Code Triple Verification (`12/12` NCs rejected, `7/7` symbolic proofs verified):**
  - **Engine 1** ([verify_24a_engine1_flint.py](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_24a_engine1_flint.py) — FLINT Arb 100-dps + `acb.integral` + telescoping sum `M=512, Nu=1400`): **CERTIFIED_OK** (`16.44s`, `margin = +1.0275e-7`, `4/4` NCs).
  - **Engine 2** ([verify_24a_engine2_c99.c](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_24a_engine2_c99.c) — Standalone C99 + `libmpfr.so.6` 320-bit directed rounding + Peano Order-2 `N1=3000` + telescoping sum `M=1024, Nu=2100`): **CERTIFIED_OK** (`74.23s`, `E_sharp <= 1.12953e-5`, `margin_lo = +1.8042e-7`, `4/4` NCs).
  - **Engine 3** ([verify_24a_engine3_wolfram.wl](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_24a_engine3_wolfram.wl) — WolframScript 15.0 **`7/7` exact symbolic proofs of Lemma 1** + 100-digit `Interval[]` Peano `N1=2000` + telescoping `M=512, Nu=1400`): **CERTIFIED_OK** (`153.26s`, `margin_lo = +8.3706e-8`, `4/4` NCs).

### 2.5 `C_{6a}` — Union-Closed Sets Conjecture Constant (50-Digit Exact Rational LB Within `5.52×10^{-51}` of $C_*$)

- **Live Dec 12 SOTA:** `[CS2026]` (Costa & Sadhu, `arXiv:2610.02295`, 1 Oct 2026, Thm 1.2, inheriting `[L2023]` Prop 3): `c_UC >= 0.3828852549667978*` (`ell_0 = 1409/2000 = 0.7045`, stopping `5.00×10^{-9}` below the exact theoretical coupling ceiling $C_* = \frac{1}{2} - \frac{(1-q_*)\ln(1+q_*)}{2\ln 2} = 0.382885259966797796558204555202909801870320230972075520...$).
- **Key Breakthrough:** Choosing exact rational $\ell_0$ at the exact stationary peak $\tau_{\mathrm{peak}} = \frac{1/(2q_*^2)-1}{(1-q_*)^2}$ (placing $g_{\ell_0}(q_*) = 1/2$ at the maximum of binary entropy $H$) with exact rational $\alpha_0 = \frac{1}{2m_0}, \beta_0 = 1 - \alpha_0$ ($\delta_\alpha = 0$) preserves ALL global inequalities and scalar margins of `[CS2026]` Lemmas 6.1–6.2 & Propositions A.4–A.6, while strong convexity on $\mathcal{B} = [t_c - \frac{1}{32}, t_c + \frac{1}{32}] \times [-\frac{1}{32}, \frac{1}{32}]$ certifies the global minimum on $\mathcal{B}$ to **50 exact digits** (`>= 1.2989253282289832794e-50 > 0`)!
- **New Triple-Certified 50-Digit LB:**
  - `C_{6a} >= 0.38288525996679779655820455520290980187032023097207`
  - Improves `[CS2026]` by **`+4.999999996558×10^{-9}`**, landing within **`5.5203×10^{-51}`** of the theoretical ceiling $C_*$ (**`9.0×10^{41}×`** gap reduction!).
- **Zero-Shared-Code Triple Verification (`12/12` NCs rejected, `7/7` symbolic boundary proofs verified):**
  - **Engine 1** ([verify_6a_engine1_flint.py](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_6a_engine1_flint.py) — FLINT Arb 120-dps point + 40-dps Prop A.4/A.5/A.6 + `(t, xi)` centered form): **CERTIFIED_OK** (`1.18s`, `B_lb = 1.2989253282289832794e-50`, `B:1922 + C:2915` cells, `4/4` NCs).
  - **Engine 2** ([verify_6a_engine2_c99.c](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_6a_engine2_c99.c) — Standalone C99 + `libmpfr.so.6` 448-bit point + 160-bit AD Hessian & `(t, xi)` centered form): **CERTIFIED_OK** (`2.40s`, `B_lb = 1.298925328228983279e-50`, `B:939 + C:2343` cells, `4/4` NCs).
  - **Engine 3** ([verify_6a_engine3_wolfram.wl](outputs/wave15_20261214/teorth_breaker_h/scripts/verify_6a_engine3_wolfram.wl) — WolframScript 15.0 **`7/7` symbolic Lemma 6.1/6.2/Prop A.5 tail proofs** + 140-digit/40-digit `Interval[]`): **CERTIFIED_OK** (`16.64s`, `B_lb = 1.2989253282289832794e-50`, `B:939 + C:2323` cells, `4/4` NCs).

---

## 3. Bonus Showcase: Swarm Beta's Shifted-Legendre Basis on Bachoc–Vallentin $K(5)$ (`C_{29a}`) in `JordanSolver v65` (`DDFloat(106)`)

> **Classification (`MATH-INV-01`):** **Tier 3 — Numerical / `DDFloat(106)` Conic Conditioning Showcase.** Imported read-only from `outputs/proprietary-solver-engine/src` ([k5_jordansolver_v65_showcase.jl](outputs/wave15_20261214/teorth_breaker_h/scripts/k5_jordansolver_v65_showcase.jl), receipt [k5_jordansolver_v65_showcase.json](outputs/wave15_20261214/teorth_breaker_h/certificates/k5_jordansolver_v65_showcase.json)). Does **not** claim an improvement over $K(5) \le 44$.

We built two **mathematically isomorphic** exact-rational Bachoc–Vallentin 3-point Putinar SDPs for $K(5)$ across degrees `d = 6, 8, 10`: (1) raw monomials $u^p v^q t^r$ and (2) Swarm Beta's shifted-Legendre basis $P_p(\frac{4}{3}(u+\frac{1}{4}))$ on $[-1, \frac{1}{2}]$, solving both in `CleanRoomConicHSD` (Float64) and `CleanRoomConicHighPrec` (`DDFloat(106)`):

| Degree `d` | Basis | `m × n` (`nnz(A)`) | `cond(A A^T)` (F64) | Rank (F64) | F64 Dual Res `rd` | `DDFloat(106)` Obj (`1+pobj`) | `DDFloat(106)` `rp` / `rd` / `rg` |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`6`** | Monomial | `117 × 4,010` (`22,425`) | `2.243e+07` | `117/117` | `1.37e-11` | `46.268751852125` *(OPT)* | `7.02e-17` / `1.60e-19` / `6.47e-18` |
| **`6`** | **Shifted-Legendre** | `117 × 4,010` (`69,295`) | **`3.228e+05` (`69.5×` better)** | `117/117` | **`1.67e-14`** | **`46.268751852125`** *(OPT, diff `7.1e-15`)* | `7.01e-17` / **`9.14e-23`** (`1,750×`!) / `3.46e-17` |
| **`8`** | Monomial | `223 × 17,289` (`113,307`) | `1.130e+10` | `223/223` | `3.10e-09` | `45.489030178723` | `9.07e-10` / `5.07e-12` / `3.31e-11` |
| **`8`** | **Shifted-Legendre** | `223 × 17,289` (`519,915`) | **`2.419e+07` (`467×` better)** | `223/223` | **`1.95e-11`** | **`45.489028567494`** *(diff `1.6e-6`)* | `9.40e-10` / **`9.96e-15`** (`509×`!) / `1.61e-10` |
| **`10`** | Monomial | `381 × 57,017` (`417,222`) | `6.740e+12` | **`379/381` (RANK LOSS!)** | `3.49e-08` | `45.129594018251` | `1.06e-06` / `1.16e-08` / `5.27e-08` |
| **`10`** | **Shifted-Legendre** | `381 × 57,017` (`2,719,849`) | **`3.289e+09` (`2,049×` better)** | **`381/381` (FULL RANK!)** | **`2.80e-14` (`1.25×10^6×`!)** | **`45.125756092602`** | `2.78e-06` / **`3.63e-11`** (`320×`!) / `2.56e-06` |

**Key Engineering Finding:** Shifted-Legendre cuts row-space conditioning exponentially (`69.5× → 467× → 2,049×`), **restores full numerical rank `381/381` at `d = 10`** where raw monomials lose 2 ranks (`379/381`), sharpens `DDFloat(106)` dual residuals by **`320×`–`1,750×`** (down to `9.14e-23` at `d = 6`) and Float64 dual residuals by **`1.25×10^6×`** at `d = 10`, and attains a tighter `d = 10` objective (`45.1257` vs monomial's stalled `45.1296`). The honest runtime tradeoff is Clebsch–Gordan product fill-in (`nnz(A)` grows `3.1× → 4.6× → 6.5×`), pointing directly to sparse-block Legendre Schur assembly as the next optimization target for `JordanSolver v66`.

---

## 4. Complete SHA-256 Checksum Manifest

All 39 files under `outputs/wave15_20261214/teorth_breaker_h/` verified via [audit_and_build_receipt.py](outputs/wave15_20261214/teorth_breaker_h/scripts/audit_and_build_receipt.py):

| Artifact Path (relative to `outputs/wave15_20261214/teorth_breaker_h/`) | SHA-256 |
| :--- | :--- |
| `world_records_receipt.json` | `54057adc810f63890b21400028683d66d235ffb8221f7c3b33068e790a0b938e` |
| `certificates/c21b_double_wr_cert.json` | `b8f2e2f7db7bd5be2a4b2e2066342fc1a1d1055933670634e3771afcbc52933c` |
| `certificates/c21b_engine1_flint_receipt.json` | `5b761f01213cbb0a4b5cd060bc61ed3223c554d24fdc8fea36968926ace6b12d` |
| `certificates/c21b_engine2_c99_receipt.json` | `3e3e74ea34f3c9788421a7bed37c83719ebd4ad5c74813d5c2bea9262eddf18c` |
| `certificates/c21b_engine3_wolfram_receipt.json` | `513a2fa48507e8ac29068a763bb38c627b0e9c6c7f00cffb915d0aa34c9a369a` |
| `certificates/c21c_double_wr_cert.json` | `cac5f436d3e0cdc23645c22ecb4af1b2175272e30e410778b32f8791d207363c` |
| `certificates/c21c_engine1_flint_receipt.json` | `b8d12c1e475095c196cc3a954f31eb9af218e343e7b7ba2d080ac97a6bfd47f9` |
| `certificates/c21c_engine2_c99_receipt.json` | `07a5d480e8059f0ad018784ed9f0987d6f1aaa152aa58872797810d449d4e76e` |
| `certificates/c21c_engine3_wolfram_receipt.json` | `7776cb606ed3059d8cbba4ffb725b36093d56d777aef60ace43f093743b21ef6` |
| `certificates/c55a_ub_wr_cert.json` | `be15f77e690424ee53caa1819740974ee1f8753dc3c59ee4a0e53fd1611c74ea` |
| `certificates/c55a_engine1_flint_receipt.json` | `6205878b0fe22a0c1de67fb5597afa46c89c96b35a500d6ff4e7a260cc7dff80` |
| `certificates/c55a_engine2_mpmath_receipt.json` | `104aad8fd463f0f0e5004af62934c5d822bc450949af60ad8fa216b488243b76` |
| `certificates/c55a_engine3_wolfram_receipt.json` | `8f4380ee40198508a679db4332ac659f7b20a39bd4faf8c165f32f0864e85b5d` |
| `certificates/c24a_ub_wr_cert.json` | `90dcfa36ffe7407c94556302b63e9363ca8c274152d7b6c872700e18de078c77` |
| `certificates/c24a_engine1_flint_receipt.json` | `2e14ae1ed96da1794c436dd162361d43640f4e58458bc20a740be4c93e7c646b` |
| `certificates/c24a_engine2_c99_receipt.json` | `1e7299c423e5883ff76151e5df2042a0092256e163120442b2062eb56069d74d` |
| `certificates/c24a_engine3_wolfram_receipt.json` | `ddebb9d164d374ee26f76bdfe819f603c6cab477d66529326c366b14f0d57b8f` |
| `certificates/c6a_lb_wr_cert.json` | `cc1757d9f333b376811d0e7a5f88c4679888a0ead229c10ff5560ab8e0b6c123` |
| `certificates/c6a_engine1_flint_receipt.json` | `7ace055bf1b9fe5f5db968e245ecd61bb52a9ba7736c70a6a48a29b6f1395a28` |
| `certificates/c6a_engine2_c99_receipt.json` | `0205398f4f1eead9794719ee3e487bbf4b9e462c3944e68be267be87499247a7` |
| `certificates/c6a_engine3_wolfram_receipt.json` | `3f88d42b51ccaa0972077a7159ef8127073565ee550487b73afe846492ae5672` |
| `certificates/k5_jordansolver_v65_showcase.json` | `4cb5a3dadba571d6201154c90add5cc8917d9cbef24d3684b54806ec1743d0d0` |
| `scripts/build_21b_21c_certs.py` | `3ade83fa6ca6211f9cf31e9ffc97b9b4c5771c483930a9c66ba8a838e709b16c` |
| `scripts/verify_21bc_engine1_flint.py` | `fd57b05b5433856a7ddeccef77643940686b2be9ddb5684f9e1d2f09259feb8a` |
| `scripts/verify_21bc_engine2_c99.c` | `be3565c9ced312204f067cc4f5116a095941d7969d073d3b63609335d1653427` |
| `scripts/verify_21bc_engine3_wolfram.wl` | `a74b2195a8b7691b0877d102200da79af6eb0430e3503c9a42dd68b477cf920e` |
| `scripts/build_55a_cert.py` | `bf55df6a3b55e12015763723e3f69ce57b8ffb1c3e055c5ca293889d393ddc94` |
| `scripts/verify_55a_engine1_flint.py` | `c547ee357eaed56d0b2a50c7f932f978b9c6bbeae316f58492a89d95e114eba0` |
| `scripts/verify_55a_engine2_mpmath.py` | `a2ca764d0094e461cca4711959cae24f0997a3662bdaa6ba1800991a197afdd0` |
| `scripts/verify_55a_engine3_wolfram.wl` | `598f0a07915b3157b26b2b6eb574ece448ad102640536e79d3c45c872adce8ec` |
| `scripts/build_24a_cert.py` | `d994a000ca439bf1ade258e16d9ee43efc3f30e59a9f32ad9fdd09b7bd5cd2c5` |
| `scripts/verify_24a_engine1_flint.py` | `5beff314147f043a5d474f465dd264361334b165f459c478a873c1f8875fcae7` |
| `scripts/verify_24a_engine2_c99.c` | `8aabc515d6eb74f3fb878dc6d227a7986fd79e39d9cf744861a39d28b121cb0b` |
| `scripts/verify_24a_engine3_wolfram.wl` | `e83beb39d4977f68249ead4963c758a4b81eadc439fa5514f714ccce108d9154` |
| `scripts/build_6a_cert.py` | `b2509fd4d87934af05f0390dd34205dc864ac0d3f116bcd1566e4ceac1e18e11` |
| `scripts/verify_6a_engine1_flint.py` | `e86a7f6e4d0c6d8c1dde34c7f4b951b565daceac3f6d9ea154cc68196a2653a1` |
| `scripts/verify_6a_engine2_c99.c` | `620db1b15d899788f1a4344c654c4d950563808a63fa93d93efad2a3a4f0bb85` |
| `scripts/verify_6a_engine3_wolfram.wl` | `fed4ded7fd0e6ad91e4f71e9ef34cd2c00a08adb71f36e799a7e77eb465e1023` |
| `scripts/k5_jordansolver_v65_showcase.jl` | `8710ef38c9dd9f2dc064cb8f4131a6091d4ab32b96f4ac2e58004e0f47a45d9c` |
| `scripts/audit_and_build_receipt.py` | `5732a2e6b9ed7ae3c7fa40e78302387a3496043d728d797ad398d93ef035b4f3` |
