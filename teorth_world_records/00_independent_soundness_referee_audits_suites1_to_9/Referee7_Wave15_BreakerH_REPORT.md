# Wave-15 Independent Hostile Zero-Trust Soundness Audit — Breaker H (`+7` New Bounds Across `5` Untouched Constants)

> **Date:** 2026-12-14 (UTC)  
> **Auditor:** Wave-15 Independent Hostile Zero-Trust Soundness Referee H  
> **Audited Bundle:** `outputs/wave15_20261214/teorth_breaker_h/` (`world_records_receipt.json` SHA-256 `54057adc810f63890b21400028683d66d235ffb8221f7c3b33068e790a0b938e`, `REPORT.md` SHA-256 `cdb6d4157d5b5b2bd49c19c41e4c414a7e7861c5bb8b8eb9e060751b8416aa70`)  
> **Verdict JSON:** `outputs/wave15_20261214/soundness_referee_breaker_h/breaker_h_soundness_verdict.json`  
> **Invariants:** Zero Memgraph mutations; zero edits to `teorth_breaker_h/`, `papers/`, or canonical external repos; zero shared code with Breaker H; zero PII, handles, or raw local drive paths.

---

## 1. Executive Verdict Summary

**OVERALL VERDICT: `SOUND_VERIFIED` — ALL `5/5` CONSTANTS (`7/7` BRAND-NEW WORLD-RECORD BOUNDS) INDEPENDENTLY RE-CERTIFIED.**

Every mathematical theorem, formula reduction, rational certificate, and SOTA comparison across `C_{21b}`, `C_{21c}`, `C_{55a}`, `C_{24a}`, and `C_{6a}` survived hostile first-principles derivation, adversarial counterexample search, direct canonical definition cross-checks, isolated Engine 1 replay, and independent clean-room zero-float, zero-assert (`python -O`-safe) re-certification.

**Non-blocking verifier-hardening findings** (which do **not** invalidate any of the 5 certificates — all 5 are independently certified by zero-float, zero-assert C99/Wolfram engines and by our clean-room verifiers) are documented in Section 3 so Breaker H's Python Engine 1 scripts can be hardened before any public release.

| Constant | Sides (`+7`) | Canonical SOTA | Breaker H Certified Bound | Clean-Room Re-Verification (Zero-Float, `python -O`) | Breaker H Engines / NCs | Verdict |
| :---: | :---: | :--- | :--- | :--- | :---: | :---: |
| **`C_{21b}`** | **LB & UB** (`2`) | `[Ray2026e]` 30-digit interval (`gap = 1e-30`) | 100-digit enclosure (`...91293 < C_{21b} < ...91294`) | 230-dps zero-early-break FLINT Arb: `q_off <= 1.10e-26`, `y_off >= 9.10e-51`, `q2d <= 8.78e-46`, direct $Q_{15}(3)$ match `1.0000` | `3/3` PASS · `12/12` NCs (replay: `8.40s`) | **`SOUND_VERIFIED`** |
| **`C_{21c}`** | **LB & UB** (`2`) | `[Ray2026f]` 30-digit interval (`gap = 1e-30`) | 100-digit enclosure (`...55437 < C_{21c} < ...55438`) | 360-dps zero-early-break FLINT Arb: `q_off <= 4.18e-24`, `y_off >= 9.13e-51`, `q2d <= 4.73e-36`, direct $D(3)$ match `1.0000000` | `3/3` PASS · `12/12` NCs (replay: `18.98s`) | **`SOUND_VERIFIED`** |
| **`C_{55a}`** | **UB** (`1`) | `[Feng2026-55a]` `<= 3.047766084` | `<= 3.04776608383357397648344044522139372203335744311010` | Brute-force tree enum `n <= 21` exact match; `t(n,i)` SHA-256 `13fcdada...` bitwise match; 160-dps `e^U cosh(V)` Lemma C `margin = 5.670e-51 > 0` | `3/3` PASS · `12/12` NCs (replay: `29.37s`) | **`SOUND_VERIFIED`** |
| **`C_{24a}`** | **UB** (`1`, all $d,n\ge 1$) | `[Eri24a2026]` `<= 683885/100000` | `<= 683842/100000 = 6.83842` | **Lemma 1 proved airtight** (`0/1216` counterexamples, $b=0.465 < \pi/2$ breaks it!); `h_0 >= 1` Arb-proved; direct $d=1$ spatial overlap `2.1638 > 2.00001`; 120-dps `margin = 1.0275e-7 > 0` | `3/3` PASS · `12/12` NCs (replay: `11.88s`) | **`SOUND_VERIFIED`** |
| **`C_{6a}`** | **LB** (`1`) | `[CS2026]` `>= 0.3828852549667978` | `>= 0.38288525996679779655820455520290980187032023097207` | 140/45-dps pure `mpmath.iv` `B_lb >= 1.2989e-50`, `C_* - c_lb = 5.5203e-51`; `0/3486` Lemma 6.1 grid violations; zero-float FLINT complement `2894` cells `min >= 3.88e-6` | `3/3` PASS · `12/12` NCs (replay: `1.49s`) | **`SOUND_VERIFIED`** |

---

## 2. Per-Constant Hostile Zero-Trust Audit

### 2.1 `C_{21b}` — de Bruijn–Newman Constant of Principal Epstein Zeta $Q_{15}$ (`SOUND_VERIFIED`)

- **Canonical Definition Match (`teorth_optimizationproblems/constants/21b.md`, `[Ray2026e]` Thm 2.1):**
  - Derived from scratch: $Q(m, n) = m^2 + mn + 4n^2$ has $\det M = 15/4$ and is self-dual under $(p, q) \mapsto (q, -p)$, giving exact modular law $\vartheta(1/x) = x\vartheta(x)$ for $c_0 = 2\pi/\sqrt{15}$, $g(-v) = g(v) + \sinh v$, $g'(0) = -1/2$, and via two integrations by parts $C((1+iz)/2) = \int_0^\infty (g''(v)-g(v))\cos(zv)\,dv$ with even kernel $\Phi_{15}(v) = e^v \sum_{k\ge 1} r_k (4a_k^2 - 8a_k) e^{-a_k}$ and heat flow $\partial_t H_t = -\partial_z^2 H_t$ ($C_t = e^{(t/4)\partial_s^2} C$).
  - Direct raw Dirichlet-series cross-check at $s = 3$ ($z = -5i$) in `audit_21bc_cleanroom.py`: $C(3)_{\mathrm{direct}} = [2.99 \pm 6.20 \times 10^{-3}]$, $H_0(-5i) = 2.98520564898676$, ratio $= 1.0000 \pm 4.71 \times 10^{-4}$ (confirms exact factor `1` and sign).
- **Unconditional LB & 2D Krawczyk UB Audit:**
  - Verified exact rational/decimal agreement of `t_lb`, `t_ub` and strict SOTA nesting (`sota_lb < t_lb < t_ub < sota_ub`).
  - Verified 2nd-order Taylor Complex-Disc Banach Contraction theorem: $|1 - A H'(z)| \le q_{\mathrm{off}} < 1$ implies $A \ne 0$ and $H'(z^*) \ne 0$, guaranteeing a simple non-real zero with $\operatorname{Im}(z^*) \ge y_0 - \rho_{\mathrm{off}} > 0$, hence strictly $C_{21b} > t_{\mathrm{lb}}$ **100% unconditionally** via Laguerre–Pólya monotonicity and Hurwitz's theorem.
  - Verified 2D Real Krawczyk Jacobian $J_G(t, z) = \begin{pmatrix}-H'' & H'\\ -H''' & H''\end{pmatrix}$ and Mean-Value box bounds using $\partial_t = -\partial_z^2$.
  - Clean-room 230-dps FLINT Arb (`audit_21bc_cleanroom.py`, zero `float()`, zero early break inside `acb.integral`, `python -O`) certifies in `16.27s`:
    - Unconditional LB: `q_off <= 1.0988804e-26 < 1`, `k_rad / rho <= 1.0988804e-26 < 1`, `y_off >= 9.10017166792e-51 > 0`, `NC1` (`t_eval = t_ub`) rejected.
    - 2D Krawczyk UB: `q2d <= 8.7787023e-46 < 1`, `kt/rho <= 7.810e-46 < 1`, `kz/rho <= 8.779e-46 < 1`, `H'' = [4.80449023444e-8 +/- 1.53e-20] > 0`, strictly inside `(t_lb, t_ub)` and `[Ray2026e]` Thm 2.1 global-threshold box.
  - Note on `r_k <= 2k`: verified for all $k \ge 1$ ($r_1 = 1 \le 2$; for $k \ge 2$, $r_k \le 2\sqrt{4k/15} + 1 \le 2k$).
  - Breaker H C99 Engine 2 verified zero `double`/`float` in math path (`a.lo > 950` strictly covered by `tail_phi_ub = 1e-350`); `12/12` NCs confirmed across all 3 engines; isolated Engine 1 replay passed (`8.40s`, `4/4` NCs).

### 2.2 `C_{21c}` — de Bruijn–Newman Constant of Davenport–Heilbronn $D(s)$ (`SOUND_VERIFIED`)

- **Canonical Definition Match (`teorth_optimizationproblems/constants/21c.md`, `[Ray2026f]` Thm 2.2):**
  - Derived from scratch: primitive odd character $\chi \bmod 5$ with $\chi(2) = i$ yields real coefficients $c_n \in \{0, 1, \kappa, -\kappa, -1\}$ with $\kappa = \frac{\sqrt{10-2\sqrt{5}}-2}{\sqrt{5}-1}$, modular law $\theta_{\mathrm{DH}}(1/x) = x^{3/2}\theta_{\mathrm{DH}}(x)$, and even kernel $\Phi_{\mathrm{DH}}(v) = 8 e^{3v} \theta_{\mathrm{DH}}(e^{4v})$ giving $C((1+iz)/2) = \int_0^\infty \Phi_{\mathrm{DH}}(v)\cos(zv)\,dv$.
  - Direct raw Dirichlet-series cross-check at $s = 3$ ($z = -5i$) in `audit_21bc_cleanroom.py`: $C(3)_{\mathrm{direct}} = [2.5672371 \pm 5.10 \times 10^{-8}]$, $H_0(-5i) = 2.56723713824505$, ratio $= 1.0000000 \pm 4.94 \times 10^{-9}$.
- **Unconditional LB & 2D Krawczyk UB Audit:**
  - Clean-room 360-dps zero-float, zero-early-break FLINT Arb (`audit_21bc_cleanroom.py`, `python -O`) certifies the winning quartet at `z* ≈ 480.69023104...` in `30.32s`:
    - Unconditional LB: `q_off <= 4.1799504e-24 < 1` (tighter than Breaker H Engine 1's `2.32e-14`), `k_rad / rho <= 4.1799504e-24 < 1`, `y_off >= 9.12822934340e-51 > 0`, `NC1` rejected.
    - 2D Krawczyk UB: `q2d <= 4.7298777e-36 < 1`, `kt/rho <= 4.014e-36 < 1`, `kz/rho <= 4.730e-36 < 1`, `H'' = [4.54584038139e-81 +/- 4.70e-93] > 0`, strictly inside `(t_lb, t_ub)` and `[Ray2026f]` Thm 2.2 global-threshold box.
  - `12/12` NCs confirmed across all 3 Breaker H engines; isolated Engine 1 replay passed (`18.98s`, `4/4` NCs).

### 2.3 `C_{55a}` — Coefficient of the Acyclic Chromatic Index (`SOUND_VERIFIED`)

- **Mathematical Fidelity (`teorth_optimizationproblems/constants/55a.md`, `[Rex2026]` / `[Feng2026-55a]` / `[KLS2026]` Lemma 7):**
  - Verified exact Pólya generating function for unordered rooted witness trees with outdegree in $\{0\} \cup \{4, 6, 8, \dots\}$: $T(z, w) = z + z w \Psi(T)$, with $\Psi(t_1, t_2, \dots) = \frac{1}{2}(e^{S_+} + e^{S_-}) - 1 - \frac{t_1^2 + t_2}{2} = e^U \cosh(V) - 1 - \frac{t_1^2 + t_2}{2}$ ($U = \sum_{k\ge 1} t_{2k}/(2k)$, $V = \sum_{k\ge 0} t_{2k+1}/(2k+1)$).
  - Proved coordinatewise monotonicity on $\{t_j \ge 0\}$: $\partial_{t_1}\Psi = e^U \sinh(V) - t_1 \ge 0$, $\partial_{t_2}\Psi = \frac{1}{2}(e^U\cosh(V)-1) \ge 0$, $\partial_{t_{2k}}\Psi > 0$, $\partial_{t_{2k+1}}\Psi \ge 0$.
  - Proved exact internal-node bound $4i \le n - 1 \implies i < n/4$, giving valid supersolution majorants $X_j$ ($2 \le j \le J$) and $\tilde{X}_j = X_2 r^{j-2}$ ($j > J$) with $r = A^{1/4} z_0 < 1$, closing induction on finite-height iterates $T^{(M)}(z_0, A) \le y_0$ and establishing convergence of $T(z_0, A)$ beyond $(q, (\gamma q)^{-1})$.
- **Clean-Room Computational Re-Verification (`audit_55a_cleanroom.py`, `python -O`):**
  - Pure combinatorial brute-force tree enumeration (zero generating functions) up to $n = 21$ matches `t(n, i)` **100% identically** for every $(n, i)$, $1 \le n \le 21$.
  - Clean-room `Z[w]` recurrence up to $N = 350$ reproduces bitwise-identical SHA-256 `13fcdadaf08e6d5e900d557ad413af52ef9379597914c6ca2fa1913071d1184c`.
  - Independent 160-dps FLINT Arb using the independent $e^U \cosh(V)$ algebraic form certifies `margin = [5.670221658646665833431e-51 +/- 1.60e-73] > 0`, `dz = 1.29865e-54 > 0`, `dA = 1.52765e-54 > 0`, `r = 0.686388... < 1`, exact `c_ub = 2 + gamma < 3.047766084`, and `4/4` NCs rejected (`19.74s`).
  - Isolated replay of Breaker H Engine 1 passed (`29.37s`, `4/4` NCs; `12/12` across 3 engines).

### 2.4 `C_{24a}` — Komlós Discrepancy Constant (`SOUND_VERIFIED`) — Extra-Hostile Audit of New Sharp 1D Extremal Lemma 1

- **First-Principles Derivation of Entire Reduction (`teorth_optimizationproblems/constants/24a.md`, `[AS2026]`, `[Eri24a2026]`):**
  - Derived every constant and factor of 2 from scratch starting from $q_C(x) = \frac{1}{C}\cos^2(\frac{\pi x}{2C})\mathbf{1}_{|x|\le C}$, $w_a(s) = Z_a^{-1} e^{-a s^2}\mathbf{1}_{|s|<3}$, and $\min(A, B) = \sqrt{AB}\cdot\frac{1}{2\pi}\int_{-\infty}^\infty (\frac{1}{4}+\xi^2)^{-1} (B/A)^{i\xi}\,d\xi$:
    - Direct numerical quadrature check confirms $A_\delta(\xi) = \frac{2}{\pi}\int_{-\pi/2}^{\pi/2-\delta} (\cos\theta)^{1-2i\xi}(\cos(\theta+\delta))^{1+2i\xi}\,d\theta$ to error `1.97e-31`.
    - Exact $a \to 0^+$ limit proves $F_{\mathrm{AS}}(C) = 3 - \frac{1}{2} h_{\mathrm{gauss}}(0, C)$, confirming criterion $h_{\mathrm{actual}} > 2$.
    - Prékopa–Leindler log-concavity confirms worst-case $\|v\|_2 \le 1$ is attained on the unit sphere $\|v\|_2 = 1$.
    - Rigorous FLINT Arb interval proof (`audit_24a_cleanroom.py`) verifies $h_0(u) = u\cot u + \frac{u}{\pi - u} \ge 1$ on $(0, \pi/2]$ (analytic at both endpoints + 200 Arb boxes on $[1/4, \pi/2 - 1/4]$), rigorously establishing $A_\delta(\xi) \ge G_\delta(\xi) = \exp(-\frac{1+4\xi^2}{2}\delta^2)$ for **all** $b = 2|\xi| \ge 0$ (including $0 \le b < \pi/2$ on $\cos\theta \ge 0$).
    - Direct **Fourier-free** 1D spatial overlap evaluation at $d = 1$ gives `h_actual(a, C; e_1) = 2.16383195059347 > h_gauss = 2.00001148422698 > h_gauss - E_sharp = 2.00000010275158 > 2`, independently confirming normalization and signs without Fourier inversion.
- **Step-by-Step Hostile Audit of Lemma 1 & Edge Cases:**
  - Verified $g'(u) = -(1+b^2)\sin u \sinh(b(\pi-u))$, $(u\cot u)'' = 2(u\cos u - \sin u)/\sin^3 u < 0$, $\lim_{u\to\pi/2}(u\cot u)' = -\pi/2$, $\frac{d}{du}(bu\coth(b(\pi-u))) > b$, hence $h_b'(u) > b - \pi/2 \ge 0$ for all $b \ge \pi/2$ and $u \in (0, \pi/2]$.
  - Verified $f_b(\delta) = \int_0^1 s\,g_b(\delta s)\,ds$ is strictly decreasing on $(0, \pi/2]$, proving $\prod_{j=1}^d A_{\delta_j}(\xi) \le A_r(\xi)$ for all $d \ge 1$ and all $\delta_j \in [0, \pi/2]$ with $\sum \delta_j^2 = r^2 \le (\pi/2)^2$ (including boundary $r = 0$, $\delta_j = 0$, $r = \pi/2$, $b = \pi/2$).
  - Verified algebraic envelope $A_r(\xi) \le \frac{1 + (1+E)br}{1-E^2} e^{-br} < \frac{1}{1-E}(1+br)e^{-br} \le \Lambda(b_{\min})(1+br)e^{-br}$ ($E = e^{-\pi b}$, valid for $r \le \pi/2 \iff 2\pi - 2r \ge \pi$ and $b \ge b_{\min} = \pi/(9a)$ from $t u \le (6-u)u \le 9$ and $\theta \ge \pi/2$).
  - Verified $t$-independence of $b r = \frac{\pi\theta}{a C u} = k(u)\theta$, exact $t$-integral $\int_0^{6-u} a t e^{-a t^2/4} dt = 2(1 - e^{-a(6-u)^2/4})$, exact telescoping antiderivative $-\frac{d}{d\theta}(e^{-k\theta}/\theta) = (1+k\theta)e^{-k\theta}/\theta^2$, tail $[5\pi/2, \infty) \le \frac{2}{5\pi} e^{-(5\pi/2)k}$, and exact monotonicity of all 3 outer $u$-factors under $18a < 1$.
- **Adversarial Counterexample Hunt & Clean-Room Certification (`audit_24a_cleanroom.py`, `python -O`):**
  - `1,216` structured & random tests across $d \in \{1, 2, 3, 5, 10, 50, 100\}$, boundary $b = \pi/2$, $r \in [10^{-8}, \pi/2]$, equal/near-1D/Dirichlet splits: **`0` violations** of Inequality I (`max_ratio = 1.0`) and **`0` violations** of Inequality II (`max_ratio = 1.0`).
  - Probing $b < \pi/2$ explicitly found a counterexample at $b = 0.465$ (`A_{r/sqrt(2)}^2 / A_r = 1.000099 > 1`), confirming that the domain hypothesis $b_{\min} = \pi/(9a) \ge \pi/2$ is genuinely necessary and load-bearing!
  - Clean-room 120-dps zero-float FLINT Arb certifies `h_gauss = [2.0000114842269752486 +/- 2.96e-20]`, `E_sharp_ub = [1.1381475398385126351e-5 +/- 1.82e-25]`, `margin = [1.027515768635032e-7 +/- 1.32e-24] > 0`, `4/4` NCs rejected (`14.75s`). Isolated replay of Breaker H Engine 1 passed (`11.88s`, `4/4` NCs; `12/12` across 3 engines, C99 Engine 2 zero-float, Wolfram Engine 3 `7/7` symbolic proofs).

### 2.5 `C_{6a}` — Union-Closed Sets Conjecture Constant (`SOUND_VERIFIED`)

- **Mathematical Fidelity (`teorth_optimizationproblems/constants/6a.md`, `[L2023]` Prop 3, `[CS2026]` Thm 1.2 / Lemmas 6.1–6.2 / Props A.4–A.6):**
  - Verified exact coupling $r(x, y) = xy(1 + \tau(1-x)(1-y))$, $G(u) = e^u H(e^{-u})$, $W_0(u) = e^{2u} H(g_{\ell_0}(e^{-u}))$, exact rational parameters $m_0 = 1 - c_{\mathrm{lb}}$, $\alpha_0 = 1/(2m_0)$, $\beta_0 = 1 - \alpha_0$, $\tau_0 = \ell_0^2$, and stationary peak $\tau_{\mathrm{peak}} = (1/(2q_*^2)-1)/(1-q_*)^2$ placing $g_{\ell_0}(q_*) = 1/2$.
  - Verified strong convexity bound on $B = [t_c - 1/32, t_c + 1/32] \times [-1/32, 1/32]$: evenness $F_0(t, -d) = F_0(t, d)$ enforces $F_d(t_c, 0) \equiv 0$, $2 \times 2$ PD bound $\lambda_{\min}(H) \ge \det H / (H_{tt} + H_{dd})$, and global lower bound $F_0(t_c, 0) - F_t(t_c, 0)^2 / (2\lambda_{\min})$ on all of $B$.
  - Verified all 3 Prop A.5 tail regimes covering the complement of $[2^{-11}, 17] \times [0, 15/17]$: Case 1 ($\xi \ge 15/17 \iff \sigma \ge 16s$), Case 2 ($s \ge 2$ using $G(s+\sigma) - G(s) - G(\sigma) > -1$), and Case 3 ($\sigma \le 2^{-10}$).
- **Clean-Room `mpmath.iv` + Zero-Float FLINT Re-Verification (`audit_6a_cleanroom.py`, `python -O`):**
  - 120-dps `mpmath.iv` root-enclosure certifies $q_* = 0.690907738725407754557\dots$, exact ceiling $C_* = 0.38288525996679779655820455520290980187032023097207552032641873266\dots$, `F_0(t_*, t_*)` contains `0`, and exact gap `C_* - c_lb = 5.52032641873266e-51`.
  - Direct grid check of Lemma 6.1 product bound $H(r(x,y))/(xy) \ge \sqrt{W_0(s)W_0(\sigma)}$ across `3,486` pairs on $(0, 1)^2$: **`0` violations**.
  - Pure `mpmath.iv` (ZERO FLINT, ZERO `float`) certifies: `g(45/64) > 1/2`, all 3 Prop A.5 scalar margins `> 0`, `F_0(t_c, t_c) >= 1.298925328228983279416e-50`, `|F_t(t_c, t_c)| <= 2.415730923390298e-59`, Prop A.4 on $[0, 45/64]^2$ (`1` cell, `min >= 0.168543`), Prop A.6 strong convexity on $B$ (`939` cells, `lambda_min >= 6.0150e-5`), and `B_global_lb >= 1.298925328228983279416e-50 > 0`.
  - Clean-room zero-float FLINT Arb certifies Prop A.5 1D covers (`W`: `233` cells, `min >= 6.737e-5`; `G16`: `243` cells, `min >= 3.090e-4`) and the entire compact complement (`2,894` cells, `154` pruned, `min >= 3.87968e-6 > 0`).
  - Isolated replay of Breaker H Engine 1 passed (`1.49s`, `4/4` NCs; `12/12` across 3 engines; C99 Engine 2 verified zero `double`/`float` in math path — `box4_d` typedef is unused).

---

## 3. Non-Blocking Verifier-Hardening & Hygiene Findings

None of the findings below affect the validity of the 5 certified bounds (every certificate is independently verified by zero-float, zero-assert C99/Wolfram engines and by our clean-room verifiers under `python -O`), but they should be cleaned up in Breaker H's Python scripts before external archival:

1. **`python -O` Assert Traps in All 5 Breaker H Python Verifiers (Medium — Verifier Hardening):**
   - Static AST scan found certification-path `assert` gates in `verify_21bc_engine1_flint.py` (21 asserts), `verify_55a_engine1_flint.py` (9 asserts), `verify_55a_engine2_mpmath.py` (5 asserts), `verify_24a_engine1_flint.py` (5 asserts), and `verify_6a_engine1_flint.py` (3 asserts).
   - Isolated `python -O` probes confirmed that feeding bogus certificates (`C_{24a} = 6.8383`, `C_{55a} = 2.5`, `C_{6a} > C_*`) causes those scripts to write `"status": "CERTIFIED_OK"` with `"positive_check": {"ok": false}` (and exit `rc = 0` on `verify_24a_engine1_flint.py`).
   - **Fix:** Replace all `assert` gates with explicit `if not cond: raise RuntimeError(...)`.
2. **Early-Break Callbacks & `float()` Casts in `verify_21bc_engine1_flint.py` (Medium — Verifier Hardening):**
   - `if float(a.real.lower()) > 560.0: break` (Q15) and `> 850.0: break` (DH) inside `flint.acb.integral` make the integrand callback formally discontinuous across Bernstein ellipses and omit $O(e^{-560}) / O(e^{-850})$ terms from `err_series`; `> 400.0: break` appears in `global_Mk_ub`; 84 `float()` casts appear including `y_abs_hi` and one-sided `abs(float(v.imag.upper()))`.
   - **Verified harmless to certificates:** Our clean-room `audit_21bc_cleanroom.py` eliminated all early breaks, `float()` casts, and `assert`s and re-certified both `c21b_double_wr_cert.json` and `c21c_double_wr_cert.json` cleanly (tightening `C_{21c}` contraction by `10^{10}x`).
3. **Minimum-Tracker `float()` Casts in `verify_6a_engine1_flint.py` (Low — Verifier Hardening):**
   - 18 `float()` calls used for minimum tracking (`float(lmin.lower()) < float(min_lmin.lower())`) and split-axis choice. Replace with pure `arb`/`Fraction` comparisons as in `audit_6a_cleanroom.py`.
4. **Stale Text Number in `c6a_lb_wr_cert.json` `epistemic_note` (Cosmetic):**
   - The `epistemic_note` prose (and `build_6a_cert.py` docstring) says `"within 8.08e-51 of ... C_*"`, whereas the computed `gap_to_theoretical_ceiling_C_star` field and `REPORT.md` correctly report `5.52032641873266e-51` (verified in 120-dps `mpmath.iv`).
5. **Local Absolute Links in `teorth_breaker_h/REPORT.md` (Hygiene):**
   - 17 local absolute file-URI markdown links appear in `teorth_breaker_h/REPORT.md` (zero PII, usernames, or handles found anywhere across all 41 files; zero `eval`/`exec`/`pickle`/`shell=True`/`neo4j` issues). Convert to repository-relative links before public release.

---

## 4. Integrity & SHA-256 Digest Manifest

All `39` manifest files in `teorth_breaker_h/world_records_receipt.json` matched on disk with `0` mismatches before and after the audit (`41` total files untouched).

### Audited Breaker H Key Certificates & Receipts

| Relative Path (`outputs/wave15_20261214/teorth_breaker_h/...`) | SHA-256 |
| :--- | :--- |
| `world_records_receipt.json` | `54057adc810f63890b21400028683d66d235ffb8221f7c3b33068e790a0b938e` |
| `REPORT.md` | `cdb6d4157d5b5b2bd49c19c41e4c414a7e7861c5bb8b8eb9e060751b8416aa70` |
| `certificates/c21b_double_wr_cert.json` | `b8f2e2f7db7bd5be2a4b2e2066342fc1a1d1055933670634e3771afcbc52933c` |
| `certificates/c21c_double_wr_cert.json` | `cac5f436d3e0cdc23645c22ecb4af1b2175272e30e410778b32f8791d207363c` |
| `certificates/c55a_ub_wr_cert.json` | `be15f77e690424ee53caa1819740974ee1f8753dc3c59ee4a0e53fd1611c74ea` |
| `certificates/c24a_ub_wr_cert.json` | `90dcfa36ffe7407c94556302b63e9363ca8c274152d7b6c872700e18de078c77` |
| `certificates/c6a_lb_wr_cert.json` | `cc1757d9f333b376811d0e7a5f88c4679888a0ead229c10ff5560ab8e0b6c123` |

### Independent Clean-Room Soundness Referee Artifacts

| Relative Path (`outputs/wave15_20261214/soundness_referee_breaker_h/...`) | SHA-256 |
| :--- | :--- |
| `audit_21bc_cleanroom.py` | `1afdb287a4a2ca8615774c0bcecf70f9e79c6a396ec8de88c21cf317909ad6d5` |
| `audit_21bc_cleanroom_receipt.json` | `6190ff2866a7f1a362cbb0bec70f0083d7b508a64aa0daad1af9fb2e0513cb90` |
| `audit_55a_cleanroom.py` | `4fb86bfb9c883f2378dcb28243022002029b5a66d23bf33a3e5031cc742c4d3f` |
| `audit_55a_cleanroom_receipt.json` | `2efd5f9d2718ce45f3cf27e5848bd0a08f1bbe3401601976a9dbdff1b650d20a` |
| `audit_24a_cleanroom.py` | `4aff62fa201419852462f493fd5867c5327543c03eeddcd4a816037f6113bd76` |
| `audit_24a_cleanroom_receipt.json` | `dd2ae33756356dc435931642420a586922b1f10e98326d0d89e1ffeac705dd25` |
| `audit_6a_cleanroom.py` | `0a9b361232867f6718c7104c5534ed5a46d6cd4631baad27e8d4f0e3bd05798c` |
| `audit_6a_cleanroom_receipt.json` | `852d100e8c77097ad6efc3c211a93e9c954a8b5f58bcb8181fec88a1f14daad0` |
| `replay_engine1_results.json` | `3ee9cb946bbc547a09c1dee3c1c686754bf2fe5d214ba1bce196cfc52fa89bb2` |
