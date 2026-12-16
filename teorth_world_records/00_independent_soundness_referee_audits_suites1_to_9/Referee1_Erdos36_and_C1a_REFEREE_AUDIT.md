# Independent Adversarial Mathematical Soundness Referee Report
**Role:** Wave-10A Subagent 23 — Hostile *Annals of Mathematics* / *Foundations of Computational Mathematics* Referee  
**Date:** December 12, 2026  
**Code Policy:** **Zero shared code** — every mathematical derivation, verifier, partition check, and adversarial stress-test script in [`scripts/`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/) was written from scratch with zero imports from `outputs/wave9_20261212/`.  
**Machine-Readable Receipt:** [`audit_receipt.json`](outputs/wave10_20261212/wr_adversarial_soundness_audit/audit_receipt.json)

---

## Executive Referee Verdicts

| Claim | Artifact Audited | Uncompromising Referee Verdict | Epistemic Tier (`MATH-INV-01`) | Summary |
| :--- | :--- | :--- | :--- | :--- |
| **Claim 1A: $C_{1a} \ge \frac{701}{500} = 1.402$** | [`c1a_1402_super_certs.json.gz`](outputs/wave9_20261212/c1a_133_push/c1a_1402_super_certs.json.gz) | **`SOUND_VERIFIED`** | **Tier 2** (Finite-partition pure-$\mathbb{Q}$ Farkas proof; not yet in Lean 4) | **ALL** definitions, reflection reduction, all 4 inequality blocks (`T_f/T_nu/T_g/Om-T_g`, `M_uzw`, `Combined_Weighted_Parseval_Schur`, `Cubic_M6_k`), exact 14D partition cover (`113` leaves, `vol=8192`, `0` overlaps, strict $H_0$ containment, strict 14D keys), dual Farkas sign direction (`113/113 < 0` in clean-room pure `Fraction`), and **25/25** extreme adversarial primal+dual stress tests **PASS** with zero loopholes. |
| **Claim 1B: $C_{1a} \le 1.502664613334416177\dots$** | [`c1a_wave9_v2_N8M.i64le.gz`](outputs/wave9_20261212/c1a_133_push/c1a_wave9_v2_N8M.i64le.gz), [`c1a_wave9_v2_N16M.i64le.gz`](outputs/wave9_20261212/c1a_133_push/c1a_wave9_v2_N16M.i64le.gz) | **`SOUND_VERIFIED`** | **Tier 2** (Exact integer step-function primal witnesses) | Exact continuum normalization $2N \max_k (h*h)_k / S^2$ verified from first principles and continuum integration; bit-for-bit reproduction of `[Du2026-1a]` control, `N=8M` (`-6.118592e-15`), and `N=16M` (`-1.294081e-14`). |
| **Claim 2A (Pre-Repair SHA `582ce592...`): Erdős #36 ($C_{1b}$) $> \frac{19031817}{50000000}$** | Pre-repair `erdos36_wr_certs.json` (`582ce592...`) | **`CRITICAL_DEFECT_FOUND`** *(RETRACTED / SUPERSEDED)* | **REJECTED (Pre-Repair)** | **Proof-invalidating sign flip (`E36-DEFECT-01`):** `d_bnd[6..7]` coded `-m2n` instead of `+m2n` across 31/39 leaves, violated by $+1/3$ on $f=\mathbf{1}_{[0,1]}$ and $f=\mathbf{1}_{[-1,-0.71)\cup[0,0.71)}$, breaking PD on Leaves 29–38. |
| **Claim 2A (Post-Repair SHA `7ca0895d...`): Erdős #36 ($C_{1b}$) $> \frac{19031817}{50000000} = 0.3806363400$** | Repaired [`erdos36_wr_certs.json`](outputs/wave9_20261212/erdos36_sota_push/erdos36_wr_certs.json) (`7ca0895d...`) + all 4 patched verifiers | **`SOUND_VERIFIED`** *(POST-REPAIR)* | **Tier 2** (Quadruple-verified + clean-room 80-dps `mpmath.iv` across all 39/39 leaves; not yet in Lean 4) | **`E36-DEFECT-01` FULLY RESOLVED:** `-m2n -> +m2n` confirmed in all 4 verifiers and production solvers (zero leftover `-m2n`), Leaves 0–4 preserved identically (`d_bnd[6..7]==0`), outer Leaves 5–38 re-solved cleanly. **Clean-room 80-dps `mpmath.iv` PASS on 39/39 leaves (78/78 matrices)** with binding Leaf 0 margin `+2.34328529874e-8`; **26/26** adversarial stress tests (including BOTH referee counterexamples) **PASS with 0 violations**; **4/4** updated receipt SHA-256s verified. |
| **Claim 2B: Erdős #36 UB $\le 0.38088177935347226711$** | [`erdos36_wave9_upper_witness.json`](outputs/wave9_20261212/erdos36_sota_push/erdos36_wave9_upper_witness.json) | **`SOUND_VERIFIED`** | **Tier 2** (Exact rational step-function witness) | Clean-room Kronecker + direct $O(N)$ verification matches `3772070439167384000215762377 / 9903520314283042199192993792` at `k = +4832` bit-for-bit. |

---

## AUDIT A: $C_{1a} \ge \frac{701}{500} = 1.402$ & $C_{1a} \le 1.502664613334416177\dots$ — **`SOUND_VERIFIED`**

### A.1 Verbatim Problem Definition & Domain Reduction
From [`constants/1a.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/1a.md):
$$C_{1a} = \inf_{f \ge 0,\; \int_{-1/4}^{1/4} f > 0} \frac{\max_{-1/2 \le t \le 1/2} \int_{\mathbb{R}} f(t-x) f(x)\,dx}{\left(\int_{-1/4}^{1/4} f(x)\,dx\right)^2}.$$
1. **Support truncation:** Replacing $f$ by $\tilde{f} = f \mathbf{1}_{[-1/4, 1/4]}$ preserves the denominator identically and cannot increase the numerator (since $f \ge 0$). Assuming $0 < \int_{-1/4}^{1/4} f < \infty$ (zero is trivial; infinite gives infinite numerator by monotone convergence on $\min(f, M)\mathbf{1}_{[-1/4, 1/4]}$), rescaling yields $f \in L^1([-1/4, 1/4])$, $f \ge 0$, $\int_{-1/4}^{1/4} f = 1$.
2. **No wrap-around on $\mathbb{T} = [-1/2, 1/2)$:** Since $\operatorname{supp}(f) \subseteq [-1/4, 1/4]$, $g := f * f$ satisfies $\operatorname{supp}(g) \subseteq [-1/2, 1/2]$, $g \ge 0$, $\int_{-1/2}^{1/2} g(t)\,dt = 1$, and $g(\pm 1/2) = 0$ (overlap at $t = \pm 1/2$ is a single point of measure zero). If $\|g\|_\infty \le \Omega$, then $g \in L^1 \cap L^\infty \subset L^2([-1/2, 1/2])$, so Parseval's identity on $\mathbb{T} = [-1/2, 1/2)$ holds without any extra $f \in L^2$ regularity assumption.
3. **Fourier & Reflection Symmetry ($b_1 \ge 0$):** Setting $\hat{f}_k = \int_{-1/4}^{1/4} f(x) e^{-2\pi i k x}\,dx = a_k - i b_k$, the exact reflection $f(x) \mapsto f(-x)$ preserves support, nonnegativity, unit mass, $\|f * f\|_\infty$, and all cosine moments $a_k$, while negating every sine moment $b_k \mapsto -b_k$. Because the unconditional root hypercube
   $$\mathcal{H}_0 = [-1, 1]^6_{(a_1,\dots,a_6)} \times [0, 1]_{b_1} \times [-1, 1]^7_{(b_2,\dots,b_8)}, \qquad \operatorname{Vol}_{14}(\mathcal{H}_0) = 2^{13} = 8192$$
   is symmetric in $(b_2, \dots, b_8)$ (and all unbranched $a_k, b_k$ have unconditional bounds $[-1, 1]$), restricting to $b_1 \ge 0$ is **100% lossless** with zero odd/even sign ambiguity.

### A.2 First-Principles Proof Audit of Every SDP Block & Cut
Audited line-by-line against [`exact_fraction_sdp.py`](outputs/wave9_20261212/c1a_133_push/exact_fraction_sdp.py) and re-implemented cleanly from scratch in [`audit_c1a_cover_and_farkas.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/audit_c1a_cover_and_farkas.py):

1. **Hermitian Real Embedding (`_add_hermitian_block`):** Verified that $H = R + i I \succeq 0 \iff \begin{pmatrix} R & -I \\ I & R \end{pmatrix} \succeq 0$ matches the lower-triangle storage `(r, c) -> R`, `(D+r, D+c) -> R`, `(D+r, c) -> I`, `(D+c, r) -> -I`, with asserted zero imaginary diagonals on every block.
2. **Fejér–Riesz Toeplitz Blocks (`T_f`, `T_nu`, `T_g`, `Om_minus_Tg`):**
   - $(T_f)_{r, c} = \hat{f}_{r-c} = a_{r-c} - i b_{r-c} \succeq 0$ ($f \ge 0$).
   - $(T_\nu)_{r, c} = \frac{1}{2}(\hat{f}_{r-c-1} + \hat{f}_{r-c+1}) \succeq 0$ ($\cos(2\pi x) f(x) \ge 0$ on $[-1/4, 1/4]$).
   - $\hat{g}_m = (\hat{f}_m)^2 = (a_m^2 - b_m^2) - i(2 a_m b_m) = A_m - i B_m$, so $T_g \succeq 0$ ($g \ge 0$) and $\Omega I - T_g \succeq 0$ ($\Omega - g \ge 0$, with $(r, c)$ entry $(\Omega \delta_{r,c} - A_{r-c}) + i B_{r-c}$). **Exact match.**
3. **Moment, Covariance & Putinar/Schmüdgen Blocks (`M_ab`, `Cab_minus_W`, `M_extra`, `C_extra`, `*_L_*`, `*_U_*`, `*_quad_*`, `Mat_*_Tf`, RLT cuts):** Every trigonometric product-to-sum identity ($\cos p \cos q$, $\sin p \sin q$, $\sin p \cos q$ with signed $b_{p-q}$), degree-2/3 Putinar weight $(s - L) \ge 0$, $(U - s) \ge 0$, $(s - L)(U - s) \ge 0$, Kronecker block $\begin{pmatrix} 1 \\ s \end{pmatrix}\begin{pmatrix} 1 & s \end{pmatrix} \otimes T_f \succeq 0$, and all RLT cut signs ($\sum w x_v \ge \text{rhs}$) are **100% sound**.
4. **`M_uzw` & Complement-Density Covariance (`M_zw`, `u2_eq_z2w2_k`, `qtail_blk_k`, `Cg_minus_Wzw`, `Cov_Om_minus_g_full`):**
   - Exact algebraic identity $u_k^2 := R_k^2 = (a_k^2 + b_k^2)^2 = (a_k^2 - b_k^2)^2 + (2 a_k b_k)^2 = z_k^2 + w_k^2$ implies $\begin{pmatrix} 1 & R_k \\ R_k & z_k^2 + w_k^2 \end{pmatrix} = \begin{pmatrix} 1 \\ R_k \end{pmatrix}\begin{pmatrix} 1 & R_k \end{pmatrix} \succeq 0$ for every individual $f$.
   - For the complement density $h(t) = \frac{\Omega - g(t)}{\Omega - 1} \ge 0$ ($\int_{-1/2}^{1/2} h = 1$, $\Omega > 1$), $\mathbb{E}_h[\psi] = -\mu_{zw}/(\Omega-1)$ and $\mathbb{E}_h[\psi\psi^T] = (\frac{1}{2}\Omega I - C_g)/(\Omega - 1)$, giving $(\Omega - 1)^2 \operatorname{Cov}_h(\psi) = \frac{1}{2}\Omega(\Omega - 1) I - (\Omega - 1) C_g - W_{zw} \succeq 0$. **Exact match.**
5. **`Combined_Weighted_Parseval_Schur`:** For any $p(t) = \sum_{j=0}^{d} u_j e^{2\pi i j t}$, $0 \le g \le \Omega$ implies $\int |p g|^2 \le \Omega \int g |p|^2 = u^* (\Omega T_g^{(d)}) u$. By Bessel/Parseval on disjoint mode sets $S_{\text{in}} = [-L_{\text{wp}}, L_{\text{wp}}]$ and $S_{\text{out}} = [-L_{\text{out}}, -L_{\text{wp}}-1] \cup [L_{\text{wp}}+1, L_{\text{out}}]$, $\Omega T_g^{(d)} - P^{(d, L_{\text{wp}})} - G_{\text{out}}^* G_{\text{out}} \succeq 0$ where $P_{j,l} = \sum_{k \in S_{\text{in}}} \overline{\hat{g}_{k-j}} \hat{g}_{k-l}$ and $(G_{\text{out}}^*)_{j, c} = \overline{\hat{g}_{k_c - j}} = A_{k_c-j} + i B_{k_c-j}$. Expanding $\overline{\hat{g}_{p_1}}\hat{g}_{p_2} = (z_{p_1}z_{p_2} + w_{p_1}w_{p_2}) + i(w_{p_1}z_{p_2} - z_{p_1}w_{p_2})$ matches lines 739–755 identically. Replacing $z_{p_1}z_{p_2}, w_{p_1}w_{p_2}, z_{p_1}w_{p_2}$ by $W_{zw}$ is exact on every individual $f$ (and since the SDP proves infeasibility, containment of every single $x(f)$ in the convex SDP relaxation suffices). **100% sound.**
6. **Per-Frequency $6\times 6$ Cubic Consistency (`Cubic_M6_k`):** For $v_k(f) = (1, a_k, b_k, u_k, z_k, w_k)^T$, $v_k v_k^T \succeq 0$ identically, with exact algebraic identities:
   - $a_k z_k + b_k w_k = a_k(a_k^2 - b_k^2) + b_k(2 a_k b_k) = a_k(a_k^2 + b_k^2) = a_k u_k$,
   - $a_k w_k - b_k z_k = a_k(2 a_k b_k) - b_k(a_k^2 - b_k^2) = b_k(a_k^2 + b_k^2) = b_k u_k$,
   - $u_k^2 = z_k^2 + w_k^2$.
   All variable bounds $[-1, 1]$ hold universally since $|a_k|, |b_k|, |u_k|, |z_k|, |w_k| \le 1$. **100% sound.**
7. **Dual Farkas Sign Direction:** Verified from scratch that for any primal feasible $x \in [L, U]^p$ with $F_b(x) \succeq 0$ and $\sum w x_v \ge \text{rhs}_c$,
   $$0 \le \sum_b \langle U_b U_b^T, F_b(x) \rangle + \sum_v \lambda_{l, v}(x_v - L_v) + \sum_v \lambda_{u, v}(U_v - x_v) + \sum_c \mu_c \left(\sum w x_v - \text{rhs}_c\right) \le \text{obj\_num} + \text{absorb\_num},$$
   so $(\text{obj\_num} + \text{absorb\_num})/D^2 < 0$ is an **airtight infeasibility proof** of $\|f*f\|_\infty \le 701/500$.

### A.3 Clean-Room 14D Cover, Exact Farkas, 25-Function Stress Test & UB Audit
- **Clean-Room 14D Partition & Exact `Fraction` Farkas ([`audit_c1a_cover_and_farkas.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/audit_c1a_cover_and_farkas.py)):**
  - SHA-256 verified: `78fab6b40e8f7de8fdba7c940574c6b3851cdc066cc24c6afba0f11af6cab26d`, `target_omega == 701/500`.
  - Strict key audit: ALL `113/113` leaves contain **exclusively** `a_1..a_6` and `b_1..b_8` (zero hidden extra box constraints!).
  - Strict boundary containment: ALL `113/113` boxes lie strictly within $\mathcal{H}_0$, exact volume $= 8192$, `0` pairwise interior overlaps, **ALL $2^{14} = 16{,}384$ vertices** of $\mathcal{H}_0$ covered, and **50,000/50,000** random points in $\mathcal{H}_0$ covered.
  - **113/113 leaves PASS** in pure Python `Fraction` arithmetic (strict `int` type checks on all `U_int`, nonnegative `lam_l_nz`, `lam_u_nz`, `mu_nz`, `D_rat > 0`). Worst leaf reproduced bit-for-bit: `idx = 104` (`bnb_leaf`, `super56`), exact Farkas $= -5852521721812875573 / 10240000000000000000000000 = -5.71535324 \times 10^{-7} < 0$ (`82.96s`).
- **25-Function Adversarial Primal + End-to-End Dual Stress Test ([`audit_c1a_adversarial_stress.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/audit_c1a_adversarial_stress.py)):**
  - **25/25 PASS** across uniform, boundary piles, skewed positive/negative $b_1$ steps (testing reflection), $10^{-6}$-width Dirac spikes at $0$, $+1/4$, $-1/4$, 2/3/5-spike mixtures, arcsine singularity $(1/4 - x^2)^{-0.45}$, high-frequency cos/sin oscillations, steep $e^{40x}$, Cantor-like multi-gap support, 95%-sparse random spikes, `AlphaEvolve_1319`, `[Du2026-1a]` `N=8M`, `Wave9_N8M`, and `Wave9_N16M`.
  - Global worst relative primal eigenvalue across ALL blocks (both containing-leaf config and full `super56`): **`-8.29e-14`** (pure float64 machine precision on $10^6$-scale spike matrices; `-6.74e-16` on all $O(1)$ witnesses!). Global worst cut slack: **`>= -1.5e-15`**.
  - **End-to-end dual Farkas consistency on every containing leaf:** For all 25 functions, $\Phi(1.402; x(f)) < 0 < \Phi(\Omega_{\text{true}}(f); x(f))$ and $d\Phi/d\Omega > 0$ (e.g., on `Wave9_N16M` in Leaf 51 `super56`: $\Phi(1.402) = -2.37 \times 10^{-4}$, $\Phi(1.502665) = +1.66 \times 10^{-2}$).
- **Upper-Bound Witness & Normalization Audit ([`audit_c1a_ub_witness.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/audit_c1a_ub_witness.py)):**
  - Continuum piecewise-linear autoconvolution identity $\max_{[-1/2, 1/2]} (f*f) / (\int_{-1/4}^{1/4} f)^2 = 2N \max_{0 \le k \le 2N-2} (h*h)_k / S^2$ verified by exact rational continuum integration on $N \in \{1, 2, 5, 17\}$.
  - Clean-room FFT + exact Python big-int direct $O(N)$ verification bit-for-bit reproduces:
    * `[Du2026-1a]` (`du_N8388608.i64le.gz`): `1.502664613334429117601844420771...` at `lag = 9384959`
    * `Wave9_v2_N8M` (`c1a_wave9_v2_N8M.i64le.gz`): `8121685689964863898609661188456761524224 / 5404855892588558470162148035302701196201 = 1.502664613334422999...` at `lag = 3605983` (`-6.118592e-15` vs Du2026)
    * `Wave9_v2_N16M` (`c1a_wave9_v2_N16M.i64le.gz`): `203042117821546029294507017689117034020864 / 135121381058541806253047280861076206211249 = 1.502664613334416177...` at `lag = 11521663` (`-1.294081e-14` vs Du2026).

---

## AUDIT B: Erdős #36 ($C_{1b}$) $> \frac{19031817}{50000000} = 0.3806363400$ — **`CRITICAL_DEFECT_FOUND`**

### B.1 Smoking-Gun Critical Defect (`E36-DEFECT-01`): Sign Flip in `d_bnd[6]` and `d_bnd[7]`

> [!CAUTION]
> **PROOF-INVALIDATING MATHEMATICAL DEFECT:** The published certificate [`erdos36_wr_certs.json`](outputs/wave9_20261212/erdos36_sota_push/erdos36_wr_certs.json) AND all three independent-engine verifiers ([`verify_lb_mpmath50.py`](outputs/wave9_20261212/erdos36_sota_push/verify_lb_mpmath50.py#L266-L271), [`verify_lb_wolfram15.wl`](outputs/wave9_20261212/erdos36_sota_push/verify_lb_wolfram15.wl#L181-L182), [`verify_lb_jordansolver.jl`](outputs/wave9_20261212/erdos36_sota_push/verify_lb_jordansolver.jl#L195-L200)) enforce two **MATHEMATICALLY FALSE** boundary inequalities (`d_bnd[6]` and `d_bnd[7]`) with strictly positive dual multipliers on **31 of 39 leaves**, and removing or sign-fixing them causes the dual slack matrix $S_E$ to become **strictly indefinite on all 10 leaves 29–38**.

#### Exact Algebraic Derivation of the Sign Error
With $y(\delta) = (1, \delta, s_0(\delta), \dots, s_m(\delta))^T$, $|s_0(\delta)| \le \frac{1}{2} + \delta$, $|s_m(\delta)| \le \frac{1}{2} - \delta$, and complement-reflection involution $J$ ($J e_0 = +e_0$, $J e_1 = -e_1$, $J e_{2+i} = -e_{2+m-i}$):
- Under $\overline{W} = \frac{1}{2}(W(f) + J W(f) J)$, we have $\overline{W}_{0, N-1} = -\overline{W}_{0, 2} = -m_{02}$ and $\overline{W}_{1, N-1} = +\overline{W}_{1, 2} = +m_{12}$.
- Expanding the valid pointwise product $(\frac{1}{2} + \delta + \epsilon s_0)(\frac{1}{2} - \delta - \epsilon s_m) \ge 0$ ($\epsilon \in \{-1, +1\}$) and taking expectation under $\overline{W}$:
  $$0 \le \mathbb{E}\left[\frac{1}{4} - \delta^2\right] + \epsilon\,\mathbb{E}\left[\left(\frac{1}{2} - \delta\right)s_0\right] - \epsilon\,\mathbb{E}\left[\left(\frac{1}{2} + \delta\right)s_m\right] - \mathbb{E}[s_0 s_m] = \frac{1}{6} + \epsilon(m_{02} - 2 m_{12}) - m_{2, N-1}.$$
- Moving the moment terms to the LHS **MUST negate $-m_{2, N-1}$ to $+m_{2, N-1}$**:
  $$\text{TRUE INEQUALITIES:} \qquad \pm (m_{02} - 2 m_{12}) \mathbf{+} m_{2, N-1} \le \frac{1}{6}.$$
- Instead, the solver origin [`test_sota_killer_lb.py`](outputs/wave9_20261212/erdos36_sota_push/test_sota_killer_lb.py#L226-L228) and all downstream solvers/verifiers coded **MINUS $m_{2, N-1}$**:
  $$\text{CODED FALSE INEQUALITIES:} \qquad \text{Row 6: } (m_{02} - 2 m_{12}) \mathbf{-} m_{2, N-1} \le \frac{1}{6}, \qquad \text{Row 7: } -(m_{02} - 2 m_{12}) \mathbf{-} m_{2, N-1} \le \frac{1}{6}.$$

#### Exact Closed-Form Rational Counterexamples (Verified in [`audit_erdos36_row6_and_ub.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/audit_erdos36_row6_and_ub.py))
1. **Counterexample to Row 7 (`d_bnd[7]`) inside Leaf 38 (`[7/15, 1/2]`, where `d_bnd[7] = 0.11904843`):**
   Take $f(t) = \mathbf{1}_{[0, 1]}(t)$ ($u = -1$ on $[-1, 0)$, $+1$ on $[0, 1]$, $\int_{-1}^1 f = 1$, $c = 1/2 \in [7/15, 1/2]$, complement-reflection invariant $\tilde{u} = u$ so $\overline{W} = W$). For every $m \ge 2$ and $\delta \in [-1/2, 1/2]$, $s_0(\delta) = -(\frac{1}{2} + \delta)$ and $s_m(\delta) = +(\frac{1}{2} - \delta)$, hence
   $$m_{02} = -\frac{1}{2}, \qquad m_{12} = -\frac{1}{12}, \qquad m_{2, N-1} = -\frac{1}{6}.$$
   Evaluating coded Row 7 yields $-\left(-\frac{1}{2} + \frac{1}{6}\right) - \left(-\frac{1}{6}\right) = \mathbf{\frac{1}{2} > \frac{1}{6}}$ (**violated by $+\frac{1}{3}$**; corrected $+m_{2, N-1}$ gives $\frac{1}{6} \le \frac{1}{6}$, exact!).
2. **Counterexample to Row 6 (`d_bnd[6]`) inside Leaf 9 (`[1/250, 1/200]`, where `d_bnd[6] = 2.707e-9 > 0`):**
   Take $f(t) = \mathbf{1}_{[-1, -71/100) \cup [0, 71/100)}(t)$ ($u$ odd, $\int_{-1}^1 f = 1$, $c = (71/100)^2 - 1/2 = 41/10000 \in [1/250, 1/200]$, $\tilde{u} = u$). For $m = 36$ ($h = 1/18 < 29/100$), $s_0(\delta) = +(\frac{1}{2} + \delta)$ and $s_m(\delta) = -(\frac{1}{2} - \delta)$, giving $m_{02} = \frac{1}{2}$, $m_{12} = \frac{1}{12}$, $m_{2, N-1} = -\frac{1}{6}$, so coded Row 6 yields $\mathbf{\frac{1}{2} > \frac{1}{6}}$ (**violated by $+\frac{1}{3}$**; corrected $+m_{2, N-1}$ gives $\frac{1}{6} \le \frac{1}{6}$, exact!).

#### Impact Across All 39 Leaves ([`audit_erdos36_defect_deepdive.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/audit_erdos36_defect_deepdive.py))
- **Leaves 0–4 (`[0, 1/1000]`):** `d_bnd[6] == 0` AND `d_bnd[7] == 0` identically (**ZERO contamination!**).
- **Leaves 5–14, 17, 19–28 (21 leaves):** Small nonzero multipliers `d_bnd[6], d_bnd[7]` $\in [5.8 \times 10^{-11}, 1.5 \times 10^{-8}]$ on false inequalities.
- **Leaves 29–38 (`[1/6, 1/2]`, 10 leaves):** Large nonzero `d_bnd[7]` from `6.14e-4` (Leaf 29) up to **`0.119048`** (Leaf 38). Removing (`zeroed`) or sign-fixing (`+m2n`) `d_bnd[6..7]` causes **$S_E$ to lose positive definiteness on ALL 10 leaves 29–38**:

| Leaf | Interval $[c_L, c_U]$ | `d_bnd[7]` | $\lambda_{\min}(S_E)$ (coded) | $\lambda_{\min}(S_E)$ (zeroed) | $\lambda_{\min}(S_E)$ (sign-fixed `+m2n`) |
| ---: | :--- | ---: | ---: | ---: | ---: |
| 29 | `[1/6, 1/5]` | `6.137e-4` | `+5.39e-10` | **`-2.79e-4`** | **`-4.19e-4`** |
| 33 | `[3/10, 1/3]` | `6.568e-3` | `+4.72e-9` | **`-3.47e-3`** | **`-6.22e-3`** |
| 36 | `[2/5, 13/30]` | `1.921e-2` | `+1.50e-9` | **`-8.45e-3`** | **`-1.73e-2`** |
| 37 | `[13/30, 7/15]` | `5.814e-2` | `+1.97e-9` | **`-3.68e-2`** | **`-6.11e-2`** |
| 38 | `[7/15, 1/2]` | **`1.190e-1`** | `+4.09e-9` | **`-5.72e-2`** | **`-1.14e-1`** |

- **Why All 4 Wave-9 Verifiers Missed It:** Verifiers 1–3 (`mpmath50`, `WolframScript 15`, `JordanSolver`) shared the same algebraically flipped formula for `d_bnd[6..7]`, while Verifier 4 (`verify_lb_adversarial_primal.py`) only tested 4 near-$c=0$ witnesses and omitted unit tests for `d_bnd[0..7]`, `rlt_active`, and `sub_active`.

### B.2 Verification of ALL 5 Headline Mechanisms & Clean-Room Audit of Leaves 0–4
Crucially, our clean-room first-principles derivation and 25-function stress test ([`audit_erdos36_soundness.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/audit_erdos36_soundness.py)) confirm that **EVERY OTHER MECHANISM in the Erdős #36 proof is 100% mathematically sound**:
1. **Exact 39-interval cover of $[0, 1/2]$ & reflection symmetry $f(t) \mapsto f(-t)$:** Contiguous from `0` to `1/2` with zero gaps; reflection negates $c$ while reversing $M(x) \mapsto M(-x)$ and preserving $\sup M$. **SOUND.**
2. **Symmetry basis $(Q_e, Q_o)$ & exact zero-discretization hat coupling $L_k(M) = T_k + \langle A_k, \overline{W}\rangle$:** Exact complement-reflection symmetrization $\overline{W} = \frac{1}{2}(W(f) + J W(f) J)$ requires **zero** symmetry assumption on $f$; hat-coupling residual $= O(10^{-16})$ across all lags. **SOUND.**
3. **Continuous linear-weighted Bernoulli scaling ($k \le 128$) & shift-difference subadditivity (`sm in {-1, 0, +1}`):** Derived pointwise identity $a(1-b) + b(1-c) - a(1-c) = b(1-a)(1-c) + a(1-b)c \ge 0$ for all $a, b, c \in [0, 1]$ and convexity of $[-1, 1]$, proving $M(x+y) \le M(x) + M(y)$ separately on $[0, \infty)$ and $(-\infty, 0]$; all `scale_R`, `scale_L`, and `shift` dual ramp weights match exact signs and factors ($k^2$). **25/25 PASS. SOUND.**
4. **Extended-spin cut-polytope facets (`rlt_active`, `tri_active`, `hyp_active` on $U \in [-1, 1]^{m+3}$):** Because every triangle/hypermetric inequality has **no diagonal squares $u_a^2$** on distinct coordinates, it is **multilinear** on $[-1, 1]^{m+3}$, hence achieves its minimum at a Boolean corner $\{-1, +1\}^{m+3}$, where odd-sum $\sum b_a \equiv 1 \pmod 2$ forces $((\sum b_a u_a)^2 - 1)/2 \ge 0$. All `d_bnd[0..5]` and `rlt_active` (including $\delta$-coupled `sub_t in 4..7`) are exact. **25/25 PASS. SOUND.**
5. **Exact $L^2([-1, 1])$ Bessel Moment-Variance Inequality (`d_bessel`):** Derived every single constant ($\frac{h^2}{6}$ from $c_0^3 + (m-1) + c_m^3 = m - \frac{3}{4} + 3\delta^2 \le m$, $\int (u - \bar{u})^2 \le 2 - h \sum s_i^2$, boundary residual $\mathbb{E}[e_{\text{bnd}}^2] \le \frac{h^4}{48}$, Young splitting $(\alpha, \beta)$). Holds for ALL measurable $f : [-1, 1] \to [0, 1]$ (including fractional $f \in (0, 1)$). **25/25 PASS (`min_bessel_slack = +1.02e-7 > 0`). SOUND.**
6. **Clean-Room 80-dps `mpmath.iv` Audit of Bottleneck Leaves 0–4 ([`audit_erdos36_leaves04_mpmath.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/audit_erdos36_leaves04_mpmath.py)):** Strictly asserting `d_bnd[6] == d_bnd[7] == 0`, ALL 5 bottleneck leaves covering $c \in [0, 1/1000]$ **PASS** at $\mu_0 = \frac{19031817}{50000000} = 0.38063634$:
   - **Leaf 0** `[0, 1/10000]` ($m=400$): `PD=(True, True)`, pivots `(1.152e-9, 1.134e-9)`, margin **`+2.34328529874e-8`**
   - **Leaf 1** `[1/10000, 1/5000]` ($m=400$): `PD=(True, True)`, pivots `(8.096e-11, 3.104e-10)`, margin **`+7.73973981585e-7`**
   - **Leaf 2** `[1/5000, 7/20000]` ($m=252$): `PD=(True, True)`, pivots `(1.607e-10, 5.564e-10)`, margin **`+1.80969826938e-6`**
   - **Leaf 3** `[7/20000, 1/2000]` ($m=252$): `PD=(True, True)`, pivots `(1.850e-10, 6.824e-10)`, margin **`+5.66284966552e-6`**
   - **Leaf 4** `[1/2000, 1/1000]` ($m=200$): `PD=(True, True)`, pivots `(2.770e-10, 7.260e-10)`, margin **`+8.6483788974e-6`**

### B.3 Mandatory Surgical Remediation Before Publishing Erdős #36
Because the sole bottleneck Leaves 0–4 (`[0, 1/1000]`) are **completely uncontaminated** and all 5 headline mathematical mechanisms are **100% sound**, the `19031817/50000000 = 0.3806363400` world record can be **fully rescued in under 1 minute without losing a single digit**:
1. Fix the sign `-m2n` $\to$ `+m2n` in `d_bnd[6]` and `d_bnd[7]` across the solver (`2*B2e + m2ne`, `-2*B2e + m2ne`) and ALL THREE verifiers (`verify_lb_mpmath50.py` lines 266–271, `verify_lb_wolfram15.wl` lines 181–182, `verify_lb_jordansolver.jl` lines 195–200).
2. Re-solve **ONLY** the fast outer Leaves 5–38 ($m = 24\text{--}100$, whose true dual bounds sit `+2.8e-5` to `+0.06+` above `0.38063634`), keep clean Leaves 0–4 intact, and re-run all 4 verifiers (expanding Verifier 4 to unit-test ALL 8 `d_bnd` rows on $f = \mathbf{1}_{[0,1]}$ and $f = \mathbf{1}_{[-1, -0.71) \cup [0, 0.71)}$).
3. Until that re-solve and re-certification is complete, **DO NOT PUBLISH** the pre-repair `erdos36_wr_certs.json` (`582ce592...`).

---

## POST-REPAIR RE-AUDIT ADDENDUM (`E36-DEFECT-01` RESOLVED) — **`SOUND_VERIFIED`**

Following our rejection of the pre-repair Erdős #36 bundle (`582ce592...`), Subagent 3 (`ef5c6799`) applied the exact surgical fix (`-m2n -> +m2n` in `d_bnd[6..7]` across production solvers and all 4 verifiers), preserved uncontaminated Leaves 0–4 unchanged, re-solved outer Leaves 5–38, and regenerated [`erdos36_wr_certs.json`](outputs/wave9_20261212/erdos36_sota_push/erdos36_wr_certs.json) with new SHA-256 `7ca0895d42656826cfdccb312bd8c834df15198bd1575383921e022725fce910`.

We performed a **100% independent, zero-shared-code clean-room re-audit** of the repaired bundle and all 4 patched verifiers:

### R.1 Source Inspection of All 4 Patched Verifiers & Production Solvers
- **[`verify_lb_mpmath50.py`](outputs/wave9_20261212/erdos36_sota_push/verify_lb_mpmath50.py#L266-L271):** Confirmed `+dv` on `(Qe_rows[2], Qe_rows[N - 1])` and `(Qo_rows[2], Qo_rows[N - 1])` in both `r_idx == 6` and `r_idx == 7`.
- **[`verify_lb_wolfram15.wl`](outputs/wave9_20261212/erdos36_sota_push/verify_lb_wolfram15.wl#L181-L182):** Confirmed `+dv` on `(QeR[[3]], QeR[[nn]])` and `(QoR[[3]], QoR[[nn]])` in both `Switch` cases `7` and `8`.
- **[`verify_lb_jordansolver.jl`](outputs/wave9_20261212/erdos36_sota_push/verify_lb_jordansolver.jl#L195-L200):** Confirmed `+dv` on `(Qe[3], Qe[N])` and `(Qo[3], Qo[N])` in both `r0 == 6` and `r0 == 7`.
- **[`verify_lb_adversarial_primal.py`](outputs/wave9_20261212/erdos36_sota_push/verify_lb_adversarial_primal.py#L187-L290):** Confirmed unit tests for ALL 8 `d_bnd[0..7]` rows with corrected `+m2n`, all active `rlt_active` rows, AND both exact referee counterexamples (`Counterex_Leaf38` $f = \mathbf{1}_{[0,1]}$, `Counterex_Leaf09` $f = \mathbf{1}_{[-1,-0.71)\cup[0,0.71)}$).
- **Production solvers (`run_m400_*.py`):** Confirmed `2*B2e + m2ne, -2*B2e + m2ne` with zero leftover `-m2n`.
- **4/4 Updated Receipt SHA-256 Verification ([`reaudit_erdos36_stress_and_receipts.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/reaudit_erdos36_stress_and_receipts.py)):**
  - `verify_lb_mpmath50_receipt.json` (`be85aa7ebcd62d0c...`): `certs_sha256 == 7ca0895d...`, `all_intervals_passed == true`
  - `verify_lb_wolfram15_receipt.json` (`f21cb5fabf78f18a...`): `all_intervals_passed == true`, `max_margin_diff_vs_mpmath <= 5.55e-17`
  - `verify_lb_jordansolver_receipt.json` (`080ca044cb0b204e...`): `certs_sha256 == 7ca0895d...`, `all_strict_pd_exact_rational == true` (`78/78` matrices)
  - `verify_lb_adversarial_primal_receipt.json` (`3c89fd26d3393f7a...`): `all_witnesses_passed == true` (`6/6` witnesses including both referee counterexamples).

### R.2 Clean-Room 80-dps Outward `mpmath.iv` Audit Across ALL 39/39 Leaves (78/78 Matrices)
Run independently from scratch in [`reaudit_erdos36_all39_mpmath.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/reaudit_erdos36_all39_mpmath.py) (`220.25s`, zero shared code):
- **SHA-256 Match:** `7ca0895d42656826cfdccb312bd8c834df15198bd1575383921e022725fce910` (exact).
- **39-Interval Partition Cover:** Contiguous exact rational cover of $[0, 1/2]$ with zero gaps.
- **Bottleneck Integrity:** Leaves 0–4 (`[0, 1/1000]`) preserved cleanly with `d_bnd[6] == d_bnd[7] == 0`.
- **Full 39/39 Leaf & 78/78 Matrix Strict-PD + Positive-Margin Verification at $\mu_0 = \frac{19031817}{50000000} = 0.3806363400$:** **39/39 PASS, 78/78 strictly PD** (`min_piv_lo > 0` on every pivot of every matrix):

| Leaf | Interval $[c_L, c_U]$ | $m$ | Clean-Room 80-dps Min Pivots $(S_E, S_O)$ | Certified Margin above `19031817/50000000` | `d_bnd[6..7]` | Status |
| ---: | :--- | ---: | :--- | ---: | :--- | :--- |
| **0** *(binding)* | `[0, 1/10000]` | 400 | `(1.152e-9, 1.134e-9)` | **`+2.34328529874e-8`** | `(0, 0)` | **PASS** |
| **1** | `[1/10000, 1/5000]` | 400 | `(8.096e-11, 3.104e-10)` | `+7.73973981585e-7` | `(0, 0)` | **PASS** |
| **2** | `[1/5000, 7/20000]` | 252 | `(1.607e-10, 5.564e-10)` | `+1.80969826938e-6` | `(0, 0)` | **PASS** |
| **3** | `[7/20000, 1/2000]` | 252 | `(1.850e-10, 6.824e-10)` | `+5.66284966552e-6` | `(0, 0)` | **PASS** |
| **4** | `[1/2000, 1/1000]` | 200 | `(2.770e-10, 7.260e-10)` | `+8.64837889740e-6` | `(0, 0)` | **PASS** |
| **5** *(re-solved)* | `[1/1000, 3/2000]` | 100 | `(8.139e-10, 4.702e-9)` | `+2.78155482065e-5` | `(6.62e-5, 7.58e-5)` | **PASS** |
| **29** *(re-solved)* | `[1/6, 1/5]` | 24 | `(3.648e-9, 2.384e-8)` | `+0.0631031445825` | `(4.07e-10, 5.80e-4)` | **PASS** |
| **37** *(re-solved)* | `[13/30, 7/15]` | 24 | `(2.553e-8, 1.353e-8)` | `+0.26714095402` | `(0, 3.99e-2)` | **PASS** |
| **38** *(re-solved)* | `[7/15, 1/2]` | 24 | `(1.419e-8, 2.198e-8)` | `+0.448807591265` | `(0, 9.90e-2)` | **PASS** |

### R.3 Post-Repair 26-Function Adversarial Stress Test
Run independently in [`reaudit_erdos36_stress_and_receipts.py`](outputs/wave10_20261212/wr_adversarial_soundness_audit/scripts/reaudit_erdos36_stress_and_receipts.py) (`28.68s`):
- **26/26 PASS (`0` violations across ALL constraints: `U`, `diag`, ALL 8 `d_bnd[0..7]`, `rlt_active`, `tri_active`, `hyp_active`, exact hat coupling, `sub_active`, `d_bessel`, and weak duality $\int P M - \text{RHS} \ge 0$)!**
- **Both exact referee counterexamples now pass cleanly at tight zero slack:**
  - `01_cex_row7_1_on_0_1_LEAF38` ($f = \mathbf{1}_{[0, 1]}$): `min_bnd8 = -9.992e-16`, `hat_err = 4.13e-16`, `WD_gap = +0.146546` (**PASS**)
  - `02_cex_row6_71pct_odd_LEAF9` ($f = \mathbf{1}_{[-1, -0.71) \cup [0, 0.71)}$): `min_bnd8 = -1.332e-15`, `hat_err = 4.00e-08`, `WD_gap = +0.101844` (**PASS**)
  - `26_Wave9_UB_N16384` (Leaf 0): `min_bnd8 = -4.996e-16`, `hat_err = 1.83e-11`, `WD_gap = +0.000103` (**PASS**)

### Final Post-Repair Referee Verdict (Both Headline World Records)
- **Claim 1 ($C_{1a} \ge \frac{701}{500} = 1.402$ & $C_{1a} \le 1.502664613334416177\dots$):** **`SOUND_VERIFIED`**
- **Claim 2 (Repaired Erdős #36 $C_{1b} > \frac{19031817}{50000000} = 0.3806363400$, SHA `7ca0895d...` & UB $\le 0.38088177935347226711$):** **`SOUND_VERIFIED`**

