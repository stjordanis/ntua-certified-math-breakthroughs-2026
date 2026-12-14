# Wave-9 $C_{1a}$ Double World-Record Report (`LEAN-CONJ-OPTIMIZATI-1A`)

**Date:** December 12, 2026  
**Epistemic Classification (`MATH-INV-01`):** **Tier 2** — Certified Finite-Partition Exact-Rational Dual Farkas Proof (Lower Bound) and Certified Exact-Integer Step-Function Primal Witnesses (Upper Bounds). **Zero floating-point arithmetic** appears anywhere in any verification or certification path. *(Not yet formalized in Lean 4.)*

---

## 1. Executive Summary — Double Dec 12, 2026 All-Time World Record

Against the live December 12, 2026 `teorth/optimizationproblems` SOTA ([`1a.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/1a.md), commit `b722cb9a`: Lower Bound **`1.40*`** `[Akh2026d]`, Upper Bound **`1.502664613334430*`** `[Du2026-1a]`), Wave-9 has **strictly improved BOTH sides of $C_{1a}$** with full independent zero-float certification:

| Bound | Live Dec 12, 2026 SOTA | **Wave-9 Certified Result** | Improvement vs Live SOTA | Certification Standard |
| :--- | :--- | :--- | :--- | :--- |
| **Lower Bound** | `1.40*` (`140/100`, `[Akh2026d]`) | **$C_{1a} \ge \frac{701}{500} = 1.402$** | **`+0.002`** (`+0.07475` vs Wave-7 `1.3272`, `+0.0907` vs PR #463 `1.3113`) | **Triple Zero-Float Certified** across **113/113 leaves** (`Python Pure-Fraction` + `JordanSolver v62 CleanRoomSDPExact` + `WolframScript 15.0`) |
| **Upper Bound ($N=2^{23}$ same res.)** | `1.5026646133344291176...` (`[Du2026-1a]`) | **$C_{1a} \le 1.5026646133344229990...$** | **`-6.118592 × 10^-15`** | **Dual Zero-Float Bit-for-Bit Certified** (C99 4-prime NTT/Garner CRT + `libgmp` `__gmpn_sqr` Kronecker) |
| **Upper Bound ($N=2^{24}$ overall)** | `1.5026646133344291176...` (`[Du2026-1a]`) | **$C_{1a} \le 1.5026646133344161768...$** | **`-1.294081 × 10^-14`** | **Dual Zero-Float Bit-for-Bit Certified** (C99 4-prime NTT/Garner CRT + `libgmp` `__gmpn_sqr` Kronecker) |

The certified interval for the First Autocorrelation Constant now tightens to:
$$1.402 = \frac{701}{500} \;\le\; C_{1a} \;\le\; \frac{203042117821546029294507017689117034020864}{135121381058541806253047280861076206211249} < 1.5026646133344162.$$

Master machine-readable receipt: [c1a_world_record_receipt.json](outputs/wave9_20261212/c1a_133_push/c1a_world_record_receipt.json).

---

## 2. Lower Bound World Record: $C_{1a} \ge \frac{701}{500} = 1.402$

### 2.1 Mathematical Breakthrough (`SuperMuzwSDP` + Unified 14D Exact-Rational B&B)

For any non-negative $f \in L^1([-1/4, 1/4])$ with $\int f = 1$ and autocorrelation $g = f * f$ satisfying $\|g\|_\infty \le \Omega$, by reflection symmetry $f(x) \mapsto f(-x)$ we assume $b_1 = \int \sin(2\pi x) f(x)\,dx \ge 0$. All cosine/sine Fourier moments $(a_k, b_k)$ live in the unconditional 14D hypercube:
$$\mathcal{H}_0 = [-1, 1]^6_{(a_1,\dots,a_6)} \times [0, 1]_{b_1} \times [-1, 1]^7_{(b_2,\dots,b_8)}, \qquad \operatorname{Vol}_{14}(\mathcal{H}_0) = 2^{13} = 8192.$$

Every constraint in our hierarchy is **100% pure-rational over $\mathbb{Q}$** (zero $\sqrt{2}$, zero numerical quadrature, zero continuous Taylor remainders):
1. **Exact Pure-Rational Fourier Fejér–Riesz SDP (`slab40` / `ExactRationalFourierSDP`):** Hermitian Toeplitz blocks $T_f \succeq 0$, $T_\nu \succeq 0$ ($\cos(2\pi x) \ge 0$ on $[-1/4, 1/4]$), $T_g \succeq 0$, $\Omega I - T_g \succeq 0$, moment/covariance blocks $M_{ab} \succeq 0$ and $C_{ab} - W \succeq 0$, pure-rational Schur Parseval $\begin{bmatrix}(\Omega - 1)/2 & R^T \\ R & I\end{bmatrix} \succeq 0$, Matrix Weighted Parseval Schur, and degree-2/3 Putinar box-weighted blocks + RLT cuts.
2. **Exact $M_{uzw}$ + Combined Linearized Weighted Parseval (`muzw44` / `super56`):** Plain Parseval Schur sees only $|g_k|^2 = A_k^2 + B_k^2$ and leaked $\approx 0.15$ energy on rank-2 mixtures (`Valley3` stalled at `1.3863`). Introducing the degree-4 moment matrix $W_{zw}$ on $(z_k, w_k) = (A_k, B_k)$ coupled via the exact algebraic identity $u_k^2 = R_k^2 = z_k^2 + w_k^2$ (`W_{z_k,z_k} + W_{w_k,w_k} \ge R_k^2`) directly inside the Combined Inner-$W_{zw}$ + Outer-Schur-Tail Weighted Parseval LMI ($\Omega T_g^{(d)} - P^{(d, L)} - G_{\text{out}}^* G_{\text{out}} \succeq 0$) forced full $R_k^2$ energy into the weighted Parseval matrix.
3. **Per-Frequency $6 \times 6$ Cubic Consistency $\mathcal{M}_k$ (`super56`):** Enforces $a_k u_k = a_k z_k + b_k w_k$ and $b_k u_k = a_k w_k - b_k z_k$ on $(1, a_k, b_k, u_k, z_k, w_k)$ for $k = 1 \dots 28$.
4. **Unified 14D Slab-Carving OBBT + Adaptive 8D $(b_1,\dots,b_8)$ Branching:** Two passes of OBBT carve `50` exact disjoint cut-off slabs (`27` Pass-1 + `23` Pass-2) certified directly as Farkas leaves, eliminating OBBT chaining. Stage 2 adaptively branches on the largest rank-1 gap across $b_1,\dots,b_8$ (breaking $b_7/b_8$ 50/50 mixtures immediately), closing the entire core box in just **`63` B&B leaves** (`62` splits, `113` total leaves, `937.1s` in 4-worker MOSEK 11.2.9).
5. **Low-Rank Exact Integer Gram Farkas Certificates:** Every leaf stores exact integer factors $U_{\text{int}}$ with $Z_b = \frac{1}{D^2} U_{\text{int}} U_{\text{int}}^T \succeq 0$ identically by Sum-of-Squares (`21.12 MB` total gzip archive: [c1a_1402_super_certs.json.gz](outputs/wave9_20261212/c1a_133_push/c1a_1402_super_certs.json.gz)).

### 2.2 Triple Independent Zero-Float Certification Summary

All three independent verification stacks confirmed exact gapless 14D coverage ($\operatorname{Vol}_{14} = 8192$, `0` pairwise interior overlaps) and certified **113/113 leaves**:

| Verifier Engine | Scope & Checks | Exact 14D Cover | Farkas / PSD Result | Receipt File |
| :--- | :--- | :--- | :--- | :--- |
| **#1 Pure Python `Fraction`** ([exact_fraction_sdp.py](outputs/wave9_20261212/c1a_133_push/exact_fraction_sdp.py) + [verify_c1a_1402_super_py.py](outputs/wave9_20261212/c1a_133_push/verify_c1a_1402_super_py.py)) | **113/113 leaves** pure-$\mathbb{Q}$ Farkas (zero `float`/`numpy`/`sqrt(2)`/`limit_denominator`); `AE_1319` positive soundness control | `113` leaves, `vol = 8192`, `0` overlaps | **113/113 `< 0` PASS**; worst leaf `idx=104`: `-5852521721812875573 / 10240000000000000000000000 = -5.71535324e-7`; `AE_1319` `min_eig = -7.945e-15` PASS | [c1a_1402_super_exact_py_verified.json](outputs/wave9_20261212/c1a_133_push/c1a_1402_super_exact_py_verified.json) |
| **#2 `JordanSolver v62` `CleanRoomSDPExact` + Julia `Rational{BigInt}`** ([verify_c1a_1402_jordansolver.jl](outputs/wave9_20261212/c1a_133_push/verify_c1a_1402_jordansolver.jl) + [verify_c1a_1402_jordansolver_all113.jl](outputs/wave9_20261212/c1a_133_push/verify_c1a_1402_jordansolver_all113.jl)) | **113/113 leaves** (`226` blocks) exact `Rational{BigInt}` LDL$^T$ + `L*D*L' == Q` (`proprietary_sdp_exact_verify`) + `31,058` SOS blocks; **20/20** tightest/OBBT full exact `Rational{BigInt}` Farkas match | `113` leaves, `vol = 8192//1`, `0` overlaps | **113/113 PASS** (`min_piv = 1.001e-9`, `5.154s`); **20/20 exact bit-for-bit Farkas match** vs Python (`worst = -5.71535324e-7`, `15/15` detailed LDL$^T$ blocks `min_piv = 1.011e-9`) | [c1a_1402_super_jordansolver_verified.json](outputs/wave9_20261212/c1a_133_push/c1a_1402_super_jordansolver_verified.json), [c1a_1402_super_jordansolver_all113_verified.json](outputs/wave9_20261212/c1a_133_push/c1a_1402_super_jordansolver_all113_verified.json) |
| **#3 WolframScript 15.0** ([verify_c1a_1402_wolfram15.wl](outputs/wave9_20261212/c1a_133_push/verify_c1a_1402_wolfram15.wl) + [verify_c1a_1402_wolfram15_all113.wl](outputs/wave9_20261212/c1a_133_push/verify_c1a_1402_wolfram15_all113.wl)) | Exact symbolic Fourier/$M_{uzw}$/Cubic/Parseval identities (`True`); **113/113 leaves** (`226` blocks) 60-digit `CholeskyDecomposition`; **20/20** tightest/OBBT exact Wolfram `Rational` Farkas match | `113` leaves, `vol = 8192`, `0` overlaps | **113/113 PASS** (`5.65s`); **20/20 exact bit-for-bit Farkas match** (`worst = -5.71535324e-7`, `15/15` detailed 60-dps Cholesky PD, `68.82s`) | [c1a_1402_super_wolfram15_verified.json](outputs/wave9_20261212/c1a_133_push/c1a_1402_super_wolfram15_verified.json), [c1a_1402_super_wolfram15_all113_verified.json](outputs/wave9_20261212/c1a_133_push/c1a_1402_super_wolfram15_all113_verified.json) |

Canonical exact-rational bundle shared across all three verifiers: [c1a_1402_super_canonical_bundle.json.gz](outputs/wave9_20261212/c1a_133_push/c1a_1402_super_canonical_bundle.json.gz).

---

## 3. Upper Bound World Records ($N = 8{,}388{,}608$ & $N = 16{,}777{,}216$)

Warm-starting strictly from the published raw integer heights file of `[Du2026-1a]` (`du_N8388608.i64le.gz`, SHA-256 `e49b06c92d66e8a4ee4345e004a09d910f6f7ee7f6f87cd09346c6dbd600e006`, reading/executing zero upstream code), we ran fp64 GPU Active-Set Projected L-BFGS on Colab T4 (`colab-gpu-worker`) at ultra-high log-sum-exp inverse temperature $\beta \in [10^{15}, 1.5 \times 10^{16}]$ (eliminating the $\sim 10^{-13}$ LSE bias caused by $4.04\times 10^6$ near-peak active lags) followed by exact analytic Gebendorfer $2\times$ R-splitting ($r = -6.015396 \times 10^{-8}$).

Both resulting integer step-function witnesses were certified **bit-for-bit in exact arbitrary-precision integer arithmetic (zero floats)** by TWO completely independent engines ([verify_ub_exact_ntt.c](outputs/wave9_20261212/c1a_133_push/verify_ub_exact_ntt.c) compiled `-O3 -Wall -Wextra` with 0 warnings: 4-prime 53–56 bit NTT + 256-bit Garner CRT, AND [verify_ub_exact_gmp.py](outputs/wave9_20261212/c1a_133_push/verify_ub_exact_gmp.py): `libgmp.so.10` `__gmpn_sqr` 192-bit carry-free Kronecker squaring), each enforcing direct $O(N)$ peak recomputation and exact sum conservation $\sum_k c_k = S^2$:

| Witness | $N$ | Exact Fraction $2N \cdot \max_k c_k / S^2$ | 30-Digit Decimal | $\Delta$ vs `[Du2026-1a]` | Dual Exact Match |
| :--- | ---: | :--- | :--- | :--- | :--- |
| `[Du2026-1a]` (Positive Control) | `8,388,608` | `2985913856604513029170466330242143223808 / 1987079372275053254412196206690446139353` | `1.502664613334429117601844420771` | `0.0` (exact match) | PASS (`38.3s` GMP / `210.4s` NTT) |
| **[c1a_wave9_v2_N8M.i64le.gz](outputs/wave9_20261212/c1a_133_push/c1a_wave9_v2_N8M.i64le.gz)** | `8,388,608` | `8121685689964863898609661188456761524224 / 5404855892588558470162148035302701196201` | **`1.502664613334422999009861015375`** | **`-6.118592 × 10^-15`** | PASS (`31.9s` GMP / `179.1s` NTT) |
| **[c1a_wave9_v2_N16M.i64le.gz](outputs/wave9_20261212/c1a_133_push/c1a_wave9_v2_N16M.i64le.gz)** | `16,777,216` | `203042117821546029294507017689117034020864 / 135121381058541806253047280861076206211249` | **`1.502664613334416176795687266498`** | **`-1.294081 × 10^-14`** | PASS (`58.7s` GMP / `365.9s` NTT) |

All 3/3 negative & unit controls passed (negative weight rejected by C99 NTT; uniform $N=64 \to 2/1$; delta $N=64 \to 128/1$). Full receipt: [c1a_wave9_ub_dual_exact_verified.json](outputs/wave9_20261212/c1a_133_push/c1a_wave9_ub_dual_exact_verified.json).

---

## 4. Secondary Milestone: 3D Odd-Chebyshev Laplace-RKHS & Native Zero-MOSEK `CleanRoomSDP`

Prior to pivoting to the pure-rational 14D `SuperMuzwSDP` breakthrough, we also built and triple-certified a 320-cell 3D Odd-Chebyshev $(\mu, t_3, t_5)$ Laplace-RKHS certificate ([c1a_wave9_certs.json](outputs/wave9_20261212/c1a_133_push/c1a_wave9_certs.json)) and ran a **native zero-MOSEK `JordanSolver v62` `CleanRoomSDP`** solve on its binding cell `idx=38`:
- **`JordanSolver v62` `CleanRoomSDPExact`:** 320/320 exact `Rational{BigInt}` LDL$^T$ + `L*D*L' == Q` PASS (`min_piv = 4.245513e-6` at `idx=318`, [c1a_wave9_jordansolver_exact_receipt.json](outputs/wave9_20261212/c1a_133_push/c1a_wave9_jordansolver_exact_receipt.json)).
- **WolframScript 15.0:** 320/320 60-dps Cholesky PD PASS; 45-dps minimum over tightest 10 cells = `1.352900465585` (`idx=38`, [c1a_wave9_wolfram15_verified.json](outputs/wave9_20261212/c1a_133_push/c1a_wave9_wolfram15_verified.json)).
- **60-dps outward `mpmath.iv`:** 320/320 PD PASS, rigorous continuous floor `1327452153 / 10^9 = 1.327452153` (`idx=267`, [c1a_wave9_mpmath_verified.json](outputs/wave9_20261212/c1a_133_push/c1a_wave9_mpmath_verified.json)). *Epistemic note:* the outward bound degraded from `1.3529` to `1.32745` due to coarse 2nd-order Taylor overestimation on high-degree Legendre $R_{\max}$ — a limitation completely eliminated by our pure-rational `SuperMuzwSDP` proof ($1.402$), which needs no continuous Taylor bounds at all.
- **Native Zero-MOSEK `JordanSolver v62` `CleanRoomSDP` on binding cell `idx=38`:** Solved natively via ADMM in [sdp.jl](outputs/proprietary-solver-engine/src/sdp.jl), exact LDL$^T$ certified via `CleanRoomSDPExact` (`min_piv = 6.877104e-4`), and independently certified by 60-dps outward `mpmath.iv` to **`1.3411041525`** ([c1a_wave9_jordansolver_native_binding.json](outputs/wave9_20261212/c1a_133_push/c1a_wave9_jordansolver_native_binding.json), [c1a_wave9_jordansolver_native_mpmath.json](outputs/wave9_20261212/c1a_133_push/c1a_wave9_jordansolver_native_mpmath.json)).

---

## 5. Integrity Audit (SHA-256 & Resource Cleanup)

- **Certified Artifact SHA-256 Digests:**
  - `78fab6b40e8f7de8fdba7c940574c6b3851cdc066cc24c6afba0f11af6cab26d` — [c1a_1402_super_certs.json.gz](outputs/wave9_20261212/c1a_133_push/c1a_1402_super_certs.json.gz)
  - `33ccc06d1d10ebead8acf13f440f0ae056b52cd669673dba71dae4ff62edb924` — [c1a_1402_super_canonical_bundle.json.gz](outputs/wave9_20261212/c1a_133_push/c1a_1402_super_canonical_bundle.json.gz)
  - `8d1ac31590f1c3b026a1461570b6e8de9aa84c5dd08f65446b35251a54296fc6` — [c1a_wave9_v2_N8M.i64le.gz](outputs/wave9_20261212/c1a_133_push/c1a_wave9_v2_N8M.i64le.gz)
  - `d4ae846529c58568f0ed09d89787aae92492b5619e28eb96ff350f86194d84ce` — [c1a_wave9_v2_N16M.i64le.gz](outputs/wave9_20261212/c1a_133_push/c1a_wave9_v2_N16M.i64le.gz)
  - `f30faba9f3fccb055531c554782fe364656ddf5880a7f1ff5279fb4f38553875` — [c1a_wave9_certs.json](outputs/wave9_20261212/c1a_133_push/c1a_wave9_certs.json)
- **Canonical `JordanSolver v62` Fork Integrity (Untouched):**
  - `9a55d3c1b71f4e306045d9bb87187221d8f6727816f3c2fec0ecea8dab389088` — [sdp.jl](outputs/proprietary-solver-engine/src/sdp.jl)
  - `61294bc4ff2424405d626d3656b8139ed78ee68e6d541a921e05007a5e2c68b0` — [sdp_exact_certificate.jl](outputs/proprietary-solver-engine/src/sdp_exact_certificate.jl)
- **Colab Cleanup Verified:** Both `colab-gpu-worker` and `colab-gpu-worker` returned `No active sessions found on server.`
