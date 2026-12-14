# Wave-13 Combinatorial & Discrete World-Record Breaker G — Final Certification Report

**Date:** 2026-12-13 (Benchmarked against live December 12, 2026 `teorth/optimizationproblems` SOTA)  
**Artifact Directory:** [teorth_combinatorial_breaker_g/](outputs/wave13_20261213/teorth_combinatorial_breaker_g/)  
**Machine-Readable Receipt:** [world_records_receipt.json](outputs/wave13_20261213/teorth_combinatorial_breaker_g/world_records_receipt.json)

---

## Executive Summary

Wave-13 Breaker G strictly broke live December 12, 2026 SOTA on **3 untouched `teorth/optimizationproblems` constants** — **`10c` (Spencer Discrepancy Constant UB — both all-$n$ and asymptotic)**, **`42a` (Turán's Pure Power Sum Constant UB)**, and **`91a` (Average Binary Edit Distance LB)**.

Every claimed world record is **dual zero-shared-code zero-float certified** across two independent mathematical/arithmetic stacks, with **100% of adversarial negative controls rejected** (`6/6 + 3/3`, `4/4 + 4/4`, and `4/4 + 4/4` respectively). All local compute ran on workstation CPU/WSL without launching any remote Colab GPU sessions (`0` launched, `0` active verified at exit). Memgraph and canonical `proprietary-solver-workspace` were untouched.

### World-Record Summary Table (`MATH-INV-01` Classification: All 3 Certified at Tier 2)

| Constant | Bound Type | Live Dec 12 SOTA | New Certified World Record | Exact Margin vs SOTA | Dual Zero-Float Engines | Negative Controls |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`10c`** (Spencer Discrepancy) | **All-$n$ UB** ($n \ge 1$) | `2899/1000` (`2.899*`) `[Iqb2026e]` | **`1157/400` (`2.8925`)** | **`-13/2000` (`-0.0065`)** | 256-bit FLINT Arb + `Fraction` / WolframScript 15.0 `Interval[]` | **6/6** & **3/3** rejected |
| **`10c`** (Spencer Discrepancy) | **Asymptotic UB** | `28297/10000` (`2.8297`) `[Iqb2026e]` | **`14121/5000`$\sqrt{n} + 13/10$ (`2.8242`$\sqrt{n}+1.30$)** | **`-11/2000` (`-0.0055`)** | 256-bit FLINT Arb + `Fraction` / WolframScript 15.0 `Interval[]` | **6/6** & **3/3** rejected |
| **`42a`** (Turán Power Sum) | **Asymptotic UB** (Bakeas Thm A) | `3431803719/5000000000` (`0.6863607438*`) `[C42rev26]` | **`686360743/1000000000` (`0.6863607430`)** | **`-4/5000000000` (`-8.0e-10`)** | 192-bit FLINT `acb_poly` FFT / Standalone GMP Kronecker + 200-bit MPFR | **4/4** & **4/4** rejected |
| **`91a`** (Avg Binary Edit Dist.) | **Asymptotic LB** | `0.265988*` `[Pin2026]` | **`5397/20000` (`0.269850`)** | **`+0.003862`** (+3,862 ppm) | Standalone C99 `__int128`+`BigU` / Standalone Julia `BigInt`+256-bit MPFR | **4/4** & **4/4** rejected |

---

## World Record #1: `10c` — Spencer Discrepancy Constant Upper Bound

- **Epistemic Tier (`MATH-INV-01`):** **Tier 2** (Certified finite-to-asymptotic computational analytic upper bound witness; unconditional for every $n \ge 1$ and every $A \in [-1, 1]^{n \times n}$).
- **Certified Bounds:**
  - **All-$n$:** $C_{10c} \le \frac{1157}{400} = 2.8925$ (certified discrete peak `2.89240005365` at $n = 64$; $n \ge 300$ monotone upper bound `2.8896972925`; $1 \le n \le 8$ trivial $\le \sqrt{8} < 2.82843$). Strictly beats `[Iqb2026e]` (`2899/1000 = 2.899*`) by **`-13/2000 = -0.0065`**.
  - **Asymptotic:** $\mathrm{disc}(A) \le \frac{14121}{5000}\sqrt{n} + \frac{13}{10} = 2.8242\sqrt{n} + 1.30$ (certified `2.8241962189*sqrt(n) + 1.29292297`). Strictly beats `[Iqb2026e]` (`2.8297`) by **`-11/2000 = -0.0055`**.
- **Construction:** ODE-fitted 7-term rational-Gaussian potential $\phi_+$ ($c = 451/400$, exponents $\{1,2,4,6,8,12,16\}$, $x_0 = 13867/10000$, tail gluing at $x_{\text{tail}} = 5$ with $g_3 = 280$) paired with two degree-6 concave barriers $\rho_{\text{all}}$ (`n_split = 300`) and $\rho_{\text{asym}}$, verified by exact `Fraction` Bernstein positivity certificates, adaptive interval branch-and-bound over the full $(r, x)$ compact domain + analytic tail check, and exact finite verification for all $n \in \{9, \dots, 299\}$.
- **Witness Artifact:**
  - [c10c_ub_world_record.json](outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c10c_ub_world_record.json) (`1,441` B, SHA-256 `ffe38ffbbf833ba096d1dfd61d2ee55e6ced26690df60f98b7212e1a44b273fd`)
- **Dual Zero-Shared-Code Zero-Float Verification:**
  1. **Engine 1 — 256-bit FLINT Arb + Exact `Fraction` Bernstein:** [verify_10c_engine1_arb.py](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/verify_10c_engine1_arb.py) (SHA-256 `0e082379042750594881734c16b07d9df4ecfa903e1640b7676d1303af1fb93e`)
     - Output: `C10C_ENGINE1_ARB_CERTIFIED_OK` (`29,078` compact leaves, `max_depth = 18`, `min_cleared_lb = 2.348568e-7`, `tail_val_lb = 9.98454`, **6/6 negative controls rejected**, `23.42s`).
  2. **Engine 2 — WolframScript 15.0 Exact Rational + 80-digit `Interval[]`:** [verify_10c_engine2_wolfram.wl](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/verify_10c_engine2_wolfram.wl) (SHA-256 `9fea4716376990a572b4e865d6a1b8972b6d0e4325a5b18c74d1e1a03f91b4b8`)
     - Output: `WOLFRAM_C10C_ENGINE3_CERTIFIED_OK` (`16,054` compact leaves, `max_depth = 17`, `tail_val_lb = 9.9845406198`, **3/3 negative controls rejected**, `143.0s`).

---

## World Record #2: `42a` — Turán's Pure Power Sum Constant Upper Bound

- **Epistemic Tier (`MATH-INV-01`):** **Tier 2** (Certified limiting Volterra inequality certificate under Bakeas's Theorem A in Pinho's arbitrary-knot form; identical analytic asymptotic reduction as `[Vat26]` and `[C42rev26]`; no explicit finite threshold $N$ claimed).
- **Certified Bound:** $C_{42} \le \frac{686360743}{1000000000} = 0.6863607430$, strictly beating live Dec 12 SOTA `[C42rev26]` (`3431803719/5000000000 = 0.6863607438*`) by **`-4/5000000000 = -8.0e-10`**.
- **Construction:** 110-piece exact rational phase profile $\psi$ on a uniform mesh $N = 147,456$ ($12$-digit exact rational `psi_num / 10^12`, exact grid knots `u_idx / 147456`), solved by a 3-zone dyadic rational trial polynomial $\tilde{\rho}$ (`P_lo = 4` bulk avoiding Vandermonde conditioning loss, exact 320-bit Arb `P_hi = 16` boundary layer on cells `0..255`, and `P_hi1 = 10` echo boundary layer on cells `73728..73759` resolving the $\log(1+s)$ kink after $t = 1/2$, with knot-buffer mesh refinement eliminating interior knot jumps). Certified via Chebyshev-basis exact residual bounds, Pinho/Bakeas weighted Volterra a posteriori error $E(1) \le 6.576 \times 10^{-11}$, and an exact antiderivative convex-tangent lower bound on $\int_0^{1/2} |p(t)|/(1-t)\,dt$ using geometric near-zero panels ($r = 199/200$, $k = 3600 \dots 0$) plus `M_SUB = 8` sub-grid FFT refinement.
- **Witness Artifacts:**
  - [c42a_ub_world_record.json](outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c42a_ub_world_record.json) (`4,161` B, SHA-256 `a3f02b94e8b821a9be4e14ccaecf634421b3b664d2c17f32a433ef03e0a55b68`)
  - [c42a_trial_lo_N147456_P4.bin](outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c42a_trial_lo_N147456_P4.bin) (`11,796,480` B, SHA-256 `b2fbadfc81f1c35dda1caba4f85f4d1d21527b288dfb1604c70b2239b224b456`)
  - [c42a_trial_bl_N256_P16.bin](outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c42a_trial_bl_N256_P16.bin) (`49,152` B, SHA-256 `f28eb46ce68d2f9b1d39586e5beacdca8d0f92bc8a661234bfa342ef5ef48710`)
  - [c42a_trial_bl1_N32_P10.bin](outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c42a_trial_bl1_N32_P10.bin) (`3,072` B, SHA-256 `99ab2cd14225920a494c45eed28e2d5f81a98472c81af512c6f31f98ff4f012e`)
- **Dual Zero-Shared-Code Zero-Float Verification (11–12 Digit Cross-Engine Agreement):**

| Metric | Engine 1 (192-bit FLINT Arb + `acb_poly` FFT) | Engine 2 (Zero-FLINT GMP Kronecker + 200-bit MPFR) |
| :--- | :--- | :--- |
| Script & SHA-256 | [verify_42a_engine1_arb.py](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/verify_42a_engine1_arb.py) (`2eff6f70...`) | [verify_42a_engine2_gmp_mpfr.py](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/verify_42a_engine2_gmp_mpfr.py) (`d26dd16a...`) |
| Convex Tangent & Sub-Grid | Midpoint tangent, `N_SUB = 4096, M_SUB = 8` | Left-endpoint tangent, `N_SUB = 8192, M_SUB = 8` |
| $\max_n \bar{r}_n$ | `9.150e-12` (`@ n = 73729`) | `9.150e-12` (`@ n = 73729`) |
| $E(1)$ Upper Bound | `6.574e-11` | `6.576e-11` |
| $|p(1)|_{\text{ub}}$ | **`0.186809604291`** | **`0.186809604291`** (12-digit exact match) |
| $\text{denom}_{\text{lb}}$ | **`0.272174080754`** | **`0.272174080761`** (11-digit exact match) |
| Certified $F_{\text{ub}} < T$ | **`0.68636074299699`** (`margin = +3.009e-12`) | **`0.68636074298046`** (`margin = +1.954e-11`) |
| Negative Controls | **4/4 REJECTED** (`NC1: 0.6863658224`, `NC4: 0.7456825597`) | **4/4 REJECTED** (`NC1: 0.6863658224`, `NC4: 0.7456825596`) |
| Verdict & Runtime | `C42A_ENGINE1_ARB_CERTIFIED_OK` (`311.1s` main / `1007.0s` total) | `C42A_ENGINE2_GMP_MPFR_CERTIFIED_OK` (`394.9s` main / `1064.9s` total) |

---

## World Record #3: `91a` — Average Binary Edit Distance Lower Bound

- **Epistemic Tier (`MATH-INV-01`):** **Tier 2** (Certified finite-state transfer-matrix Collatz–Wielandt majorant + exact big-integer exponent & prefix convergence checks + exhaustive exact DP soundness verification).
- **Certified Bound:** $C_{91} \ge \frac{5397}{20000} = 0.269850$, strictly beating live Dec 12 SOTA `[Pin2026]` (`0.265988*`) by **`+0.003862`** (`+3,862` ppm, closing ~43% of the gap toward the empirical Monte Carlo estimate `~0.27496`).
- **Construction:** Exact online half-integer L-frontier gap-debt automaton (`W = 4, R = 4`, `1,674,936` states, `6,454,129` edges) encoding the context-compatible, bit-complement-invariant strict total order $(\mathrm{cost}(w), \mathrm{op\_lex}(w))$ with `Match/Sub < Del < Ins`, tilted by all 8 even Walsh span-4 input-correlation statistics (`masks = {3, 5, 9, 15, 17, 23, 27, 29}`), optimized via exact left+right Perron eigenvector gradient Adam ([solve_91a_world_record.c](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/solve_91a_world_record.c)). Certified parameters: $x = 44663232/10^8$, $t = 111488653/10^8$, prefix warmup convergence $t \cdot x \cdot \exp(\sum_w |\theta_w|) = 0.537 < 1$, and strict integer majorant $A v < v$ across all $1,674,936$ states.
  - *Exploratory note:* An uncertified exploratory run at `W = 4, R = 5` (`3,022,426` states, 16 even Walsh statistics) yielded `gamma_LB ~ 0.2698649` (`+7e-6` above `W = 4, R = 4` at ~2× witness size); the official dual-certified world record uses the compact `W = 4, R = 4` certificate `5397/20000 = 0.269850`.
- **Witness Artifacts:**
  - [c91a_lb_world_record.json](outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c91a_lb_world_record.json) (`784` B, SHA-256 `b7559de2c6ef746b65cccc28c85b981659e0341c88b3edb0ea564af2e4d8c28f`)
  - [c91a_v_int64.bin](outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c91a_v_int64.bin) (`13,399,488` B, SHA-256 `1f0db3db7aa2df0ae88945ce02f7a2308cb3bd2f3d1596708846eeff540a9405`)
- **Dual Zero-Shared-Code Zero-Float Verification (Exact State-by-State & 9-Digit Slack Match):**

| Metric | Engine 1 (Standalone C99 `__int128` + `BigU`, ZERO Floats / ZERO `<math.h>`) | Engine 2 (Standalone Julia `BigInt` + `Int128` + 256-bit MPFR) |
| :--- | :--- | :--- |
| Script & SHA-256 | [verify_91a_engine1_c99_int128.c](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/verify_91a_engine1_c99_int128.c) (`713fcc29...`) | [verify_91a_engine2_julia_mpfr.jl](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/verify_91a_engine2_julia_mpfr.jl) (`77ecc92d...`) |
| Exact DP Soundness Audit | ALL `261,121` pairs $|X|,|Y| \le 8$ + `100,000` random long ($n=12..60$): **0 failures** | ALL `261,121` pairs $|X|,|Y| \le 8$ + `20,000` random long ($n=12..50$): **0 failures** |
| Independent BFS Rebuild | `1,674,936` states, `6,454,129` edges | `1,674,936` states, `6,454,129` edges |
| Exact Exponent Inequality | `(111488653/10^8)^(40000) * (44663232/10^8)^5397 > 1` **PASS** | `gamma_lb = 0.269851096761 > 5397/20000` **PASS** |
| Collatz–Wielandt $A v < v$ | `0` violations; min rel slack `2678178472 / 10^15 @ i = 277336` | `0` violations; min rel slack `2678178477 / 10^15 @ i = 277336` |
| Negative Controls | **4/4 REJECTED** | **4/4 REJECTED** |
| Verdict & Runtime | `C91A_ENGINE1_C99_INT128_CERTIFIED_OK` (`75.0s`) | `C91A_ENGINE2_JULIA_MPFR_CERTIFIED_OK` (`4.52s`) |

---

## Audit of Remaining 7 Assigned Constants & Honest HPC Deferrals

| Constant | Live Dec 12 SOTA | Disposition | Evidence & Technical Barrier |
| :--- | :--- | :--- | :--- |
| **`100a`** (Planar Unit-Equilateral-Triangle Avoidance) | UB `138079361/250000000 = 0.552317444*` `[Mil2026]` | **Explored — No Record (Tier 3)** | Built C99 exact branch-and-bound cutting-plane LP oracle ([c100a_oracle.c](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/c100a_oracle.c), [bench_100a_patches.py](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/bench_100a_patches.py), [scout_100a_zomega_eta.py](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/scout_100a_zomega_eta.py)). Tested `m18_in` (`0.5668`), `m21_in_best` (`0.5665`), `U25` (`0.5678`), and proved `Z7_tri` has $\alpha_\Delta = 2/3$. Beating `[Mil2026]`'s 24-pt Moser-spindle union (3.14M masks, 17,177 all-degree monomials) requires dedicated multi-hour patch optimization. |
| **`5b`** (Sidon Density in `(4,5)`-Sets) | LB `7/13*` `[Iqb2026n]`; UB `5/9` `[EPD26]` | **Explored — No Record (Tier 3)** | Built exact mod-$p$ nullspace + 2-point max-plus gluing searcher ([scout_5b_ub.py](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/scout_5b_ub.py)) across 104 dense $(4,5)$-sets from Pasch $P_6$; best self-similar ratio found `11/18 = 0.6111 > 5/9`. |
| **`95a`** (Ring Loading Constant) | LB `9/8 = 1.125` `[Mak2026]`; UB `13/10` `[D2022]` | **Explored — No Record (Tier 3)** | Built exact 128-bit corridor-bitset DP ([hunt_95a_lb.c](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/hunt_95a_lb.c), 200/200 verified vs brute force) and trust-region bilevel LP + C99 minimax B&B oracle ([c95a_oracle.c](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/c95a_oracle.c), [hunt_95a_bilevel_lp.py](outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/hunt_95a_bilevel_lp.py)) for $m = 14 \dots 20$; starts settled in the `1.0` local basin. |
| **`23b`** ($\kappa(n) \to 1$ Decay Rate) | LB `5/23` `[Lin2026]`, `[DoC2026]`; UB `1/2` `[Pat2026]` | **Analytic Barrier** | Analytic Hadamard-gap exponent $\varepsilon = 3/23$ barrier; independent entrywise rounding is provably capped at $(k/n)^{1/4}$. |
| **`99a`** (Levine's Hat Game, 2 Players) | LB `7/20`; UB `1785064249/5079674880` `[Song2026b]` | **HPC Deferred (`CERTCOMB-v2.1`)** | `[Song2026b]` required 225 machine-hours and 212 GB RAM for exact strategy-tree LP/B&B; LB `7/20` is conjectured tight. |
| **`31a`** (Binary Chvátal–Sankoff) | LB `0.800198854*` `[Fra2026]`; UB `0.82370286*` `[Du2026-31a]` | **HPC Deferred (`CERTCOMB-v2.1`)** | `6.05B`-state (`27.35` GB) LB and `1.115B`-state (`18.9B`-edge) UB automata exceed single-workstation RAM/compute budgets. |
| **`31b`** (4-Letter Chvátal–Sankoff) | LB `0.629155079*` `[Par2026c]`; UB `0.678862*` `[Kir2026]` | **HPC Deferred (`CERTCOMB-v2.1`)** | `6.26B`-state (`208` GiB RAM) LB and `282.7M`-state UB automata require large-memory HPC infrastructure. |
| **`91a` UB** (Avg Binary Edit Dist. UB) | UB `0.2993752*` `[Iqb2026c]` | **HPC Deferred (`CERTCOMB-v2.1`)** | `3.01B`-state GPU Bellman MDP; Breaker G instead achieved the `+0.003862` Lower Bound world record above. |

---

## Reproducibility Commands

```powershell
# 1. C_10c UB (All-n 1157/400 & Asymptotic 14121/5000*sqrt(n) + 13/10)
.venv\Scripts\python.exe outputs\wave13_20261213\teorth_combinatorial_breaker_g\scripts\verify_10c_engine1_arb.py
wolframscript -file outputs\wave13_20261213\teorth_combinatorial_breaker_g\scripts\verify_10c_engine2_wolfram.wl

# 2. C_42a UB (686360743/1000000000 = 0.6863607430)
.venv\Scripts\python.exe outputs\wave13_20261213\teorth_combinatorial_breaker_g\scripts\verify_42a_engine1_arb.py
.venv\Scripts\python.exe outputs\wave13_20261213\teorth_combinatorial_breaker_g\scripts\verify_42a_engine2_gmp_mpfr.py

# 3. C_91a LB (5397/20000 = 0.269850)
wsl bash -c "gcc -O3 -Wall outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/verify_91a_engine1_c99_int128.c -o /tmp/v91_e1 && /tmp/v91_e1 outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c91a_lb_world_record.json outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c91a_v_int64.bin"
wsl bash -c "/usr/local/bin/julia outputs/wave13_20261213/teorth_combinatorial_breaker_g/scripts/verify_91a_engine2_julia_mpfr.jl outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c91a_lb_world_record.json outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c91a_v_int64.bin"
```
