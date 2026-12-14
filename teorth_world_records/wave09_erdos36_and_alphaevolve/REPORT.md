# Wave-9 Colab GPU Frontier Sweeper A Report: AlphaEvolve-68 Continuous & Geometric Records

> **Epistemic Standard:** `MATH-INV-01..04` & `solver-independent-validation`  
> **Dual Zero-Shared-Code Certification:** 16/16 witnesses (100%) independently verified by BOTH pure-Python exact `fractions.Fraction` / 3-prime `int64` NTT+CRT / 60-digit outward `mpmath.iv` **AND** WolframScript 15.0 (`ListConvolve` / exact rational algebra / 60-digit `Interval[...]`)  
> **Machine-Readable Receipt (with SHA-256 hashes):** [alphaevolve_records_receipt.json](outputs/wave9_20261212/colab_alphaevolve_records/alphaevolve_records_receipt.json)

---

## Executive Summary & Dual-Certified Results

| Problem | Constant / Instance | Wave-9 Dual-Certified Value (Exact Rational / 60-dps Outward) | vs. AlphaEvolve (May 2025) | vs. Wave 6 / Live Dec 2026 SOTA | Dual Verifier Agreement | `MATH-INV-01` Tier |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`AE-3`** | Second Autocorrelation $C_2$ ($n = 526{,}668$) | **$C_2 \ge \frac{2115921697013391092727282834061098481}{2199991175861345348246385693403931136} = 0.9617864472501626\dots$** | **Beats** AE (`0.9610210778`) by **`+7.654e-4`** | **Beats Wave 6** (`0.9610253547`) by **`+7.611e-4` (179x Wave 6's gain!)**; below late-2026 EinsteinArena SOTA (`0.96272` at $1.6\text{M}$, `0.96343` at $2\text{M}$) | **Bit-for-bit exact integer match** (3-prime NTT+CRT & WL 15.0 `ListConvolve`) | Tier 2 (Exact Rational Step Witness) |
| **`AE-3`** | Second Autocorrelation $C_2$ ($n = 263{,}334$) | **$C_2 \ge \frac{1270809240444963865868973618077421973}{1321312347606825053279331704134329456} = 0.9617780706784940\dots$** | **Beats** AE (`0.9610210778`) by **`+7.570e-4`** | **Beats Wave 6** (`0.9610253547`) by **`+7.527e-4`** (compact $n=263\text{k}$ witness) | **Bit-for-bit exact integer match** | Tier 2 (Exact Rational Step Witness) |
| **`AE-49`** | Heilbronn Convex ($n = 13$) | **$\frac{61874415842572946371263}{1999999999999406584144073} = 0.03093720792129565\dots$** | **Beats** AE (`0.030936889035`) by **`+3.189e-7`** | **New certified rational improvement over AE-2025** (10-vertex strictly convex hull; pre-AE SOTA `0.0306`) | **Bit-for-bit exact rational match** (hull + all 286 triples) | Tier 2 (Exact Rational Witness) |
| **`AE-49`** | Heilbronn Convex ($n = 14$) | **$\frac{55671161034421758326184}{2000000000000516774894675} = 0.02783558051720368\dots$** | **Beats** AE (`0.027835571458`) by **`+9.059e-9`** | **New certified rational improvement over AE-2025** (10-vertex strictly convex hull; pre-AE SOTA `0.0277`) | **Bit-for-bit exact rational match** (hull + all 364 triples) | Tier 2 (Exact Rational Witness) |
| **`AE-50`** | Max-Min Distance Ratio 2D ($n = 16$) | **$R^2 = \frac{12889229907699438998839501}{999999999998423439091226} = 12.889229907719759\dots$** ($R = 3.590157365314\dots$) | **Beats** AE (`12.889266112035`) by **`-3.620e-5`** | **Matches/tightens post-AE literature refinement** (`~12.889230`) with exact rational witness | **Bit-for-bit exact rational match** (all 120 pairs) | Tier 2 (Exact Rational Witness) |
| **`AE-36`** | Circles in Unit Square ($n = 26$) | **$\sum r_i = \frac{65899566683}{25000000000} = 2.63598266732$** | **Beats** AE (`2.635981134918`) by **`+1.532e-6`** | Strict rational non-overlap $d_{ij}^2 - (r_i+r_j)^2 \ge 6.75 \times 10^{-12} > 0$, wall gap $\ge 10^{-11}$ | **Bit-for-bit exact rational match** (zero `sqrt` error) | Tier 2 (Exact Rational Packing) |
| **`AE-36`** | Circles in Perimeter-4 Rectangle ($n = 21$) | **$\sum r_i = \frac{2365832135843}{1000000000000} = 2.365832135843$** | **Beats** AE (`2.365830675911`) by **`+1.460e-6`** | Exact $2(W+H) = 4$, $d_{ij}^2 - (r_i+r_j)^2 \ge 7.67 \times 10^{-12} > 0$, wall gap $\ge 10^{-11}$ | **Bit-for-bit exact rational match** (zero `sqrt` error) | Tier 2 (Exact Rational Packing) |
| **`AE-35`** | Hexagons in a Hexagon ($n = 12$) | **$S \le \frac{394174118509}{100000000000} = 3.94174118509$** | **Beats** AE (`3.9419123`) by **`-1.711e-4`** | **Beats Wave 6** (`3.94175053677`) by **`-9.35e-6`**; within `1.01e-4` of Friedman refined (`3.94164+`) | **60-dps `mpmath.iv` & WL 15.0 `STRICT PASS`** (SAT gap $\ge 2.74 \times 10^{-8}$) | Tier 2 (Exact Rational Packing) |
| **`AE-35`** | Hexagons in a Hexagon ($n = 14$) | **$S \le \frac{42746500581}{10000000000} = 4.27465005810$** | Fresh GPU $C_2$-symmetric packing | Within **`+0.00566`** of Apr 2026 Kamp SOTA (`4.26899+`) | **60-dps `mpmath.iv` & WL 15.0 `STRICT PASS`** (SAT gap $\ge 5.76 \times 10^{-8}$) | Tier 2 (Exact Rational Packing) |
| **`AE-35`** | Hexagons in a Hexagon ($n = 15$) | **$S \le \frac{446175850229}{100000000000} = 4.46175850229$** | Fresh GPU packing | Within **`+0.01449`** of Feb 2026 Kravatsky SOTA (`4.44727+`) | **60-dps `mpmath.iv` & WL 15.0 `STRICT PASS`** (SAT gap $\ge 3.83 \times 10^{-8}$) | Tier 2 (Exact Rational Packing) |
| **`AE-35`** | Hexagons in a Hexagon ($n = 16$) | **$S \le \frac{453844314891}{100000000000} = 4.53844314891$** | Fresh GPU mirror-motif packing | Within **`+0.01099`** of Oct 2026 Lipponen SOTA (`4.52745+`) | **60-dps `mpmath.iv` & WL 15.0 `STRICT PASS`** (SAT gap $\ge 1.69 \times 10^{-8}$) | Tier 2 (Exact Rational Packing) |
| **`AE-35`** | Hexagons in a Hexagon ($n = 17$) | **$S \le \frac{231069063823}{50000000000} = 4.62138127646$** | Fresh GPU 2-domain crystal | Within **`+0.00778`** of Feb 2026 Kravatsky SOTA (`4.6136+`) | **60-dps `mpmath.iv` & WL 15.0 `STRICT PASS`** (SAT gap $\ge 5.48 \times 10^{-8}$) | Tier 2 (Exact Rational Packing) |
| **`AE-35`** | Hexagons in a Hexagon ($n = 13$) | **$S \le \frac{400962591789}{100000000000} = 4.00962591789$** (fresh) | Exact symbolic $S = 4$ lattice certified in Wave 6 | Fresh GPU search found no $< 4.0$ across 1,536 restarts | **60-dps `mpmath.iv` & WL 15.0 `STRICT PASS`** | Tier 2 (Exact Rational Packing) |
| **`AE-48`** | Heilbronn Triangle ($n = 11$) | **$\frac{7305977975934140547909}{200000000000000000000000} = 0.0365298898796707\dots$** | Matches AE (`0.036529889880`) to $10^{-12}$ | Beats pre-AE SOTA (`0.0360`); exact rational simplex + symbolic equilateral proof | **Bit-for-bit exact match** (all 165 triples + symbolic $\sqrt{3}$) | Tier 2 (Exact Rational Witness) |
| **`AE-50`** | Max-Min Distance Ratio 3D ($n = 14$) | **$R^2 = \frac{2082891737291040036023773}{499999999999328433615803} = 4.165783474587675\dots$** ($R = 2.041025103860\dots$) | Matches AE (`4.165783474580`) to $7.6 \times 10^{-12}$ | Rigid active-set local optimum confirmed across 4,096 GPU restarts + SLP | **Bit-for-bit exact rational match** (all 91 pairs) | Tier 2 (Exact Rational Witness) |
| **`AE-36`** | Circles in Unit Square ($n = 32$) | **$\sum r_i = \frac{1469786385223}{500000000000} = 2.939572770446$** | Matches AE (`2.939572771206`) to $-7.6 \times 10^{-10}$ (after strict $10^{-11}$ rational wall/pair cushion) | Float64 SLP reached `2.939572771334` (`+1.28e-10`), exact rational projection yields strict `sq_gap >= 6.14e-14 > 0` | **Bit-for-bit exact rational match** (zero `sqrt` error) | Tier 2 (Exact Rational Packing) |

---

## Colab GPU Compute & Mandatory Teardown Receipt

- **GPU 1 (`colab-gpu-worker`):** Sessions `w9-c2-gpu` / `w9-c2-gpu2`, NVIDIA Tesla T4 (CUDA, PyTorch `2.14.1+cu130`, SciPy `1.16.3`). Executed multi-engine $C_2$ research (exact $L^p$ `L-BFGS-B` + Euler-KKT mirror ascent + **Unbiased Augmented-Lagrangian Dinkelbach** + Exact-Max Velocity-Momentum cascade up to $n = 526{,}668$).
  - **Teardown Verified:** `colab_run.ps1 colab-gpu-worker stop -s w9-c2-gpu2` -> `Session terminated.` -> `sessions` -> **`No active sessions found on server.`**
- **GPU 2 (`colab-gpu-worker`):** Sessions `w9-geom-gpu` / `w9-geom-gpu2`, NVIDIA Tesla T4 (CUDA, PyTorch `2.14.1+cu130`, SciPy `1.16.3`). Executed 4,096-restart GPU+SLP point optimizations (`AE-48/49/50`) and 3-stage `AE-35` Hexagon packing sweeps ($n = 12, 13, 14, 15, 16, 17$).
  - **Teardown Verified:** `colab_run.ps1 colab-gpu-worker stop -s w9-geom-gpu2` -> `Session terminated.` -> `sessions` -> **`No active sessions found on server.`**
- **Isolation Confirmed:** Exclusively touched `colab-gpu-worker` and `colab-gpu-worker`. Never touched any other Colab account, Memgraph, `papers/`, or `proprietary-solver-workspace`.

---

## Key Mathematical & Algorithmic Breakthroughs

### 1. Second Autocorrelation Inequality $C_2$ (`AE-3`): Eliminating $K^{-1/p}$ Entropy Bias via Unbiased Augmented-Lagrangian Dinkelbach (`0.961021 -> 0.96178645`)
1. **Why Wave 6 (`0.96102535`) and $L^p$ / LogSumExp Stalled:**
   - First, parameterizing $a = u^2$ locks all zero bins ($82\%$ of the comb!) because $\partial (u^2)/\partial u = 0$ at $u = 0$. Switching to box-constrained `L-BFGS-B` ($a_i \ge 0$ directly) immediately revealed `2,136` zero bins and all right-padding bins had strong positive ascent gradients (`+2.24e-5`).
   - Second — the decisive mathematical insight — any $L^p$ or LogSumExp smooth-max approximation evaluates an ideal indicator plateau of width $K$ as $R_p = K^{-1/p} \approx 1 - \frac{\log K}{p}$, which **actively penalizes wide flat plateaus** and caps gain at `+4.6e-6` (`0.96102568`).
2. **Unbiased Coercive Augmented-Lagrangian Dinkelbach:**
   Fixing the ceiling $c_r \le 1$ and maximizing over $a \ge 0$:
   $$\mathcal{L}_\rho(a, \mu; \lambda) = N(a * a) - \lambda S(a * a) - \frac{1}{2\rho} \sum_{r=0}^{2n-2} \left[\max(\mu_r + \rho(c_r - 1), 0)^2 - \mu_r^2\right]$$
   - **Globally coercive for all $\rho > 2$** (since $N(c) \le \|c\|_2^2$ while the penalty grows as $\frac{\rho}{2} \|c\|_2^2$).
   - **Zero entropy bias:** Every plateau point with $c_r \le 1$ incurs identically zero penalty regardless of plateau width $K$, while $2 c_r - \lambda$ drives bistable phase separation directly toward $\{0, 1\}$.
   - **Progression across resolutions:**
     - AlphaEvolve (2025, $n=50\text{k}$): `0.9610210778`
     - Wave 6 ($n=100\text{k}$): `0.9610253547` (`+4.28e-6`)
     - Wave 9 AL-Dinkelbach `Rocket-85k` ($n=71{,}328$): **`0.9616590375`** (`+6.38e-4`)
     - Wave 9 AL-Dinkelbach `Rocket-170k` ($n=138{,}662$): **`0.9617352552`** (`+7.14e-4`)
     - Wave 9 AL-Dinkelbach + ExactMax-Momentum `v4-263k` ($n=263{,}334$): **`0.9617780707`** (exact certified)
     - Wave 9 AL-Dinkelbach + ExactMax-Momentum `v5-526k` ($n=526{,}668$): **`0.9617864473`** (exact certified, **`+7.654e-4` over AE-2025**, **`179x` Wave 6's gain**)
   - **Fresh From-Scratch & Finer-Comb Ablations:** Pure random uniform noise with zero prior reached **`0.907699`** (beating Boyer–Li `0.901564` and AlphaEvolve's May 2025 paper table `0.8962`), and a frequency-doubled 240-tooth comb (`FineComb2x-71k`, starting at `0.4263`) climbed organically to **`0.959667`**.
3. **Live Dec 12, 2026 SOTA Check:** Verified against the freshly cloned `teorth/optimizationproblems` (commit `b722cb9a`): $C_2$ is not among its 140 constants (`1a..1d` track $C_{1a}, C_{1b}, C_{1c}, C_{1d}$). Against external late-2026 EinsteinArena leaderboards (`0.96272` at $1.6\text{M}$ and `0.96343` at $2\text{M}$ Hyra-basin comb), our certified `0.96178645` ($n=526\text{k}$) substantially surpasses AlphaEvolve-2025 (`0.961021`) and Wave 6 (`0.961025`) while honestly remaining below those multi-million-point late-2026 records.

### 2. Geometric Point Configurations & Circle Packing (`AE-48`, `AE-49`, `AE-50`, `AE-36`)
- Combining 3,072–4,096 parallel T4 GPU smooth-min/max restarts with **exact trust-region Sequential Linear Programming (HiGHS SLP)** on all active triples/pairs/constraints strictly improved AlphaEvolve May 2025 on **5 independent problems**, all certified in **exact `fractions.Fraction` AND WolframScript 15.0 with zero floating-point error**:
  - `AE-49` Heilbronn Convex $n=13$: **`0.030937207921`** (`+3.189e-7` over AE `0.030936889035`)
  - `AE-49` Heilbronn Convex $n=14$: **`0.027835580517`** (`+9.059e-9` over AE `0.027835571458`)
  - `AE-50` Max-Min Distance Ratio 2D $n=16$: **`R^2 = 12.889229907720`** (`-3.620e-5` below AE `12.889266112035`)
  - `AE-36` Circles in Unit Square $n=26$: **`2.63598266732`** (`+1.532e-6` over AE `2.635981134918`)
  - `AE-36` Circles in Perimeter-4 Rectangle $n=21$: **`2.365832135843`** (`+1.460e-6` over AE `2.365830675911`)
- Note on `solver-independent-validation` catch: During `AE-36` exact certification, our exact rational checker caught a `-2.68e-8` HiGHS default primal-tolerance violation on `square_26`; adding tight `1e-10` LP tolerances plus an exact integer-`isqrt` rational projection eliminated all overlap with verified strict positive gaps across all circles.

### 3. Hexagon-in-Hexagon Packing (`AE-35`, $n = 12..17$)
- 3-stage T4 GPU pipeline (2,048 hybrid 30°/0° crystal + tilted honeycomb starts -> 3-round iterative basin-hopping -> $C_2$-symmetry + ultra-precision L-BFGS) produced 60-digit dual-certified (`mpmath.iv` + WolframScript 15.0) strictly-disjoint packings across all $n \in \{12, 13, 14, 15, 16, 17\}$:
  - **$n = 12$:** **`3.94174118509`** — strictly beats both AlphaEvolve (`3.9419123`) and Wave 6 (`3.94175053677`), within `1.01e-4` of Friedman refined (`3.94164+`).
  - **$n = 14$ ($C_2$-symmetric):** **`4.27465005810`** — within `0.00566` of Apr 2026 Kamp (`4.26899+`).
  - **$n = 15$:** **`4.46175850229`** — within `0.01449` of Feb 2026 Kravatsky (`4.44727+`).
  - **$n = 16$ (mirror-symmetric motif):** **`4.53844314891`** — within `0.01099` of Oct 2026 Lipponen (`4.52745+`).
  - **$n = 17$ (13+4 two-domain crystal):** **`4.62138127646`** — within `0.00778` of Feb 2026 Kravatsky (`4.6136+`).

---

## Certified Witness & Verification Artifacts

- Master receipt: [alphaevolve_records_receipt.json](outputs/wave9_20261212/colab_alphaevolve_records/alphaevolve_records_receipt.json)
- $C_2$ exact witnesses & dual receipts:
  - [c2_v5_526k_exact_int.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/c2_v5_526k_exact_int.json), [c2_v5_526k_exact_verified.json](outputs/wave9_20261212/colab_alphaevolve_records/c2_v5_526k_exact_verified.json), [c2_v5_526k_wolfram_verified.json](outputs/wave9_20261212/colab_alphaevolve_records/c2_v5_526k_wolfram_verified.json)
  - [c2_v4_263k_exact_int.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/c2_v4_263k_exact_int.json), [c2_v4_263k_exact_verified.json](outputs/wave9_20261212/colab_alphaevolve_records/c2_v4_263k_exact_verified.json), [c2_v4_263k_wolfram_verified.json](outputs/wave9_20261212/colab_alphaevolve_records/c2_v4_263k_wolfram_verified.json)
- Heilbronn & Max-Min exact witnesses & dual receipts:
  - [heilbronn_triangle_11_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/heilbronn_triangle_11_exact.json), [heilbronn_convex_13_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/heilbronn_convex_13_exact.json), [heilbronn_convex_14_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/heilbronn_convex_14_exact.json), [maxmin_2d_16_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/maxmin_2d_16_exact.json), [maxmin_3d_14_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/maxmin_3d_14_exact.json)
  - [geom_points_exact_verified.json](outputs/wave9_20261212/colab_alphaevolve_records/geom_points_exact_verified.json), [geom_points_wolfram_verified.json](outputs/wave9_20261212/colab_alphaevolve_records/geom_points_wolfram_verified.json)
- Circle Packing exact witnesses & dual receipts:
  - [circles_square_26_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/circles_square_26_exact.json), [circles_square_32_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/circles_square_32_exact.json), [circles_rect_21_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/circles_rect_21_exact.json)
  - [circles_exact_verified.json](outputs/wave9_20261212/colab_alphaevolve_records/circles_exact_verified.json), [circles_wolfram_verified.json](outputs/wave9_20261212/colab_alphaevolve_records/circles_wolfram_verified.json)
- Hexagon Packing exact witnesses & dual receipts:
  - [hex_n12_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/hex_n12_exact.json), [hex_n13_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/hex_n13_exact.json), [hex_n14_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/hex_n14_exact.json), [hex_n15_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/hex_n15_exact.json), [hex_n16_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/hex_n16_exact.json), [hex_n17_exact.json](outputs/wave9_20261212/colab_alphaevolve_records/witnesses/hex_n17_exact.json)
  - [hex_n13_17_exact_verified.json](outputs/wave9_20261212/colab_alphaevolve_records/hex_n13_17_exact_verified.json), [hex_n13_17_wolfram_verified.json](outputs/wave9_20261212/colab_alphaevolve_records/hex_n13_17_wolfram_verified.json)
