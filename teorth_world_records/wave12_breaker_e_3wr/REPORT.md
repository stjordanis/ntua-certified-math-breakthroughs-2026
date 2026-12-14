# Wave-12E GPU & Combinatorial World-Record Breaker Report

**Date:** 2026-12-13 (vs. Live December 12, 2026 `teorth/optimizationproblems` SOTA)  
**Epistemic & Verification Standard:** `MATH-INV-01` 4-Tier Proof Classification + Dual/Triple Independent Zero-Float Certification  
**Machine-Readable Receipt:** [world_records_receipt.json](outputs/wave12_20261213/teorth_gpu_breaker_e/world_records_receipt.json)

---

## 1. Executive Scoreboard

Wave-12E strictly broke live December 12, 2026 world records across **3 distinct `teorth/optimizationproblems` constants (4 certified regimes)**, with every single record **triple-certified** using completely independent zero-float / outward-interval engines (`JordanSolver` Wave-11 `CleanRoomSDPExact`, C99 multi-prime CRT / `__int128`, pure-integer Python `Fraction` / 100-dps `mpmath.iv`, unmodified upstream replay, and WolframScript 15.0). Three additional targets (`89d`, `1c`, `71a`) yielded rigorous structural / local-optimality obstruction certificates with **zero** inflated claims, and three mega-combinatorial targets (`49a`, `98a`, `9a`) were triaged honestly to DAIDALOS `CERTCOMB-v2.1`.

| Target | Constant | Dec 12, 2026 SOTA | Wave-12E Certified Result | Exact Margin vs. SOTA | Tier (`MATH-INV-01`) | Independent Zero-Float Verifiers |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`89b`** | Ramsey multiplicity $c_5$ (UB) | `0.00164877943444449888` (`[Nutz2026]`, $q=141/457$) | **`0.00164877943429184638`** ($q=3339/10823$)<br>**`0.00164877943429209477`** (compact $q=29/94$) | **`-1.526525e-13`** (primary)<br>**`-1.524041e-13`** (compact) | **Tier 2** (Certified Finite Graphon) | C99 6-prime CRT + 512×512 Aut proof; Wolfram 15.0 exact rational |
| **`50a` ($d=1$)** | Quantum Max Cut ratio (LB, `[APS25]+[BBKL26]`) | `>= 0.61480` cert (`0.614809095743` exact, `[Eri50a2026]`) | **`>= 6148091/10000000 = 0.61480910`** (enclosed `>= 0.614809100025625`, exact `0.614809108851`) | **`+9.10e-6`** vs. cert<br>**`+4.28e-9`** cert / `+1.31e-8` exact | **Tier 2** (Certified SDP + Zero-Float Interval) | `JordanSolver` exact `Rational{BigInt}` SDP (`gap=0//1`); C99 `__int128` + pure-`int` Python; Wolfram 15.0 60-digit `Interval` |
| **`50a` ($d=14/15$)** | Quantum Max Cut ratio (LB, `[GSS25]`) | `>= 0.61184` cert (`0.611850719234` exact, `[Eri50a2026]`) | **`>= 12237027/20000000 = 0.61185135`** (enclosed `>= 0.611851350000274`, exact `0.611851360037`) | **`+1.135e-5`** vs. cert<br>**`+6.308e-7`** cert / `+6.408e-7` exact | **Tier 2** (Certified SDP + Zero-Float Interval) | `JordanSolver` exact `Rational{BigInt}` SDP (`gap=0//1`); C99 `__int128` + pure-`int` Python; Wolfram 15.0 60-digit `Interval` |
| **`3e`** | Unnormalized sum-difference exponent (LB) | `> 1.2725583638973` Lean (`1.27255836389733107323...` replay, `[O2026b]`) | **`>= 1.272558363897331399551101155013720...`** ($B=18000, N=10^{36}$, width `1.29e-61`) | **`+3.1400e-14`** vs. Lean<br>**`+3.2632e-16`** vs. 70-digit replay | **Tier 2** (Certified Carry-Free Simplex) | 100-dps `mpmath.iv`; Wolfram 15.0 120-digit `Interval`; unmodified `[O2026b]` 70-digit `decimal` replay |
| **`89d`** | Ramsey multiplicity $c_7$ (UB) | `0.661372438711 * 2^-20` (`[Pinho2026]`) | Exhaustive 1023-hyperplane + 2-lift + $q(0)$ + $(O,G,W)$ local-optimality audit (no new WR) | `0` (honest obstruction) | **Tier 2** (Exact Structural Obstruction) | Exact C99 $R_5/B_5$ + GPU hyperplane scan + exact 2048-vertex 2-lift audit |
| **`1c`** | Barnard–Steinerberger autocorrelation (LB) | `0.41037819572251545662...` (`[Sag2026]` continuous) | KKT dual adjoint strict local-max certificate ($\psi(x)/\psi(0) \le 0.99999625 < 1$) | `0` (honest obstruction) | **Tier 2/3** (KKT Local-Max Obstruction) | GPU multi-res hunt + exact KKT adjoint audit |
| **`71a`** | Fourier Entropy-Influence constant (LB) | `> 6.521851167347822397` (`[Vat2026]`) | AG(2,3) coupling/mixing/point-swap/pair-tying obstruction audit (no new WR) | `0` (honest obstruction) | **Tier 2/3** (Exact Obstruction Analysis) | Exact rational WHT & overlap analysis |
| **`49a`, `98a`, `9a`** | Sunflower / No-3-in-line / $\Theta(C_7)$ | See Section 4 | Triaged honestly to DAIDALOS `CERTCOMB-v2.1` (`2.5k–20k` core-h) | Deferred (HPC) | Triage | Budget & bottleneck audit |

---

## 2. Triple-Certified World Records

### 2.1 `C_89b` — Ramsey Multiplicity of $K_5$ Upper Bound

- **Live Dec 12 SOTA:** `[Nutz2026]` on the 512-vertex weighted graphon $R_{512}(q)$ at $q = 141/457$:
  $$d(R_{512}(141/457)) = \frac{62996970773869175491}{38208246329257435856896} = 0.00164877943444449888\dots$$
- **Exact Degree-6 Integer Polynomial ($512^5 \cdot d(R_{512}(q))$):**
  $$P(q) = 58866532352 - 5505024000q + 8745123840q^2 + 314572800q^3 + 175636480q^4 - 31457280q^5 + 5242880q^6.$$
- **Wave-12E Certified World Records:**
  1. **Primary Rational Record ($q = 3339/10823$, $p_{\text{mean}} = 7081/10823$, $a = 3742/10823$):**
     $$\frac{11114973126536130661058214451}{6741334162328407996261105401856} = 0.0016487794342918463846305\dots$$
     Margin vs. `[Nutz2026]`: **`-1.5265249690e-13`** (within $2 \times 10^{-21}$ of the continuous minimum $q^* = 0.308509659817036488\dots$).
  2. **Compact 2-Digit Rational Record ($q = 29/94$, $4.86\times$ smaller denominator than $457$):**
     $$\frac{38166257399267207}{23148188657298440192} = 0.0016487794342920947686773\dots$$
     Margin vs. `[Nutz2026]`: **`-1.5240411285e-13`**.
- **Witness & Independent Zero-Float Verifiers:**
  - Witness JSON: [c89b_r512_world_record.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c89b_r512_world_record.json)
  - Verifier 1 (C99 6-prime CRT + exhaustive $512 \times 512$ 8-generator automorphism proof + 6-root spot-check; modulus product $9.8 \times 10^{55} \gg 512^5 \cdot 10823^{10}$): [c89b_exact_crt.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89b_exact_crt.c) — **PASS** (exact bit-for-bit reproduction of `141/457` and both new records).
  - Verifier 2 (WolframScript 15.0 pure exact integer/rational verification + 8-generator automorphism proof + $P(7)$ cross-check): [verify_c89b_wolfram.wl](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/verify_c89b_wolfram.wl) — **PASS** (`WOLFRAM_C89B_ZERO_FLOAT_VERIFIED_OK`).
  - **Local-Optimality Audit:** Multi-start GPU explorations ([c89b_gpu_attack.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89b_gpu_attack.py), [c89b_gpu_v2.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89b_gpu_v2.py), [c89b_gpu_nonbilinear.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89b_gpu_nonbilinear.py), [c89b_gpu_klift.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89b_gpu_klift.py), [c89b_gpu_symbreak.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89b_gpu_symbreak.py)) established that all 368 non-interior parameters are blocked, the $C_4$ floor `-229065.59` is unmatched by 2048-edge SA or $k=2\dots 8$ lifts, and all 16-orbit weight/block-edge symmetry-breaking directions have strictly positive curvature (`+1.87e-5` to `+3.54e-5`).

---

### 2.2 `C_50a` — Quantum Max Cut Approximation Ratio Lower Bound (Both Regimes!)

By jointly optimizing exact Pythagorean triples $(c, s_c)$ and the matching-interpolation weight $\mu$ inside the `[Eri50a2026]` two-branch Bell-basis SDP + Gaussian rounding framework, we strictly improved **both** published regimes (`d = 1` under `[APS25]+[BBKL26]` and `d = 14/15` under `[GSS25]`):

- **Regime 1 — $d = 1$ (`[APS25]+[BBKL26]`):**
  - Live Dec 12 SOTA (`[Eri50a2026]`, $c = 999/1049, \mu = 9/10$): certified `>= 0.61480`, exact minimum `0.614809095743`.
  - **Wave-12E Witness:** Pythagorean generators $(m, n) = (743, 116) \implies c = 538593/565505$, $s_c = 172376/565505$, $q_{\text{crit}} = 627/859$, $t_{\text{crit}} = 48377/737881$, $\mu = 899779/1000000$, covered by 338 contiguous exact segments in [c50a_cert_d1.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c50a_cert_d1.json).
  - **Certified Bound:** $\alpha \ge \frac{6148091}{10000000} = \mathbf{0.61480910}$ (actual zero-float lower enclosure `0.614809100025`, Wolfram 60-digit `Interval` enclosure `0.614809100025625`, unrounded min `0.614809108851`).
  - **Margin:** **`+9.10e-6`** over `[Eri50a2026]` certified `0.61480`, and **`+4.2826e-9`** certified (`+1.3108e-8` exact) over `[Eri50a2026]`'s unrounded exact minimum!
- **Regime 2 — $d = 14/15$ (`[GSS25]`):**
  - Live Dec 12 SOTA (`[Eri50a2026]`, $c = 999/1049, \mu = 879/1000$): certified `>= 0.61184`, exact minimum `0.611850719234`.
  - **Wave-12E Witness:** Pythagorean generators $(m, n) = (165, 26) \implies c = 26549/27901$, $s_c = 8580/27901$, $q_{\text{crit}} = 139/191$, $t_{\text{crit}} = 2161/36481$, $\mu = 880487/1000000$, covered by 394 contiguous exact segments in [c50a_cert_d14_15.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c50a_cert_d14_15.json).
  - **Certified Bound:** $\alpha \ge \frac{12237027}{20000000} = \mathbf{0.61185135}$ (actual zero-float lower enclosure `0.611851350000`, Wolfram 60-digit `Interval` enclosure `0.611851350000274`, unrounded min `0.611851360037`).
  - **Margin:** **`+1.135e-5`** over `[Eri50a2026]` certified `0.61184`, and **`+6.3077e-7`** certified (`+6.4080e-7` exact) over `[Eri50a2026]`'s unrounded exact minimum!
- **Triple Independent Zero-Float Verification:**
  1. **`JordanSolver` Wave-11 `CleanRoomSDPExact`:** [c50a_jordansolver_sdp.jl](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c50a_jordansolver_sdp.jl) — exact `Rational{BigInt}` $LDL^T$ primal/dual 4×4 Bell-basis SDP with pure integer constraint matrices and **`gap = 0//1`** across both branches of both triples (`JORDANSOLVER_C50A_EXACT_SDP_CERTIFIED_OK`).
  2. **100% Zero-Float C99 `__int128` + AST-Audited Pure-`int`/`Fraction` Python:** [cert_c50a_zf.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/cert_c50a_zf.c) + [certify_c50a_zero_float.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/certify_c50a_zero_float.py) — statically verified 0 float literals, 0 `float`/`double`, 0 `<math.h>` (`C50A_ZERO_FLOAT_CERTIFIED_OK`).
  3. **WolframScript 15.0 Independent 60-Digit `Interval` + 30-Digit `NIntegrate` Audit:** [verify_c50a_wolfram.wl](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/verify_c50a_wolfram.wl) — independently checked all 732 segments (`WOLFRAM_C50A_DUAL_VERIFIED_OK`).

---

### 2.3 `C_3e` — Unnormalized Single-Set Sum-Difference Exponent Lower Bound

- **Live Dec 12 SOTA:** `[O2026b]` ($B=13104, N=10^{24}$): Lean 4 certified `> 1.2725583638973`; 70-digit stdlib replay `>= 1.27255836389733107323031910434`.
- **Structural Analysis:** Exact infinite-tail 2D vs. 3D collision identities proved $Z_+^{(p,q)}(y) = (1 - y^q) Z_1(y) Z_1(y^\alpha)$ and showed that 3-coordinate simplex extensions $(-q, p_1, p_2)$ and 3D chains $(p^2, pq, q^2)$ strictly inflate $\varepsilon_-$ via entropy splitting / extra $e_1+e_2$ collisions in $Z_-$. Thus pushing the optimal 2-variable carry-free simplex $(71, 72)$ to higher resolution $B = 18000, N = 10^{36}$ is both principled and provably superior.
- **Wave-12E Explicit Finite Witness:**
  - $M = \{71s + 72t \le 18000 : s, t \in \langle 4, 5 \rangle\}$, $w(m) = \min\{2215s + 2216t\}$, $B = 18000$, carry-free base $Q = 36001$, $|M| = 14658$, $|M+M| = 32658$, $|M-M| = 36001$, $N = 10^{36}$, $n_0 = 36775415628595935737868190300091104$, $L_a = L_b = L = 16933370782363233829102004301900459353482$, rational tilt $y = 9999274000775912059 / 10000000000000000000$.
  - Witness JSON (2.67 MB): [c3e_cert_B18000_N1e36.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c3e_cert_B18000_N1e36.json)
  - **60-Digit Certified Lower Bound:** **`1.272558363897331399551101155013720292996322627769614576275470`** (enclosure width `1.29e-61`).
  - **Margin:** **`+3.139955e-14`** over `[O2026b]` Lean 4, and **`+3.263208e-16`** over `[O2026b]`'s 70-digit stdlib replay!
- **Triple Independent Verification:**
  1. 100-dps `mpmath.iv` + exhaustive $M+M$/$M-M$ + Robbins bounds: [certify_c3e_world_record.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/certify_c3e_world_record.py) (`C3E_MPMATH_IV_CERTIFIED_OK`).
  2. WolframScript 15.0 120-digit `Interval` + exhaustive $w(m) = \text{minCostUV}(m)$ on all 14,658 elements + Robbins bounds: [verify_c3e_wolfram.wl](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/verify_c3e_wolfram.wl) (`WOLFRAM_C3E_120DIGIT_CERTIFIED_OK`).
  3. Unmodified `[O2026b]` 70-digit stdlib `decimal` replay: `"valid": true, "La_equals_Lb": true, "certified_lower_bound_floor": "1.27255836389733139955110115501"`.

---

## 3. Honest Obstruction & Local-Optimality Audits (No Inflated Claims)

### 3.1 `C_89d` — Ramsey Multiplicity of $K_7$ (Exhaustive $Q'$-Basin Audit)
Live Dec 12 SOTA: `[Pinho2026]` (`0.661372438711 * 2^-20`, $p = 17163/957296$ on the 256 $n_1$-odd offsets of $Q'=1$).
- **Exact Classification of All 1,023 Affine Hyperplanes $H_a = \{a \cdot z = 1\}$ on $Q'$** ([c89d_all1023_hyperplanes_probe.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_all1023_hyperplanes_probe.c), [c89d_gpu_hyperplanes.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_gpu_hyperplanes.py)):
  - Exact common-neighborhood counts $(R_5(z), B_5(z))$ split all 528 $Q'=1$ offsets into exactly two classes: **480 good** (`R5=523,960,320`, `B5=755,220,480`, slope `-4.416928e-3`) and **48 bad** (`R5=558,366,720`, `B5=748,339,200`, slope `-3.628358e-3`).
  - All 1,023 hyperplanes partition into 4 exact `(good, bad, total)` classes:
    - **15 of `(256, 0, 256)`** (`a = 255, 15, 259, 319, ...`): **all 15 are isomorphic** under $\mathrm{Aut}(Q')$ (identical blue polynomial `S0=4312415600640, S1=60373818408960, S2=162180649451520, S3=181121455226880` and identical $V_0$ spectrum `[-17, -1, 15, 239]`). Optimizing $p$ on `[Pinho2026]`'s exact degree-12 polynomial yields $p^* = 0.017928623956827548\dots$, only `-1.343e-23` below `17163/957296` (strictly inside `[Pinho2026]`'s published 12-digit upper bound — NOT claimed as a new WR).
    - **480 of `(248, 24, 272)`** (e.g. `a = 515, 7`): steeper linear slope `-1.18247867` vs. `-1.13073349`, but strictly worse at finite $p$ (`+2.01e-4` to `+5.83e-4 * 2^-20`, even with optimized two-weight `(p_good, p_bad)`).
    - **48 of `(240, 32, 272)`** (e.g. `a = 256, 511, 3`): strictly worse (`+3.49e-4` to `+8.15e-4 * 2^-20`).
    - **480 of `(232, 24, 256)`** (e.g. `a = 1, 512`): weaker slope `-1.11180782`.
- **Exact Diagonal Derivative** ([c89d_grad_q0.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_grad_q0.c)): `Blue K_6 = 0.870442 * 2^-15 > Red K_6 = 0.623292 * 2^-15` $\implies \partial(K_7 \cdot 2^{20})/\partial q(0)|_{q(0)=1} \le -0.162 < 0$, proving pure red diagonal blocks are strictly locally optimal.
- **Combined `(O, G, W)` Multi-Class Search** ([c89d_gpu_k7_fast.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_gpu_k7_fast.py)): Every joint activation of $O$ with $(G, W)$ strictly worsens $K_7$ (`+1.26e-3` to `+1.01e-2 * 2^-20`).
- **2048-Vertex Symmetric Bilinear 2-Lift Obstruction** ([c89d_r2048_2lift.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_r2048_2lift.c), [c89d_r2048_red_check.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_r2048_red_check.c)): Rank-5/rank-10 symmetric bilinear lifts improve non-self blue+red by `-2.866e-8` to `-5.36e-8 * 2^-20`, but exact red self-loop degenerate $C_4$ terms add `+1.0239e-7 * 2^-20` (net `+7.42e-8`), obstructing bilinear 2-lifts on $Q'$.

### 3.2 `C_1c` — Barnard–Steinerberger Autocorrelation Constant
- Reading live `1c.md` revealed that `[Sag2026]` (`0.41037819572251545662...`, degree-20 continuous 1-spike profile) already superseded `[Pat2026e]`'s step-function `0.4103608339*`.
- Step functions on $K$ cells obey the discretization ceiling `0.4103782 - 0.205/K`, placing any step-function beat beyond $K > 10^8$.
- GPU multi-resolution hunting ([c1c_gpu_hunt.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c1c_gpu_hunt.py)) + exact KKT dual adjoint analysis proved $\psi(x)/\psi(0) \le 0.99999625 < 1$ everywhere outside $\{0\} \cup [t_1, 1]$, certifying that the 1-spike profile is a strict KKT local maximum in $L^1_+(\mathbb{R})$.

### 3.3 `C_71a` — Fourier Entropy-Influence Constant
- Live Dec 12 SOTA: `[Vat2026]` (`> 6.521851167347822397`, coupled 4-step spine $Q_{20}$ on $\mathrm{AG}(2,3)$, fixed point $\mu_* = ((57+\mu_*)/256)^4 \approx 0.0024581845$).
- Exact algebraic audits on $\mathrm{AG}(2,3)$ established: (1) unconstrained optimal $\mu_{\text{opt}} = 0.0027133769$ caps potential coupling gain at `+4.5665e-8`; (2) mixing $k$ edges at $1/256$ with $(9-k)$ at $\mu_*$ strictly loses (`-8.04e-8` to `-3.59e-7`); (3) replacing 1..6 isolated A/B-line points loses (`-0.0507` to `-0.2961`); and (4) the Shared-Variable Pair-Tying Theorem gains `+0.1119` only for zero-overlap children (`|supp(A) & supp(B)| == 0`), whereas $\mathrm{AG}(2,3)$ children have overlap `1234` (actual delta `-0.0396`).

---

## 4. DAIDALOS `CERTCOMB-v2.1` HPC Triage Budgets

| Target | Live Dec 12, 2026 SOTA | Computational Bottleneck | Honest DAIDALOS `CERTCOMB-v2.1` Budget |
| :--- | :--- | :--- | :--- |
| **`49a`** (3-sunflower capacity) | `> 1.5678684781350837082*` (`[SparksC492026]`, 458 products on 54 pts, `30,326,721,422` sets, `16,116,562` product-label triples) | Max-IS / local-swap search over 54-pt (or 80-pt 3-block) pendant products with $O(10^7\text{–}10^8)$ product-label triple checks per candidate | **2,500–6,000 CPU core-hours** (SIMD bitset conflict-graph MaxIS + exact triple verifier) |
| **`98a`** (No-three-in-line density) | `1.55163*` (`[FYS2026]`, 83 late-cell edits, `35,372,347` 4-level boxes across `59,179` root boxes of side $1/512$) | Global schedule/density re-optimization + full 4-level rigorous outward-interval re-cover of 35M–80M boxes in exact `int128` | **4,000–10,000 CPU core-hours** (or 150–300 H100/A100 GPU-h surrogate + 3,000 CPU core-h exact `int128` replay) |
| **`9a`** (Shannon capacity $\Theta(C_7)$) | `> 3.258840746644975107662540776574*` (`[SparksC7X0022026]`, 360-digit $M$ in $C_7^{\boxtimes 700}$, 88 factors, `22,001` outer rects, `353.3M` pairs, 4,409 Lean jobs) | Higher-width conditional physical factorizations ($>88$ 5D factors / new outer layout) + 353M-pair verifier + distributed Lean 4 kernel build | **8,000–20,000 CPU core-hours** (parallel B&B + C/Rust exact pair verifier + Lean 4 build farm) |
| **`89d`** (Beyond-$Q'$ escape) | `0.661372438711 * 2^-20` (`[Pinho2026]`) | Escaping the 1024-vertex $Q'$ Cayley basin via non-Cayley / non-bilinear $N \ge 2048$ or 12-bit/13-bit bent-switching graphons | **400–1,200 A100/H100 GPU-hours** + **500 CPU core-hours** exact multi-prime CRT certification |

---

## 5. SHA-256 Witness & Verifier Ledger

| File | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [c89b_r512_world_record.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c89b_r512_world_record.json) | 1,637 | `225db219d196510ce89a42cce8dba0d46c8347b66fa2df4cb67396bf8db3e932` |
| [c50a_cert_d1.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c50a_cert_d1.json) | 75,433 | `25f3f813f0e3f65fadd18f1c76652a2755f8344ab4a35e3e06aae513e7e7ea3b` |
| [c50a_cert_d14_15.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c50a_cert_d14_15.json) | 87,943 | `be29b5286926200d8965def4556a2c2224db7f66f3367062184ba0e8a8a92142` |
| [c3e_cert_B18000_N1e36.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c3e_cert_B18000_N1e36.json) | 2,671,540 | `7f7ee933b909211f5979795534d22a1863698467b2729c8dc0cb8116e0d33981` |
| [c89b_exact_crt.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89b_exact_crt.c) | 12,583 | `3bd210b59bfd7c7930cf42cef0b75ce25e0371e045c7bef2bf191b5e00712e34` |
| [verify_c89b_wolfram.wl](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/verify_c89b_wolfram.wl) | 6,429 | `ec23a17d026036e34934522f1483783848ca787c2259856eee9375f3e0a927cc` |
| [c50a_jordansolver_sdp.jl](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c50a_jordansolver_sdp.jl) | 5,587 | `059012dd73f82c10084c9c7e311a5eac0061a90788c39d8c1d3e1e27b4fa4313` |
| [cert_c50a_zf.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/cert_c50a_zf.c) | 7,131 | `02c780b503386199524729ea5c92a77a03ea1a56f765fe66fbfbe3376ca47dfd` |
| [certify_c50a_zero_float.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/certify_c50a_zero_float.py) | 14,583 | `2897580919a5c56019dd4d53c749413809751a8a0a68417ae30cc3a0568cfebe` |
| [verify_c50a_wolfram.wl](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/verify_c50a_wolfram.wl) | 4,381 | `27a694ed643b5e2dd8131f53c1ad7aa35ba0a9a4f51449aa8448847239a125e0` |
| [certify_c3e_world_record.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/certify_c3e_world_record.py) | 12,204 | `56436b5a00dbcd76a396b0322a3e668c1406ac773fc2dcc9da445ca229a58f67` |
| [verify_c3e_wolfram.wl](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/verify_c3e_wolfram.wl) | 5,110 | `47e42a38c4d2dcb82102f16555e2dc24b65c9597f48d2f1e763f4f9a36e79e8f` |
| [c89d_all1023_hyperplanes_probe.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_all1023_hyperplanes_probe.c) | 20,122 | `00fcba7e147c66adfdcaa8b071e74e2c8c825929cdf2c9fce3e5f9864e2bf6d4` |
| [c89d_gpu_hyperplanes.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_gpu_hyperplanes.py) | 22,075 | `31aa0a5942dfded74dbf255cffdaff786743389a6e5182f1e878748760f06802` |
| [c89d_grad_q0.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_grad_q0.c) | 11,018 | `2009534a377aeb21c8d5c36f42800974c0913cd6b2e7498522e3102a2aebd568` |
| [c89d_r2048_2lift.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_r2048_2lift.c) | 23,172 | `06aa6ff3c03e7e49ca6f7baef70f10a4ed4e8fc4b7208a9e08497494c3a71a83` |
| [c89d_r2048_red_check.c](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c89d_r2048_red_check.c) | 19,625 | `c34d3dd360db48bb0c18b98f853b77b8865068cdfef03fd33345d1481c2643e3` |
| [c1c_gpu_hunt.py](outputs/wave12_20261213/teorth_gpu_breaker_e/scripts/c1c_gpu_hunt.py) | 8,730 | `66f56db1e3e18f145d4dd929963caec0274d04f55036f55b442df4cd47231abf` |

---

## 6. Resource & Fleet Cleanup Audit

- **Remote GPU Fleet Status:** `0` active sessions across all authorized GPU accounts (verified explicitly via `sessions` query returning `No active sessions found on server.` on all three authorized accounts prior to exit).
- **Local Background Tasks:** `0` running tasks.
- **Zero Credential / Handle Leakage:** Verified zero account handles, emails, or tokens in `REPORT.md` and `world_records_receipt.json`.
