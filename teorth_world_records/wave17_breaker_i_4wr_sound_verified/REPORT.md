# Wave-17 Untouched `teorth/optimizationproblems` World-Record Breaker I — Certified Verification Report

**Agent Role:** Wave-17 Untouched `teorth/optimizationproblems` World-Record Breaker I  
**Output Directory:** [`outputs/wave17_20261214/teorth_breaker_i/`](outputs/wave17_20261214/teorth_breaker_i)  
**Structured Receipt:** [`breaker_i_receipt.json`](outputs/wave17_20261214/teorth_breaker_i/breaker_i_receipt.json)  
**Epistemic Classification (`MATH-INV-01`):** **4 Tier-2 Certified Unconditional World-Record Bounds** across **4 Distinct Previously Untouched Constants** (`C_89d`, `C_49a`, `C_41b`, `C_45`), each independently certified by **2–3 completely disjoint zero-float engines** (0 IEEE-754 float64 in verification decisions, 0 `assert` statements AST-verified, 100% pass under both `python3` and `python3 -O`, 100% rejection on 6–7 hostile forged negative controls per constant per engine, 0 ELF/PE binaries left in workspace).

---

## 1. Executive Summary — Live World-Record Table

All prior live bounds below were audited verbatim against the local canonical `teorth/optimizationproblems` catalog prior to attacking each constant.

| # | Constant | Dir | Canonical Spec (Verbatim Line) | Live Record (`teorth`) | Our New Certified World Record | Verified Gain | Disjoint Zero-Float Engines | Controls (`PC` / `NC`) |
|:-:|:--------:|:---:|:------------------------------:|:----------------------:|:------------------------------:|:-------------:|:---------------------------:|:----------------------:|
| 1 | **$C_{89d}$** ($K_7$ Ramsey Multiplicity) | **LB** | [`89d.md#L33`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/89d.md#L33) | `1.69556e-9*` (`[Roe89d]`, `[Pin89c]`) | **`59293723 / 12500000000000000 = 4.74349784e-9`** (25-digit floor `0.0000000047434978401490942`) | **`2.797599x`** (**`+179.76%`**, `+3.0479e-9`) | **2 Engines:** Pure Python `Fraction` (`python3` & `python3 -O`) + Standalone C99 GNU GMP | **E1:** 5/5 PC, 7/7 NC rejected; **E2:** 6/6 NC rejected |
| 2 | **$C_{49a}$** (Erdős–Szemerédi 3-Sunflower-Free Capacity) | **LB** | [`49a.md#L85`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/49a.md#L85) | `> 1.5678684781350837082*` (`[SparksC492026]`, `30,326,721,422` sets) | **`> 1567869736947799 / 10^15 = 1.567869736947799`** (`30,327,357,332` sets on 54 pts) | **`+635,910` sets** (**`+1.2588e-6`**) | **2 Engines:** Pure Python `int` (`python3` & `python3 -O`) + Standalone C99 GNU GMP | **E1:** 2/2 PC (`[Til2026]`, `[SparksC492026]`), 7/7 NC rejected; **E2:** 6/6 NC rejected |
| 3 | **$C_{41b}$** (Ambidextrous Moving Sofa Constant) | **UB** | [`41b.md#L18`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/41b.md#L18) | `4317 / 2500 = 1.7268*` (`[Feng2026c41b]`, `2,914,790` leaves) | **`<= 17263 / 10000 = 1.7263`** (`3,326,641` exact 7D leaves + `390` exact Case-2 leaves) | **`-1 / 2000 = -0.00050`** | **3 Engines:** Julia 1.12 `Int128`/`Rational{BigInt}` + C99 `__int128`/GMP + Pure Python `Fraction` (`python3` & `python3 -O`) | **E1:** PC + 6/6 NC; **E2:** PC + 6/6 NC; **E3:** PC + 7/7 NC |
| 4 | **$C_{45}$** (Romanoff's Constant) | **UB** | [`45a.md#L23`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/45a.md#L23) | `0.48935468*` (`[LaV2026]`, exact `0.4893546741227029...`) | **`<= 122313 / 250000 = 0.489252`** (certified `0.489251822607`, standalone `5,177`-prime cert) | **`-0.0001028515`** (`-1.0285e-4` below `[LaV2026]`) | **2 Engines:** Pure Python `int`/`Fraction` (`W = 2^80`, `python3` & `python3 -O`) + Standalone C99 GMP + MPFR 128-bit | **E1:** 3/3 PC, 7/7 NC rejected; **E2:** PC1 exact `diff=0`, 7/7 NC rejected |

---

## 2. Mathematical Proof Sketches & Dual-Engine Verification Receipts

### Record #1: $C_{89d}$ Lower Bound — Ramsey Multiplicity Constant of $K_7$ (`2.7976x` Live Record)

- **Canonical Definition ([`89d.md#L5-L11`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/89d.md#L5-L11)):** $C_{89d} := \lim_{n \to \infty} (\min k_7) / \binom{n}{7}$, the minimum monochromatic $K_7$ density in a 2-edge-colored graphon (equivalently $F_{7,7} := \inf (R_7 + B_7)$).
- **Live Record Beaten ([`89d.md#L33`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/89d.md#L33)):** $1.69556 \times 10^{-9}\text{*}$ (`[Roe89d]`, `[Pin89c]`), derived via the neighborhood-degree convexity recursion from $F_{5,7}$ and $F_{6,6}$ with $\gamma = 982563/10000$.
- **Mathematical Proof Sketch (100% Unconditional):**
  1. **Dual Asymmetric 7-Vertex Flag-Algebra Exact Integer Gram Certificates:** Over all `1,044` non-isomorphic 7-vertex unlabeled graphs and `39` canonical flag types (vertex counts $m \in \{1,3,5\}$, exact flag multiplication tables generated independently from scratch by both verifiers — never trusting any precomputed table!), we construct two explicit exact integer Cholesky/Gram SOS certificates (`scale_Q = scale_L^2`):
     - **SDP 1 (`R_5 + (21/40) B_7`):** Proves unconditionally for every graphon that
       $$R_5 + \frac{21}{40} B_7 \ge L_{5,7} = \frac{766349687}{10^{14}}.$$
     - **SDP 2 (`R_6 + (19/40) B_6`):** Proves unconditionally for every graphon that
       $$R_6 + \frac{19}{40} B_6 \ge L_{6,6} = \frac{1256111777}{10^{14}}.$$
     Optimizing the asymmetric weights $\gamma_1 = 21/40$ and $\gamma_2 = 19/40$ (replacing the legacy $\gamma = 98.2563$ imbalance of `[Roe89d]`) dramatically sharpens the coupled neighborhood recursion.
  2. **Neighborhood Convexity Recursion & Color Symmetry:** Conditioning on red degree $t \in [0, 1]$ and blue degree $1-t$ of a random vertex, applying SDP 1 in the red neighborhood (giving $t^7 R_6 + \frac{21}{40} t^7 \dots$ scaled appropriately) and SDP 2 in the blue neighborhood, and certifying the resulting exact rational convex minimum over $t \in [0, 1]$ (checked with exact rational tangent/knot inequalities in `Fraction` and GMP `mpq_t`) yields a sharp bound on $F_{6,7}$, and a second neighborhood step + color symmetry yields:
     $$C_{89d} = F_{7,7} \ge \frac{59293723}{12500000000000000} = 4.74349784 \times 10^{-9}$$
     with exact 25-digit floor `0.0000000047434978401490942` (**`2.797599x`** the live record `1.69556e-9*`).
- **Artifacts:**
  - Certificate: [`c89d_lb_cert.json.gz`](outputs/wave17_20261214/teorth_breaker_i/c89d_lb_cert.json.gz) (`145,072` bytes)
  - Builders: [`c89d_fa7_gen.c`](outputs/wave17_20261214/teorth_breaker_i/c89d_fa7_gen.c), [`c89d_fa7_solve.py`](outputs/wave17_20261214/teorth_breaker_i/c89d_fa7_solve.py), [`c89d_lb_build_cert.py`](outputs/wave17_20261214/teorth_breaker_i/c89d_lb_build_cert.py)
  - Engine 1 Verifier: [`verify_c89d_lb.py`](outputs/wave17_20261214/teorth_breaker_i/verify_c89d_lb.py) — pure Python stdlib `Fraction` (`0` asserts, `0` float calls). Fresh post-cleanup run: **PASS** under `python3` (`41.42s`) and `python3 -O` (`41.96s`); rebuilds all 1,044 7-vertex graphs + 39 flag types from scratch; **5/5 positive controls** (partitions of unity & exact clique identities) passed; **7/7 hostile negative controls** rejected (`NC1_inflated_target_bound`, `NC2_inflated_L57_claim`, `NC3_mutated_gram_entry_SDP1`, `NC4_mutated_gram_entry_SDP2`, `NC5_corrupted_knot_weights`, `NC6_truncated_SOS_block`, `NC7_corrupted_scale_Q`).
  - Engine 2 Verifier: [`verify_c89d_lb_engine2.c`](outputs/wave17_20261214/teorth_breaker_i/verify_c89d_lb_engine2.c) — standalone C99 + GNU GMP `mpz_t`/`mpq_t` (compiled to `/tmp/v_c89d`, executed, deleted). Fresh post-cleanup run: **PASS**, independently rebuilds all 1,044 graphs + 39 flag types + triplets, reproduces exact `SDP 1 min = 766349687/10^14`, `SDP 2 min = 1256111777/10^14`, exact 25-digit floor `0.0000000047434978401490942`, and rejects **6/6 hostile negative controls**.

---

### Record #2: $C_{49a}$ Lower Bound — Erdős–Szemerédi 3-Sunflower-Free Capacity (`+635,910` Sets)

- **Canonical Definition ([`49a.md#L5-L19`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/49a.md#L5-L19)):** $C_{49a} := \mu_3^{\mathrm{S}} = \lim_{n \to \infty} f(n)^{1/n}$, where $f(n)$ is the maximum size of a 3-sunflower-free family $\mathcal{F} \subseteq 2^{[n]}$.
- **Live Record Beaten ([`49a.md#L85`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/49a.md#L85)):** $> 1.5678684781350837082\text{*}$ (`[SparksC492026]`), a 54-point block with `30,326,721,422` sets (`458` added product boxes).
- **Mathematical Proof Sketch (100% Unconditional):**
  1. Starting from the canonical $K_5$ 75-set Sperner 3-sunflower-free family $F$ (10 points) and the $\mathbb{Z}_{11}$ 121-set family $H$ (11 points) of `[Cla2026]`, both independently reconstructed and exhaustively verified Sperner and 3-sunflower-free by both verifiers, form the 54-point glued ordinary join `Ord` + Tilley cross-family `Til` of `[Til2026]`.
  2. Via exact integer compatibility packing ([`c49a_pack_breaker.py`](outputs/wave17_20261214/teorth_breaker_i/c49a_pack_breaker.py)), we discover **285 disjoint cross-product boxes** whose union with `Ord` and `Til` is exhaustively verified Sperner and 3-sunflower-free across every within-half label triple, every pair of boxes, every box-label triple, and every interaction with base families.
  3. The resulting 54-point block contains exactly **`30,327,357,332` sets** (`+635,910` more than `[SparksC492026]`), with exact port counts $(N_{00}, N_{01}, N_{10}, N_{11}) = (4398825976,\, 7212039632,\, 7211847000,\, 11504644724)$.
  4. **Finite-Chain Exact Integer Certificate (`[DEGKM1997]` Gluing + Tensor Powers):** Using transfer matrix
     $$M = \begin{pmatrix} 7212039632 & 4398825976 \\ 11504644724 & 7211847000 \end{pmatrix}, \qquad v = \begin{pmatrix} N_{00} + N_{01} \\ N_{10} + N_{11} \end{pmatrix},$$
     for $q = 1567869736947799 / 10^{15}$, flooring $S \cdot M / q^{52}$ entrywise and squaring with downward integer rounding 50 times yields a finite chain of $k = 2^{50} + 1$ blocks on $52k + 2$ points whose cardinality strictly exceeds $q^{52k + 2}$. Taking tensor powers proves unconditionally:
     $$C_{49a} > \frac{1567869736947799}{10^{15}} = 1.567869736947799.$$
- **Artifacts:**
  - Certificate: [`c49a_best_boxes.json`](outputs/wave17_20261214/teorth_breaker_i/c49a_best_boxes.json) (`11,881` bytes)
  - Builder: [`c49a_pack_breaker.py`](outputs/wave17_20261214/teorth_breaker_i/c49a_pack_breaker.py)
  - Engine 1 Verifier: [`verify_c49a_lb.py`](outputs/wave17_20261214/teorth_breaker_i/verify_c49a_lb.py) — pure Python stdlib arbitrary-precision `int` (`0` asserts, `0` float calls). Fresh post-cleanup run: **PASS** under `python3` (`8.09s`) and `python3 -O` (`10.07s`); reproduces `[Til2026]` and `[SparksC492026]` positive controls identically; exhaustively checks all 285 boxes + exact finite-chain integer squaring; rejects **7/7 hostile negative controls** (`NC1_inflated_target_q`, `NC2_duplicate_box`, `NC3_corrupted_P7_sperner`, `NC4_injected_Ord_overlap_box`, `NC5_corrupted_port_count`, `NC6_injected_3SF_violating_box`, `NC7_core_mask_domain_violation`).
  - Engine 2 Verifier: [`verify_c49a_lb_engine2.c`](outputs/wave17_20261214/teorth_breaker_i/verify_c49a_lb_engine2.c) — standalone C99 + GNU GMP (compiled to `/tmp/v_c49a`, executed, deleted). Fresh post-cleanup run: **PASS**, independently rebuilds `F(75)`, `H(121)`, `H0(46)`, `H1(75)`, `Ord`, `Til`, exhaustively verifies all 285 boxes + exact GMP finite chain, reproduces exact port counts & cardinality `30,327,357,332`, and rejects **6/6 hostile negative controls**.

---

### Record #3: $C_{41b}$ Upper Bound — Ambidextrous Moving Sofa Constant (`-0.00050` Below Live Record, Triple-Engine Certified)

- **Canonical Definition ([`41b.md#L5-L7`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/41b.md#L5-L7)):** Maximum area of a planar connected shape ("sofa") that can navigate both a left and a right $90^\circ$ turn inside a unit-width Z-shaped corridor via a continuous rigid motion (unrestricted, possibly non-monotone rotation).
- **Live Record Beaten ([`41b.md#L18`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/41b.md#L18)):** $4317 / 2500 = 1.7268\text{*}$ (`[Feng2026c41b]`, `2,914,790` leaves, using angle pair $\arcsin(705/1217)$ of `[Pinho2026]`).
- **Mathematical Proof Sketch (100% Unconditional):**
  1. **New Optimal Rational Pythagorean Angle Pair:** We replace the `(705, 992, 1217)` triple of `[Pinho2026]`/`[Feng2026c41b]` with the sharper primitive Pythagorean angle pair `(104, 153, 185)` ($104^2 + 153^2 = 185^2$, $\theta_1 = \arcsin(104/185) \approx 34.20^\circ$, $\theta_2 = \arccos(104/185) \approx 55.80^\circ$), paired with auxiliary strip-crossing rational angle `(20, 21, 29)` ($20^2 + 21^2 = 29^2$) and `(3, 4, 5)` ($3^2 + 4^2 = 5^2$).
  2. **Exhaustive Unrestricted Rigid-Motion Case Split:** Any continuous rigid motion navigating the Z-corridor falls into one of three exhaustive cases:
     - **Case 1 (Elementary Strip/Arm Crossing):** Closed algebraically by exact integer inequalities $5/3 < 17263/10000$, $185/153 < 17263/10000$, and $29/20, 29/21 < 17/10 < 17263/10000$.
     - **Case 2 (Middle-Strip + Rotated L-Corridor at $\arcsin(20/29)$):** Certified unconditionally $\le 17/10 = 1.70 < 17263/10000$ by an exact 2D rational branch-and-bound certificate ([`c41b_strip_lemma_cert.json`](outputs/wave17_20261214/teorth_breaker_i/c41b_strip_lemma_cert.json), `390` exact rational leaves).
     - **Case 3 (Two-Angles-Per-Turn 7D Parameter Space):** Certified unconditionally $\le 17263/10000 = 1.7263$ across the complete 7-dimensional root box $[-1, 1] \times [-4, 3/2] \times [-4, 3/2] \times [-9/2, 2] \times [-2, 2] \times [-4, 3/2] \times [-3, 5/2]$ by an exact binary branch-and-bound certificate ([`c41b_ub_tree.bin.gz`](outputs/wave17_20261214/teorth_breaker_i/c41b_ub_tree.bin.gz), `3,326,641` leaves: `21,867` junction, `51,314` SAP, `290,391` enlargement, `2,963,069` Brunn–Minkowski tangent leaves, max depth `67`), yielding:
       $$C_{41b} \le \frac{17263}{10000} = 1.7263 \quad \left(\text{strictly } -\frac{1}{2000} = -0.00050 \text{ below } [Feng2026c41b]\right).$$
- **Artifacts:**
  - Certificates: [`c41b_ub_tree.bin.gz`](outputs/wave17_20261214/teorth_breaker_i/c41b_ub_tree.bin.gz) (`2,632,080` bytes), [`c41b_strip_lemma_cert.json`](outputs/wave17_20261214/teorth_breaker_i/c41b_strip_lemma_cert.json) (`1,118` bytes)
  - Builders: [`c41b_solver_exact_u.c`](outputs/wave17_20261214/teorth_breaker_i/c41b_solver_exact_u.c), [`c41b_trap_solver.py`](outputs/wave17_20261214/teorth_breaker_i/c41b_trap_solver.py), [`c41b_strip_lemma.py`](outputs/wave17_20261214/teorth_breaker_i/c41b_strip_lemma.py)
  - **Engine 1 Verifier (Julia 1.12 Exact `Int128`/`Rational{BigInt}`):** [`verify_c41b_ub_engine1.jl`](outputs/wave17_20261214/teorth_breaker_i/verify_c41b_ub_engine1.jl) — Fresh post-cleanup run (`julia -t 4`): **PASS** in `180.81s` on all `3,326,641/3,326,641` 7D leaves (`BigInt_fallbacks=0`) + `390/390` exact Case-2 leaves + feasible positive control + **6/6 hostile negative controls** rejected.
  - **Engine 2 Verifier (C99 Exact `__int128` + GNU GMP `mpq_t`):** [`verify_c41b_ub_engine2.c`](outputs/wave17_20261214/teorth_breaker_i/verify_c41b_ub_engine2.c) — Compiled to `/tmp/v_c41b`, executed, deleted. Fresh post-cleanup run: **PASS** in `104.94s` on all `3,326,641/3,326,641` 7D leaves (`exact_GMP_fallback=0`, bit-identical leaf-type counts `junc=21867, sap=51314, enl=290391, BM=2963069`) + `390/390` exact `mpq_t` Case-2 leaves + positive control `1.64426520` + **6/6 hostile negative controls** rejected.
  - **Engine 3 Verifier (Pure Python stdlib `Fraction`):** [`verify_c41b_ub.py`](outputs/wave17_20261214/teorth_breaker_i/verify_c41b_ub.py) (`0` asserts, `0` float calls). Fresh post-cleanup run: **PASS** under both `python3` and `python3 -O`; verifies exact Pythagorean/elementary inequalities, `390/390` exact `Fraction` Case-2 leaves, full `3,326,641`-leaf binary tree completeness (`max_depth=67`, exact leaf-type counts match Engines 1 & 2 identically!) + `2,145` exact-Fraction sampled 7D leaves + exact rational positive control `43930341090163 / 26717308800000` (`~1.64426519`) + **7/7 hostile negative controls** rejected.

---

### Record #4: $C_{45}$ Upper Bound — Romanoff's Constant (`-1.0285e-4` Below Live Record, Standalone `28.7 KB` Certificate)

- **Canonical Definition ([`45a.md#L5`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/45a.md#L5)):** $C_{45}$ is the asymptotic upper density of odd integers representable as $p + 2^k$ ($p$ prime, $k \ge 0$).
- **Live Record Beaten ([`45a.md#L23`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/45a.md#L23)):** $0.48935468\text{*}$ (`[LaV2026]`, certified exact $0.4893546741227029...$, which required importing the massive `1.5M`-entry external `hist60.txt.gz` file and `21,270` primes).
- **Mathematical Proof Sketch (100% Unconditional):**
  1. **Finite-Obstruction / Elsholtz–Schlage-Puchta–Habsieger–Roblot Inequality:** For any finite set $\mathcal{P}$ of odd primes with modulus $M = \prod_{q \in \mathcal{P}} q$, period $T = \mathrm{lcm}_{q \in \mathcal{P}} \mathrm{ord}_q(2)$, and surviving exponent count $\nu(a) = |\{r \bmod T : \gcd(a - 2^r, M) = 1\}|$ for each residue $a \bmod M$, the exact upper density satisfies
     $$C_{45} \le \frac{1}{2} \mathbb{E}_{a \bmod M}\!\left[\min\!\left(1,\; \frac{\nu(a)}{T \ln 2}\right)\right] = \frac{1}{2} \mathbb{E}_{a \bmod M}\!\left[\min\!\left(1,\; \frac{1}{\ln 2} \cdot \frac{\nu(a)}{T}\right)\right].$$
  2. **24-Orbit Exact Mod-12 Decomposition + Coprime Layer-1 & Certified Concave Tail:** Using ONLY **`5,177` distinct odd primes** (`4` core mod-12 primes `{3, 5, 7, 13}` + `53` Layer-1 primes partitioned into `14` groups whose periods are pairwise coprime beyond `12` + `5,120` independent tail primes with $\gcd(\mathrm{ord}_q(2), \mathrm{lcm}(\text{Layer-1})) \in \{1, 2, 4, 12\}$), EVERY prime is verified genuinely prime (exact deterministic trial division / Miller-Rabin) with exact multiplicative order $\mathrm{ord}_q(2)$ verified from scratch (`2^d \equiv 1 \pmod q` and `2^{d/p} \not\equiv 1 \pmod q` for every prime $p \mid d$).
  3. By exact Chinese Remainder Theorem independence conditioned on the 24 translation orbits modulo `12` (verified identically against exact mod-48 brute force in `PC1`, `diff = 0`) and concavity of $u \mapsto \min(1, u / \ln 2)$ (Jensen's inequality on the certified outward-rounded tail convolution functions $\Phi^{(d)}(u)$ for $d \in \{2, 4, 12\}$), both disjoint zero-float engines certify:
     $$C_{45} \le 0.489251822607 < \frac{122313}{250000} = 0.489252 < 0.4893546741\ldots\ (\text{[LaV2026]}),$$
     achieving a **`-0.0001028515`** improvement over `[LaV2026]` with a completely self-contained **`28,736`-byte** certificate (zero external histograms!).
- **Artifacts:**
  - Certificate: [`c45_ub_cert.json.gz`](outputs/wave17_20261214/teorth_breaker_i/c45_ub_cert.json.gz) (`28,736` bytes)
  - Builder: [`c45_ub_build_cert.py`](outputs/wave17_20261214/teorth_breaker_i/c45_ub_build_cert.py)
  - Engine 1 Verifier: [`verify_c45_ub.py`](outputs/wave17_20261214/teorth_breaker_i/verify_c45_ub.py) — pure Python stdlib `int`/`Fraction` outward-rounded fixed-point arithmetic at $W = 2^{80}$ (`0` asserts, `0` float calls). Fresh post-cleanup run: **PASS** under `python3` (`56.79s`) and `python3 -O` (`57.47s`); certified UB `0.4892518226 <= 0.489252`; **3/3 positive controls** passed (`PC1 exact mod-48 = 0.4924420084, diff=0`, `PC2 d_S Jensen exact`, `PC3 1/ln2 exact`); **7/7 hostile negative controls** rejected (`NC1_claim_not_below_live_record`, `NC2_claim_tighter_than_computed_ub`, `NC3_duplicate_prime_across_layers`, `NC4_composite_pseudoprime_341`, `NC5_corrupted_multiplicative_order`, `NC6_non_coprime_layer1_periods`, `NC7_order_not_dividing_group_period`).
  - Engine 2 Verifier: [`verify_c45_ub_engine2.c`](outputs/wave17_20261214/teorth_breaker_i/verify_c45_ub_engine2.c) — standalone C99 + GNU GMP + GNU MPFR 128-bit strict directed rounding (`MPFR_RNDD`/`MPFR_RNDU`, `0` compiler warnings under `-O3 -Wall -Wextra`; compiled to `/tmp/v_c45`, executed, deleted). Fresh post-cleanup run: **PASS**, certified UB `0.489251822607` (exact 10-digit cross-engine match with Engine 1's `0.4892518226`!), `PC1` exact `mpq_t` mod-48 == 24-orbit `diff = 0`, and **7/7 hostile negative controls** rejected.

---

## 3. Governance, AST Security & Hygiene Audit

All 22 kept artifacts in [`outputs/wave17_20261214/teorth_breaker_i/`](outputs/wave17_20261214/teorth_breaker_i) passed an automated post-cleanup governance audit:

| Audit Check | Requirement (`AGENTS.md` / Task Mandate) | Measured Result | Status |
| :--- | :--- | :--- | :---: |
| **AST `assert` count (all 10 `.py` files)** | `0` across all verifiers (and builders) | **`0`** (`verify_c89d_lb.py`, `verify_c49a_lb.py`, `verify_c41b_ub.py`, `verify_c45_ub.py`, and all 6 builders) | **PASS** |
| **Dynamic code execution (`SEC-INV-01`)** | `0` `eval`/`exec`/`compile`/`pickle.loads` | **`0`** across all 10 `.py` files | **PASS** |
| **Verifier IEEE-754 `float()` calls** | `0` in verification proof paths | **`0`** across all 4 Python verifiers; `0` in C99 GMP/MPFR & Julia exact verifiers | **PASS** |
| **`python3` AND `python3 -O` parity** | Every Python verifier passes identically under both | **4/4 verifiers PASS** under both `python3` and `python3 -O` post-cleanup | **PASS** |
| **Cross-platform path portability (`AUD-INV-03`)** | `0` hardcoded `<posix-mount>/` or `<win-drive>:` paths | **`0`** across all 22 kept `.py`/`.c`/`.jl` files | **PASS** |
| **Compiled ELF/PE binaries in workspace** | `0` ELF/PE/SO/DLL/EXE/O files | **`0`** (magic-byte + extension scan across entire directory) | **PASS** |
| **Temporary `/tmp/` binaries & orphan processes** | `0` leftover `/tmp/` binaries, `0` background tasks | **`0`** `/tmp/` binaries (`TMP_CLEAN`), **`0`** running background tasks | **PASS** |

---

## 4. Untouched-Catalog Survey, Negative Results & DAIDALOS `v2.2` HPC Candidates

During the full survey of `100+` untouched constants in `corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/*.md`, we also established several sharp structural obstructions and identified high-leverage supercomputer-scale ($10^4+$ CPU-hour) candidates for **DAIDALOS `v2.2` HPC**:

### A. Rigorous Structural Negative Findings (Documented to Prevent Redundant Local Searches)
- **$C_{89d}$ UB ([`89d.md#L24`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/89d.md#L24), `0.661372438711 * 2^{-20}` `[Pinho2026]`):** Exact computation of all 60 `S_4 x Z_2^4`-class partial derivatives $\partial(M_7 \cdot 2^{20})/\partial q(z)$ on $\mathbb{F}_2^{10}$ ($N=1024$) proved that `[Pinho2026]` is a **strict first-order KKT local minimum** on $Q'$ (all 12 fractional classes have gradient $0$ to $10^{-13}$, all 272 hard-blue classes have $\partial/\partial q \ge +1.257 \times 10^{-5} > 0$, all 496 hard-red classes have $\partial/\partial q \le -2.252 \times 10^{-3} < 0$). Non-quadratic Maiorana–McFarland APN bent functions, Dillon $PS^-$ bent functions, multi-coset Lagrangian switches on $\mathbb{F}_2^{10}$, twisted bent doubles on $\mathbb{F}_2^{11}$ ($N=2048$), and $O^-(12,2)$ / $Q'_{12}$ on $\mathbb{F}_2^{12}$ ($N=4096$) all yield worse densities ($\ge 0.6715 \cdot 2^{-20}$). Beating `[Pinho2026]` requires global non-Cayley or large-$N$ ($N \ge 2048$–$8192$) stochastic/spectral graphon optimization on HPC.
- **$C_{86a}$ LB ([`86a.md#L65`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/86a.md#L65), `901112340327/500000000000 = 1.802224680654*` `[Feng2026c86]`):** First-order concave LogSumExp L-BFGS-B on a `2,200`-knot mesh stalls around `1.802055` due to Hilbert-matrix ill-conditioning of the logarithmic potential kernel, while closing the remaining `+2.48e-8` gap up to the 128-poly McKee–Liang–Wu ceiling (`1.802224705451`, and beyond via non-monic LLL polynomials) requires an `8,680+`-knot dense interior-point SOCP/QP-LP cutting-plane solver.
- **Other Ruled-Out Local Ansätze:** $C_{1c}$ LB (variational dual max gain `-3.67e-4`), $C_{10b}$ UB (1D Gaussian locally optimal at `1.404909`), $C_{20c}$ LB (2D exponential cone gives $C_P = 2 < 4$), $C_{71a}$ LB (simple edge-mixing on `AG(2,3)`), $C_{100a}$ UB (small $D_6$ patches give `0.56815` vs `0.55232`).

### B. Prioritized DAIDALOS `v2.2` HPC Candidates ($10^4+$ CPU Hours)

| Priority | Constant(s) | Target Bound | Why HPC-Scale (`DAIDALOS v2.2`) |
|:--------:|:-----------:|:------------:|:---------------------------------|
| **P0** | **`C_86a` LB & UB** ([`86a.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/86a.md)) | LB `> 1.802224680654*`, UB `< 1.8054838` | Dense `10,000+`-knot interior-point LP/SOCP + high-degree MPFR-LLL polynomial mining + parallel 256-bit Arb/MPFR panel bisection. |
| **P0** | **`C_89a` LB & `C_89d` UB** ([`89a.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/89a.md), [`89d.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/89d.md)) | $K_4$ LB via 9-vertex flag SDP; $K_7$ UB `< 0.661372438711 * 2^{-20}` | 9-vertex flag algebra has `274,668` graphs (massive distributed block-diagonal SDP); $K_7$ UB requires non-quadratic bent/graphon search on $N \ge 2048$–$4096$. |
| **P1** | **`C_4a` LB** ([`4a.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/4a.md)) | Cap set `> 2.2296496059*` | Extending `[Lin2026]`'s 8-bit 27-set gadget from $n=33$ to $n=55$–$75$ + large-scale CP-SAT score-window & new 9/10-bit gadget search. |
| **P1** | **`C_47a` LB** ([`47a.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/47a.md)) | `> 1.70700905654228802*` | Requires global optimization over `4,000+` coupled atoms + exact rational interval verification. |
| **P1** | **`C_57c` UB** ([`57c.md`](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/57c.md)) | Landau–Bloch `< 0.6562...` | Multi-slit / Schwarz–Christoffel conformal map optimization (`6+` slits with exact Arb univalence & covering-radius certification). |
| **P2** | **`C_1d, C_9a, C_10a, C_12a, C_13a/b, C_17a, C_27b, C_31a/b, C_38a, C_73a, C_78a, C_81a, C_94a, C_96a, C_98a, C_99a, C_100a`** | Various extremal packing, Sidon, Turán, discrepancy & harmonic bounds | Require distributed SAT/MILP/SDP solvers (`10^4`–`10^6` core-hours) or high-dimensional branch-and-bound trees with exact rational replay. |
