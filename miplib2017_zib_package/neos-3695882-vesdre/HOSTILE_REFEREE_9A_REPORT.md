# Wave-17 Hostile Zero-Shared-Code Soundness Referee #9A — Final Audit Report

**Date:** 2026-12-14  
**Target Claim:** MIPLIB 2017 `open-v31` global optimality closure of **`neos-3695882-vesdre`** at **`OPT_EXACT = 518.5 = 1037/2`** (`outputs/wave17_20261214/miplib_closer_b/`)  
**Audit Verdict:** **`SOUND_VERIFIED`** *(Tier 2 — Certified Finite Instance Exact Zero-Violation Global Optimality, with 3 minor prose-precision clarifications noted in §6 below)*  
**Governance:** `AGENTS.md` (`SEC-INV-01..03`, `MATH-INV-01..04`, `AUD-INV-01..03`) & `solver-independent-validation/SKILL.md`  
**Zero-Shared-Code Guarantee:** 100% independent clean-room Python + C++20 verification stack built from scratch directly on raw `.mps.gz`; ZERO code shared with `outputs/wave17_20261214/miplib_closer_b/scripts/`.

---

## 1. Executive Verdict

We independently audited every link in the global optimality proof for **`neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`)** from raw immutable inputs with zero shared code, zero `assert` statements, exact `fractions.Fraction` arithmetic, and a from-scratch C++20 exact minimum-duration pricing DP (`__int128` checked arithmetic, unclamped exact `U`, zero heuristics, zero `U == 1500` shortcut):

1. **Immutable Input Integrity:** All pre-audit and post-audit SHA-256 digests match bit-for-bit (`0` drift). The decompressed raw MPS digest `76edcc47cf037cdc0f2e9d4b255e91e334eb93b6ca5e7747ba2aa60d21fadc7d` matches the claimed benchmark byte-for-byte.
2. **Exact Zero-Violation Primal Witness:** Independently evaluated against all **`191,504` raw MPS constraint rows**, **`6,135` variable bounds**, and **`5,955` binary domains** in exact `fractions.Fraction`: **`EXACT_OBJ = 1037/2 = 518.5`**, **`0`** row violations, **`0`** bound violations, **`0`** integrality violations.
3. **Exact `0.1`-Lattice & Total Unimodularity (TU) Theorem:** Verified exhaustively across all **`598,125` nonzero matrix entries**, all **`191,504` RHS values**, and all **`6,135` bounds** directly in raw `.mps.gz`. Every continuous-involving row is strictly either a directed difference constraint (`+1, -1`) or a unit bound (`+1` or `-1`), and all continuous variables have pointed domain $[0, +\infty)$. Thus for every exact binary vector $x \in \{0,1\}^{5955}$, the feasible continuous subproblem is TU with RHS in $\frac{1}{10}\mathbb{Z}$, forcing $\text{OPT}_{\text{EXACT}} \in \frac{1}{10}\mathbb{Z}$.
4. **B&B Partition Completeness & SR Cut Soundness:** Verified all `31` tree nodes (`15` customer-to-customer arc branches, `16` leaves, `0` open nodes, max depth `7`, exact partition measure $\sum_{L} 2^{-\text{depth}(L)} = 1/1$, `0` cycles, `0` gaps, `0` illegal fixings) and all **`205` rank-1 3-customer Subset-Row cuts** (`|S| = 3` strictly distinct customers in `{1..34}`, `0` duplicates within any leaf, all duals $\mu_S \le 0$, all `v_row_int = 0 <= 0`).
5. **Independent Clean-Room C++20 Exact Pricing DP Replay (`16 / 16` Exact Matches):** Replayed all `16 / 16` leaves directly from raw-MPS-extracted routing parameters under both **`python3`** (`25.09 s` total, `6.61 s` DP) and **`python3 -O`** (`22.02 s` total, `6.54 s` DP). Every single leaf matched the certificate to **1 part in $5.18 \times 10^9$** (`16 / 16` exact integer matches), certifying global dual lower bound **`5,184,004,245 / 10,000,000 = 518.4004245 > 518.4`** (strict margin **`+0.0004245`**). An additional zero-backward-pruning brute-force DP spot check on the two tightest leaves (`30006` and `30008`, generating `49.5M` and `32.9M` labels with ZERO completion pruning) confirmed the identical integers **`5,184,004,245`** and **`5,184,007,194`**.
6. **Hostile Negative-Control Attack Suite (`28 / 28` Rejected, `0` Accepted):** Executed **`14` distinct surgical forgery attacks** across both `python3` and `python3 -O` (`28` black-box subprocess runs), including live C++20 DP dual-shift detection, `+1`-unit bound inflation, dropping 1 leaf, flipping branch polarity, SR dual sign & 4-customer cut injection, primal binary/TW mutation, and raw MPS `0.1`-lattice / bound / non-TU tampering: **`28 / 28` REJECTED** with **`28 / 28` exact semantic diagnostic matches** (`0` forged acceptances).

> [!IMPORTANT]
> **Honest Exact-MIP vs. MIPLIB `1e-6` Float64 Tolerance Framing (`MATH-INV-01`):**  
> This audit certifies **`OPT_EXACT = 518.5 = 1037/2`** strictly for the **exact zero-violation MIP** ($x \in \{0,1\}^{5955}$, $0$ primal/row/integrality tolerance). Published MIPLIB `v38.solu` (`=best= 518.0526087188509`) and `v36` (`518.350548`) achieve lower objective values solely by exploiting MIPLIB's `1e-6` integrality tolerance against the model's `M = 30,000` big-M travel-time rows ($30{,}000 \times 10^{-6} = 0.03$ duration shortcut per fractional arc). That float64 big-M relaxation is a distinct feasible set; this certificate proves exact zero-violation global optimality (`OPT_EXACT = 518.5`) and does **not** bound `1e-6`-infeasible fractional solutions below `518.5`.

---

## 2. Immutable Input Hashes (Verified Pre- and Post-Audit)

| Input Artifact | Compressed Size (B) | Compressed SHA-256 | Decompressed Size (B) | Decompressed SHA-256 |
|---|---:|---|---:|---|
| [neos-3695882-vesdre.mps.gz](outputs/wave13_20261213/miplib_open_closer/instances/neos-3695882-vesdre.mps.gz) | 3,141,364 | `d4659d6d0d325d2e1d9603da22265545f0e2e32f1ac88f901c416d8d663ede4f` | 22,972,067 | `76edcc47cf037cdc0f2e9d4b255e91e334eb93b6ca5e7747ba2aa60d21fadc7d` |
| [neos-3695882-vesdre_opt518_5_bcp_cert.json.gz](outputs/wave17_20261214/miplib_closer_b/certificates/neos-3695882-vesdre_opt518_5_bcp_cert.json.gz) | 5,254 | `65505045818a60c9439d67ed7f22c69a19878a71ae1819e04ca563e06c923b96` | 59,435 | `7efe738f0852d63b611ab30cf7d7f1ace78ea725096f98110020ad969976257c` |
| [neos-3695882-vesdre_exact_518_5.sol.gz](outputs/wave17_20261214/miplib_closer_b/certificates/neos-3695882-vesdre_exact_518_5.sol.gz) | 387 | `c0ff216873ec5f4811bfc90afddcf65fff2cc8eba9770b254257dc3372639722` | 815 | `089269eaf990caa239a8ba9a6f96ae02eb0acc0d02598a7aadce7e9ccd6e56bb` |

All three immutable artifacts matched bit-for-bit before and after all verification and negative-control runs (`0` bytes altered).

---

## 3. Exact Mathematical Audit: Raw MPS Decomposition, TU `0.1`-Lattice Theorem & VRPTW Equivalence

Parsed from scratch by [referee9a_audit_core.py](outputs/wave17_20261214/soundness_referee_9a_vesdre/referee9a_audit_core.py) in exact `fractions.Fraction`:

### 3.1 Exact Row & Column Partition (`191,504` Constraints, `6,135` Columns)
- **Columns (`6,135` total):**
  - `180` continuous arrival-time variables `C0001..C0180` representing $T_{k,i}$ for $k \in \{0..4\},\, i \in \{0..35\}$, with standard MPS default domain $[0, +\infty)$ (`0` explicit `BOUNDS` entries on continuous columns).
  - `5,955` binary arc variables `C0181..C6135` (`'INTORG'`..`'INTEND'` + `UP BOUND 1`, default lower bound `0`), representing $x_{k,u,v} \in \{0,1\}$ across `5` identical vehicles × `1,191` arcs (`35` from depot `0` to `{1..35}` + `34 × 34 = 1,156` from customers `{1..34}` to `{1..35} \setminus \{u\}`).
- **Objective Row (`R191505`, default MPS minimization, no `OBJSENSE`):**
  $$\min \sum_{k=0}^{4} (T_{k,35} - T_{k,0}), \qquad \text{all } 10 \text{ coefficients } \in \{-1, +1\} \subset \mathbb{Z}.$$
- **Exhaustive Classification of All `191,504` Constraint Rows (`0` unclassified rows):**

| Row Class | Count | Sense | Continuous Support & Coeffs | Binary Support & Exact Mathematical Meaning |
|---|---:|---:|---|---|
| Big-M travel/service arcs | `5,955` | `G` | 2 vars: `(+1, -1)` | $T_{k,v} - T_{k,u} - 30000 x_{k,u,v} \ge t_{u,v} - 30000$, identical across all 5 vehicles, $t_{u,v} \in [0, 61.5] \cap \frac{1}{10}\mathbb{Z}$, $t_{0,35} = 0$, and **strictly positive** $t_{u,v} > 0$ for all $u, v \in \{1..34\}, u \ne v$ |
| Customer upper time windows | `170` | `L` | 1 var: `(+1)` | $T_{k,i} - l_i \sum_{v \ne i} x_{k,i,v} \le 0$ for all $k \in \{0..4\}, i \in \{1..34\}$ ($l_i \in [35, 299] \cap \mathbb{Z}$) |
| Customer lower time windows | `35` | `L` | 1 var: `(-1)` | $-T_{k,i} + e_i \sum_{v \ne i} x_{k,i,v} \le 0$ for 7 customers $i \in \{1, 3, 10, 11, 23, 28, 34\}$ ($e_i \in \{30, 40, 90, 150\}$; other 27 have $e_i = 0$ via $T_{k,i} \ge 0$) |
| Depot out-degree | `5` | `E` | `0` | $\sum_{v=1}^{35} x_{k,0,v} = 1$ for $k = 0..4$ |
| Customer exact coverage | `34` | `E` | `0` | $\sum_{k=0}^{4} \sum_{u \ne i} x_{k,u,i} = 1$ for $i = 1..34$ |
| Customer flow conservation | `170` | `E` | `0` | $\sum_{u \ne i} x_{k,u,i} - \sum_{v \ne i} x_{k,i,v} = 0$ for $k=0..4, i=1..34$ |
| Vehicle capacity | `5` | `L` | `0` | $\sum_{u=1}^{34} q_u \sum_{v \ne u} x_{k,u,v} \le 25$, identical across $k=0..4$, $q_u \in \frac{1}{10}\mathbb{Z}_{>0}$, $\sum q_u = 111.8$ |
| 2-cycle elimination | `5,610` | `L` | `0` | $x_{k,u,v} + x_{k,v,u} \le 1$ (5 vehicles × 34 × 33 ordered pairs) |
| 3-cycle elimination | `179,520` | `L` | `0` | $x_{k,u,v} + x_{k,v,w} + x_{k,w,u} \le 2$ (5 vehicles × 34 × 33 × 32 directed triples) |
| **Total** | **`191,504`** | — | **`5,955` diff + `205` unit + `185,344` zero** | **100% of raw MPS rows classified** |

### 3.2 Rigorous Proof of the Exact `0.1`-Lattice & Total Unimodularity Theorem
1. **Lattice Integrality of All Data:** Every one of the `598,125` matrix nonzeros (objective + all `191,504` constraint rows), every RHS value, and every variable bound was checked in exact `fractions.Fraction` to satisfy `(10 * val).denominator == 1`.
2. **Total Unimodularity of the Continuous Subsystem:** For any fixed binary assignment $x \in \{0,1\}^{5955}$, moving binary columns to the RHS produces a continuous linear program $\min \{c^T T : A_c T \ge b'(x),\; T \ge 0\}$ where $c \in \{-1, 0, +1\}^{180}$, $b'(x) \in (\frac{1}{10}\mathbb{Z})^{6160}$, and **every row of $A_c$** is either:
   - a directed difference row with one `+1` and one `-1` (`5,955` rows), or
   - a unit row with one `+1` or one `-1` (`205` rows).
   The matrix $A_c$ is therefore the transpose of a directed-graph node-arc incidence matrix augmented with unit rows, which is **Totally Unimodular (TU)** (every square submatrix has determinant in $\{-1, 0, +1\}$).
3. **Pointedness, Boundedness & Exact `0.1`-Lattice Conclusion:** Because $T \ge 0$, the continuous polyhedron is pointed (contains no lines). Because every customer-to-customer arc has $t_{u,v} > 0$, no disconnected customer cycle can satisfy $T_{k,v} - T_{k,u} \ge t_{u,v}$ around a cycle; thus every feasible integer $x$ decomposes into 5 disjoint depot-to-depot elementary paths (or empty $0 \to 35$ paths) with $T_{k,35} - T_{k,0} \ge 0$, bounding the continuous LP below. Hence the continuous optimum for any feasible $x$ is attained at a vertex $T_B = A_B^{-1} b'_B(x) \in (\frac{1}{10}\mathbb{Z})^{180}$ (by Cramer's rule with $\det(A_B) = \pm 1$), and $c \in \mathbb{Z}^{180}$ guarantees $\text{OPT}_{\text{EXACT}} \in \frac{1}{10}\mathbb{Z}$.
4. **Big-M Non-Interference & Exact VRPTW Equivalence:** Since $\max_i l_i = 299.0$ and $\max t_{u,v} = 61.5$, active schedules have $T_{k,v} \le 360.5$ and unvisited customer variables are forced to $T_{k,i} = 0$, whereas inactive big-M constraints require only $T_{k,v} - T_{k,u} \ge t_{u,v} - 30000 \le -29938.5$, which is strictly non-binding. Therefore the raw MIP is in exact 1-to-1 correspondence (up to vehicle symmetry) with partitioning $\{1..34\}$ into $m \le 5$ feasible elementary routes (in fact $m = 5$ since $\sum q_i = 111.8 > 4 \times 25 = 100$) minimizing $\sum_{p=1}^m D^*(r_p)$.

### 3.3 Exact Minimum-Duration `(E, D, U)` & `ng+prev` Relaxation Soundness Proof
- By LP duality on the 1D difference-constraint graph of a single route $P = (0, v_1, \dots, v_m, 35)$ with $T_0, T_{m+1} \in [0, +\infty)$, the exact minimum duration is $D^*(P) = \max\big(S(P),\, E(P) - U(P)\big)$, recursively computed by $E_k = \max(e_{v_k}, E_{k-1} + t)$, $U_k = \min(U_{k-1}, l_{v_k} - (D_{k-1} + t))$, $D_k = \max(D_{k-1} + t, E_k - U_k)$ with $U_0 = +\infty$. Cross-validated against explicit Bellman-Ford / longest-path evaluation on all `5` incumbent routes (`sum = 5185` exact) plus `2,000` random routes (`1,255` feasible): **`0 / 2,000` mismatches**.
- **Exact `ng+prev` Relaxation Proof:** For the memory transition $M_0 = \emptyset$, $M_1 = \{v_1\}$, $M_j = (M_{j-1} \cap N(v_j)) \cup \{v_j\} \cup \{v_{j-1}\}$, induction gives $M_j \subseteq \{v_1, \dots, v_j\}$ on every path. Hence every elementary route $r \in \mathcal{R}(B)$ satisfies $v_{j+1} \notin M_j$ at every step (strict inclusion $\mathcal{R}(B) \subseteq \widetilde{\mathcal{R}}_{\text{ng+prev}}(B)$), and monotonicity $M_1 \subseteq M_2 \implies M'_1 \subseteq M'_2$ validates exact dominance without separate predecessor state.
- **Exact Jepsen–Tilk–Irnich Dominance Proof:** For any suffix $Q$, $D^*(P \circ Q) = \max(D_u + A(Q),\, B(Q) - U_u)$, so for two labels $K, L$ at node $u$ with $K.\text{cap} \le L.\text{cap}$, $K.M = L.M$, $K.E \le L.E$, and $\text{sr\_ex}(K, L) = \sum_{t: p_K(t)=1 \wedge p_L(t)=0} (-\mu_t) \ge 0$, the conditions $K.\text{rc}_D + \text{sr\_ex} \le L.\text{rc}_D$ and $K.\text{rc}_U + \text{sr\_ex} \le L.\text{rc}_U$ guarantee $\overline{c}(K \circ Q) \le \overline{c}(L \circ Q)$ for every feasible suffix $Q$.

---

## 4. Independent 16-Leaf Clean-Room C++20 Exact DP Replay Results

Executed via clean-room [referee9a_exact_dp.cpp](outputs/wave17_20261214/soundness_referee_9a_vesdre/referee9a_exact_dp.cpp) (compiled to `/tmp/referee9a_exact_dp` with `g++ -O3 -std=c++20 -fopenmp -Wall -Wextra -Werror`, binary deleted post-audit) orchestrated by [referee9a_full_verifier.py](outputs/wave17_20261214/soundness_referee_9a_vesdre/referee9a_full_verifier.py).

- **Clean `python3` run:** `VERDICT=SOUND_VERIFIED`, `25.09 s` total (`mps_parse=9.80 s`, `primal=1.29 s`, `dp_replay=6.61 s`).
- **Clean `python3 -O` run:** `VERDICT=SOUND_VERIFIED`, `22.02 s` total (`mps_parse=7.48 s`, `primal=1.53 s`, `dp_replay=6.54 s`).
- **Global Cutoff (`518.4`):** `5,184,000,000` (scale `1,000,000` on `10×` duration $\implies$ divisor `10,000,000`).

| Rank | Leaf ID | Depth | Forb / Req Arcs | SR Cuts | `v_row` | Claimed `min_rc` | Indep. `min_rc` | Indep. RHS Dual | Indep. Exact LB (scaled) | Exact Decimal LB | Margin `> 518.4` | Match? |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 *(worst)* | `30006`* | 6 | `4 / 2` | 15 | 0 | `-2` | `-2` | `5,184,004,255` | `5,184,004,245` | `518.4004245` | `+0.0004245` | **EXACT** |
| 2 | `30008`* | 7 | `5 / 2` | 12 | 0 | `0` | `0` | `5,184,007,194` | `5,184,007,194` | `518.4007194` | `+0.0007194` | **EXACT** |
| 3 | `12`* | 3 | `1 / 2` | 14 | 0 | `-96,429` | `-96,429` | `5,184,510,716` | `5,184,028,571` | `518.4028571` | `+0.0028571` | **EXACT** |
| 4 | `6`* | 2 | `0 / 2` | 15 | 0 | `-2` | `-2` | `5,184,058,825` | `5,184,058,815` | `518.4058815` | `+0.0058815` | **EXACT** |
| 5 | `10007` | 6 | `5 / 1` | 12 | 0 | `-1` | `-1` | `5,184,080,014` | `5,184,080,009` | `518.4080009` | `+0.0080009` | **EXACT** |
| 6 | `30007` | 7 | `6 / 1` | 15 | 0 | `-2` | `-2` | `5,184,171,053` | `5,184,171,043` | `518.4171043` | `+0.0171043` | **EXACT** |
| 7 | `20002`* | 4 | `2 / 2` | 13 | 0 | `0` | `0` | `5,184,200,000` | `5,184,200,000` | `518.4200000` | `+0.0200000` | **EXACT** |
| 8 | `10` | 3 | `1 / 2` | 16 | 0 | `-1` | `-1` | `5,184,265,384` | `5,184,265,379` | `518.4265379` | `+0.0265379` | **EXACT** |
| 9 | `10005` | 6 | `6 / 0` | 15 | 0 | `-2` | `-2` | `5,184,422,301` | `5,184,422,291` | `518.4422291` | `+0.0422291` | **EXACT** |
| 10 | `20001` | 4 | `3 / 1` | 15 | 0 | `-1` | `-1` | `5,184,500,000` | `5,184,499,995` | `518.4499995` | `+0.0499995` | **EXACT** |
| 11 | `10002` | 4 | `3 / 1` | 12 | 0 | `-1` | `-1` | `5,184,500,000` | `5,184,499,995` | `518.4499995` | `+0.0499995` | **EXACT** |
| 12 | `30002` | 4 | `2 / 2` | 9 | 0 | `0` | `0` | `5,184,500,000` | `5,184,500,000` | `518.4500000` | `+0.0500000` | **EXACT** |
| 13 | `10008` | 6 | `4 / 2` | 9 | 0 | `0` | `0` | `5,184,500,000` | `5,184,500,000` | `518.4500000` | `+0.0500000` | **EXACT** |
| 14 | `30004` | 5 | `3 / 2` | 10 | 0 | `0` | `0` | `5,185,000,000` | `5,185,000,000` | `518.5000000` | `+0.1000000` | **EXACT** |
| 15 | `10006` | 6 | `5 / 1` | 11 | 0 | `-1` | `-1` | `5,185,071,429` | `5,185,071,424` | `518.5071424` | `+0.1071424` | **EXACT** |
| 16 | `11` | 3 | `2 / 1` | 12 | 0 | `-2` | `-2` | `5,186,115,913` | `5,186,115,903` | `518.6115903` | `+0.2115903` | **EXACT** |

*\*Leaves marked with `*` (`30006`, `30008`, `12`, `6`, `20002`) were additionally cross-checked in `--no-bwd` brute-force mode (ZERO backward bound pruning, ZERO cutoff pruning): e.g., Leaf `30006` (`49,537,605` gen, `3,710,763` kept, `28.68 s`) $\to$ `5,184,004,245` exact; Leaf `30008` (`32,929,612` gen, `2,525,036` kept, `19.56 s`) $\to$ `5,184,007,194` exact.*

---

## 5. Hostile Forged Negative-Control Attack Matrix (`14` Attacks × `{python3, python3 -O}` = `28` Runs)

Executed via [referee9a_negative_controls.py](outputs/wave17_20261214/soundness_referee_9a_vesdre/referee9a_negative_controls.py) (full black-box subprocess invocations against mutated inputs; raw results in [negative_controls_results.json](outputs/wave17_20261214/soundness_referee_9a_vesdre/negative_controls_results.json)):

| Attack ID | Hostile Mutation | `python3` | `python3 -O` | Exact Verifier Rejection Diagnostic |
|---|---|---:|---:|---|
| `A01_drop_one_leaf` | Delete leaf `30008` from `leaves` (adjusting count to `15`) | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Missing leaves from leaves array: {30008}` |
| `A02_flip_branch_polarity` | Flip `[2, 8, 1] -> [2, 8, 0]` in leaf `6` | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Leaf 6 branches mismatch vs tree path` |
| `A03_positive_sr_dual` | Set illegal positive SR dual `+1` on `<= 1` cut in leaf `6` | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Leaf 6 SR cut 0 illegal positive dual mu=1 (must be <= 0 for <= 1 cut)` |
| `A04_non_distinct_sr_cut` | Corrupt SR cut triple in leaf `6` to `[10, 10, 25]` | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Leaf 6 SR cut 0 non-distinct customers: (10, 10, 25)` |
| `A05_inject_4cust_sr_cut` | Inject invalid 4-customer SR cut `[1, 2, 3, 4, -1000000]` (RHS `1`) | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Leaf 6 SR cut 15 malformed (must be 3-customer [i,j,k,mu])` |
| `A06_shift_pi_live_dp` | Shift `pi[0]` & claimed LB by `+500,000` in leaf `6` *(caught LIVE by C++20 DP!)* | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Leaf 6 FORGED/INFLATED bound: claimed_lb=5184558815 > independent true_lag=5182058825 (ind_min_rc=-500000)` |
| `A07_lower_leaf_lb_below_518_4` | Shift leaf `30006` `pi[0]` & LB by `-500,000` (`<= 518.4`) | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Leaf 30006 FAILS optimality cutoff: independent true_lag=5183504245 <= cutoff=5184000000` |
| `A08_inflate_claimed_lb_by_1` | Inflate leaf `30006` claimed `exact_lb_scaled` by `+1` unit (`5184004246`) | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Leaf 30006 FORGED/INFLATED bound: claimed_lb=5184004246 > independent true_lag=5184004245` |
| `A09_positive_v_row_dual` | Set illegal positive `v_row_int = +1` on `<= 5` vehicle row in leaf `6` | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Leaf 6 illegal v_row_int=1 (must be <= 0)` |
| `A10_mutate_primal_binary` | Mutate primal binary `C0192` from `1` to fractional `0.5` | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Primal integrality violations: 1` |
| `A11_break_primal_tw` | Break primal time window `C0119` ($T_{3,10}: 150.0 \to 149.9$) | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Primal row violations: 2 (first: ('R189506', 'G', -59989/2, -149972/5))` |
| `A12_tamper_mps_01_lattice` | Tamper raw MPS `R185345` RHS `-29996.7 -> -29996.75` | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Non-0.1-lattice value -119987/4 at rhs[R185345] (10*val=-599935/2)` |
| `A13_corrupt_mps_var_bound` | Corrupt raw MPS `UP BOUND C0181 1 -> 2` | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Integer col C0181 not binary [0,1]: [0, 2]` |
| `A14_tamper_mps_non_tu_cont` | Tamper raw MPS cont coeff `C0001 R185345 -1 -> -2` | **REJECT (`rc=1`)** | **REJECT (`rc=1`)** | `Non-TU 2-var continuous pattern [Fraction(-2, 1), Fraction(1, 1)] in row R185345` |

**Score:** **`28 / 28` forged runs rejected (`0` accepted)**, **`28 / 28` exact semantic diagnostic matches**, **`2 / 2` clean passes (`python3` & `python3 -O`)**.

---

## 6. Hostile Technical Clarifications (Non-Fatal Prose Discrepancies in Closer's `REPORT.md`)

Although the certificate, primal witness, and mathematical optimality proof are **100% mathematically sound**, our independent clean-room reconstruction surfaced **three prose imprecisions** in `miplib_closer_b/REPORT.md` that future external verifiers and papers should state accurately:

1. **Immediate-Predecessor `ng`-Memory Semantics (`| {u}`):** `REPORT.md` describes the pricing relaxation as "`ng`-route dynamic programming" without noting that the certificate relies on the stronger (yet strictly sound!) memory update $M_{\text{new}} = (M \cap N(v)) \cup \{v\} \cup \{u\}$. Under standard Baldacci–Mingozzi–Roberti `ng`-routes *without* `| {u}` (even with strict 2-cycle elimination $v \ne u_{\text{prev}}$), `10 / 16` leaves admit non-elementary 3- to 6-cycle routes with negative reduced cost (e.g., Leaf `20002` admits `0->16->11->12->14->16->15->20->22->18->10->16->35` with `rc = -2,200,000`). Because $M_{\text{new}} \subseteq \text{visited}(P)$ holds inductively on every path, the `| {u}` update is 100% sound for elementary routes and preserves monotonicity for dominance; however, any independent verifier MUST be informed of this exact relaxation definition in the certificate specification.
2. **Fractional `0.1`-Tenths Demands (Not Integers):** `REPORT.md` §3.1 writes "identical integer demands $q_i$", whereas raw MPS capacity rows `R185340..R185344` contain tenths in $\frac{1}{10}\mathbb{Z}_{>0}$ (e.g., $q_4 = 1.5, q_{14} = 3.9, \sum q_i = 111.8$, scaled integers $10 q_i \in \{10..150\}$ vs. $10 Q = 250$). This does not affect proof soundness or the `0.1`-lattice theorem.
3. **Unbounded Depot Time Windows `[0, +inf)` (Not `[0, 150]`):** `REPORT.md` §3.1 loosely writes `([0, 150] at depot)`, whereas raw MPS places NO upper bound on $T_{k,0}$ or $T_{k,35}$ (`0` explicit `BOUNDS` on continuous columns; the optimal primal witness itself has $T_{3,35} = 196.2$ and $T_{4,35} = 156.8$). The constant `150.0` (`1500` tenths) is actually $\max_{i \in 1..34} e_i$ (attained at customers `10` and `34`), which is why clamping $U$ at `1500` leaves $D^*(P)$ invariant for all routes in this instance.

---

## 7. Security, Hygiene & Cleanliness Verification

Verified programmatically by [referee9a_finalize.py](outputs/wave17_20261214/soundness_referee_9a_vesdre/referee9a_finalize.py) and recorded in [referee9a_receipt.json](outputs/wave17_20261214/soundness_referee_9a_vesdre/referee9a_receipt.json):
- **AST Audit across all `5` Referee #9A Python scripts:** `0` `assert` statements, `0` `eval`/`exec`/`compile`/`pickle.loads`, `0` `shell=True`, `0` `neo4j` imports, `0` hardcoded OS paths, `0` imports from `miplib_closer_b`.
- **Binary Cleanliness:** `0` compiled ELF/PE binaries in `outputs/wave17_20261214/soundness_referee_9a_vesdre/`; all `/tmp/referee9a*` compiled binaries and temporary attack directories deleted (`TMP_CLEAN_OK`).
- **Process Cleanliness:** `0` orphan WSL processes (`ORPHANS_ZERO_OK`).
