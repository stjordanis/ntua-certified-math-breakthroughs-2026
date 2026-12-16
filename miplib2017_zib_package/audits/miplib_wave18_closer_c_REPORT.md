# Wave-18 MIPLIB 2017 `open-v31` Closer C — Final Technical Report

**Date:** 2026-12-16  
**Role:** Wave-18 MIPLIB 2017 `open-v31` Closer C (Hunting Global Closure #5+ after `genus-sym-g62-2 = -38`, `xmas10 = -497`, `xmas10-2 = -497`, `neos-3695882-vesdre = 518.5`)  
**Workspace Ownership:** Exclusively [`outputs/wave18_20261216/miplib_closer_c/`](outputs/wave18_20261216/miplib_closer_c)  
**Epistemic & Security Standard:** `MATH-INV-01..04`, `SEC-INV-01..03`, zero-`assert` standalone exact verifiers (`python3` and `python3 -O`), immutable raw `.mps.gz` SHA-256 verification.

---

## 1. Executive Summary & Verdicts

### Live MIPLIB 2017 Standings Verification (2026-12-16)
Before targeting any instance, live ZIB MIPLIB 2017 status was verified over IPv4 against `miplib.zib.de`:
- Latest official solufile remains [`live_miplib2017-v38.solu`](outputs/wave18_20261216/miplib_closer_c/live_miplib2017-v38.solu) (Dec 6, 2026; SHA-256 `10d8707da8d8ed9935af8ed94cb90fe62e038cc28aa7c653309470b9e8703ea7`).
- Official open testset [`live_open-v31.test`](outputs/wave18_20261216/miplib_closer_c/live_open-v31.test) (SHA-256 `f761006d3275617696819e60285b0532fad58d274031bb6d44a945cf42e7a00c`).
- Cross-filtering all 210 live `tag_open.html` instances against Anthropic's 61 `v38` closures, LLM4MIP's 46 closures, Stylianos's 7 prior closures (`S7`), and Wave-13..17's 4 closures yielded **98 strictly uncontested `open-v31` instances** archived in [`uncontested_98_enriched.json`](outputs/wave18_20261216/miplib_closer_c/uncontested_98_enriched.json).

### Headline Verdicts Table

| Instance | Live `v38` / `open-v31` | Prior Best Bounds (`v38` / LLM4MIP / COPT-10h) | Wave-18 Result & Epistemic Tier | Verdict |
| :--- | :--- | :--- | :--- | :--- |
| **`graph40-20-1rand`** | `=best= -15` / **OPEN** | `v38=-15`, LLM4MIP **OPEN** (`dual=null`, graph identity uncertified), COPT-10h `-134.43` (`88.8%` gap) | **Tier 2 Exact Global Optimality (`OPT_EXACT = -15`)**: zero-violation `Fraction` primal (`0 / 99,067` rows) + **Double-Engine LRAT UNSAT proofs** (`JordanSolver CleanRoomCertSAT` `0.724s` + `CaDiCaL` `0.223s`, both `lrat-check-strict` `c VERIFIED`). Canary **`2/2` clean, `0/18` forged accepted**. | **`SOUND_CLOSED` (CLOSURE #5)** |
| **`ns1690781`** | `=best= -929.71062241` / **OPEN** | `v38=-929.7106`, LLM4MIP **OPEN** (`[-932.7213, -928.1888]`, exact cert `-935.38`), COPT-10h `-1022.68` | **Tier 2 Exact 1,402-Box & Primal Lemma**: exact `0 / 11,181`-violation rational primal (`-929.710622405999629`) + exact rational refutation of **`1,402 / 1,404`** opening boxes (`249` Pigeonhole Farkas + `1,153` exact Neumaier-Shcherbina LP duals, exact floor `-935.3798517091583`, canary **`2/2` clean, `0/12` forged accepted**) + strict-tol SCIP refutation of `Box (16,10,3)` (`246.08s`, `6,366` nodes), collapsing entire MIP to **1 sole opening box `Box (15,10,3)`** (`prio_chrono` SCIP `-933.4646` in `692s`). | **Tier 2 Structural Reduction + `DAIDALOS_CANDIDATE` (`~10-50` CPU-hrs)** |
| **`neos-1420790`** | `=best= 3119.8051` / **OPEN** | `v38=3119.81`, LLM4MIP `[3067.07, 3119.81]`, COPT-10h `3003.05` | Proved exact 6-identical-block $S_6$ symmetry (`720x`) + exact concave $\phi_4(s)$ cost (`+44` gap); Iter-0 DW `2954.99`; MOSEK disj+RLT-SOCP `2942.75`; Colab $S_6+\phi_4$ 60s SCIP `2948.40` / 8t HiGHS `2952.49`. Requires stabilized Branch-and-Price. | **`DAIDALOS_CANDIDATE` (`400-1500` CPU-hrs)** |
| **`milo-v12-6-r1-75-1`** | `=best= 1153756.40` / **OPEN** | `v38=1153756.40`, COPT-10h `1135852.03` (`1.55%` gap) | Dissected 385-bar truss (`||B_disp^T - B_eq|| = 0`, 6 areas `{2..500}`, Euler buckling). MOSEK raw LP `669,700.76` -> 6-piece Perspective Compliance SOCP `673,098.65` (`2.05s`) -> disaggregated buckling `669,913.42`. | **`DAIDALOS_CANDIDATE` (`500-2000` CPU-hrs)** |
| **`ns1828997`** | `=best= 8` / **OPEN** | `v38=8`, COPT-10h `0` | 375 core binaries (15 blocks of 25 choose 5, 710 conflicts, 2,058 pair costs). `pynauty` proved `|Aut| = 1` (zero symmetry); MOSEK `376x376` SDP (`5,337` conss) gave `0.000026` (`26.25s`). | **`DAIDALOS_CANDIDATE` (Cube-and-Conquer SAT)** |
| **`neos-5044663-wairoa`**, **`neos-4292145-piako`**, **`sct5`** | **OPEN** | All strictly uncontested `open-v31` | Structural raw audits completed (`wairoa`: `44,513` int; `piako`: `75,834` rows big-M `5000`; `sct5`: raw LP stalled `>3 min`). | **`DAIDALOS_CANDIDATE`** |

---

## 2. Global Closure #5 (`SOUND_CLOSED`): `graph40-20-1rand` (`OPT_EXACT = -15`)

### 2.1 Uncontested Standing & Epistemic Transparency
- **Official MIPLIB 2017 Status:** Listed as **OPEN** in [`live_open-v31.test`](outputs/wave18_20261216/miplib_closer_c/live_open-v31.test) and `=best= graph40-20-1rand -15` in [`live_miplib2017-v38.solu`](outputs/wave18_20261216/miplib_closer_c/live_miplib2017-v38.solu). `Anthropic v38 = false`, `Stylianos S7 = false`, `COPT 10h dual = -134.42884` (`88.8%` gap).
- **Prior Literature & LLM4MIP Audit:** In LLM4MIP (Oct 2026), `graph40-20-1rand` is explicitly graded **OPEN** (`final_dual: null`, `dual_validation_grade: "-15 published, graph identity not certified"`). Specifically, while Bastubbe's paper reported 15 for an intended random graph, neither the raw graph nor any replayable dual proof certificate was released, leaving the byte-level identity and optimality of the official MIPLIB 2017 MPS uncertified.
- **Wave-18 Contribution:** We deliver the **first byte-exact, zero-trust, independently replayable, double-engine LRAT global optimality certificate** tied directly by SHA-256 to the immutable raw [`graph40-20-1rand.mps.gz`](outputs/wave18_20261216/miplib_closer_c/instances/graph40-20-1rand.mps.gz):
  - Compressed `.mps.gz`: `3,013,954` bytes, SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649` (bit-exact match to official MIPLIB 2017 & LLM4MIP).
  - Decompressed `.mps`: `35,014,192` bytes, SHA-256 `51e65fd80117bfa399b769e8a57d86e1e715386fdaa7164122f316cb4b5ca6ba`.

### 2.2 Exact Mathematical Reduction Proof (Checked in Exact `Fraction` on All 99,067 Rows)
Our standalone verifier [`verify_graph40_closure.py`](outputs/wave18_20261216/miplib_closer_c/scripts/verify_graph40_closure.py) parses all `99,067` raw rows and `31,243` binary columns of `graph40-20-1rand.mps.gz` in exact `fractions.Fraction` and certifies:
1. **Graph Identity:** Every one of the `98,596 = 24,649 × 4` XOR cut rows (`b_cuta..d`), `157` `b_empty_` rows (fixing `u#k#0 = 0`), `157` `b_used_` rows, and `157` `m_once_` rows encodes exact edge-disjoint non-empty cut packing on a connected **40-vertex, 151-unique-edge** graph (`157` ordered edge slots containing `6` reverse-ordered parallel pairs, which share identical cut predicates).
2. **Exact Objective Equivalence:** Every feasible binary solution achieves objective `-\sum_{k=0}^{156} \text{used}_k \in \mathbb{Z}_{\le 0}`, equal to minus the number of edge-disjoint non-empty cuts.
3. **100% Lossless Symmetry-Broken CNF (`K = 16`):** Any feasible solution with objective $\le -16$ produces $K = 16$ edge-disjoint non-empty cuts $u_0, \dots, u_{15} \in \{0,1\}^{40}$ with $u_k[0] = 0$. Since two identical non-empty cuts share every edge they cut (violating `m_once_`), all 16 cut vectors are pairwise distinct; permuting cut indices into strict lexicographic order $u_0 >_{\text{lex}} u_1 >_{\text{lex}} \dots >_{\text{lex}} u_{15}$ along the deterministic BFS/degree vertex order `vertex_order` (with `order[0] == 0`) is 100% lossless. The verifier independently reconstructs the entire `3,626`-variable, `29,571`-clause CNF from the raw MPS and checks bit-for-bit equality against [`graph40-20-1rand_k16.cnf.gz`](outputs/wave18_20261216/miplib_closer_c/certificates/graph40-20-1rand_k16.cnf.gz) (raw SHA-256 `16d853c6732ef50e0a2c7d942b9a01557efb8246d672d07e5a17564523db0937`).

### 2.3 Double-Engine Zero-Trust Proof Receipts (`JordanSolver` + `CaDiCaL`)
- **Exact Primal Witness:** [`graph40-20-1rand_exact_neg15.sol.gz`](outputs/wave18_20261216/miplib_closer_c/certificates/graph40-20-1rand_exact_neg15.sol.gz) (`624 B`, SHA-256 `ecc0b4238a47afea7f035f67cd16daff3692d59bc4abb7a15cca89df53ce8599`): 15 edge-disjoint non-empty cuts, verified in exact `Fraction` on all `99,067` raw rows and `31,243` binary columns -> **`EXACT_OBJ = -15`, `0` row violations, `0` bound/integrality violations**.
- **Dual LRAT Proof #1 — Canonical `JordanSolver CleanRoomCertSAT`** (read-only invocation of `proprietary-solver-workspace/bench/certsat_cli.jl`, engine `certsat-1 (2026-12-01)`):
  - Proof file: [`graph40-20-1rand_k16_jordansolver.lrat.gz`](outputs/wave18_20261216/miplib_closer_c/certificates/graph40-20-1rand_k16_jordansolver.lrat.gz) (`92 KB` gz, SHA-256 `198380a3fa17c10891716611d25290d42230caf2a1d9e8196a5a730416d24e17`; raw `330,440 B`, raw SHA-256 `28a6b37ea4543896d28a7424e0350d2d525f87650b4fa0334acb78cb90d6969e`).
  - Performance: **`0.724 s`**, **`1,088` conflicts**, `19,794` decisions, `455,337` propagations, `3,047` pure-RUP lemmas -> `lrat-check-strict` (`011cd930164b1ef7...`) **`c VERIFIED`** in **`0.088 s`** ([`jordansolver_graph40_certsat_receipt.json`](outputs/wave18_20261216/miplib_closer_c/jordansolver_graph40_certsat_receipt.json)).
- **Dual LRAT Proof #2 — Independent `CaDiCaL` Cross-Certification:**
  - Proof file: [`graph40-20-1rand_k16.lrat.gz`](outputs/wave18_20261216/miplib_closer_c/certificates/graph40-20-1rand_k16.lrat.gz) (`131 KB` gz, SHA-256 `25bdcda9411664a65973e65b9440c28691e34de4768843e259ab5596349e92b8`; raw `414,634 B`, raw SHA-256 `9e7e981275452be2a35f146d5ea3b022748e8683bd8f8ea214c6fc1fa81fc707`).
  - Performance: **`0.223 s`**, **`1,209` conflicts** -> `lrat-check-strict` **`c VERIFIED`** in **`0.122 s`**. Notably, canonical `JordanSolver CleanRoomCertSAT` used **10% fewer conflicts** (`1,088` vs `1,209`) and produced a **20.3% smaller raw LRAT proof** (`330 KB` vs `415 KB`) than `CaDiCaL`.
- **Master Certificate & Adversarial Forgery Canary Suite:**
  - Certificate manifest: [`graph40-20-1rand_opt_neg15_cert.json`](outputs/wave18_20261216/miplib_closer_c/certificates/graph40-20-1rand_opt_neg15_cert.json).
  - Canary script: [`canary_graph40_verifier.py`](outputs/wave18_20261216/miplib_closer_c/scripts/canary_graph40_verifier.py) ([`graph40_canary_receipt.json`](outputs/wave18_20261216/miplib_closer_c/graph40_canary_receipt.json)).
  - Result across 20 runs (`CLEAN` + 9 mutations `M1..M9` including `M9_corrupt_jordansolver_lrat`, under BOTH `python3` and `python3 -O`, zero `assert` statements):
    - **`clean = 2/2` PASSED** (`11.06s` std / `9.07s` `-O`), **`forged_accepted = 0/18` (`18/18` REJECTED)**, `all_passed = true`.

---

## 3. Exact Rational 1,402-Box Certification & 1-Box Collapse on `ns1690781`

- **Official MIPLIB 2017 Status:** Strictly uncontested **OPEN** (`open-v31 = true`, `v38.solu = -929.7106224059996`, `Anthropic v38 = false`, `Stylianos S7 = false`, `LLM4MIP = OPEN` with primal `-928.1888`, dual `-932.7213`, exact cert `-935.38`; `COPT 10h = -1022.68453`).
- **Immutable Raw MPS:** `outputs/wave13_20261213/miplib_open_closer/instances/ns1690781.mps.gz` (`917,431 B`, SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`; `5,736` cols, `2,880` binaries, `11,181` rows).

### 3.1 Exact Rational Primal Repair (`0 / 11,181` Violations)
Official MIPLIB solution `ns1690781_sol6.sol.gz` had exact integer variables (`int_viols = 0`) but a `3.05e-17` row residual from decimal truncation. Solving the exact `69 × 69` active continuous basis via exact `fractions.Fraction` Gaussian elimination ([`repair_ns169_sol6_exact.py`](outputs/wave18_20261216/miplib_closer_c/scripts/repair_ns169_sol6_exact.py)) produced the zero-violation rational primal witness [`ns1690781_exact_primal_sol6_repaired.json`](outputs/wave18_20261216/miplib_closer_c/certificates/ns1690781_exact_primal_sol6_repaired.json):
- **Exact Objective:** `-738552211289458219712349696281 / 794389343834921233334000000` $\approx -929.710622405999629$
- **Exact Feasibility on Raw MPS:** `int_viols = 0`, `bnd_viols = 0`, `row_viols = 0 / 11,181`, `max_viol = 0`.

### 3.2 Zero-Trust Exact Rational Refutation of 1,402 / 1,404 Opening Boxes (Tier 2 Lemma)
Our standalone zero-`assert` verifier [`verify_ns169_reduction_and_duals.py`](outputs/wave18_20261216/miplib_closer_c/scripts/verify_ns169_reduction_and_duals.py) proves directly from the immutable raw MPS in exact rational arithmetic (`D_A = 10,000`):
1. **Direct Stope Gates (`68/68` stopes):** Exact reserve + `40` cumulative + `40` exclusion rows (`R2882..`) imply $XL_{g,s,t} \le M_{g,s}\, YL_{g,s,t}$ for every integer-feasible point, compacting `8,160` cumulative and `2,240` redundant same-stope rows into `781` base rows + direct gates.
2. **Group-Opening Dominance:** Every `YLs` column has objective `0` and `0` lower-bounding rows, so $YL_{g,s,t} \le \sum_{\tau \le t} YL_{g,\tau}$ is 100% optimality-preserving.
3. **40-Period Coverage Cuts (`sum_{g,s} YL_{g,s,t} >= 1`, `t = 1..40`):** Verified all `39/39` forward and `39/39` backward strict positive grade-ramping rows (`R2722..R2799`) and `0` negative non-`XL` costs, proving every solution with $\text{obj} < 0$ activates at least one stope in every period `1..40`.
4. **Exhaustive 1,404-Box Partition (`18 × 13 × 6`) & Exact `R2801` `T41` Bounds:** Verified exact `ub == 0` outside `{15..31}` (`1192`), `{10..21}` (`1292`), `{3..7}` (`1392`), `YL1656T1` cost `0` and absence from `R1` (`R1 == -R0`), plus finite upper bounds on all `68` horizon-end `XL*T41` variables directly from `R2801`.
5. **Exact Rational 1,402-Box Certification:** Against the compressed LP dual archive [`ns169_1404_lp_duals.json.gz`](outputs/wave18_20261216/miplib_closer_c/certificates/ns169_1404_lp_duals.json.gz) (`51 MB`, exported in `82.7s` on 8-vCPU Colab High-RAM):
   - **`249 / 1,404` infeasible boxes** certified by exact 1-line **Pigeonhole Farkas Lemma** (`avail_stopes(T_h) < T_h` contradicts `sum_{t=1..T_h} YL_t >= T_h`).
   - **`1,153 / 1,404` optimal boxes** certified strictly above `-929.710622405999629` by exact integer-scaled **Neumaier-Shcherbina (2004) safe rational LP duality** (tightest refuted box `(17, 10, 3)` sits **`+1.694925`** strictly above `sol6`).
   - **Exact Rational Global Floor (zero floating-point trust):** **`-935.3798517091583`** (`+119.59` over raw LP `-1054.97`, `+87.30` over COPT-10h `-1022.68`).
   - **Adversarial Canary Suite:** [`canary_ns169_verifier.py`](outputs/wave18_20261216/miplib_closer_c/scripts/canary_ns169_verifier.py) ([`ns169_canary_receipt.json`](outputs/wave18_20261216/miplib_closer_c/ns169_canary_receipt.json)) passed **`clean = 2/2`, `forged_accepted = 0/12`** across `M1..M6` (including `M6_corrupt_box_dual` zeroing `(17, 10, 3)` duals!) under both `python3` and `python3 -O`.

### 3.3 Colab High-RAM SCIP Refutation of `Box (16, 10, 3)` & `Box (15, 10, 3)` Telemetry
All heavy MIP runs were executed exclusively on Colab High-RAM (`colab-gpu-worker / w18_miplib_c`, 8 vCPU, subsequently terminated; local WSL stayed `< 1.5 GB`):
- **`Box (16, 10, 3)` (`LP = -931.602543`):** Refuted (`status = infeasible` under strict cutoff `-929.7106223`, `feastol = dualfeastol = 1e-9`) by SCIP with chronological branching priority `50 - t` in **`246.08 s`** (`6,366` nodes; [`colab_ns169_run.log`](outputs/wave18_20261216/miplib_closer_c/colab_ns169_run.log)). Controlled A/B comparison against default SCIP branching (`300.02s`, `3,001` nodes, only reached `-930.5698` / `12.75%` complete) confirmed `> 4×` speedup from chronological branching priority. *(Epistemic note: Colab `pyscipopt` lacks exact VIPR `certificate/filename`, so `Box (16, 10, 3)` refutation is strict-tolerance floating-point SCIP rather than VIPR; the 1,402 boxes and primal witness are Tier-2 exact rational.)*
- **Sole Remaining Opening Box `Box (15, 10, 3)` (`LP = -935.379852`, `2,240` active binaries):**
  - Single-threaded `prio_chrono` SCIP reached **`dual = -933.4646`** in `692 s` (`38,800` nodes, `0.40%` gap, `8.25%` tree complete).
  - 8-core parallel default-SCIP across an exact 8-leaf dichotomy partition (`splits = [(1192S20, T29), (1292S15, T29), (1392S15, T3)]`, `420s/leaf = 56 CPU-min`; [`ns169_8core_v2_summary.json`](outputs/wave18_20261216/miplib_closer_c/ns169_8core_v2_summary.json)) reached global `dual = -934.4493` (`0/8` leaves closed, `0` new primals `< -929.71062241`), further confirming chronological branching superiority.
  - **DAIDALOS `v2.3` Projection:** With our exact compacted 1-box model `Box (15, 10, 3)` + chronological priority + repaired `sol6` warm-start, `ns1690781` drops from Wave-17's `200-800` CPU-hr estimate to **`~10-50` CPU-hrs** on a 64-core commercial MIP / ParaSCIP node (prime Closure #6 candidate for DAIDALOS `v2.3`!).

---

## 4. Calibrated Tier-3 / DAIDALOS `v2.3` Candidate Dissections

1. **`neos-1420790`** (`ad7bceb13076684ac185803cd88fc3bbc25a527b638ab136432d224fff2e082a`, `540` bin, `2,310` rows, `v38 = 3119.8051`, `LLM4MIP = [3067.07, 3119.81]`, `COPT-10h = 3003.05`):
   - Proved all 6 blocks are 100% identical ($S_6 = 720\times$ exact symmetry; [`check_1420_blocks.py`](outputs/wave18_20261216/miplib_closer_c/scripts/check_1420_blocks.py)).
   - Proved exact closed-form feature-4 cost $\phi_4(s) = (90-s)(as) + s|1-as|$ ($a = 0.066666667$), exposing a `+44`-unit concave integrality gap on feature 4 alone.
   - Probes: Raw LP `2942.75`; MOSEK disjunctive + RLT-SOCP stayed at `2942.75` (global $U_m = 12.01 \approx 6 \bar{m}_1$); Iter-0 DW integer pricing jumped to `2954.99` (`30s`); Colab 60s exact $S_6 + \phi_4$ indicator model reached SCIP `2948.40` (`195` nodes) and 8-thread HiGHS `2952.49` (`1,546` nodes; [`neos1420_s6_results.json`](outputs/wave18_20261216/miplib_closer_c/neos1420_s6_results.json)). **Route to DAIDALOS `v2.3` stabilized Branch-and-Price (`400-1500` CPU-hrs).**
2. **`milo-v12-6-r1-75-1`** (`6a8c835e832d473566a9920d1fd5eae6ac2f4a9f26fdaeaee610246fac2b83b7`, `1,925` bin, `12,243` rows, `v38 = 1153756.40`, `COPT-10h = 1135852.03`):
   - Dissected 385-bar truss (`||B_disp^T - B_eq|| = 0`, single load `Topology305 = -10.0`, 6 discrete areas `{2,10,25,100,200,500}`, Euler buckling `0.301..0.602`).
   - MOSEK 11.2.9 probes: raw LP `669,700.76` (`0.48s`), 6-piece Perspective Compliance SOCP `673,098.65` (`2.05s`, weakened by unbounded nodal displacements), disaggregated buckling LP `669,913.42` (`0.42s`). **Route to DAIDALOS `v2.3` MISOCP + displacement bound tightening (`500-2000` CPU-hrs).**
3. **`ns1828997`** (`fd75a2046132b9a7cdac326b4fcaf2f953b5f59934ee80b3f120a6082cd1ca90`, `v38 = 8`, `COPT-10h = 0`):
   - `375` core binaries (`15` blocks of `25` choose `5`, `710` conflicts, `2,058` pair costs). `pynauty` proved `|Aut| = 1` (zero symmetry); MOSEK `376×376` SDP (`5,337` constraints) yielded `0.000026` (`26.25s`). **Route to DAIDALOS `v2.3` Cube-and-Conquer SAT / PB.**
4. **`neos-5044663-wairoa`** (`876e23cb467244a9...`, `44,513` int), **`neos-4292145-piako`** (`92d4aaff085b4e17...`, `75,834` rows, big-M `5000`), **`sct5`** (`52320ec2f68ffc3a...`): Audited and logged for DAIDALOS `v2.3`.

---

## 5. Hygiene, Security, and Compute-Discipline Attestation

- **File Ownership:** Zero files written outside `outputs/wave18_20261216/miplib_closer_c/`. Zero edits to `papers/`, `zenodo_releases/`, `[CONFIDENTIAL_PROPOSALS_EXCLUDED]/`, `github_public_release/`, or `proprietary-solver-workspace/`. Clean-room barrier strictly observed.
- **Compute Discipline:** Zero usage of `workstation1` or Oracle ARM. Local WSL capped at `<= 1.5 GB RAM` (`ulimit -v 1572864`) and 1–2 threads after the 06:54Z guardrail; heavy MIP runs offloaded to Colab High-RAM (`colab-gpu-worker / w18_miplib_c`), which is **terminated** and verified absent from active sessions.
- **AST Security & Zero-`assert` Audit (`audit_wave18_hygiene.py`):** Audited all `66` Python scripts under `scripts/`:
  - `SEC-INV-01..03` violations (`eval`, `exec`, `compile`, `pickle.load(s)`, `shell=True`, hardcoded verifier paths): **`0`**
  - `assert` statements in all verifiers and canary scripts: **`0`**
  - Compiled ELF/PE binaries in output directory: **`0`**
  - Orphan WSL processes: **`0`**; `/tmp/w18_*` scratch removed.
