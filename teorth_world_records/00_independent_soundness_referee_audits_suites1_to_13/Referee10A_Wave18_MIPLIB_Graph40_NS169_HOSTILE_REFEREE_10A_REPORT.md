# Wave-18 Hostile Soundness Referee #10A — Independent Verification Report

**Date:** 2026-12-16  
**Referee Role:** Wave-18 Independent Hostile Soundness Referee #10A (strictly zero-shared-code verification)  
**Target Under Audit:** [`outputs/wave18_20261216/miplib_closer_c/`](outputs/wave18_20261216/miplib_closer_c)  
**Referee Output Directory:** [`outputs/wave18_20261216/soundness_referee_10a_miplib/`](outputs/wave18_20261216/soundness_referee_10a_miplib)  
**Isolation Guarantee:** **0 lines** of Closer C's Python code were read, copied, or imported. All MPS parsers, mathematical equivalence auditors, exact `fractions.Fraction` primal checkers, CNF reconstructor, pure-Python LRAT RUP checker, Neumaier–Shcherbina integer-scaled LP duality checker, and forged-certificate negative-control suites were written from scratch. All local WSL runs were executed single-threaded under `ulimit -v 2097152` (2 GB cap; measured peak RSS `965.6 MB`) with zero usage of `workstation1` or `Oracle ARM`.

---

## 1. Executive Verdicts

| Instance | Claim Audited | Independent Referee #10A Verdict | Epistemic Tier | Key Verification Evidence |
| :--- | :--- | :--- | :--- | :--- |
| **`graph40-20-1rand`** | Global Closure #5 (`OPT_EXACT = -15`, double-engine LRAT + exact primal) | **`SOUND_VERIFIED`** | **Tier 2** (Certified Finite Instance Exact Global Optimality) | Live ZIB `.mps.gz` SHA-256 bit-exact match; all `99,067` rows & `31,243` binary cols audited from scratch; `0 / 99,067` exact `Fraction` primal violations (`obj = -15`); independently reconstructed `3,626`-var / `29,571`-clause CNF matches bit-for-bit (`16d853c6...`); **triple-checked LRAT** (from-scratch pure-Python RUP + 2 distinct `lrat-check-strict` binaries) passes on BOTH `JordanSolver` (`3,047` pure-RUP steps) and `CaDiCaL` (`5,061` adds / `2,400` dels); **`2/2` clean, `0/12` forged accepted** under `python3 -O`. |
| **`ns1690781`** | Exact `0`-violation rational primal repair + exact rational refutation of `1,402 / 1,404` opening boxes (`global floor = -935.3798517091583`) + honest non-VIPR SCIP `Box (16,10,3)` telemetry | **`SOUND_VERIFIED`** | **Tier 2** (Exact Rational Primal + Exact Rational 1,402-Box Lemma; SCIP `Box (16,10,3)` honestly tagged non-VIPR float) | Live ZIB `.mps.gz` & LLM4MIP decompressed `.mps` SHA-256 bit-exact match; exact `Fraction` primal verified `0 / 11,181` row violations (`-738552211289458219712349696281 / 794389343834921233334000000`); all 6 structural reduction theorems proved directly from raw MPS; **ALL `1,404 / 1,404` boxes** verified in exact integer/rational arithmetic (`249` Pigeonhole Farkas + `1,153` exact Neumaier–Shcherbina LP duals strictly above `sol6`, tightest `(17,10,3)` margin `+1.694925`); independent exact rational global floor **`-935.3798517090489`** `>=` claimed `-935.3798517091583`; **`2/2` clean, `0/6` forged accepted** under `python3 -O`; zero overclaim on SCIP `Box (16,10,3)`. |

---

## 2. Live ZIB MIPLIB 2017 & LLM4MIP Provenance Verification

Independently fetched over IPv4 directly from `https://miplib.zib.de/` and `https://llm4mip.github.io/` on 2026-12-16:

| Artifact | Live Official SHA-256 | Local Archive SHA-256 | Match |
| :--- | :--- | :--- | :--- |
| `miplib2017-v38.solu` (latest on ZIB) | `10d8707da8d8ed9935af8ed94cb90fe62e038cc28aa7c653309470b9e8703ea7` | `10d8707da8d8ed9935af8ed94cb90fe62e038cc28aa7c653309470b9e8703ea7` | **EXACT** |
| `open-v31.test` (latest on ZIB) | `f761006d3275617696819e60285b0532fad58d274031bb6d44a945cf42e7a00c` | `f761006d3275617696819e60285b0532fad58d274031bb6d44a945cf42e7a00c` | **EXACT** |
| `graph40-20-1rand.mps.gz` (`3,013,954 B`) | `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649` | `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649` | **EXACT** |
| `ns1690781.mps.gz` (`917,431 B`) | `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1` | `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1` | **EXACT** |
| `ns1690781.mps` (decompressed, vs LLM4MIP `source_model_sha256`) | `d11c31844cad9fa278433d7d1fd0efa1e986a066071e33760c33388476becd03` | `d11c31844cad9fa278433d7d1fd0efa1e986a066071e33760c33388476becd03` | **EXACT** |

### Live Standing & Attribution Honesty Checks
1. **`graph40-20-1rand`:**
   - Confirmed present in live `open-v31.test` and `https://miplib.zib.de/tag_open.html`.
   - Confirmed `=best= graph40-20-1rand -15` in `miplib2017-v38.solu` (not `=opt=`; `Anthropic v38 = false`).
   - Confirmed live LLM4MIP `data/campaign-catalogue.json` records `conclusion: "open"`, `final_primal: "-15"`, `final_dual: null`, `dual_validation_grade: "-15 published, graph identity not certified"`, `copt10h_dual: "-134.42884"`.
   - **Minor Editorial / Bibliographic Observation (Non-Soundness):** On `miplib.zib.de/instance_details_graph40-20-1rand.html`, **Michael Bastubbe** is listed as the MIPLIB 2017 instance *submitter*, whereas the associated paper cited in the page's BibTeX is **M. Bergner, M. E. Lübbecke, and J. T. Witt (2016)**, *"A Branch-Price-and-Cut Algorithm for Packing Cuts in Undirected Graphs"*, ACM JEA 21, Article 1.2 (DOI `10.1145/2851492`). Closer C's report refers to "Bastubbe's paper" — recommend tightening the wording to "the associated Bergner–Lübbecke–Witt (2016) paper (MIPLIB submitter: Michael Bastubbe)" prior to external publication. This does not affect mathematical soundness or the uncontested open standing.
2. **`ns1690781`:**
   - Confirmed present in live `open-v31.test` and `tag_open.html`; `=best= ns1690781 -929.7106224059996` in `miplib2017-v38.solu` (`Anthropic v38 = false`).
   - Confirmed live LLM4MIP records `conclusion: "open"`, `final_primal: "-928.1888286539681"`, `final_dual: "-932.7213054566289"`, `independently replayed exact dual: -935.3800281901563`, `copt10h_dual: "-1022.68453"`.
   - **Contextual Note:** LLM4MIP (Oct 2026) already utilized the 1,404-box decomposition (with an `assert`-guarded `replay.py` that explicitly warned `"Do not use Python -O"`). Wave-18 Closer C independently produced a `python3 -O`-safe, zero-`assert` exact rational 1,402-box certificate with a slightly tighter exact global floor (`-935.3798517091583`), repaired official `v38` `sol6` to exact `0 / 11,181` rational feasibility, and honestly distinguished the non-VIPR SCIP refutation of `Box (16, 10, 3)` from the exact rational theorem.

---

## 3. Hostile Audit #1: `graph40-20-1rand` (`OPT_EXACT = -15`) — **`SOUND_VERIFIED`**

Independent zero-`assert` verifier: [`verify_g40_referee10a.py`](outputs/wave18_20261216/soundness_referee_10a_miplib/verify_g40_referee10a.py) (`python3 -O` receipt: [`g40_verify_result.json`](outputs/wave18_20261216/soundness_referee_10a_miplib/g40_verify_result.json)).

### 3.1 Exhaustive Raw MPS Equivalence Audit (`99,067` Rows, `31,243` Columns)
Our from-scratch exact `Fraction` MPS parser verified **every single column and every single row** of raw `graph40-20-1rand.mps.gz` (`51e65fd80117bfa399b769e8a57d86e1e715386fdaa7164122f316cb4b5ca6ba`):
- **Columns (`31,243` total — `100%` integer binary `[0, 1]`, ZERO continuous variables, ZERO unexpected sections `RANGES`/`OBJSENSE`):**
  - `157` `x#0..x#156`: binary, objective `-1`.
  - `6,280` `u#k#v` (`k=0..156`, `v=0..39`): binary, objective `0`.
  - `24,649` `y#k#a#b` (`157` cut slots × `157` directed edge slots): binary, objective `0`.
  - `157` `slack#a#b` (`157` edge slots): binary, objective `0`.
  - **No other columns exist.** Every feasible binary point has objective $-\sum_{k=0}^{156} x_k \in \mathbb{Z}_{\le 0}$.
- **Rows (`99,067` constraint rows + 1 `N` row `profit` — ZERO dropped/unclassified rows):**
  - `24,649 × 4 = 98,596` rows `b_cuta_..d`: For **every** `(k, a, b)`, verified exact XOR linearization $y_{k,a,b} \ge u_{k,a} - u_{k,b}$, $y_{k,a,b} \ge u_{k,b} - u_{k,a}$, $y_{k,a,b} \le u_{k,a} + u_{k,b}$, $y_{k,a,b} \le 2 - u_{k,a} - u_{k,b}$, forcing $y_{k,a,b} = u_{k,a} \oplus u_{k,b}$ identically.
  - `157` rows `b_empty_`: Verified exact `u#k#0 == 0` for all `k = 0..156`.
  - `157` rows `b_used_`: Verified exact `x#k - sum_{e in 157 slots} y#k#e <= 0` for all `k = 0..156`.
  - `157` rows `m_once_`: Verified exact `sum_{k=0..156} y#k#e + slack#e == 1` for all `157` slots. Since `slack#e >= 0`, this forces $\sum_{k=0}^{156} y_{k,e} \le 1$.
- **Parallel Edges & Graph Connectivity Audit:**
  - The `157` edge slots contain ZERO self-loops, **`151` unique undirected edges**, and **`6` reverse-ordered parallel pairs**: `(27, 11)`, `(28, 12)`, `(32, 21)`, `(34, 30)`, `(35, 31)`, `(38, 34)`.
  - Because $y_{k,a,b} = u_{k,a} \oplus u_{k,b} = u_{k,b} \oplus u_{k,a} = y_{k,b,a}$, both slots of each reverse pair carry identical binary cut predicates, so `m_once_` on both slots enforces the identical at-most-one constraint on the unique undirected edge `{a, b}`, and `b_used_` ($x_k = 1 \implies \sum_e y_{k,e} \ge 1$) holds iff cut $k$ crosses at least one of the `151` unique undirected edges.
  - BFS from vertex `0` over the `151` unique edges reaches all **`40 / 40` vertices** (**connected graph**).
- **Soundness of Lossless Symmetry-Broken CNF Reduction (`MPS(obj <= -16) => CNF(SAT)`):**
  - Any MPS-feasible solution with `obj <= -16` has $\ge 16$ active indices $k$ with $x_k = 1$.
  - For each active $k$: `b_empty_` forces $u_k[0] = 0$; `b_used_` + `b_cuta..d` forces $u_k \ne \mathbf{0}$ (hence $\bigvee_{v=1}^{39} u_k[v]$).
  - Because the graph is connected, $u_k[0] = 0$ and $u_k \ne \mathbf{0}$ guarantee that cut $k$ crosses at least one edge $e \in E_{\text{unique}}$. Hence two identical active cut vectors $u_{k_1} = u_{k_2}$ would both cross $e$, violating `m_once_`. Thus all 16 active cut vectors are **pairwise distinct**.
  - Sorting the 16 distinct cut vectors strictly descending along any permutation `vertex_order` of `{0..39}` with `vertex_order[0] == 0` is **100% lossless** (verified `vertex_order` is a valid bijection anchored at `0`).
  - Our independently reconstructed CNF (`3,626` vars, `29,571` clauses = `16` anchor + `16` non-empty + `9,664` XOR + `18,120` pairwise AMO + `1,755` strict-lex) matches the archived `graph40-20-1rand_k16.cnf.gz` **bit-for-bit** (`SHA-256 = 16d853c6732ef50e0a2c7d942b9a01557efb8246d672d07e5a17564523db0937`).
  - **Semantic Gadget Cross-Checks:** Exhaustive truth-table verification of the strict-lex clause template over all `256` 4-bit pairs `(a, b)` confirmed `SAT iff a > b` (`256/256` exact). Furthermore, the actual `15` active cuts from `graph40-20-1rand_exact_neg15.sol.gz`, sorted along `vertex_order`, satisfy all **`26,583 / 26,583`** clauses of the matching `K = 15` CNF built by the exact same encoder.

### 3.2 Exact Primal Witness Verification
- Checked [`graph40-20-1rand_exact_neg15.sol.gz`](outputs/wave18_20261216/miplib_closer_c/certificates/graph40-20-1rand_exact_neg15.sol.gz) (`SHA-256 = ecc0b4238a47afea7f035f67cd16daff3692d59bc4abb7a15cca89df53ce8599`) directly against all `99,067` raw MPS rows and `31,243` binary columns in exact `fractions.Fraction`:
  - `EXACT_OBJ = -15`, `row_violations = 0 / 99,067`, `bound_violations = 0`, `integrality_violations = 0`, `active_cut_count = 15`.

### 3.3 Triple Independent LRAT Proof Verification (Zero External Binary Trust)
Both LRAT proofs are **100% pure-RUP** (0 RAT steps) and were verified on our **independently reconstructed CNF** by **three independent checkers**:

| LRAT Proof File (Raw SHA-256) | Proof Stats | Pure-Python From-Scratch RUP Checker | `lrat-check-strict` Build #1 (`011cd930...`) | `lrat-check-strict` Build #2 (`cadc7d47...`) |
| :--- | :--- | :--- | :--- | :--- |
| `graph40-20-1rand_k16_jordansolver.lrat.gz` (`28a6b37ea454...`) | `3,047` adds, `0` dels, final ID `32,618` | **`PURE_PYTHON_VERIFIED`** (`0.2326s`) | **`c VERIFIED`** (`0.0337s`) | **`c VERIFIED`** (`0.0331s`) |
| `graph40-20-1rand_k16.lrat.gz` (`CaDiCaL`, `9e7e98127545...`) | `5,061` adds, `2,400` dels, final ID `34,632` | **`PURE_PYTHON_VERIFIED`** (`0.0578s`) | **`c VERIFIED`** (`0.0353s`) | **`c VERIFIED`** (`0.0365s`) |

### 3.4 Forged-Certificate Negative Controls (`python3 -O`)
Executed via [`canary_g40_referee10a.py`](outputs/wave18_20261216/soundness_referee_10a_miplib/canary_g40_referee10a.py) (receipt: [`g40_canary_referee10a.json`](outputs/wave18_20261216/soundness_referee_10a_miplib/g40_canary_referee10a.json)). For every mathematical mutation (`F02..F12`), SHA-256 hashes in the forged cert JSON were **recomputed and updated** so that the forgery had to be caught by the underlying mathematical/structural/LRAT checker rather than by a hash mismatch:
- **Clean runs:** `2 / 2` PASSED (`python3`: `6.682s`; `python3 -O`: `12.808s`).
- **Forged controls under `python3 -O`:** **`0 / 12` ACCEPTED (`12 / 12` REJECTED)**:
  - `F01_hash_mismatch_only`: REJECTED (SHA-256 mismatch)
  - `F02_primal_row_violation`: REJECTED (`6` row violations, `max_viol=1`)
  - `F03_primal_fractional_binary`: REJECTED (`int_viols=1`)
  - `F04_primal_unknown_var`: REJECTED (unknown var `'ghost_col'`)
  - `F05_primal_wrong_obj_neg14`: REJECTED (`-14 != -15`)
  - `F06_mps_mutated_coeff_with_rehash`: REJECTED (`Unexpected obj coeff on x#0: -2`)
  - `F07_cnf_stray_unit_clause`: REJECTED (`Reconstructed CNF dims (3626, 29571) != cert (3626, 29572)`)
  - `F08_invalid_vertex_order_anchor`: REJECTED (`vertex_order[0] must be anchored at 0, got 39`)
  - `F09_js_lrat_truncated_no_empty`: REJECTED (never derived empty clause)
  - `F10_js_lrat_corrupt_hint_id`: REJECTED (`LRAT line 3047 (cid=32618) did NOT reach conflict`)
  - `F11_cad_lrat_truncated_no_empty`: REJECTED (never derived empty clause)
  - `F12_cad_lrat_flipped_lemma_lit`: REJECTED (`LRAT line 1 hint 33 is already satisfied (non-unit)`)

---

## 4. Hostile Audit #2: `ns1690781` (Exact Primal + Exact 1,402-Box Theorem) — **`SOUND_VERIFIED`**

Independent zero-`assert` verifier: [`verify_ns169_referee10a.py`](outputs/wave18_20261216/soundness_referee_10a_miplib/verify_ns169_referee10a.py) (`python3 -O` receipt: [`ns169_verify_result.json`](outputs/wave18_20261216/soundness_referee_10a_miplib/ns169_verify_result.json), elapsed `16.713s`, peak RSS `965.6 MB`).

### 4.1 Exact Rational Primal Witness Verification
Checked [`ns1690781_exact_primal_sol6_repaired.json`](outputs/wave18_20261216/miplib_closer_c/certificates/ns1690781_exact_primal_sol6_repaired.json) directly against ALL `11,181` raw MPS rows and `5,736` columns of immutable `ns1690781.mps.gz` (`73491752fd5ef...`) in exact `fractions.Fraction`:
- **Exact Rational Objective:** `-738552211289458219712349696281 / 794389343834921233334000000` ($\approx -929.710622405999629$).
- **Exact Feasibility:** `row_violations = 0 / 11,181` (`max_violation = 0`), `bound_violations = 0 / 5,736`, `integrality_violations = 0 / 2,880`.

### 4.2 Independent Proof of Structural Reduction Directly from Raw MPS
Our standalone verifier proved every structural inequality directly from raw `ns1690781.mps.gz` in exact `Fraction` (`D_A = 10,000` exact common matrix/RHS/objective denominator):
1. **Direct Stope Gates (`68 / 68` stopes, `2,720` inequalities):** Verified exact `R5602..R5669` reserve bounds $M_{g,s}$, `R5670..R5737` single-start bounds ($\sum_{t=1}^{40} YL_{g,s,t} \le 1$), `R2..R2721` cumulative start gates, and `R2882..R5601` post-start exclusions $\implies$ $XL_{g,s,t} \le M_{g,s}\, YL_{g,s,t}$ holds for every integer-feasible point.
2. **Group-Opening & `YL1656T1` Dominance:** Verified every `YL_{g,s,t}` has `obj = 0`, never appears in any `G` row, and has only `>= 0` coefficients in all `L` rows outside `R2..R2721`, proving $YL_{g,s,t} \le \sum_{\tau \le t} YL_{g,\tau}$ is 100% optimality-preserving. Verified `YL1656T1..40` all have `obj = 0`, are absent from `R1 == -R0` and from all rows outside `R5738..R8457` & `R8461`, proving `YL1656T1 = 1, YL1656T2..40 = 0` is 100% optimality-preserving.
3. **40-Period Coverage Cuts ($\sum_{g,s} YL_{g,s,t} \ge 1$ for `t = 1..40`):** Verified all `39` forward/backward pairs `R2722..R2799` have strictly positive `T_t` coefficients, strictly negative `T_{t+1}` coefficients, and `RHS = 0`, and verified `0` negative objective coefficients outside `XL*T1..40` (all `XL*T41`, `YL*S*T*` have `obj = 0`; all `YL*T*` have `obj >= 0`). Thus any solution with an empty period has `obj >= 0`, so every solution with `obj < 0` satisfies all `40` coverage cuts.
4. **Exhaustive `1,404`-Box Opening Partition (`18 × 13 × 6`):** Verified exact `ub == 0` outside `{15..31}` (`1192`), `{10..21}` (`1292`), `{3..7}` (`1392`), plus `R8458..R8460` ($\sum_t YL_{g,t} \le 1$).
5. **Exact Finite Rational Upper Bounds on ALL `5,736` Columns:** Proved exact finite upper bounds on all `XL*T1..40` (from `R5602..R5669`), all `XL*T41` (from `R2801`, in `[27.3779, 307.7656]`), and all `YL*S*T41` (`<= 1` from `R8462..R11181`), guaranteeing zero unbounded-variable loopholes in Neumaier–Shcherbina LP duality.

### 4.3 Full Exact Rational Verification of ALL `1,404 / 1,404` Opening Boxes
Evaluated every single record in [`ns169_1404_lp_duals.json.gz`](outputs/wave18_20261216/miplib_closer_c/certificates/ns169_1404_lp_duals.json.gz) (`52,719,344 B`, SHA-256 `877af32faadb...`) in exact integer/rational arithmetic (`D_A = 10,000`, `D_Y = 10^{12}`, zero floating-point trust):
- **Bijection Check:** Exact `1,404 / 1,404` opening boxes present, `0` duplicates, `0` missing.
- **`249 / 1,404` Infeasible Boxes:** Every single one independently certified by an exact **Pigeonhole Farkas witness** $T_h \in \{1..40\}$ with $\text{avail}(T_h) < T_h$ using raw group stope counts `{1656: 8, 1392: 20, 1292: 24, 1192: 16}`.
- **`1,153 / 1,404` Optimal Refuted Boxes:** Every single one independently certified strictly above exact `sol6_repaired` via exact integer-scaled **Neumaier–Shcherbina LP duality** (`288` tiny solver dual sign-noise entries $\le 1.03 \times 10^{-10}$ clamped strictly to `0` to guarantee exact dual sign feasibility). Tightest refuted box: **`Box (17, 10, 3)`** with exact outward-rounded lower bound **`-928.0156971774248`** (strict margin **`+1.694925`** above `sol6_repaired`).
- **Sole `2` Unrefuted Boxes & Exact Rational Global Floor:**
  - `Box (15, 10, 3)`: exact rational lower bound (outward-rounded 13 d.p.) **`-935.3798517090489`**
  - `Box (16, 10, 3)`: exact rational lower bound (outward-rounded 13 d.p.) **`-931.6025429744282`**
  - Our exact rational global floor **`-935.3798517090489`** is strictly `>=` Closer C's claimed outward-rounded global floor **`-935.3798517091583`** (by `+1.094e-10`), **independently confirming the claimed global floor with zero floating-point trust**.

### 4.4 Forged-Certificate Negative Controls (`python3 -O`) & SCIP `Box (16, 10, 3)` Honesty Audit
- Executed via [`canary_ns169_referee10a.py`](outputs/wave18_20261216/soundness_referee_10a_miplib/canary_ns169_referee10a.py) (receipt: [`ns169_canary_referee10a.json`](outputs/wave18_20261216/soundness_referee_10a_miplib/ns169_canary_referee10a.json)):
  - **Clean runs:** `2 / 2` PASSED (`python3`: `17.813s`; `python3 -O`: `15.224s`).
  - **Forged controls under `python3 -O`:** **`0 / 6` ACCEPTED (`6 / 6` REJECTED)**:
    - `N01_primal_1e9_row_violation`: REJECTED (`42` violations, `max_viol=1/1000000000`)
    - `N02_primal_fractional_binary`: REJECTED (`int=1`)
    - `N03_primal_fake_objective_neg930`: REJECTED (exact `Fraction` mismatch)
    - `N04_duals_missing_box_1403`: REJECTED (`1403 != 1404`)
    - `N05_fake_pigeonhole_infeasible_box17`: REJECTED (no Pigeonhole Farkas witness)
    - `N06_zeroed_duals_tightest_box17`: REJECTED (`1152 != 1153` refuted)
- **SCIP `Box (16, 10, 3)` Zero-Overclaim Audit:** Checked [`colab_ns169_run.log`](outputs/wave18_20261216/miplib_closer_c/colab_ns169_run.log), [`colab_ns169_v2_run.log`](outputs/wave18_20261216/miplib_closer_c/colab_ns169_v2_run.log), [`WAVE18_MIPLIB_CLOSER_C_REPORT.md`](outputs/wave18_20261216/miplib_closer_c/WAVE18_MIPLIB_CLOSER_C_REPORT.md), and [`manifest.json`](outputs/wave18_20261216/miplib_closer_c/manifest.json). All reported SCIP numbers (`246.08s`, `6,366` nodes, cutoff `-929.710622306`, `status=infeasible` for `prio_chrono`; `300.02s`, `3,001` nodes, `-930.5698`, `vipr_exists=false` for default A/B; `692s`, `38,800` nodes, `-933.4646` for `Box (15, 10, 3)`) match raw logs verbatim, and both the report and manifest explicitly tag `Box (16, 10, 3)` as non-VIPR strict-tolerance floating-point SCIP, strictly distinct from the Tier-2 exact rational 1,402-box theorem.

---

## 5. Referee #10A Hygiene & Security Attestation

- **Zero-`assert` & SEC-INV-01..03 AST Audit:** All 4 standalone referee scripts (`verify_g40_referee10a.py`, `canary_g40_referee10a.py`, `verify_ns169_referee10a.py`, `canary_ns169_referee10a.py`) passed AST inspection with **`0` `assert` statements** and **`0` `SEC-INV` violations**.
- **File Ownership & Clean-Room Barrier:** Zero writes outside `outputs/wave18_20261216/soundness_referee_10a_miplib/`; zero edits to `miplib_closer_c/`, `papers/`, `zenodo_releases/`, `[CONFIDENTIAL_PROPOSALS_EXCLUDED]/`, `github_public_release/`, or `proprietary-solver-workspace/`; zero access to quarantined directories; zero usage of `workstation1` or `Oracle ARM`.
- **Machine-Readable Receipt:** [`referee10a_receipt.json`](outputs/wave18_20261216/soundness_referee_10a_miplib/referee10a_receipt.json).
