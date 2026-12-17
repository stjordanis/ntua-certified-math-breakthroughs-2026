# Wave-18 Independent Hostile Soundness Referee #26 (MIPLIB Referee #10C) — Audit Report

> **Target Campaign:** `ns1690781` (MIPLIB 2017 `open-v31`), Closer C (`ddca7ffe`)  
> **Target Directory (Strictly Read-Only):** [ns169_closure6_kaggle](outputs/wave18_20261216/miplib_closer_c/ns169_closure6_kaggle/)  
> **Referee Directory:** [referee_26_ns169_closure6](outputs/wave18_20261216/referee_26_ns169_closure6/)  
> **Machine-Readable Receipt:** [referee_26_receipt.json](outputs/wave18_20261216/referee_26_ns169_closure6/referee_26_receipt.json)  
> **Final Verdict:** **`SOUND_VERIFIED`** (`0` blocking mathematical/artifact defects; `8 / 8` audit checks PASS; `41 / 41` hostile mutation probes rejected by Referee #26 under `python3 -O`; `5` non-blocking verifier-hardening & release-hygiene advisories `ADV-01..ADV-05` itemized below)

---

## 1. Executive Summary & Check-by-Check Verdict Matrix

All verification code in this audit was written from scratch (`0` code imported from Closer C, `0` `assert` statements, `0` `eval`/`exec`/`pickle`/`shell=True`/`neo4j`), executed sequentially in WSL under `python3 -O` with peak RSS `1,152.9 MB` (strictly `<= 2,048 MB`), and left Closer C's directory 100% unmodified (`42 / 42` `manifest.json` SHA-256 hashes verified unchanged before and after audit).

| # | Mandatory Hostile Audit Check | Status | Key Independent Evidence (Zero Shared Code, `python3 -O`) |
|---|---|---|---|
| **1** | **Raw MIPLIB 2017 Instance, Primal `z*` & Cutoff Direction** | **PASS** | Raw `ns1690781.mps.gz` SHA-256 = `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1` (`MIN`, `obj_row=R0`, `obj_offset=0`, `has_ranges=False`, `5,736` cols / `2,880` int, `11,181` rows). Exact primal $z^* = -\frac{738552211289458219712349696281}{794389343834921233334000000} \approx -929.710622405999629$ has **`0` row / bound / integrality violations** (cross-checked with Referee #10A). Exact cutoff margin $\text{CUTOFF} - z^* = \frac{395499428974469613647}{3971946719174606166670000000000} \approx +9.9573 \times 10^{-11} > 0$, strictly preserving $z^*$ and all strictly better solutions. |
| **2** | **Complete `1,404`-Box Global Partition & `1,402`-Box Refutation** | **PASS** | Independently proved all 4 structural reductions (`68` stopes, `2,720` cum/excl/grp gates, group opening dominance, `YL1656T1=1` dominance, 40-period `COV_T` for $\text{obj} < 0$, `R2801` finite `XL*T41` bounds, `D_A = 10000`). Verified exact `18 × 13 × 6 = 1,404` partition (`0` gaps, `0` duplicates): `249` exact pigeonhole/Farkas + `1,153` exact Neumaier–Shcherbina LP duals = **`1,402` boxes strictly above BOTH $z^*$ and `CUTOFF`** (tightest refuted `(17,10,3)` at `-928.0156971775`, `+1.694925` above `CUTOFF`), leaving solely `Box (15,10,3)` and `Box (16,10,3)`. |
| **3** | **`Box (16, 10, 3)` `16/16` Unpresolved `viprchk` + Live Pure-Python VIPR** | **PASS** | All `17,878` hierarchy RCF fixings (`784` root + `17,094` splits; `13,853` across the 16 active leaves) verified in exact integer arithmetic (`denominator == 1`, zero float trust). **100% column/row/bound/`UP`/`R_CUTOFF` equivalence** of all `16` leaf `.mps.gz` + `5` hierarchy `.mps.gz` files verified against raw MPS. **`512 / 512`** (`2^9`) truth table verified directly from actual disk MPS files (`0` gaps, `0` overlaps). All `16/16` raw Kaggle leaf logs (`*_vipr_full.log`) + `3/3` kernel stream logs confirm `presolving (0 rounds)`, `0` presolve edits, exact var/cons dimensions, `exact/enable = TRUE`, `viprcomp rc=0`, `viprchk rc=0`, exact sums **`128,136` nodes**, **`8,133,272` derivations**, **`99.383 GB`**. Local `viprchk` not installed; **pure-Python exact-rational VIPR 1.0 verifier PASSED `5/5` LIVE** on all 5 locally archived `.vipr.gz` files (**`9,139 / 9,139` derivations** + verbatim `VER/VAR/INT/OBJ/CON` match to disk MPS). |
| **4** | **`Box (15, 10, 3)` Exact-Rational Dual Bound World Record (`S00..S15`)** | **PASS** | `COV_T1` all-zero infeasibility proved directly from raw MPS. **`510 / 510`** shard truth table + all recursive split trees (including `S03`'s `11`-leaf / `256`-assignment tree) verified directly from actual disk MPS files (`0` gaps, `0` overlaps, `0` dangling children). All `1,650` base-shard + `4,081` split RCF fixings verified in exact integer arithmetic, plus **100% column/row/bound/`UP`/`R_CUTOFF` equivalence** of all `68` Box 15 `.mps.gz` files against raw MPS. All `37/37` active leaf raw `SCIP 10.0.3 Exact` logs + `16/16` Kaggle kernel stream logs verified for MPS filename, exact problem dimensions, exact solving mode, `0` Safe Bounding failures, and exact bounds: **$d^*_{\text{exact}} = -\frac{512749152876815431}{549755813888000} \approx -932.6852757600417$** (bottleneck `S03/s03_b1`), beating LLM4MIP Oct 2026 (`-932.721305`) by exact $+\frac{495182103426321}{13743895347200000} \approx +0.03602924$ across **`16/16` shards** (`S14` & `S15` exact `INFEASIBLE` below `-929.7106224059`). |
| **5** | **Master Verifier AST, Manifest `42/42` & Live `python3 -O` Re-Run** | **PASS** | AST scan of all `10/10` verifiers: **`0` `assert`s**, **`0` `eval`/`exec`/`compile`/`pickle`/`shell=True`/`neo4j`**, **`0` hardcoded paths** (`53` other `.py` scripts also have `0` security violations). All **`42 / 42`** SHA-256 digests and byte lengths in `manifest.json` match bit-for-bit. Live re-run of `verify_ns169_closure6_all.py --run-sub-verifiers --full-1402` under `python3 -O` exited **`rc = 0`** (`72.10 s`, peak RSS `987.2 MB`), matching `master_verification_receipt.json` identically. |
| **6** | **Hostile Mutation Probe Suite (`41` Distinct Adversarial Attacks)** | **PASS** | Executed `41` isolated mutations + `1` clean control inside `referee_26_ns169_closure6/probes/` under `python3 -O` (peak RSS `1,152.9 MB`). **Referee #26 rejected `41 / 41 (100.0%)` attacks.** Closer C's unmodified scripts rejected `35 / 41` directly (`rc != 0`), downgraded verdict on `P28` (`beats_llm4mip=False`), and exhibited 5 non-blocking self-verifier blind spots (`P28, P37..P41`), itemized in Section 5 (`ADV-01..ADV-04`). |
| **7** | **Epistemic Honesty, Zero-Leak & Clean-Room Audit (`MATH-INV-01..04`)** | **PASS** | `0` credential/token/email hits across `322` scanned files; `0` `.jl` source files in `ns169_closure6_kaggle/` (`dataset_pkg/jordansolver_code.tgz` is strictly inside private Kaggle staging `"isPrivate": true` and excluded from `manifest.json`). Honest Tier-2 distinction between `1,403/1,404` unpresolved `viprchk` boxes vs `Box (15,10,3)` presolved `SCIP 10.0.3 Exact`, honest float-only `JordanSolver 39.3.0` (`cert_status = not_certified`), honest open `DAIDALOS_CANDIDATE` status (`0.31995%` exact gap), accurate MIPLIB/Bergner–Lübbecke–Witt/LLM4MIP attribution. |
| **8** | **Final Verdict & Report** | **PASS** | **`SOUND_VERIFIED`** — zero mathematical, proof-certificate, dual-bound, manifest, or epistemic defects; 5 non-blocking verifier-hardening/hygiene advisories documented with exact remediation specs. |

---

## 2. Detailed Independent Audit Findings (Checks 1–4)

### 2.1 Check 1 & Check 2 — Raw MPS, Primal `z*`, Cutoff Direction & `1,404`-Box Partition
Script: [audit_01_02_raw_primal_1404.py](outputs/wave18_20261216/referee_26_ns169_closure6/audit_01_02_raw_primal_1404.py) (`19.85 s`, peak RSS `979.1 MB`, `python3 -O`, receipt: [audit_01_02_result.json](outputs/wave18_20261216/referee_26_ns169_closure6/audit_01_02_result.json)).

- **Raw Instance Integrity:** `ns1690781.mps.gz` SHA-256 = `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1` (identical to `dataset_pkg/ns1690781.mps.gz` and Referee #10A's live ZIB hash). Problem is `MIN`, unique `N`-row `R0`, zero RHS objective constant (`obj_offset = 0`), no `RANGES` section, zero duplicate matrix entries, `5,736` columns (`2,880` integer), `11,181` constraint rows.
- **Exact Primal & Critical Sign/Cutoff Check:**
  - $z^* = -\frac{738552211289458219712349696281}{794389343834921233334000000} \approx -929.710622405999629$, `0` row violations, `0` bound violations, `0` integrality violations.
  - Cutoff $c_{\text{cut}} = -\frac{9297106224059}{10^{10}} = -929.7106224059$.
  - Exact rational difference: $c_{\text{cut}} - z^* = \frac{395499428974469613647}{3971946719174606166670000000000} \approx +9.9573196 \times 10^{-11} > 0$.
  - Because `ns1690781` is a minimization problem with `obj_offset = 0`, adding `R_CUTOFF`: $c^\top x \le c_{\text{cut}}$ strictly retains $z^*$ and every strictly improving solution ($c^\top x < z^* < c_{\text{cut}}$). No leaf drops any fixed-to-1 column with nonzero objective, and every leaf with `R_CUTOFF` matches raw objective coefficients and `RHS = -9297106224059/10000000000` verbatim.
- **`1,404`-Box Opening Partition:** Verified free opening ranges directly from raw MPS `BOUNDS` (`1192: 15..31` + `None` = 18; `1292: 10..21` + `None` = 13; `1392: 3..7` + `None` = 6; `1656: 1..40` with `YL1656T1 = 1` proved lossless). Verified `249` pigeonhole/Farkas + `1,153` exact Neumaier–Shcherbina LP duals (`D_A = 10000`, `D_Y = 10^{12}`) = `1,402` boxes strictly above both $z^*$ and $c_{\text{cut}}$ (tightest refuted `(17, 10, 3)` at `-928.0156971775276`), leaving solely `(15, 10, 3)` (`-935.3798517091583`) and `(16, 10, 3)` (`-931.6025429745397`).

### 2.2 Check 3 — `Box (16, 10, 3)` `16/16` Unpresolved `viprchk` + Live Pure-Python Exact VIPR 1.0 Audit
Script: [audit_03_box16_vipr.py](outputs/wave18_20261216/referee_26_ns169_closure6/audit_03_box16_vipr.py) (`73.84 s`, peak RSS `230.9 MB`, `python3 -O`, receipt: [audit_03_result.json](outputs/wave18_20261216/referee_26_ns169_closure6/audit_03_result.json)).

- **Exact RCF & Full Matrix Equivalence:** Independently verified all `17,878` exact integer Neumaier–Shcherbina RCF fixings (`784` on `box_16_10_3` root + `17,094` across the 4 split tiers; `13,853` on the 16 active leaves) with strict `.denominator == 1` checks and zero floating-point trust. Verified 100% column-by-column, row-by-row, bound-by-bound, `UP`-by-`UP`, and `R_CUTOFF`-by-`R_CUTOFF` equivalence of all `16` leaf `.mps.gz` files (+ `5` hierarchy `.mps.gz` files) against raw `ns1690781.mps.gz`. *(Verified that the 48 `YL*T41` columns omitted from the reduced MPS are pure zero-objective, `lb=0` slack columns appearing in zero kept rows, and that `b16_r1_a3` explicitly preserves empty infeasible row `COV_T29: 0 >= 1`.)*
- **`512 / 512` Exhaustive Partition from Actual Disk MPS:** Over the 9 branching variables (`YL1192S13T30`, `YL1192S16T30`, `YL1192S20T28`, `YL1192S20T29`, `YL1192S20T30`, `YL1192S20T31`, `YL1392S15T3`, `YL1392S5T5`, `YL1656S2T30`), verified every leaf MPS actually eliminates its `fix_zero` columns and fixes its `fix_one` columns to `[1, 1]`, covering all `2^9 = 512` binary assignments with `0` gaps and `0` overlaps.
- **Independent Raw Kaggle Log Audit (`16/16` Leaf Logs + `3/3` Kernel Logs):** Every leaf log (`*_vipr_full.log`) confirmed `presolving (0 rounds: 0 fast, 0 medium, 0 exhaustive)`, `0` presolve deletions/edits, exact original and presolved variable/constraint counts matching disk `.mps.gz`, `solving problem in exact solving mode`, `SCIP Status : problem is solved [infeasible]`, `viprcomp rc=0`, `viprchk rc=0` (`"Successfully verified infeasibility."`), and bit-exact `mps_sha256` match with raw Kaggle stdout logs. Independently summed totals: **`128,136` nodes**, **`8,133,272` VIPR derivations**, **`99,383,168,694` bytes (`99.383 GB`)**, **`13,227.70 s`** `viprchk` runtime.
- **LIVE Pure-Python Exact-Rational VIPR 1.0 Verification (`5 / 5` Archived `.vipr.gz` Certificates):** Because ZIB `viprchk` is not installed locally in WSL/Windows, Referee #26 wrote a complete from-scratch exact-rational VIPR 1.0 verifier checking gzipped & decompressed SHA-256, verbatim `VER`/`VAR`/`INT`/`OBJ`/`CON` (rows + bounds) match to each leaf `.mps.gz`, `RTP infeas`, `SOL 0`, and **every single derivation step (`lin`, `asm`, `uns`)** in exact `fractions.Fraction` arithmetic down to an unconditional contradiction with empty assumption set:

| Archived VIPR Certificate | Raw Size | Vars / Ints / Rows / Bounds vs MPS | Rules Verified (`lin` / `asm` / `uns`) | Final Contradiction | Pure-Python Exact Verdict |
|---|---:|---|---|---|---|
| `b16_q0_r3_vipr_complete_verified.vipr.gz` | `0.79 MB` | `4532 / 2224 / 2943 / 9044` (EXACT) | `3 / 0 / 0` (`3` total) | `0 G 1` (`asms={}`) | **`PURE_PYTHON_EXACT_VERIFIED`** (`0.44 s`) |
| `b16_r0_a2_vipr_complete_verified.vipr.gz` | `77.65 MB` | `2526 / 1221 / 1826 / 5032` (EXACT) | `4447 / 280 / 140` (`4,867` total) | `0 G 1` (`asms={}`) | **`PURE_PYTHON_EXACT_VERIFIED`** (`42.94 s`) |
| `b16_r0_a3_vipr_complete_verified.vipr.gz` | `21.07 MB` | `2502 / 1209 / 1807 / 4984` (EXACT) | `412 / 190 / 95` (`697` total) | `0 G 1` (`asms={}`) | **`PURE_PYTHON_EXACT_VERIFIED`** (`5.84 s`) |
| `b16_r1_a1_vipr_complete_verified.vipr.gz` | `34.26 MB` | `2492 / 1204 / 1807 / 4964` (EXACT) | `823 / 456 / 228` (`1,507` total) | `0 G 1` (`asms={}`) | **`PURE_PYTHON_EXACT_VERIFIED`** (`10.73 s`) |
| `b16_r1_a3_vipr_complete_verified.vipr.gz` | `1.47 MB` | `1668 / 792 / 1336 / 3316` (EXACT) | `2065 / 0 / 0` (`2,065` total) | `0 L -1` (`asms={}`) | **`PURE_PYTHON_EXACT_VERIFIED`** (`1.21 s`) |
| **TOTAL (`5 / 5` Archived)** | **`135.26 MB`** | **100% Verbatim MPS Match** | **`9,139 / 9,139` Derivations** | **All Unconditional** | **`5 / 5` `PURE_PYTHON_EXACT_VERIFIED`** |

### 2.3 Check 4 — `Box (15, 10, 3)` Exact-Rational World-Record Dual Bound (`S00..S15`)
Script: [audit_04_box15_world_record.py](outputs/wave18_20261216/referee_26_ns169_closure6/audit_04_box15_world_record.py) (`35.50 s`, peak RSS `86.7 MB`, `python3 -O`, receipt: [audit_04_result.json](outputs/wave18_20261216/referee_26_ns169_closure6/audit_04_result.json)).

- **Shard & Recursive Split Truth Tables:** Directly proved from raw MPS that `COV_T1` reduces to $\sum_{s=1}^8 \text{YL1656S}s\text{T1} \ge 1$ in `Box (15,10,3)`, making `(0,...,0)` infeasible. Verified all `510 / 510` valid shard assignments (`S00..S15`) AND every recursive split tree (`S01, S02, S06, S10, S11, S12` 2-way; `S07` 3-leaf; `S08` 4-way; `S03` 11-leaf across 8 split variables = `256 / 256` assignments) directly from actual disk `.mps.gz` files (`0` gaps, `0` overlaps, `0` missing siblings).
- **Exact RCF & Full Matrix Equivalence:** Independently verified all `1,650` base-shard RCF fixings + `4,081` recursive-split RCF fixings (`5,731` total) in exact integer Neumaier–Shcherbina arithmetic (`denominator == 1`, zero float trust). Verified **100% column/row/bound/`UP`/`R_CUTOFF` equivalence** of all `68` Box 15 `.mps.gz` files (`16` clean + `16` enhanced + `36` splits) against raw `ns1690781.mps.gz`.
- **Raw `SCIP 10.0.3 Exact` Log Audit (`37/37` Active Leaves + `16/16` Kaggle Kernel Logs):** Verified every winning leaf log matches its exact `MPS=` filename, exact original variable/constraint dimensions on disk, exact solving mode (`presolving (in exact solving mode):` + `solving problem in exact solving mode`, or exact presolve infeasibility on `s03_e2_f3` which has contradictory `YL1192S20T28 = YL1192S20T30 = 1`), `0` Safe Bounding failures on all stats-logged runs, exact `Exact Dual Bound` consistency with 15-digit `Dual Bound`, and cross-agreement with raw Kaggle kernel stream logs (`w18-ns169-b15-k0..k3.log`, `wr-0..3.log`, `bfs-0..7.log`).
  - For the 5 unsplit baseline shards (`S00, S04, S05, S09, S13`) that logged 15-digit `Dual Bound` without `printStatistics()`, subtracting `1e-11` (`10×` the `1e-12` last-digit ULP) is strictly downward-conservative, and all 5 shards sit `>= +0.092` units above the global bottleneck (`S09 = -932.592926` vs bottleneck `S03/s03_b1 = -932.685276`).
  - **Independently Computed Exact Rational World Record:**
    $$d^*_{\text{exact}} = -\frac{512749152876815431}{549755813888000} \approx -932.6852757600417$$
    - Global bottleneck: `S03` (leaf `s03_b1`, `out_bfs_1/s03_b1_exact.log`, `Exact Dual Bound` printed verbatim by `SCIP 10.0.3 Exact`).
    - Exact margin over LLM4MIP Oct 2026 float SOTA (`-932.721305 = -186544261/200000`): $+\frac{495182103426321}{13743895347200000} \approx +0.03602923995832105$.
    - Exact optimality gap to $z^*$: `2.974653354` units (`0.319955%`, rounding to `0.31995%`).
    - **`16 / 16` shards** strictly beat LLM4MIP (`S14` and `S15` exact `INFEASIBLE` below `-929.7106224059`).

---

## 3. Check 5 & Check 7 — AST, Manifest `42/42`, Live `-O` Re-Run & Clean-Room Audit

Script: [audit_05_07_ast_manifest_cleanroom.py](outputs/wave18_20261216/referee_26_ns169_closure6/audit_05_07_ast_manifest_cleanroom.py) (receipt: [audit_05_07_result.json](outputs/wave18_20261216/referee_26_ns169_closure6/audit_05_07_result.json)).

- **AST Audit (`10/10` Verifiers + `53` Helper Scripts):**
  - All `10/10` verifiers (`verify_ns169_closure6_all.py`, 8 sub-verifiers in `ns169_closure6_kaggle/`, and `../scripts/verify_ns169_reduction_and_duals.py`): **`0` `ast.Assert`**, **`0` `eval`/`exec`/`compile`/`pickle`/`shell=True`/`neo4j`**, **`0` hardcoded absolute paths**.
  - All `53` other `.py` scripts in `ns169_closure6_kaggle/`: `0` security violations (`5` internal builder/compat scripts contain optional `if cc_dir.exists():` references to local WSL `[local-mount]/.../private_solver_core/bench`; see `ADV-05`).
- **Manifest Integrity:** All **`42 / 42`** SHA-256 digests and byte lengths in `manifest.json` matched bit-for-bit (`0` mismatches).
- **Live Master Re-Execution under `python3 -O`:**
  - Ran `OPENBLAS_NUM_THREADS=1 python3 -O verify_ns169_closure6_all.py --run-sub-verifiers --full-1402` in WSL -> **`Exit status: 0`**, elapsed `72.10 s`, peak RSS `987.2 MB` (`<= 2,048 MB`), output JSON identical to `master_verification_receipt.json` on all mathematical/hash fields ([closer_c_master_rerun.json](outputs/wave18_20261216/referee_26_ns169_closure6/closer_c_master_rerun.json)).
- **Epistemic Honesty, Zero-Leak & Attribution (`MATH-INV-01..04`):**
  - `0` secret/token/email hits across `322` scanned files.
  - `0` `.jl` source files anywhere in `ns169_closure6_kaggle/`. Private Kaggle staging tarball `dataset_pkg/jordansolver_code.tgz` is protected by `"isPrivate": true` in `dataset-metadata.json` and excluded from `manifest.json`.
  - Every report table entry (`16/16` Box 16 leaves, `16/16` Box 15 shards, `13,227.7 s` `viprchk`, `2.974653` / `0.31995%` gap) matches our independent audit 100%.
  - Clear Tier-2 separation between `1,403/1,404` unpresolved `viprchk` boxes, `Box (15,10,3)` presolved `SCIP 10.0.3 Exact` exact-mode dual bounds / refutations, and float-only `JordanSolver 39.3.0` (`cert_status = not_certified`). Global optimality is honestly labeled `DAIDALOS_CANDIDATE` (strictly open). Attribution accurately cites MIPLIB 2017 `ns1690781`, LLM4MIP Oct 2026 (`-932.721305`), and `graph40-20-1rand` (submitter Michael Bastubbe; Bergner, Lübbecke & Witt, ACM JEA 2016, `doi:10.1145/2851492`).

---

## 4. Check 6 — Hostile Mutation Probe Suite (`41` Distinct Adversarial Attacks)

Script: [audit_06_hostile_probes.py](outputs/wave18_20261216/referee_26_ns169_closure6/audit_06_hostile_probes.py) (`302.60 s`, peak RSS `1,152.9 MB`, `python3 -O`, isolated copy in `probes/fake_repo/` deleted after completion; receipt: [audit_06_result.json](outputs/wave18_20261216/referee_26_ns169_closure6/audit_06_result.json)).

- **Clean Baseline Control:** `1 / 1` PASS (`rc = 0`, `SOUND_VERIFIED_NS169_WORLD_RECORD_EXACT`).
- **Referee #26 Independent Stack Rejection Rate:** **`41 / 41 (100.0%)` REJECTED (`0` forged artifacts accepted)**.
- **Closer C Unmodified Verifier Stack Rejection Rate:** `35 / 41` exited `rc != 0` directly; `1 / 41` (`P28`) downgraded JSON verdict to `SOUND_VERIFIED_NS169_PARTIAL_EXACT` (`beats_llm4mip = false`) with `rc = 0`; `5 / 41` (`P37..P41`) exposed non-blocking self-verifier coverage gaps (all 5 caught loudly by Referee #26!).

| Probe Group | IDs | Attack Scope | Closer C Unmodified | Referee #26 Strict |
|---|---|---|---|---|
| **A. Box 16 Partition & Leaves** | `P01..P06` | Drop 1 leaf, duplicate/overlap leaf, flip branching signs (`b16_p0_q1`, `b16_p1`), tamper Kaggle `mps_sha256`, corrupt disk `.mps.gz` byte | **`6 / 6` rejected (`rc=1`)** | **`6 / 6` rejected** |
| **B. Box 15 Shards & Recursive Trees** | `P07..P12` | Drop base shard `b15_s15`, flip shard sign `b15_s07`, drop child `s03_e2_f3`, flip `s03_e2_f2` sign, overlap `s07_b0_c0==c1`, flip `s08_q3` | **`6 / 6` rejected (`rc=1`)** | **`6 / 6` rejected** |
| **C. `R_CUTOFF` Direction, Sense & `UP` Bounds** | `P13..P18` | Tighten `cutoff_strict` past `z*`, tighten `R_CUTOFF` RHS in MPS (forged SHA), reverse `L->G`, tamper `R_CUTOFF` coeff, tighten `XL` `UP`, tighten `XL*T41` `UP` | **`6 / 6` rejected (`rc=1`)** | **`6 / 6` rejected** |
| **D. Exact Neumaier–Shcherbina RCF** | `P19..P24` | Inject uncertified RCF var (`b15_s00`, `b16_p1`, `b16_r0_a0`, `s03_e2_f0`), flip dual sign (`box_16_10_3`), relax fix-1 bound `[1,1]->[0,1]` (forged SHA) | **`6 / 6` rejected (`rc=1`)** | **`6 / 6` rejected** |
| **E. Primal, `1,404`-Box Dual & Box 15 Bounds** | `P25..P30` | Tamper `exact_obj_num`, tamper primal coord, erase `(17,10,3)` dual, tamper `s03_e2_f0` bound to `-932.73` (`P28`), strip Dual Bound, `exact/enable=FALSE` | **`5 / 6` `rc=1`** (`P28`: verdict downgraded, `rc=0`) | **`6 / 6` rejected** |
| **F. `viprchk`, `exact`, `presolve`, `.vipr.gz`, `manifest` & Deep Forgeries** | `P31..P41` | `exact/enable=FALSE` on `S15`, `viprchk_rc=1`, `viprchk_out=FAILED`, `viprcomp_rc=1`, `status=timelimit`, `.vipr.gz` byte flip (`P31..P36`); PLUS deep blind-spot probes: `presolving/maxrounds=1` in raw `b16_r0_a2_vipr_full.log` (`P37`), cross-leaf log swap `b16_q0_r3 -> s03_e2_f0` (`P38`), `manifest.json` SHA tamper (`P39`), forged VIPR multiplier + forged SHAs (`P40`), deleted row `R1` in `b16_p0_q1` MPS + forged SHA (`P41`) | **`6 / 11` `rc=1`** (`P37..P41` blind spots) | **`11 / 11` rejected** |
| **TOTAL** | **`P01..P41`** | **41 Distinct Adversarial Attacks (+ 1 Clean Control)** | **`35 / 41` `rc=1` (+ `P28` verdict downgrade)** | **`41 / 41 (100.0%)` rejected** |

---

## 5. Non-Blocking Verifier-Hardening & Release-Hygiene Advisories (`ADV-01..ADV-05`)

None of the items below indicate any mathematical, numerical, or data error in Closer C's campaign (Referee #26 independently proved every affected layer on disk is 100% sound). They are recommended hardening improvements to Closer C's standalone scripts before any external GitHub/Zenodo release:

1. **`ADV-01` (Hardening for `P38` & `P28` — Box 15 Log-to-MPS Binding):**
   - *Location:* `verify_ns169_closure6_all.py:parse_exact_scip_log()` (`L233-260`).
   - *Finding:* Currently checks exact-mode banner and parses `Exact Dual Bound`, without verifying `MPS=<expected_mps>` or `original problem has <cols> variables (<bins> bin, 0 int, <conts> cont) and <rows> constraints`, and without cross-checking `Exact Dual Bound` against the printed 15-digit `Dual Bound`.
   - *Remediation:* Pass expected `(mps_name, cols, bins, conts, rows)` into `parse_exact_scip_log()` and abort on any mismatch or `|Exact Dual Bound - Dual Bound| > 1e-10`.
2. **`ADV-02` (Hardening for `P37` — Box 16 Raw Log Unpresolved Check):**
   - *Location:* `verify_ns169_closure6_all.py:verify_box16_16leaves()` (`L161-219`).
   - *Finding:* Only reads the 3 `*_summary.json` files and does not verify `presolving (0 rounds: 0 fast, 0 medium, 0 exhaustive)` / `0 deleted vars` in the 16 raw `*_vipr_full.log` files.
   - *Remediation:* Parse each leaf's `*_vipr_full.log` and require `presolving (0 rounds: ...)`, zero presolve modifications, matching original/presolved problem dimensions, and `viprchk rc=0`.
3. **`ADV-03` (Hardening for `P41` — Full Matrix/Column/Bound MPS Equivalence in Split Sub-Verifiers):**
   - *Location:* `verify_b16_p0_4way.py` (`L161-167`), `verify_b16_q0_4way.py` (`L162-167`), `verify_b16_r0_r1_4way.py` (`L182-187`), `verify_wr_final4.py` (`L167-172`), `verify_s03_final4.py` (`L171-176`), `verify_wr_splits.py` (`L236-265`).
   - *Finding:* Unlike `verify_ns169_exact_rcf.py` (`L365-390`), these sub-verifiers do not check full row-matrix, objective, integrality, and non-`R_CUTOFF` row equality against raw `ns1690781.mps.gz`, and use `int(frac * D_A)` instead of explicit `.denominator == 1` assertions.
   - *Remediation:* Factor out a shared strict `verify_mps_matches_raw()` + `exact_scale()` helper checking every active column, objective coefficient, integrality flag, bound (`UP`), and row against raw `ns1690781.mps.gz`.
4. **`ADV-04` (Hardening for `P28` & `P39` — CLI Strict Flags):**
   - *Location:* `verify_ns169_closure6_all.py` (`L453-511`).
   - *Remediation:* Add `--require-world-record` (exit non-zero if `global_min_dual <= LLM4MIP_FLOAT_DUAL`) and `--check-manifest` (verify all 42 `manifest.json` SHA-256 digests & byte lengths).
5. **`ADV-05` (Editorial & Clean-Room Release Packaging Hygiene):**
   - Fix minor docstring typo in `verify_ns169_closure6_all.py` line 9 (`1,024 / 1,024 assignments of the 10 branching binaries` -> `512 / 512 assignments of the 9 branching binaries`; the runtime code already checks the exact `2^9 = 512` assignments).
   - **Clean-room packaging rule:** When packaging for any public release, include ONLY the 42 manifest artifacts + `manifest.json` (plus raw/certificate inputs); **NEVER** include `dataset_pkg/` (which holds private staging tarball `jordansolver_code.tgz`), `push_dataset.sh`, or the 5 internal helper scripts referencing local WSL paths (`build_b16_p0_4way.py`, `build_exact_box_mps.py`, `build_exact_rcf_and_clean_shards.py`, `build_rcf_cutoff_up.py`, `check_mps_compat.py`). Convert the 7 internal `[local-file-uri]` links in `NS169_CLOSURE6_REPORT.md` to relative links for external distribution, and add a priority-transparency cross-reference if citing `AgenticGlobalizer` (`arXiv:2612.25630`).

---

## 6. Hardware Hygiene & Final Verdict

- **WSL Memory Hygiene:** Sequential commands only; measured peak WSL RSS across all runs: `979.1 MB` (Checks 1–2), `230.9 MB` (Check 3 + live pure-Python VIPR), `86.7 MB` (Check 4), `987.2 MB` (Closer C master verifier live `-O` re-run), `1,152.9 MB` (Check 6 41-probe suite) — all strictly `<= 2,048 MB`.
- **Forbidden Resources:** `0` touches to `secondary-linux-workstation`, Oracle ARM, Kaggle, `private_solver_core/`, `github_public_release/`, `zenodo_releases/`, or `papers/`.
- **Final Unambiguous Verdict:** **`SOUND_VERIFIED`**
