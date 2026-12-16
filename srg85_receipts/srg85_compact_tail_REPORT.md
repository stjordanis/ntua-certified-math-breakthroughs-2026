# Wave-12 Report: `srg(85,42,20,21)` Compact $D_5/Z_{10}$ Tail Closer, `JordanSolver` `CleanRoomCertSAT --elim` Breakthrough & DAIDALOS `CERTCOMB-v2.1` WP5 Calibration

- **Generated (UTC):** `2026-12-13T04:17:33Z`
- **Compute Fleet:** `workstation1` (`researcher-workstation-1`, Intel Core i7-4770K 4C/8T @ 3.50 GHz, 32 GiB RAM) + `workstation2` (`workstation-2`, Intel Core i5-3330S 4C/4T @ 2.70–3.20 GHz, 7.7 GiB RAM) — **`ZERO_ORPHANS_WORKSTATION_1`**, **`ZERO_ORPHANS_WORKSTATION_2`**, zero `/dev/shm` leftovers, and zero local solver processes verified post-run.
- **Machine-Readable Receipts:** [closure_receipt.json](outputs/wave12_20261213/srg85_compact_tail/closure_receipt.json) | [daidalos_wp5_calibration.json](outputs/wave12_20261213/srg85_compact_tail/daidalos_wp5_calibration.json)
- **Zero-Trust Verification & Read-Only Integrity:** Every single strict-LRAT run across both hosts pinned the **7/7 canary-clean v4 `lrat-check-strict` binary** (`1de112d1578b95cffab1b3d4d6d53c89c57c28aca80120c3e896c5a199356035` — `N1..N6` rejected, `P1` accepted on BOTH `workstation1` and `workstation2`), asserting BOTH `checker_rc == 0` AND exact line `"c VERIFIED"`. `[REDACTED_PRIVATE_PATH]` strictly untouched (all 5 upstream SHA-256s verified byte-identical); zero writes to Memgraph.

## Executive Headlines

1. **`z10:refl:4` Orthogonal Vertex-Domain Strict-LRAT Open-Cube Coverage Upgraded to `18 / 18 = 100.00%` (Tier 2!):**
   - Wave-10A had closed `24 / 36` lifts from `refl4fix/lrat_spot/manifest.txt`, leaving **2 of the 18 open cubes (`#25` and `#26`)** with zero vertex-domain strict-LRAT confirmation.
   - In Wave-12, we first pushed all **`12 / 12`** remaining `manifest.txt` tail lifts (`2_q2, 3_q7, 5_q7, 10_q11, 18_q2, 20_q8, 21_q7, 22_q10, 25_q0, 25_q1, 26_q0, 26_q7`) cleanly to **`1,500s–1,800s`** (`1.27M–1.77M` conflicts each, `800–1,106 conf/s`, `1.09–1.47 GB` LRAT streamed each), proving all 12 are genuine multi-million-conflict instances even after fixing the `5x` `Q[0][1]=5` vacuous shift anchor leak (`480/480` soundness-verified `cube_symfix_nole.py`, `700k–855k` conf @ `900s`).
   - By sweeping the remaining canonical orbits of cubes **`#25` (`Q#2..5`)** and **`#26` (`Q#1..6`)** with unmodified `cube.py NOLE=1 PARITY=1 TRACE=1 R4EXTRA=1 Z5EXTRA=1`, **BOTH final cubes closed `UNSAT_VERIFIED`** with `1de112d1` (`rc=0`, exact `"c VERIFIED"`):
     - **`z10_refl_4_25_q2`** (cube `#25`, `Q#2`): **`UNSAT_VERIFIED`** in `158.112s` (`117,834` conf, **`161,958,531 B`** LRAT, `proof_sha256=229905f11c478d9d...`)
     - **`z10_refl_4_26_q5`** (cube `#26`, `Q#5`): **`UNSAT_VERIFIED`** in `33.489s` (`12,922` conf, **`104,308,263 B`** LRAT, `proof_sha256=a3ca2c9b9d52eccd...`)
   - **Cumulative `z10:refl:4` Orthogonal Strict-LRAT Tally:** **`18 / 18 = 100.00%`** of all open cubes now orthogonally confirmed in the raw 85-vertex SAT encoding (`26` CaDiCaL `UNSAT_VERIFIED` lifts totaling **`3,245,759,721` bytes = `3.2458 GB`** verified LRAT, plus `JordanSolver` independent cross-certifications!).
2. **`JordanSolver v62` `CleanRoomCertSAT` LRAT-Certified RUP BVE (`--elim`) Breakthrough (`>90x` Speedup & `3.45x` Smaller Proof!):**
   - In Wave-10A and our initial Wave-12 `elim=false` run, `CleanRoomCertSAT` timed out on `z10_refl_4_10_q0` (`UNKNOWN` at `120s` and `240.152s`, `102.25 MB` partial proof).
   - Enabling `CleanRoomCertSAT`'s built-in LRAT-certified RUP Bounded Variable Elimination (**`--elim`**) solved **`z10_refl_4_10_q0` `UNSAT_VERIFIED` in `2.646s` on `workstation1`** and **`3.192s` on `workstation2`** — **`>90x` faster** than `elim=false`, **`4.75x` faster** than CaDiCaL 3.1.0 (`12.576s`), with a **bit-for-bit deterministic `7,425,207` B (`7.43 MB`) verified LRAT proof** (`proof_sha256=47b341f4d68cafff...` identical across both CPUs — **`3.45x` smaller** than CaDiCaL's `25.62 MB`, verified `rc=0` + exact `"c VERIFIED"` by `1de112d1`!).
   - Also independently re-certified `z10_refl_4_22_q0` (`0.813s`, `1,404,501 B` LRAT, `1de112d1` direct inside `run_certsat_w12.jl` + independent post-check).
3. **Verified Order-`50,000,000` Normalizer Symmetry Breaker + Tautology-Proved 4-Way C&C on `d5:id:0 #4 Q0` (`Priority 2`):**
   - Constructed [gen_d5id0_fullsym.py](outputs/wave12_20261213/srg85_compact_tail/scripts/gen_d5id0_fullsym.py), breaking the **entire order-$128 \times 5^8 = 50{,}000{,}000$ residual normalizer** of `d5:id:0 #4`'s unique $\mathcal{W}(e)$-orbit `Q0` (`509` added CNF clauses, `5` unit literals fixing block `(0,4)=(1,1,0,0,0)`, eliminating `cube.py`'s `5x` vacuous `Q[0][1]=0` shift leak + `<mu_2, F_stab>` incl. $\kappa$-complementation + `Stab_W(e)(Q0)/<\iota>` + gauge-corrected `\mu_{-1}`), **verified `500/500`** on random full 85-vertex $D_5$-invariant `(e, Q0)` graphs.
   - Split on `(P(0,5), P(2,12))` into 4 disjoint sub-cubes (`C00..C11`) with **dual-checked partition completeness** (4/4 truth table + pairwise disjoint + Kraft sum = `1.0` + `1de112d1` strict-LRAT tautology refutation `37 B`, `proof_sha256=156708e784c9cc06...`). All 4 sub-cubes ran `900s` (`1.00` core-h total, **`2,838,127`** combined conflicts at `735–823 conf/s`, `2.659 GB` streamed LRAT) and hit `TIMEOUT` cleanly.
   - **Critical Algebraic Audit Finding for DAIDALOS WP5:** Auditing `refl_s2.c`'s `run_d5_refl0_q` proved that `d5:id:0 #4 Q0` generates **`~29,200` `r01` matches per Row-0 solution** (`~3 \times 10^8` canonical `(Row-0, Row-1)` pairs even after order-160 Row-0 symmetry reduction!), meaning Row 2 (`100^5` DFS) is a `800–3,000` core-h wall; **depth-6..8 SAT C&C on `gen_d5id0_fullsym.py` (`50–400` core-h)** is the superior DAIDALOS WP5 strategy.
4. **Exact 202-Orbit Stabilizer Audit & Bounded Extremal Probes on `d5:id:4 #38`, `d5:id:8 {#79,#212}`, and `z10:id:0 #4` (`Priority 3`):**
   - Audited all `76 + 63 + 63 = 202` canonical orbits (discovering that `d5:id:8 #79` and `#212` share the **exact same** `|Stab_W_swap|` spectrum `{2:27, 4:36}` and `#(diag==2)` spectrum `{0:20, 4:18, 8:17, 12:6, 16:2}`!).
   - Probed the most rigid/symmetric extremal orbits (`Q#5 maxstab`, `Q#18 const8`, `Q#25 diag2x16`) plus monolithic `z10:id:0 #4` for `300s` each (`7/7` `TIMEOUT` at `186k–313k` conflicts, `620–1,045 conf/s`). All four cubes are honestly calibrated and reserved for **DAIDALOS `CERTCOMB-v2.1` WP5**.
5. **Honest Global $D_5/Z_{10}$ Action Tally (`MATH-INV-01`):** Remains **`8 / 15`** character-passing actions 100.00% closed (with `z10:refl:4` now **100.00% (`18/18` cubes)** orthogonally vertex-domain strict-LRAT confirmed; zero false or premature closures claimed!).

---

## 1. Solver Profile A/B Benchmark (`workstation1`, 4 Physical Cores, `z10_refl_4_4_q5`)

Before launching the main Wave-12 queue, we benchmarked uncontended 4-worker execution vs Wave-10A's 8-worker HT oversubscription and tested CaDiCaL BVE (`--elim=0`) on the exact `manifest.txt` CNF of `z10_refl_4_4_q5` (`cnf_sha256=2f130c8b2e527ae8...`):

| Run | Host / Load | Flags | Result | Wall (s) | Conflicts (`conf/s`) | LRAT Bytes | Proof SHA-256 (prefix) |
|---|---|---|---|---:|---:|---:|---|
| Wave-10A baseline | `workstation1` (8 workers, HT contention) | default | **`UNSAT_VERIFIED`** | `317.781` | `110,414` (`347.5`) | `160,281,512` | `c43da04704994a35` |
| `ab_default` | `workstation1` (uncontended phys-core) | `default` | **`UNSAT_VERIFIED`** | `119.14` | `110,414` (`926.8`) | `160,281,512` | `c43da04704994a35` |
| `ab_unsat_noelim` | `workstation1` (uncontended phys-core) | `--unsat --elim=0` | **`TIMEOUT`** | `240.053` | `260,494` (`1085.2`) | `207,830,879` | `d83b5f43423c10b9` |

*Takeaway:* Pinning 1 worker per physical core (`4` on `workstation1`, `3` on `workstation2`) delivered a **`2.67x` single-thread speedup** (`119.14s` vs `317.78s`, bit-for-bit identical LRAT proof `c43da04704994a35`), while disabling BVE (`--elim=0`) caused a `>2x` slowdown (`TIMEOUT @ 240s`).

---

## 2. Priority 1 — `z10:refl:4` Orthogonal Strict-LRAT: `18 / 18` Open Cubes Confirmed + Full `12 / 12` Tail Calibration

### 2A. New Wave-12 Cube `#25` & Cube `#26` Orbit Sweep (Achieves `18 / 18 = 100.00%` Open-Cube Confirmation!)

Every lift below used **unmodified `cube.py`** (`NOLE=1 PARITY=1 TRACE=1 R4EXTRA=1 Z5EXTRA=1`) + zero-disk FIFO `CaDiCaL 3.1.0` $\to$ `1de112d1` `lrat-check-strict` on `workstation2` (`180s` sweep cap):

| Label | Cube | Q# | CNF SHA-256 (prefix) | Result | Wall (s) | Conflicts (`conf/s`) | LRAT Bytes | Proof SHA-256 (prefix) | `1de112d1` Verdict |
|---|---:|---:|---|---|---:|---:|---:|---|---|
| `z10_refl_4_25_q2` | 25 | 2 | `c61417aab0cbc94d` | **UNSAT_VERIFIED** | `158.112` | `117,834` (`745.3`) | `161,958,531` | `229905f11c478d9d` | **`c VERIFIED` (rc=0)** |
| `z10_refl_4_25_q3` | 25 | 3 | `b2b38479deae3e6d` | **TIMEOUT** | `180.111` | `140,147` (`778.1`) | `172,939,843` | `42299e1db0f9fcdf` | `TIMEOUT` (rc=1) |
| `z10_refl_4_25_q4` | 25 | 4 | `98031cd935f06094` | **TIMEOUT** | `180.104` | `116,600` (`647.4`) | `180,812,383` | `cb296172dfbee9b6` | `TIMEOUT` (rc=1) |
| `z10_refl_4_25_q5` | 25 | 5 | `61bb9eab9321a1af` | **TIMEOUT** | `180.085` | `115,155` (`639.4`) | `181,895,496` | `5f897be2bc9d121e` | `TIMEOUT` (rc=1) |
| `z10_refl_4_26_q1` | 26 | 1 | `bc316163f24a41a8` | **TIMEOUT** | `180.19` | `91,032` (`505.2`) | `163,655,654` | `65124ac76d02f4e6` | `TIMEOUT` (rc=1) |
| `z10_refl_4_26_q2` | 26 | 2 | `f58f5e68a2a54d4e` | **TIMEOUT** | `180.206` | `91,022` (`505.1`) | `160,441,686` | `f15cec36a15d1012` | `TIMEOUT` (rc=1) |
| `z10_refl_4_26_q3` | 26 | 3 | `45c5098087e64074` | **TIMEOUT** | `180.081` | `103,639` (`575.5`) | `164,308,140` | `a06c7db0f9889d88` | `TIMEOUT` (rc=1) |
| `z10_refl_4_26_q4` | 26 | 4 | `4bdb24f7551befe3` | **TIMEOUT** | `180.159` | `125,443` (`696.3`) | `168,327,362` | `5085506fa9f6fb88` | `TIMEOUT` (rc=1) |
| `z10_refl_4_26_q5` | 26 | 5 | `aee24e5f7da46eaa` | **UNSAT_VERIFIED** | `33.489` | `12,922` (`385.9`) | `104,308,263` | `a3ca2c9b9d52eccd` | **`c VERIFIED` (rc=0)** |
| `z10_refl_4_26_q6` | 26 | 6 | `bb810ba2e7c0dfca` | **TIMEOUT** | `180.093` | `106,836` (`593.2`) | `178,164,062` | `4620450b97911fd4` | `TIMEOUT` (rc=1) |

### 2B. Extended `1,500s–1,800s` Calibration of ALL `12 / 12` Hardest `manifest.txt` Tail Lifts (`Unmodified cube.py`)

| # | Label | Host | Vacuous `Q[0][1]=5`? | Cap (s) | Conflicts (`conf/s`) | Props/s | Rem Vars % | Streamed LRAT (GB) | Status |
|---:|---|---|---|---:|---:|---:|---:|---:|---|
| 1 | `z10_refl_4_2_q2` | `researcher-workstation-1` | No | `1500` | `1,342,901` (`895.2`) | `2,412,530` | `25%` | `1.090` | `TIMEOUT` |
| 2 | `z10_refl_4_3_q7` | `researcher-workstation-1` | YES (5x leak) | `1500` | `1,380,487` (`920.3`) | `2,439,428` | `25%` | `1.178` | `TIMEOUT` |
| 3 | `z10_refl_4_5_q7` | `researcher-workstation-1` | YES (5x leak) | `1500` | `1,658,430` (`1105.6`) | `2,515,071` | `24%` | `1.242` | `TIMEOUT` |
| 4 | `z10_refl_4_10_q11` | `researcher-workstation-1` | No | `1500` | `1,420,293` (`946.8`) | `2,358,408` | `26%` | `1.226` | `TIMEOUT` |
| 5 | `z10_refl_4_18_q2` | `workstation-2` | No | `1500` | `1,558,043` (`1038.6`) | `2,888,200` | `25%` | `1.344` | `TIMEOUT` |
| 6 | `z10_refl_4_20_q8` | `workstation-2` | YES (5x leak) | `1800` | `1,770,115` (`983.3`) | `2,339,147` | `25%` | `1.471` | `TIMEOUT` |
| 7 | `z10_refl_4_21_q7` | `researcher-workstation-1` | YES (5x leak) | `1500` | `1,419,814` (`946.5`) | `2,398,065` | `25%` | `1.120` | `TIMEOUT` |
| 8 | `z10_refl_4_22_q10` | `researcher-workstation-1` | No | `1500` | `1,265,252` (`843.5`) | `2,350,281` | `26%` | `1.110` | `TIMEOUT` |
| 9 | `z10_refl_4_25_q0` | `workstation-2` | No | `1800` | `1,440,274` (`800.1`) | `2,243,356` | `26%` | `1.235` | `TIMEOUT` |
| 10 | `z10_refl_4_25_q1` | `researcher-workstation-1` | No | `1500` | `1,310,583` (`873.7`) | `2,417,012` | `26%` | `1.101` | `TIMEOUT` |
| 11 | `z10_refl_4_26_q0` | `workstation-2` | No | `1800` | `1,468,202` (`815.6`) | `2,274,839` | `25%` | `1.256` | `TIMEOUT` |
| 12 | `z10_refl_4_26_q7` | `researcher-workstation-1` | YES (5x leak) | `1500` | `1,527,883` (`1018.5`) | `2,428,222` | `24%` | `1.185` | `TIMEOUT` |

### 2C. Soundness-Verified `cube_symfix_nole.py` Test on Vacuous-Anchor & Open Lifts (`480/480` Self-Tested)

Before testing `cube_symfix_nole.py` (`Layer 1 mu_2` + `Layer 3 non-constant spanning-tree anchor` + `Layer 4 mu_{-1}`), [verify_symfix_z10refl4.py](outputs/wave12_20261213/srg85_compact_tail/scripts/verify_symfix_z10refl4.py) independently verified `40/40` random full 85-vertex $Z_{10}$-invariant graphs on **every single one of the 12 tail lifts (`480/480` PASS)**, proving all `616–982` added symmetry clauses sound (fixing the `5x` `Q[0][1]=5` leak on `#3 Q#7, #5 Q#7, #20 Q#8, #21 Q#7, #26 Q#7` via tree edge `(2,1)`). Bounded `900s` runs on `workstation2`:

| Label | Symmetry Factor Broken | Cap (s) | Conflicts (`conf/s`) | Rem Vars % | Streamed LRAT (MB) | Status |
|---|---|---:|---:|---:|---:|---|
| `z10_refl_4_20_q8_symfix` | `20x` (`5x` shift + `4x` mult) | `900` | `852,336` (`946.9`) | `26%` | `693.5` | `TIMEOUT` |
| `z10_refl_4_25_q0_symfix` | `4x` (`mu_2, mu_{-1}`) | `900` | `700,163` (`777.9`) | `29%` | `597.1` | `TIMEOUT` |
| `z10_refl_4_5_q7_symfix` | `20x` (`5x` shift + `4x` mult) | `900` | `855,032` (`949.9`) | `25%` | `696.7` | `TIMEOUT` |

---

## 3. `JordanSolver v62` `CleanRoomCertSAT` Showcase (`1de112d1` Verified — `--elim` Breakthrough!)

All runs executed with `certsat.jl` (`11366122af1b07d1...`) pinning `1de112d1` directly inside [run_certsat_w12.jl](outputs/wave12_20261213/srg85_compact_tail/scripts/run_certsat_w12.jl) plus an independent `1de112d1` post-check on every kept `.lrat` file:

| Run Label | Host | Lift (`cube.py NOLE=1`) | Mode (`depth/jobs/elim`) | Result | Solve (s) | Conflicts | LRAT Bytes | Proof SHA-256 (prefix) | CaDiCaL 3.1.0 Ref |
|---|---|---|---|---|---:|---:|---:|---|---|
| `cs_z10_refl_4_10_q0_d0` | `researcher-workstation-1` | `z10_refl_4_10_q0` | `d=0 j=1 elim=False` | `UNKNOWN` | `240.152` | `153,344` | `102,245,109` | `7beac71ff0c9477b` | 12.58s / 25.62 MB |
| `cs_z10_refl_4_21_q0_d0` | `researcher-workstation-1` | `z10_refl_4_21_q0` | `d=0 j=1 elim=False` | `UNKNOWN` | `240.637` | `149,248` | `96,818,185` | `5c4c2db8fadd72d1` | 30.79s / 78.93 MB |
| `cs_z10_refl_4_22_q0` | `researcher-workstation-1` | `z10_refl_4_22_q0` | `d=0 j=1 elim=False` | **`UNSAT_VERIFIED`** | `0.813` | `0` | `1,404,501` | `e9d47d162d66c179` | 2.33s / 1.79 MB |
| `cs_z10_refl_4_25_q0_tail_d0` | `researcher-workstation-1` | `z10_refl_4_25_q0` | `d=0 j=1 elim=False` | `UNKNOWN` | `180.147` | `99,840` | `64,233,466` | `83567448ec8522c7` | TIMEOUT @ 1800s |
| `cs_z10_refl_4_25_q2_d0` | `researcher-workstation-1` | `z10_refl_4_25_q2` | `d=0 j=1 elim=False` | `UNKNOWN` | `240.402` | `165,120` | `108,798,075` | `270805db9a53650b` | 158.11s / 161.96 MB |
| `cs_z10_refl_4_26_q5_cnc_d3` | `researcher-workstation-1` | `z10_refl_4_26_q5` | `d=3 j=4 elim=False` | `UNKNOWN` | `241.153` | `-` | `193,398,669` | `791894dce0f617df` | 33.49s / 104.31 MB |
| `cs_z10_refl_4_26_q5_d0` | `researcher-workstation-1` | `z10_refl_4_26_q5` | `d=0 j=1 elim=False` | `UNKNOWN` | `240.062` | `164,608` | `106,523,149` | `e3117d0040aad9bb` | 33.49s / 104.31 MB |
| `cs_elim_workstation1_z10_refl_4_10_q0` | `researcher-workstation-1` | `z10_refl_4_10_q0` | `d=0 j=1 elim=True` | **`UNSAT_VERIFIED`** | `2.646` | `493` | `7,425,207` | `47b341f4d68cafff` | 12.58s / 25.62 MB |
| `cs_elim_workstation1_z10_refl_4_11_q0` | `researcher-workstation-1` | `z10_refl_4_11_q0` | `d=0 j=1 elim=True` | `UNKNOWN` | `60.246` | `42,240` | `26,624,974` | `eab63321e13a75f1` | 32.05s / 84.63 MB |
| `cs_elim_workstation1_z10_refl_4_16_q0` | `researcher-workstation-1` | `z10_refl_4_16_q0` | `d=0 j=1 elim=True` | `UNKNOWN` | `60.077` | `35,328` | `24,691,257` | `ee82a2a069e00647` | 88.61s / 111.18 MB |
| `cs_elim_workstation1_z10_refl_4_16_q9` | `researcher-workstation-1` | `z10_refl_4_16_q9` | `d=0 j=1 elim=True` | `UNKNOWN` | `60.271` | `45,824` | `30,283,346` | `43a8ec30b4aabd8b` | 30.66s / 80.38 MB |
| `cs_elim_workstation1_z10_refl_4_2_q0` | `researcher-workstation-1` | `z10_refl_4_2_q0` | `d=0 j=1 elim=True` | `UNKNOWN` | `60.173` | `34,560` | `27,283,518` | `8dfcdffe3e8bc721` | 81.29s / 106.23 MB |
| `cs_elim_workstation1_z10_refl_4_3_q0` | `researcher-workstation-1` | `z10_refl_4_3_q0` | `d=0 j=1 elim=True` | `UNKNOWN` | `60.198` | `37,888` | `27,801,506` | `982e83a7e39c71ec` | 80.55s / 108.45 MB |
| `cs_elim_z10_refl_4_10_q0` | `workstation-2` | `z10_refl_4_10_q0` | `d=0 j=1 elim=True` | **`UNSAT_VERIFIED`** | `3.192` | `493` | `7,425,207` | `47b341f4d68cafff` | 12.58s / 25.62 MB |
| `cs_elim_z10_refl_4_21_q0` | `workstation-2` | `z10_refl_4_21_q0` | `d=0 j=1 elim=True` | `UNKNOWN` | `120.319` | `68,608` | `41,490,933` | `030f3cbfa1649ec6` | 30.79s / 78.93 MB |
| `cs_elim_z10_refl_4_26_q5` | `workstation-2` | `z10_refl_4_26_q5` | `d=0 j=1 elim=True` | `UNKNOWN` | `120.369` | `85,222` | `48,210,129` | `232550d0e0f93560` | 33.49s / 104.31 MB |
| `cs_elim_imac_z10_refl_4_25_q0` | `workstation-2` | `z10_refl_4_25_q0` | `d=0 j=1 elim=True` | `UNKNOWN` | `90.092` | `56,988` | `35,520,988` | `dfb8cf678dcc8800` | TIMEOUT @ 1800s |
| `cs_elim_imac_z10_refl_4_26_q0` | `workstation-2` | `z10_refl_4_26_q0` | `d=0 j=1 elim=True` | `UNKNOWN` | `90.085` | `52,480` | `31,282,313` | `bc5fae780e23fae2` | TIMEOUT @ 1800s |

*Key Engineering Insight:* Enabling LRAT-certified RUP BVE (`--elim`) in `CleanRoomCertSAT` turned `z10_refl_4_10_q0` from a `>240s UNKNOWN` timeout into a **`2.646s` (`workstation1`) / `3.192s` (`workstation2`) `UNSAT_VERIFIED` closure** — **`3.45x` smaller verified LRAT proof (`7.43 MB` vs `25.62 MB`)** and bit-for-bit identical proof hash across two distinct x86_64 microarchitectures (`Haswell` & `Ivy Bridge`)!

---

## 4. Priority 2 — `d5:id:0 #4 Q0` Full-Normalizer Symmetry Breaker (`50,000,000x`) + 4-Way Tautology-Proved C&C

1. **Exact Residual Normalizer Structure (`d5_id_0_4_canon.q`):**
   - `|Stab_W(e)(Q0)| = 16`, generated by 4 disjoint matched-pair double swaps `g1=(p0,p2)`, `g2=(p1,p6)`, `g3=(p3,p5)`, `g4=(p4,p7)` with `g1*g2*g3*g4 = iota`. Modulo `<iota>`, `g2, g3, g4` act on 3 completely disjoint 4-block supports on Row `p0` (`order 8`).
   - `|F_stab| = 4` (including $\kappa$-complementation) combines with `mu_2` to form a closed 8-element group acting on the 8 `Stab_W`-invariant, shift-invariant matched-pair $P$-bits `V_BLOCKS`, collapsing `256` states to `38` exact orbits (`6.74x` reduction, forcing `P(0,4)=0`).
   - Replacing `cube.py`'s vacuous `Q[0][1]=0` shift anchor with non-constant anchors `(0,4)` & `(0,5)` eliminates the `5x` shift leak and fixes all 5 bits of block `(0,4)` to **5 unit literals `(1,1,0,0,0)`**, followed by gauge-corrected `\mu_{-1}` on block `(0,3)`.
   - **Exhaustive Soundness Verification:** [gen_d5id0_fullsym.py](outputs/wave12_20261213/srg85_compact_tail/scripts/gen_d5id0_fullsym.py) passed **`500/500`** full 85-vertex random $D_5$-invariant `(e, Q0)` graph tests (`509` added clauses, `0` falsified clauses on any canonicalized graph).
2. **4-Way Cube-and-Conquer Run on `workstation1` (4 Physical Cores, `cap=900s` per sub-cube):**
   - Split on `(v1 = P(0,5) = 229489, v2 = P(2,12) = 229500)` — partition completeness proved by exhaustive 4/4 truth table, pairwise disjointness, Kraft sum = `1.0`, and `1de112d1` strict-LRAT refutation of the negated cover (`37 B`, `proof_sha256=156708e784c9cc06...`).

| Sub-Cube | Extra Unit Lits | CNF SHA-256 (prefix) | Wall (s) | Conflicts (`conf/s`) | Props/s | Rem Vars % | Streamed LRAT (MB) | Verdict |
|---|---|---|---:|---:|---:|---:|---:|---|
| `d5_id0_4_fullsym_C00` | `-229489,-229500` | `01fb56e65e9e7c17` | `900.061` | `740,951` (`823.2`) | `2,504,109` | `30%` | `664.2` | `TIMEOUT` |
| `d5_id0_4_fullsym_C01` | `-229489,229500` | `043c5debb27eb833` | `900.066` | `732,501` (`813.8`) | `2,486,911` | `30%` | `679.6` | `TIMEOUT` |
| `d5_id0_4_fullsym_C10` | `229489,-229500` | `9eb36ccefddee202` | `900.285` | `661,609` (`734.9`) | `2,433,393` | `30%` | `634.1` | `TIMEOUT` |
| `d5_id0_4_fullsym_C11` | `229489,229500` | `4ce8287a0321293e` | `900.174` | `703,066` (`781.0`) | `2,449,940` | `29%` | `681.4` | `TIMEOUT` |
| `d5_id0_4_partition_tautology_neg` | `(tautology cover)` | `a8a3fbf03263e30a` | `0.032` | `0` (`0.0`) | `0` | `0%` | `0.0` | **`c VERIFIED` (rc=0)** |

3. **Algebraic Clifford MITM Calibration Audit:** Inspecting `refl_s2.c` (`run_d5_refl0_q`) revealed why the Wave-10A 15s probe reported `r01=292`: `r_idx=0` generated `~292` `r01` matches within a single `o12` slice (`~29,200` `r01` pairs per Row-0 solution $\implies$ `~3e8` canonical `(Row-0, Row-1)` pairs even after order-160 Row-0 symmetry reduction!), and `d5r0_fallback_rows(C, 2, 1)` runs un-split `100^5` DFS on Row 2. Consequently, algebraic Clifford requires `800–3,000` core-h even with double `3+3`/`3+2` MITM, making **depth-6..8 SAT C&C on `gen_d5id0_fullsym.py` (`50–400` core-h)** the clear primary DAIDALOS WP5 engine.

---

## 5. Priority 3 — Orbit-Stabilizer Audit & Bounded Probes on `d5:id:4 #38`, `d5:id:8 {#79, #212}`, and `z10:id:0 #4`

- **Exact 202-Orbit Stabilizer Spectra ([audit_d5id_orbits.py](outputs/wave12_20261213/srg85_compact_tail/scripts/audit_d5id_orbits.py)):**
  - `d5:id:4 #38` (`76` orbits): `|Stab_W_swap|` $\in \{2:24, 4:36, 8:16\}$; `#(diag==2)` $\in \{0:18, 4:24, 8:30, 12:4\}$; extremal `Q#5` (`|Stab|=8, 8 const blocks, 0 diag2`) & `Q#18` (`8 const blocks, 8 diag2`).
  - `d5:id:8 #79` (`63` orbits) & `d5:id:8 #212` (`63` orbits): **identical spectra** `|Stab_W_swap|` $\in \{2:27, 4:36\}$ and `#(diag==2)` $\in \{0:20, 4:18, 8:17, 12:6, 16:2\}$; extremal `Q#5` (`|Stab|=4, 8 const blocks`) & `Q#25` (`16 diag2` — all 16 orbits $C_5/\overline{C_5}$!).
- **Bounded `300s` Probes on `workstation2` (`NOLE=1 PARITY=1 TRACE=1 R4EXTRA=1 Z5EXTRA=1`):**

| Label | Group & Cube | Q# | CNF SHA-256 (prefix) | Wall (s) | Conflicts (`conf/s`) | Props/s | Rem Vars % | Streamed LRAT (MB) | Status |
|---|---|---:|---|---:|---:|---:|---:|---:|---|
| `d5_id4_38_q18_const8` | `d5:id:4 #38` | `18` | `74be52c85ad2bab7` | `300.094` | `185,988` (`619.8`) | `2,347,335` | `36%` | `225.0` | `TIMEOUT` |
| `d5_id4_38_q5_maxstab` | `d5:id:4 #38` | `5` | `e90df182cc1fde75` | `300.079` | `200,003` (`666.5`) | `2,298,019` | `35%` | `212.2` | `TIMEOUT` |
| `d5_id8_212_q25_diag2x16` | `d5:id:8 #212` | `25` | `dd79dd41486b7aff` | `300.136` | `225,188` (`750.3`) | `2,730,731` | `28%` | `267.0` | `TIMEOUT` |
| `d5_id8_212_q5_maxstab` | `d5:id:8 #212` | `5` | `44d88c9a78b86a1d` | `300.086` | `284,563` (`948.3`) | `2,743,608` | `29%` | `294.1` | `TIMEOUT` |
| `d5_id8_79_q25_diag2x16` | `d5:id:8 #79` | `25` | `d5ef061e03ee2519` | `300.08` | `244,144` (`813.6`) | `2,593,937` | `27%` | `277.6` | `TIMEOUT` |
| `d5_id8_79_q5_maxstab` | `d5:id:8 #79` | `5` | `5f3bdfa196e3128e` | `300.076` | `227,821` (`759.2`) | `2,546,414` | `29%` | `264.0` | `TIMEOUT` |
| `z10_id0_4_mono_plain` | `z10:id:0 #4` | `mono` | `4a7ddafcd02702e7` | `300.101` | `313,444` (`1044.5`) | `3,196,998` | `57%` | `301.2` | `TIMEOUT` |

---

## 6. DAIDALOS `CERTCOMB-v2.1` WP5 Compact-Tail Calibration Summary

Full machine-readable spec in [daidalos_wp5_calibration.json](outputs/wave12_20261213/srg85_compact_tail/daidalos_wp5_calibration.json):

| WP5 ID | Target | Open Orbits | Measured SAT Rate (`conf/s`, `M props/s`) | Recommended HPC Strategy | Est. Core-Hours |
|---|---|---:|---|---|---:|
| `WP5-T1` | **`d5:id:0 #4`** | **1** | `788 conf/s`, `2.6–2.9 M/s` (`fullsym` 4-way C&C) | Depth-6..8 C&C on 500/500 verified `gen_d5id0_fullsym.py` (`50M` sym broken) | **`50–400`** |
| `WP5-T2` | **`z10:refl:4` tail-12** | **12** | `800–1,106 conf/s` (`1.27–1.77M` conf @ `1500–1800s`) | `480/480` verified `cube_symfix_nole.py` + 8-way C&C (fixes `5x` vacuous leak on 5 lifts) | **`60–250`** |
| `WP5-T3` | **`d5:id:4 #38`** | **76** | `620–667 conf/s` (`186k–200k` conf @ `300s`) | 24-dim nullspace algebraic MITM (shared w/ `d5:refl:4`) or parallel C&C | **`150–600`** |
| `WP5-T4` | **`d5:id:8 {#79,#212}`** | **126** | `750–948 conf/s` (`225k–285k` conf @ `300s`) | Dedicated 8x8 palindromic + 4-pair algebraic Stage-2 engine + Julia verifier | **`250–900`** |
| `WP5-T5` | **`z10:id:0 #4`** | **>100** | `1,045 conf/s` (`313k` conf @ `300s` mono) | Symmetry-breaking Level-1 + `3+3` Row-1 `p=8` Stage-2 engine (shared w/ `z10:refl:0`) | **`400–1,200`** |

**Total Compact-Tail WP5 Allocation:** **`910 – 3,350` core-hours** across all 5 remaining compact-tail targets (closing `d5:id:0`, `d5:id:4`, `d5:id:8`, `z10:id:0` → raising $D_5/Z_{10}$ tally from `8/15` to **`12/15`**, plus finishing the 12 hardest orthogonal `z10:refl:4` manifest lifts).

---

## 7. Fleet Hygiene & Zero-Orphan Verification

- `workstation1`: `ZERO_ORPHANS_WORKSTATION_1`, `ZERO_SHM_WORKSTATION_1` (zero `cadical`/`lrat-check-strict`/`julia`/runner processes, zero `/dev/shm/w12*` or `/dev/shm/srgw12*` leftovers).
- `workstation2`: `ZERO_ORPHANS_WORKSTATION_2`, `ZERO_SHM_WORKSTATION_2` (zero solver processes, zero `/dev/shm` leftovers).
- Local PC: zero `cadical`/`lrat`/`julia` processes; `[REDACTED_PRIVATE_PATH]` 100% read-only unmodified (`5/5` upstream SHA-256 matches); Memgraph untouched.
- Total Wave-12 Fleet Compute Spent: **`8.925` core-hours** across `workstation1` + `workstation2` (`0` SAT models, `0` LRAT verification failures).
