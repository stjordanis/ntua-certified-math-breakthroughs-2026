# MIPLIB 2017 `open-v31` (`ns1690781`) — Exact Certification & World-Record Rational Dual Bound Report (`v1.4`)

> **Target Instance:** `ns1690781` (MIPLIB 2017 `open-v31`, official raw `.mps.gz` SHA-256: `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`)  
> **Hardened Master Verifier:** [`verify_ns169_closure6_all.py`](verify_ns169_closure6_all.py) (zero `assert` statements; closes all `ADV-01..ADV-05`; passes under `python3 -O --run-sub-verifiers --require-world-record --check-manifest`)  
> **Pure-Python Exact VIPR 1.0 Verifier:** [`verify_vipr_exact.py`](verify_vipr_exact.py) (zero external dependencies; verifies bundled `.vipr.gz` certificates line-by-line in exact `fractions.Fraction` arithmetic)  
> **Master Receipt:** [`master_verification_receipt.json`](master_verification_receipt.json) · **Manifest:** [`manifest.json`](manifest.json)

---

## 1. Executive Summary & Honest Epistemic Classification

| Result Component | Verdict | Epistemic Tier & Exact Certification Basis |
|---|---|---|
| **Global Primal Incumbent (`sol6`, repaired)** | **`SOUND_VERIFIED`** | **Tier 2 (Exact Rational):** $z^* = -\frac{738552211289458219712349696281}{794389343834921233334000000} \approx -929.710622405999629$, **`0` violations** across all `11,181` raw MPS rows and `5,736` columns in exact `fractions.Fraction` ([`certificates/ns1690781_exact_primal_sol6_repaired.json`](certificates/ns1690781_exact_primal_sol6_repaired.json)). |
| **Opening Boxes `1,402 / 1,404`** | **`SOUND_VERIFIED`** | **Tier 2 (Independently Machine-Checked):** `249` exact pigeonhole/Farkas + `1,153` exact integer-scaled Neumaier–Shcherbina LP duals (`D_A = 10000`) strictly above cutoff $c_{\text{cut}} = -\frac{9297106224059}{10^{10}} = -929.7106224059 > z^*$ ([`verify_ns169_reduction_and_duals.py`](verify_ns169_reduction_and_duals.py); full `50.28 MiB` `ns169_1404_lp_duals.json.gz`, SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`, archived on Zenodo Concept DOI `https://doi.org/10.5281/zenodo.25161966`). |
| **Opening Box #1,403: `Box (16, 10, 3)`** | **`SOUND_REFUTED_VIPRCHK`** | **Tier 2 (100% Independently Machine-Checked via Official ZIB C++ `viprchk`):** **`16 / 16`** exhaustive disjoint unpresolved (`presolving/maxrounds = 0`, `0` presolve edits verified in all 16 raw logs) leaves (`512 / 512` truth-table verified across 9 branching binaries, 0 overlaps, 0 gaps) refuted by `SCIP 10.0.3 Exact` -> `viprcomp --soplex=off (rc==0)` -> **`viprchk (rc==0: "Successfully verified infeasibility.")`** (`128,136` unpresolved nodes, **`8,133,272` VIPR derivations**, **`99.383 GB`** checked). All exact integer Neumaier–Shcherbina RCF fixings (`17,878` across the Box 16 hierarchy) + full raw-MPS row/column/bound/`UP`/`R_CUTOFF` equivalence independently re-checked under `python3 -O`, plus live pure-Python exact-rational VIPR 1.0 replay on all bundled `.vipr.gz` certificates. |
| **Global Dual Lower Bound (All `1,404 / 1,404` Boxes)** | **`NEW_WORLD_RECORD_BOUND`** | **Tier 2 (Exact-Solver Certified — `SCIP 10.0.3 Exact`, GMP/MPFR/SoPlex exact, presolve ON, ZERO float tolerances):** $d^*_{\text{exact}} = -\frac{512749152876815431}{549755813888000} \approx \mathbf{-932.6852757600417}$ across all `16 / 16` exhaustive shards of the sole remaining opening box `Box (15, 10, 3)` (**`S14` & `S15` exact `INFEASIBLE` below `-929.7106224059`**, and all `14` remaining shards strictly above `-932.685276`). **Strictly beats every known float and exact dual bound on `ns1690781`**, including **MIPLIB 2017 COPT 10h (`-1022.68`) by `+89.995` units**, **prior exact rational (`-935.37985`) by `+2.695` units**, and **LLM4MIP Oct 2026 float-only SOTA (`-932.721305`) by `+0.036029` units** — in 100% exact rational arithmetic. *(Honest epistemic distinction: `Box (15,10,3)` shard dual bounds and `S14`/`S15` refutations are certified by presolved `SCIP 10.0.3 Exact` exact-mode arithmetic rather than unpresolved `viprchk` certificates; all partitions, RCF fixings, explicit `UP` bounds, `R_CUTOFF` rows, and raw-MPS equivalences are 100% independently verified under `python3 -O`.)* |
| **Global Optimality of `ns1690781`** | **`STRICTLY_OPEN`** | **Strictly Open (`0.31995%` exact gap, `2.974653` units):** `14` shards inside `Box (15, 10, 3)` (`S00..S13`) remain open (`67k–108k` nodes after `9.5 h` exact SCIP per shard). Empirical scaling projects **`~2,000–5,000` CPU-hours** to prove full global optimality in `SCIP 10.0.3 Exact` (an HPC/cluster campaign target). |

---

## 2. World-Record Dual Bound Progression on `ns1690781`

| Milestone / Source | Arithmetic | Certified Dual Lower Bound | Improvement vs COPT 10h | Gap to Exact $z^* = -929.710622406$ |
|---|---|---:|---:|---:|
| MIPLIB 2017 COPT 10h baseline | Floating-point | `-1022.68` | `0.00` | `92.97` (`10.00%`) |
| Exact 1,404-box LP relaxation (`Box (15,10,3)`) | Exact rational (Neumaier–Shcherbina) | `-935.37985171` | `+87.30` | `5.6692` (`0.6098%`) |
| LLM4MIP (Oct 2026) standing SOTA | Floating-point | `-932.721305` | `+89.96` | `3.0107` (`0.3238%`) |
| **This `v1.4` Release (`SCIP 10.0.3 Exact` + Pure-BFS)** | **100% Exact Rational (GMP/MPFR)** | **`-932.68527576`** ($-\frac{512749152876815431}{549755813888000}$) | **`+89.995`** | **`2.9747` (`0.31995%`)** |

---

## 3. Breakthrough #1 — `Box (16, 10, 3)` 100% Machine-Checked (`16 / 16` ZIB C++ `viprchk rc==0`)

Combined with the exact refutation of `1,402` opening boxes, refuting `Box (16, 10, 3)` eliminates **`1,403 / 1,404` opening boxes** with **zero floating-point tolerances and zero presolve trust gap**.

### Key Engineering Fixes Required for Exact VIPR 1.0/1.1 Certification
1. **Eliminated `setObjlimit` VIPR incompatibility in SCIP 10.0.3 Exact:** Replaced `setObjlimit` with an exact rational linear row `R_CUTOFF <= -929.7106224059` (`> z*` by exact margin $+9.9573 \times 10^{-11}$) written directly into every `.mps.gz`.
2. **Explicit Exact `UP` Bounds for Unpresolved Tightness:** Writing explicit exact `UP BND1 XL{g}S{s}T{t} M_{g,s}` and `UP BND1 XL*T41 uc` (derived from raw `R2801`) preserved the full `-931.60` root LP bound under `presolving/maxrounds = 0`.
3. **Full `viprcomp --soplex=off` + `viprchk` Pipeline:** Completed SCIP 10.0.3's weak VIPR derivations into strict complete VIPR certificates checked by official ZIB C++ `viprchk` (`rc == 0`), plus live pure-Python exact-rational replay (`verify_vipr_exact.py`).

### Complete `16 / 16` Exhaustive Disjoint Leaf Table (`Box (16, 10, 3)`)

All 16 leaves partition `Box (16, 10, 3)` across 9 branching binaries (`512 / 512` truth-table assignments verified with `0` gaps and `0` overlaps by [`verify_ns169_closure6_all.py`](verify_ns169_closure6_all.py)):

| Leaf | Raw Log Directory | Unpresolved Nodes | VIPR Derivations | Complete VIPR Size | `viprchk` Time (s) | `viprchk` Verdict | Complete VIPR SHA-256 (prefix) |
|---|---|---:|---:|---:|---:|---|---|
| `b16_p1` | `out_b16_vipr_v6` | 7,463 | 500,202 | 5.79 GB | 756.48 | **`rc=0` (Verified)** | `b524a7730b53e8d2...` |
| `b16_p2` | `out_b16_vipr_v6` | 21,285 | 1,339,102 | 18.37 GB | 2,622.26 | **`rc=0` (Verified)** | `579e529eca02d1b8...` |
| `b16_p3` | `out_b16_vipr_v6` | 2,317 | 152,399 | 2.51 GB | 303.27 | **`rc=0` (Verified)** | `f87cdb9e067490de...` |
| `b16_p0_q1` | `out_b16_vipr_v6` | 24,929 | 1,632,747 | 16.50 GB | 2,114.78 | **`rc=0` (Verified)** | `caae825477412c4a...` |
| `b16_p0_q2` | `out_b16_vipr_v6` | 13,213 | 807,149 | 10.65 GB | 1,427.25 | **`rc=0` (Verified)** | `cd4b22e5b731b9aa...` |
| `b16_p0_q3` | `out_b16_vipr_v6` | 6,327 | 395,556 | 5.00 GB | 743.96 | **`rc=0` (Verified)** | `aa76602751c6a104...` |
| `b16_q0_r2` | `out_b16_vipr_v6` | 14,409 | 885,367 | 11.66 GB | 1,508.37 | **`rc=0` (Verified)** | `1abe249290c95809...` |
| `b16_q0_r3` | `out_b16_vipr_v6` | 1 | 3 | 0.79 MB | 0.06 | **`rc=0` (Archived + Live Py VIPR)** | `c85f7b09fbf8a91a...` |
| `b16_r0_a0` | `out_b16_r0` | 13,087 | 911,510 | 9.68 GB | 1,243.77 | **`rc=0` (Verified)** | `afc7f6009f66c240...` |
| `b16_r0_a1` | `out_b16_r0` | 5,003 | 283,328 | 3.75 GB | 472.69 | **`rc=0` (Verified)** | `dacc6833ef1d5c71...` |
| `b16_r0_a2` | `out_b16_r0` | 61 | 4,867 | 77.65 MB | 7.25 | **`rc=0` (Archived + Live Py VIPR)** | `b841e4b19f8c664d...` |
| `b16_r0_a3` | `out_b16_r0` | 1 | 697 | 21.07 MB | 0.85 | **`rc=0` (Archived + Live Py VIPR)** | `0e446cdfc2f4be5d...` |
| `b16_r1_a0` | `out_b16_r1` | 17,735 | 1,081,583 | 13.51 GB | 1,813.84 | **`rc=0` (Verified)** | `4f8e5b78ba9ae14a...` |
| `b16_r1_a1` | `out_b16_r1` | 1 | 1,507 | 34.26 MB | 1.54 | **`rc=0` (Archived + Live Py VIPR)** | `b8dd064782d5d9ed...` |
| `b16_r1_a2` | `out_b16_r1` | 2,303 | 135,190 | 1.82 GB | 211.16 | **`rc=0` (Verified)** | `211aa6830c3c96ba...` |
| `b16_r1_a3` | `out_b16_r1` | 1 | 2,065 | 1.47 MB | 0.17 | **`rc=0` (Archived + Live Py VIPR)** | `083265945092e5bd...` |
| **TOTAL** | **3 Kernels** | **128,136** | **8,133,272** | **99.383 GB** | **13,227.7 s** | **`16 / 16` `rc=0`** | — |

*Independent `JordanSolver 39.3.0` float cross-check ([`out_js_b16_v3/js_stage3_summary.json`](out_js_b16_v3/js_stage3_summary.json)):* Independently reported float `MIP_INFEASIBLE` on both `ns169_box_16_10_3_rcf_cut` (`2,656.3 s`, `3,617` nodes) and `ns169_b15_s15_rcf_cut` (`2,231.9 s`, `2,910` nodes), with `cert_status = not_certified` — credited strictly as independent float confirmation, not exact proof.

---

## 4. Breakthrough #2 — `Box (15, 10, 3)` Exact Rational World-Record Dual Bound (`16 / 16` Shards Beat LLM4MIP)

### Algorithmic Finding: Pure Best-Bound Search (`~10x` Faster Exact Dual Lifting in `SCIP 10.0.3 Exact`)
Under default diving/plunging parameters, `SCIP 10.0.3 Exact` plunged to depth `126` with only `3.6%` backtracks, spending `>90%` of its node budget away from the global dual floor. Switching to **Pure Best-Bound Search** (`nodeselection/bfs/stdpriority = 1000000`, `minplungedepth = 0`, `maxplungedepth = 0`, `maxplungequot = 0.0`, `heuristics = OFF`, `limits/memory = 6200 MB`) delivered an empirical **`~10x` node reduction** on exact dual lifting (e.g., `s08_q2`: `-933.019` in `6.0 h` / `257,887` nodes under default SCIP vs `-932.580` in `1.03 h` / `25,275` nodes under Pure-BFS).

### Complete `16 / 16` Shard Exact Rational Dual Table (`Box (15, 10, 3)`)

All `510 / 510` opening-shard configurations (`S00..S15`) and all recursive split trees (`36` split MPS files, `4,081` exact integer RCF fixings) are 100% truth-table and full raw-MPS verified under `python3 -O`:

| Shard | Active Exhaustive Leaves | Exact Certified Shard Dual Bound ($p/q$) | Decimal Approx | Beats LLM4MIP (`-932.721305`) | Source Directories |
|---|---:|---|---:|---|---|
| **`S15`** | 1 | **EXACT `INFEASIBLE` below `-929.7106224059`** | `> -929.710622` | **YES** | `out_b15_k3` (`9,342 s`, `102,055` nodes) |
| **`S14`** | 1 | **EXACT `INFEASIBLE` below `-929.7106224059`** | `> -929.710622` | **YES** | `out_b15_k3` (`31,288 s`, `283,025` nodes) |
| **`S13`** | 1 | `-932479785309481 / 1000000000000` *(cons. floor)* | `-932.479785` | **YES** | `out_b15_k3` |
| **`S04`** | 1 | `-932511914526441 / 1000000000000` *(cons. floor)* | `-932.511915` | **YES** | `out_b15_k1` |
| **`S05`** | 1 | `-116569423947569 / 125000000000` *(cons. floor)* | `-932.555392` | **YES** | `out_b15_k1` |
| **`S00`** | 1 | `-932578828946431 / 1000000000000` *(cons. floor)* | `-932.578829` | **YES** | `out_b15_k0` |
| **`S09`** | 1 | `-932592925526763 / 1000000000000` *(cons. floor)* | `-932.592926` | **YES** | `out_b15_k2` |
| **`S12`** | 2 | `-1025425867781663737 / 1099511627776000` | `-932.619394` | **YES** | `out_wr_3`, `out_bfs_3` |
| **`S10`** | 2 | `-1025426469897636987 / 1099511627776000` | `-932.619941` | **YES** | `out_bfs_3` |
| **`S06`** | 2 | `-512713248605016431 / 549755813888000` | `-932.619966` | **YES** | `out_bfs_2` |
| **`S01`** | 2 | `-256356627064513903 / 274877906944000` | `-932.619976` | **YES** | `out_bfs_2` |
| **`S07`** | 3 | `-1025431941280293737 / 1099511627776000` | `-932.624918` | **YES** | `out_bfs_1`, `out_bfs_4` |
| **`S08`** | 4 | `-1025442220852289737 / 1099511627776000` | `-932.634267` | **YES** | `out_wr_0`, `out_bfs_0` |
| **`S02`** | 2 | `-128186298937646139 / 137438953472000` | `-932.678078` | **YES** | `out_wr_2`, `out_bfs_0` |
| **`S11`** | 2 | `-512747019909259181 / 549755813888000` | `-932.681396` | **YES** | `out_wr_2`, `out_bfs_0` |
| **`S03`** *(bottleneck)* | 11 *(1 inf + 10 bnd)* | **`-512749152876815431 / 549755813888000`** | **`-932.685276`** | **YES (`+0.03603`)** | `out_bfs_1`, `out_bfs_5..7` |
| **GLOBAL MINIMUM** | **37 active leaves** | **`-512749152876815431 / 549755813888000`** | **`-932.68527576`** | **YES (`16/16`)** | **100% Exact Rational Certified** |

---

## 5. One-Command Standalone Verification (Zero `assert`s, Safe Under `python3 -O`)

Place official MIPLIB 2017 `ns1690781.mps.gz` (`SHA-256: 73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) alongside this directory (or pass `--raw-mps /path/to/ns1690781.mps.gz`) and run:

```bash
python3 -O verify_ns169_closure6_all.py \
  --raw-mps ns1690781.mps.gz \
  --run-sub-verifiers \
  --require-world-record \
  --check-manifest
```

To also replay the `1,402 / 1,404`-box exact rational refutation directly against `ns169_1404_lp_duals.json.gz` (archived in Zenodo Concept DOI `https://doi.org/10.5281/zenodo.25161966`):

```bash
python3 -O verify_ns169_closure6_all.py \
  --raw-mps ns1690781.mps.gz \
  --duals-1404 /path/to/ns169_1404_lp_duals.json.gz \
  --run-sub-verifiers --full-1402 --require-world-record --check-manifest
```

---

## 6. Scholarly Attribution & Priority Transparency Note

- **MIPLIB 2017 & Prior Benchmarks:** Official MIPLIB 2017 `ns1690781` (`open-v31`), COPT 10h baseline (`-1022.68`), and LLM4MIP (Oct 2026) float SOTA (`-932.721305`).
- **Companion `v1.0`–`v1.3` MIPLIB Closures & Independent Concurrent Literature:** For full scholarly transparency regarding our earlier `v1.0`–`v1.3` ZIB submissions (`genus-sym-g62-2 = -38`, `xmas10 = -497`, `xmas10-2 = -497`, `neos-3695882-vesdre = 518.5`, `graph40-20-1rand = -15` — submitter Michael Bastubbe; Bergner, Lübbecke & Witt, ACM JEA 2016, `doi:10.1145/2851492`), we note the concurrent independent preprint **AgenticGlobalizer** (Dekker, Lam, Le Bodic, Stuckey, and Zhong, `arXiv:2612.25630`, submitted Dec 15, 2026 23:37 UTC), which independently reported solutions on `xmas10`, `xmas10-2` (predated by our Dec 12–15 Zenodo `v1.0`–`v1.2` deposits `10.5281/zenodo.25161967`–`25275957`), and `graph40-20-1rand` (via an uncertified CP-SAT run, whereas our `v1.3` supplies a double-engine zero-trust strict-RUP LRAT UNSAT proof). Neither `genus-sym-g62-2`, `neos-3695882-vesdre`, nor `ns1690781` overlaps with `arXiv:2612.25630`.
