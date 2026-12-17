# NTUA Certified Mathematical Breakthroughs Archive (`v2.1`, December 2026)

[![Zenodo v1.7 Live DOI](https://img.shields.io/badge/Zenodo%20v1.7%20DOI-10.5281%2Fzenodo.25316224-007ec6.svg)](https://doi.org/10.5281/zenodo.25316224)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20Closures%20%2B%20ns1690781%20Exact%20WR-success.svg)](miplib2017_zib_package/)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-199%20modules%20%C2%B7%2050%2F50%20PRs%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-74%2F74%20Across%2062%20Constants%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Refereed Papers](https://img.shields.io/badge/Refereed%20PDFs-10%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Priority GitHub Release (`v2.1`):** **NEW MIPLIB 2017 `open-v31` `ns1690781` Exact-Rational Dual Lower Bound World Record (`-512749152876815431 / 549755813888000 ≈ -932.6852757600417`, `0.31995%` gap, `16/16` shards > LLM4MIP `-932.721305`) & `1,403 / 1,404` `viprchk` Certification (ALL `5/5` archived `.vipr.gz` certificates bundled live `< 50 MiB`, Referee #26 `SOUND_VERIFIED`, `41/41` hostile probes + `6/6` regression probes rejected; global optimality honestly open)** + **Historic `50 / 50` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs Milestone** ([`#304537`](https://github.com/lefttosolve2/open-math-agents/pull/304537) .. [`#310229`](https://github.com/lefttosolve2/open-math-agents/pull/310229), `Open (50) / Closed (0)`, `0` duplicates, `0` failures) + queued PR #6 (`oeis-a362006.R1.H1`) + **`199` kernel-verified zero-`sorry` Lean `4.33.1` modules (`138,098` lines · `4,381` proved declarations)** + **`74 / 74` dual-certified `teorth/optimizationproblems` World Records across `62` distinct constants (`12` held on BOTH sides!)** + **5 certified MIPLIB 2017 `open-v31` closures** + Black-Hole Memgraph Waves 18H–18K receipts (`1,231,535` V / `2,909,908` E / `625` sources / `61` indexes) under Zenodo Concept DOI [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(builds atop LIVE GitHub `v2.0` [`bc4bc257`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/releases/tag/v2.0) [Referee #25 Pass 2 `8/8 ACCEPT`, CI GREEN] & LIVE Zenodo `v1.7` [`https://doi.org/10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224))*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(supersedes `v1.0` `10.5281/zenodo.25161967`, `v1.1` `10.5281/zenodo.25199634`, `v1.2` `10.5281/zenodo.25275957`, `v1.3` `10.5281/zenodo.25302519`, `v1.4` `10.5281/zenodo.25310143`, & LIVE `v1.7` `10.5281/zenodo.25316224`)*  
**Release Date:** December 18, 2026

---

> **Proprietary Solver Exclusion Notice (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **ZERO proprietary solver or database source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every single mathematical breakthrough, MIPLIB 2017 closure, exact `ns1690781` certificate, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/VIPR/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python exact VIPR 1.0, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, SymPy exact `Poly.gcd`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-Base zero-import Julia `Int128`/`BigInt`/MPFR, WolframScript 15.0), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v2.1`)

| Pillar | Certified Result (`v2.1`, December 18, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **MIPLIB 2017 `open-v31` Closures & NEW `ns1690781` Exact-Rational Dual Bound WR** | **NEW `v2.1` (`ZIB v1.4`): `ns1690781` Exact-Rational Dual Lower Bound WR** $d^*_{\text{exact}} = -\frac{512749152876815431}{549755813888000} \approx -932.6852757600417$ (`0.31995%` exact gap, beating COPT 10h by `+89.995`, prior exact by `+2.695`, and LLM4MIP Oct 2026 float SOTA `-932.721305` by `+0.036029` across all `16/16` `Box (15,10,3)` shards, with `S14`/`S15` exact `INFEASIBLE` in `SCIP 10.0.3 Exact`; global optimality strictly open) + **`1,403/1,404` opening boxes machine-checked** (`1,402` exact LP/Farkas + `Box (16,10,3)` `16/16` unpresolved ZIB C++ `viprchk rc==0`: `128,136` nodes, `8,133,272` derivations, `99.383 GB`, plus **ALL `5/5` archived `.vipr.gz` certificates bundled live here** `< 50 MiB` & live pure-Python verified across `9,139/9,139` derivations; companion email-sized `zib_miplib2017_submission_v1_4_2026_12_18.zip` `13.463 MiB`, SHA-256 `bb387cdd...`). **PLUS 5 certified global optimality closures:** **`genus-sym-g62-2` (`OPT = -38`)** and **`neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`)** remain **100% globally uncontested** across `open-v31`, Anthropic (`0/6` overlap), LLM4MIP, Gurobi 14 LLM, and `AgenticGlobalizer` (`arXiv:2612.25630`); **`xmas10 = -497` & `xmas10-2 = -497`** predate `arXiv:2612.25630` via Zenodo `v1.0`–`v1.2`; **`graph40-20-1rand = -15`** provides an independent zero-trust double-engine machine-checked strict-RUP LRAT UNSAT proof (`3,047` steps / `330,440 B`). | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6, 8, #9A, #10A, & **NEW Referee #26** (`8/8` checks PASS, **`41/41` hostile probes rejected** + `6/6` `ADV-01..ADV-05` regression probes rejected under `python3 -B -O`; `34/34` MIPLIB `.py` verifiers have `0` AST `assert`s) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **Lean 4.33.1 Formal Mathematics & `50 / 50` LIVE CI-GREEN `lefttosolve` PRs** | **`199` kernel-verified modules** (`138,098` lines · `4,381` proved declarations · `1,626` `#print axioms`), adding **NEW Batch 11 `#195`–`#199`** (`22_wave18_lefttosolve_batch11/`, `+4,273` L, `+129` decls: `mo-437309`, `oeis-a321217`, `oeis-a143586`, `oeis-a124168`, `oeis-a358315`) + **HISTORIC `50 / 50` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs Milestone** (`#304537`..`#310229`: Batches 1–10 `#304537..#309137` + Batch 11 `#310087`, `#310089`, `#310152`, `#310223`, `#310229`; `Open (50) / Closed (0)`, `0` duplicates, `0` failures) + queued PR #6 (`oeis-a362006.R1.H1.lean`) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (`1,626/1,626` `#print axioms` + all `45/45` Batch 3–11 `main` theorems strictly within `{propext, Classical.choice, Quot.sound}`); `-D maxHeartbeats=200000` & `#oma_guard` verified; CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **`teorth/optimizationproblems` World Records** | **`74 / 74` dual-certified live world-record bounds across `62` distinct constants (`12` held on BOTH sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — including Wave-18L Hunter Iota `WR #71`–`WR #74`: **100% unconditional `WR #71` `C_7b` UB** ($\mu(\Gamma(1/4)) \le 391,008,035,231,152,448,001$, `-42.18%` cut vs `[Du2026-7b]`), **100% unconditional `WR #72` `C_102c` UB** (`<= 974381575659/10^12`, `39/39` exact `LDL^T`), **100% unconditional `WR #73` `C_33a` LB** (`>= 1073741822/3004733081`, beats live `main` & PR `#1075` by `+5.297e-9`), and **Conditional `WR #74` `C_84a` LB** (`>= 262012009/250000000 = 1.048048036`, **conditional on `[SDP2026-84a-2]*` ERH-port `dedekindZeta_criticalLine` — `"unconditional": false` / `*` explicitly disclosed**) | **`100% SOUND_VERIFIED`** across **18 Independent `teorth` Hostile Referee Suites (`27` passes, `0` retracted)**; Referee #24 Pass 1–2 (manifest `a6b7b527`) blocked **`288/288` cumulative adversarial rejections (`142/142` custom hostile probe runs + `146/146` built-in NCs)**, `52/52` NIST SHA-256 vectors, `0` `BigFloat`, `0` `assert`s (`90/90` hardened `.py`) | [`teorth_world_records/`](teorth_world_records/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts & HPC Proposal** | **10 refereed academic papers** (incl. **Paper 9 `v2.1`** [`46` pp., `640f94541e30a258...`], **Paper 10 `v2.0`** [`33` pp., `5ca3b51230bd2dbd...`], **Paper 8 `v1.2`** [`32` pp.] — *kept untouched for fast priority GitHub release `v2.1`*) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF + `papers_README.md` + independent referee receipts | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)**; `0` LaTeX warnings/overfulls (`383` total pages across 13 workspace PDFs) | [`papers/`](papers/) |
| **Black-Hole Memgraph Receipts, Errata & Integrity** | Full `SHA256SUMS.txt` (`1393` entries across `1394` tracked files; MIPLIB `SHA256SUMS.txt` `369` entries; max `21.62 MiB < 50 MiB`), `CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`, Referee #9A..#24 & **NEW Referee #26** reports & receipts, `lefttosolve_submissions/` (ALL `50` LIVE PRs + PR #6 + Batch 1–11 reports), `blackhole_memgraph_waves18h_to_18k/`, and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML/log files (`42` whitelisted `.jl` verifiers, `124` hardened Python `-O` verifiers) and all `11` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. NEW `v2.1`: Verify MIPLIB 2017 `ns1690781` Exact-Rational Dual Bound WR & `1,403/1,404` `viprchk` Certification

Download official `ns1690781.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:

```bash
python3 -B -O miplib2017_zib_package/ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
  --raw-mps ns1690781.mps.gz \
  --run-sub-verifiers \
  --require-world-record \
  --check-manifest
```

*(Full instructions for `ns1690781` and all 5 certified MIPLIB closures — `genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre`, `graph40-20-1rand` — are in [`miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md`](miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md) and [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md). The full `50.28 MiB` `ns169_1404_lp_duals.json.gz` archive [SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`] is archived on Zenodo Concept DOI `https://doi.org/10.5281/zenodo.25161966` so every file in this GitHub repository stays strictly `< 50 MiB`.)*

### 2. NEW `v2.1`: Verify Any of the `199` Lean 4.33.1 Proof Modules (`138,098` Lines · `50 / 50` LIVE CI-Green PRs)

```bash
lake env lean lean4_modules/22_wave18_lefttosolve_batch11/Mo437309LegendreSymbolRunsReduction.lean
lake env lean lean4_modules/22_wave18_lefttosolve_batch11/OeisA321217GenocchiIrregularPrimesReduction.lean
lake env lean lean4_modules/22_wave18_lefttosolve_batch11/OeisA143586KolakoskiFanRatioReduction.lean
lake env lean lean4_modules/22_wave18_lefttosolve_batch11/OeisA124168NStepFibonacciIntersectionsReduction.lean
lake env lean lean4_modules/22_wave18_lefttosolve_batch11/OeisA358315MirimanoffS3OrbitsReduction.lean
```

*(Complete `199`-module & `50/50`-PR manifest: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_1.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_1.md).)*

### 3. Verify Wave-18L Hunter Iota World Records (`WR #71` – `WR #74`: `C_7b`, `C_102c`, `C_33a`, `C_84a`)

```bash
cd teorth_world_records/wave18_hunter_iota_4wr_sound_verified
python3 -B -O c7b_ub/verify_c7b_ub_independent.py     c7b_ub/c7b_ub_cert.json     # Gamma(1/4) (17 NCs, unconditional)
python3 -B -O c102c_ub/verify_c102c_ub_independent.py c102c_ub/c102c_ub_cert.json # 3D Dodecahedron (17 NCs, unconditional)
python3 -B -O c33a_lb/verify_c33a_lb_independent.py   c33a_lb/c33a_lb_cert.json   # Binary Ihara A(2) (17 NCs, unconditional)
python3 -B -O c84a_lb/verify_c84a_lb_independent.py   c84a_lb/c84a_lb_cert.json   # Planar Unit Distances (22 NCs, cond. ERH-port *)
```

*(Full `74/74` `teorth` guide including `[SDP2026-84a-2]*` ERH-port disclosure on `C_84a`: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_74_WORLD_RECORDS_v2_0.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_74_WORLD_RECORDS_v2_0.md).)*

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/*.pdf`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
