# NTUA Certified Mathematical Breakthroughs Archive (`v1.5`, December 2026)

[![Zenodo v1.4 Live DOI](https://img.shields.io/badge/Zenodo%20v1.4%20DOI-10.5281%2Fzenodo.25310143-007ec6.svg)](https://doi.org/10.5281/zenodo.25310143)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-153%20modules%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20uncontested%20closures-success.svg)](miplib2017_zib_package/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-54%2F54%20Across%2043%20Constants%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Refereed Papers](https://img.shields.io/badge/Refereed%20PDFs-10%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Canonical Archival Release (`v1.5`):** Historic **`54 / 54`** dual-certified `teorth/optimizationproblems` World Records across **`43`** distinct constants (`11` held on both sides!) + **`153`** kernel-verified zero-`sorry` Lean `4.33.1` modules (`105,679` lines) + live CI-green PR [`lefttosolve2/open-math-agents#304537`](https://github.com/lefttosolve2/open-math-agents/pull/304537) (`oeis-a362006.R1`) under Zenodo Concept DOI [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(prior LIVE `v1.4`: [`https://doi.org/10.5281/zenodo.25310143`](https://doi.org/10.5281/zenodo.25310143); prior LIVE `v1.3`: [`https://doi.org/10.5281/zenodo.25302519`](https://doi.org/10.5281/zenodo.25302519))*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(supersedes `v1.0` `10.5281/zenodo.25161967`, `v1.1` `10.5281/zenodo.25199634`, `v1.2` `10.5281/zenodo.25275957`, `v1.3` `10.5281/zenodo.25302519`, & `v1.4` `10.5281/zenodo.25310143`)*  
**Release Date:** December 17, 2026

---

> **Proprietary Solver Exclusion Notice (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **ZERO proprietary solver or database source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every single mathematical breakthrough, MIPLIB 2017 closure, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-stdlib Julia `Int128`/`BigInt`/MPFR, WolframScript 15.0), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v1.5`)

| Pillar | Certified Result (`v1.5`, December 17, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **`teorth/optimizationproblems` World Records** | **`54 / 54` dual-certified live world-record bounds across `43` distinct constants (`11` held on BOTH sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — adding **NEW Wave-18 Hunter Delta `WR-51` – `WR-54`**: **`WR-51` `C_96a` UB** (Caccetta–Häggkvist **`< 33839/100000 = 0.338390`**, exact root `0.338389976883`, `43/43` PD, `0/6,583` `F`/`F'` viols, `242/242` CKLS AM–GM cones, `3/3` graphons, cond. `[CKLS2015]`+`[Xia2026b]`), **`WR-52` `C_17a` UB** (Diagonal Ramsey $\limsup R(k)^{1/k}$ **`< 3421997331/1000000000 = 3.421997331 < 3.422`**, breaking `3.422`!, `30` intervals / `961` rows / `302,933` steps / `865,237` `L(t)` args, cond. `[CFW2026]`+`[Gu2026]`), **`WR-53` `C_57b` LB** (Landau's constant **`>= 209/400 = 0.5225`**, Deg-6 Lemma 1 ceiling `M_K=35, r=93/100, K=8649/1400000`, `6` slabs, `4,142` nodes / `2,074` leaves, cond. `[Gu2026]`/`[Kaw2026-57b]`), and **`WR-54` `C_47a` LB** (Centered 2D square Hardy–Littlewood maximal constant **`> 17074484668471/10000000000000 = 1.7074484668471`**, **`5.3×`** jump pruning `130` atoms to `4,552` atoms + `27,740` witnesses, X==Y integer sweep, **100% unconditional!**) | **`100% SOUND_VERIFIED`** across **13 Independent Hostile Soundness Referee Suites (`16` passes, `0` retracted)**; Referee #14 Pass 1 caught & closed `6` blocking verifier defects / `4` live forged exploits (`5/5` raw cert/basis JSONs immutable), Pass 2 rejected **`12/12` adversarial probes (`24/24` engine runs)** + `160/160` 400b/700b MPFR stress tests + `41/41` Py E1 & `27/27` Jl E2 NCs (`0` floats, `0` `assert`s) | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics** | **`153` kernel-verified modules** (`105,679` lines · `3,218` proved declarations · `1,625` `#print axioms`), adding **NEW `#147–#153`** (`12_wave18_lefttosolve_7modules/`, `1,350` L, `75` decls, `13` `#print axioms`: `mo-103196`, `mo-238012`, `mo-112419`, `oeis-a362006.R1`, `oeis-a398229`, `oeis-a397445`, `Arxiv.2607.05739` [`14.69%` density]) + live CI-GREEN PR **`lefttosolve2/open-math-agents#304537`** (`oeis-a362006.R1`, SHA-256 `26044b06...`) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (`13/13` new `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`); CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **MIPLIB 2017 `open-v31` Closures** | **5 uncontested global optimality closures:** `genus-sym-g62-2` (`OPT = -38`), `xmas10` (`OPT = -497`), `xmas10-2` (`OPT = -497`), `neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`), and **`graph40-20-1rand` (`OPT_EXACT = -15`, where canonical `JordanSolver` beat `CaDiCaL` in conflicts & LRAT proof size)** + `ns1690781` Tier-2 exact primal repair (`-929.710622405999629`, `0/11,181` viols; global closure open) + `liu` parity theorem | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6, 8, #9A, & #10A directly from raw `.mps.gz`; **`0` forged attacks accepted** (`59/59` total rejected under `python3 -O`) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts & HPC Proposal** | **10 refereed academic papers** (incl. **NEW Paper 9 `v1.6`** [`41` pp.], **NEW Paper 10 `v1.5`** [`30` pp.], **Paper 8 `v1.2`** [`32` pp.]) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF + `papers_README.md` + independent referee receipts | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)**; `0` LaTeX warnings/overfulls | [`papers/`](papers/) |
| **Re-Certification Errata & Integrity** | Full `SHA256SUMS.txt` (`804` tracked files, max `21.62 MiB < 50 MiB`), `CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`, Referee #9A/#9B/#10A/#10B/#12/#12B/#14 reports & receipts, `lefttosolve_pr_304537/`, and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML files (`22` whitelisted `.jl` verifiers only) and all `11` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. Verify NEW Wave-18 Hunter Delta World Records (`WR-51` – `WR-54`: `C_96a`, `C_17a`, `C_57b`, `C_47a`)

```bash
cd teorth_world_records/wave18_hunter_delta_4wr_sound_verified
# Primary Engine 1 (zero-float Python stdlib under -O):
python3 -O c47a_lb/verify_c47a_lb_independent.py    # ~12 s (100% unconditional, X==Y sweep)
python3 -O c96a_ub/verify_c96a_ub_independent.py    # ~65-130 s (6,583 F_6 + 43 PD + 10 NCs)
python3 -O c17a_ub/verify_c17a_ub_independent.py    # ~6-12 min (961 rows + 865k L(t))
python3 -O c57b_lb/verify_c57b_lb_independent.py    # ~8-10 min (4,142 nodes + 10 NCs)

# Clean-Room Hardened Engine 3 (Referee #14 under -O):
python3 -O referee14/verify_ref14_c47a.py
python3 -O referee14/verify_ref14_c96a.py
python3 -O referee14/verify_ref14_c17a.py
python3 -O referee14/verify_ref14_c57b.py
```

*(All 4 also ship with bit-identical pure-stdlib Julia Engine-2 verifiers `verify_*_engine2.jl`. See [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_54_WORLD_RECORDS_v1_5.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_54_WORLD_RECORDS_v1_5.md) for full details and honest conditional scope disclosures. Prior `WR-45` – `WR-50` verifiers remain under [`teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/`](teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/).)*

### 2. Verify MIPLIB 2017 Closure #5 — `graph40-20-1rand` (`OPT_EXACT = -15`, Zero External Dependencies!)

Download canonical `graph40-20-1rand.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:

```bash
python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py \
  --mps graph40-20-1rand.mps.gz
```

*(Instructions for Closures #1–#4 — `genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre` — and `ns1690781` Tier-2 exact primal repair are in [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md). The full `50.28 MiB` `ns169_1404_lp_duals.json.gz` archive [SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`] is bundled bit-identically in the companion Zenodo `v1.5` Giga-Dump so every file in this GitHub repository stays strictly `< 50 MiB`.)*

### 3. Verify Any of the `153` Lean 4.33.1 Proof Modules (`105,679` Lines)

```bash
lake env lean lean4_modules/12_wave18_lefttosolve_7modules/OeisA362006TaylorFloorReduction.lean
lake env lean lean4_modules/12_wave18_lefttosolve_7modules/Arxiv260705739TanArctanSumAlgebra.lean
```

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/*.pdf`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
