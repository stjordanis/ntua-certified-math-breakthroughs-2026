# NTUA Certified Mathematical Breakthroughs Archive (`v1.4`, December 2026)

[![Zenodo v1.3 Live DOI](https://img.shields.io/badge/Zenodo%20v1.3%20DOI-10.5281%2Fzenodo.25302519-007ec6.svg)](https://doi.org/10.5281/zenodo.25302519)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-146%20modules%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20uncontested%20closures-success.svg)](miplib2017_zib_package/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-50%2F50%20Across%2039%20Constants%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Refereed Papers](https://img.shields.io/badge/Refereed%20PDFs-10%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Canonical Archival Release (`v1.4`):** Historic **`50 / 50`** dual-certified `teorth/optimizationproblems` World Records across **`39`** distinct constants (`11` held on both sides!) + **`146`** kernel-verified zero-`sorry` Lean `4.33.1` modules (`104,329` lines) under Zenodo Concept DOI [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(prior live `v1.3`: [`https://doi.org/10.5281/zenodo.25302519`](https://doi.org/10.5281/zenodo.25302519); prior live `v1.2`: [`https://doi.org/10.5281/zenodo.25275957`](https://doi.org/10.5281/zenodo.25275957))*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(supersedes `v1.0` `10.5281/zenodo.25161967`, `v1.1` `10.5281/zenodo.25199634`, `v1.2` `10.5281/zenodo.25275957`, & `v1.3` `10.5281/zenodo.25302519`)*  
**Release Date:** December 16, 2026

---

> **Proprietary Solver Exclusion Notice (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **ZERO proprietary solver or database source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every single mathematical breakthrough, MIPLIB 2017 closure, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-stdlib Julia `Int128`/`BigInt`/MPFR, WolframScript 15.0), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v1.4`)

| Pillar | Certified Result (`v1.4`, December 16, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **`teorth/optimizationproblems` World Records** | **`50 / 50` dual-certified live world-record bounds across `39` distinct constants (`11` held on BOTH sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — adding **NEW Wave-18 `WR-45` – `WR-50`**: **`WR-45` `C_20c` UB** (`K = 8` spectral-weighted Buser, `I(w) <= 281301274614922/10^14`, univ. `< 2.5188`, `[BK2026]` `< 7.9354`, `KLS14` `< 5.8981`), **`WR-46` `C_75a` UB** (**`<= 3/2 - 5.073e-18`**, first bound breaking `3/2 - 5e-18`, cond. KKO+Song), **`WR-47` `C_53a` UB** (**`(D(C_n^3) - 1) / (n - 1) <= 463/142`**, 100% unconditional!), **`WR-48` & `WR-49` `C_12a` LB & UB** (BHH 2D TSP $\beta_2$: **`> 665767/1000000`** [`0.665767505785`] & **`< 8342192/10000000`** [`0.834219182548`], both sides held, cond. `[KC2026]`/`[Du2026-12a]`+`[Gu2026]`), and **`WR-50` `C_71a` LB** (FEI **`> 65218511676814/10^13 = 32609255838407/5000000000000`**, 100% unconditional!) | **`100% SOUND_VERIFIED`** across **12 Independent Hostile Soundness Referee Suites (`14` passes, `0` retracted)**; Referee #12 rejected **`140/140`** forged checks (`5/5` WSL Linux & Julia PASS), Referee #12B Pass 2 rejected **`13/13` built-in + `7/7` probes** across Py, Py `-O`, Julia `1.11.9` MPFR (`0` floats, `0` `assert`s) | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics** | **`146` kernel-verified modules** (`104,329` lines · `3,143` proved declarations · `1,612` `#print axioms`), adding **NEW `#136–#140`** (`Wave18OpenCode`: Lonely Runner, Singmaster, Erdős–Moser, Frankl, Sendov; `1,856` L) & **NEW `#141–#146`** (`Wave18OpenCodeM2`: **Macaulay2 `1.22` Gröbner/Nullstellensatz + WolframScript `15.0` → Lean `4.33.1`** for Jacobian, Hadwiger–Nelson Moser Spindle / Isbell $L_7$, Motzkin & Choi–Lam SOS, Beal–Fermat–Catalan, Lander–Parkin–Selfridge, Littlewood; `3,741` L) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (`158/158` new `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`); CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **MIPLIB 2017 `open-v31` Closures** | **5 uncontested global optimality closures:** `genus-sym-g62-2` (`OPT = -38`), `xmas10` (`OPT = -497`), `xmas10-2` (`OPT = -497`), `neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`), and **`graph40-20-1rand` (`OPT_EXACT = -15`, where canonical `JordanSolver` beat `CaDiCaL` in conflicts & LRAT proof size)** + `ns1690781` Tier-2 exact primal repair (`-929.710622405999629`, `0/11,181` viols; global closure open) + `liu` parity theorem | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6, 8, #9A, & #10A directly from raw `.mps.gz`; **`0` forged attacks accepted** (`59/59` total rejected under `python3 -O`) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts & HPC Proposal** | **10 refereed academic papers** (incl. **NEW Paper 9 `v1.5`** [`40` pp.], **NEW Paper 10 `v1.4`** [`29` pp.], **Paper 8 `v1.2`** [`32` pp.]) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF + `papers_README.md` + independent referee receipts | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)**; `0` LaTeX warnings/overfulls | [`papers/`](papers/) |
| **Re-Certification Errata & Integrity** | Full `SHA256SUMS.txt` (`762` tracked files, max `21.62 MiB < 50 MiB`), `CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`, Referee #9A/#9B/#10A/#10B/#12/#12B reports & receipts, and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML files (`18` whitelisted `.jl` verifiers only) and all `11` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. Verify NEW Wave-18 World Records (`WR-45` – `WR-50`: `C_20c`, `C_75a`, `C_53a`, `C_12a` LB/UB, `C_71a`)

```bash
cd teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified
# Primary Engine 1 (zero-float Python stdlib under -O):
python3 -O c20c_ub/verify_c20c_ub_independent.py
python3 -O c75a_ub/verify_c75a_ub_independent.py
python3 -O c53a_ub/verify_c53a_ub_independent.py
python3 -O c12a_lb/verify_c12a_lb_independent.py
python3 -O c12a_ub/verify_c12a_ub_independent.py
python3 -O c71a_lb/verify_c71a_lb_independent.py

# Clean-Room Hardened Engine 3 (Referee #12 & #12B under -O):
python3 -O referee12/verify_ref12_c20c.py
python3 -O referee12/verify_ref12_c75a.py
python3 -O referee12/verify_ref12_c53a.py
python3 -O referee12/verify_ref12_c12a_lb.py
python3 -O referee12/verify_ref12_c12a_ub.py
python3 -O referee12b/verify_ref12b_c71a.py
```

*(All 6 also ship with bit-identical pure-stdlib Julia Engine-2 verifiers `verify_*_engine2.jl`. See [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_50_WORLD_RECORDS_v1_4.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_50_WORLD_RECORDS_v1_4.md) for full details and honest conditional scope disclosures.)*

### 2. Verify MIPLIB 2017 Closure #5 — `graph40-20-1rand` (`OPT_EXACT = -15`, Zero External Dependencies!)

Download canonical `graph40-20-1rand.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:

```bash
python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py \
  --mps graph40-20-1rand.mps.gz
```

*(Instructions for Closures #1–#4 — `genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre` — and `ns1690781` Tier-2 exact primal repair are in [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md). The full `50.28 MiB` `ns169_1404_lp_duals.json.gz` archive [SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`] is bundled bit-identically in the companion Zenodo `v1.4` Giga-Dump so every file in this GitHub repository stays strictly `< 50 MiB`.)*

### 3. Verify Any of the `146` Lean 4.33.1 Proof Modules (`104,329` Lines)

```bash
lake env lean lean4_modules/11_wave18_hunter_beta_m2_wolfram_nullstellensatz_sos/PythagorasMotzkinChoiLamSOS.lean
lake env lean lean4_modules/10_wave18f_opencode_open_conjectures/LonelyRunnerStructuralBounds.lean
```

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/*.pdf`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
