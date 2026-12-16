# NTUA Certified Mathematical Breakthroughs Archive (`v1.3`, December 2026)

[![Zenodo v1.2 Live DOI](https://img.shields.io/badge/Zenodo%20v1.2%20DOI-10.5281%2Fzenodo.25275957-007ec6.svg)](https://doi.org/10.5281/zenodo.25275957)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-135%20modules%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20uncontested%20closures-success.svg)](miplib2017_zib_package/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-44%2F44%20%2B%20C__1a%E2%89%A51.403%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Refereed Papers](https://img.shields.io/badge/Refereed%20PDFs-10%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Canonical Archival Release (`v1.3`):** `v1.3` priority timestamp live on GitHub (Zenodo `v1.3` deposit pending mint under Concept DOI [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966); prior live `v1.2`: [`https://doi.org/10.5281/zenodo.25275957`](https://doi.org/10.5281/zenodo.25275957))  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(supersedes `v1.0` `10.5281/zenodo.25161967`, `v1.1` `10.5281/zenodo.25199634`, & `v1.2` `10.5281/zenodo.25275957`)*  
**Release Date:** December 16, 2026

---

> **Proprietary Solver Exclusion Notice (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **ZERO proprietary solver or database source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every single mathematical breakthrough, MIPLIB 2017 closure, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-stdlib Julia `Int128`/`BigInt`, WolframScript 15.0), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v1.3`)

| Pillar | Certified Result (`v1.3`, December 16, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **MIPLIB 2017 `open-v31` Closures** | **5 uncontested global optimality closures:** `genus-sym-g62-2` (`OPT = -38`), `xmas10` (`OPT = -497`), `xmas10-2` (`OPT = -497`), `neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`), and **NEW #5 `graph40-20-1rand` (`OPT_EXACT = -15`, where canonical `JordanSolver` beat `CaDiCaL` in conflicts & LRAT proof size)** + `ns1690781` Tier-2 exact primal repair (`-929.710622405999629`, `0/11,181` viols; global closure open) + `liu` parity theorem | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6, 8, #9A, & #10A directly from raw `.mps.gz`; **`0` forged attacks accepted** (Referee #8: `13/13`, #9A: `28/28`, #10A: `12/12` `graph40` + `6/6` `ns1690781` under `python3 -O`) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`teorth/optimizationproblems` World Records** | **`44 / 44` live world-record bounds across `34` constants** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — adding Wave-18 Breaker J: **`C_103a`** Heilbronn LB (`>= 1/5558`, beating `[Gup26H] 1/5618*`, lattice-transfer scope disclosed), **`C_97a`** UB (`< 851051119654438985519329/10^24`, beating `[Abd2026c]`, both sides held), **`C_30a`** Stanley–Wilf `Av(1324)` UB (`< 40384/3125 = 12.922880`) & LB (`>= 26817/2500 = 10.726800`, both beating `[Kaw2026-30a]`, both sides held), **`C_15b`** LB (`> 233262811691165649905762705511/(5*10^29)`, beating `[Du2026-15b]`, cond. `[OAI2026]` Lemma 12.1), and **`C_31a`** Binary Chvátal–Sankoff $\gamma_2$ UB (`< 82196291938169199/10^17`, beating `[Gu2026]`, cond. `[Tom2026]`/`[Gu2026]`) | **`100% SOUND_VERIFIED`** across **10 Independent Hostile Soundness Referee Suites (`12` passes, `0` retracted)**; Referee #10B rejected **`42 / 42` forged attacks** (`0` floats, `0` `assert`s, `6/6` cross-OS bit-identical) | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics** | **`135` kernel-verified modules** (`98,732` lines · `2,945` proved declarations · `1,454` `#print axioms`), adding Wave-18 Miner K `#126–#135` (`Erdős #302` 4 verbatim `FormalConjectures` `sorry`s, Lenz `Erdős #1085`, `PPR-31/34/39/36` [Chvátal shifted core noting Chang–Liu–Liu Nov 2026], Thirios Part III, Chebyshev primes, Chevalley–Warning/EGZ, Schur/Sidon) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (strictly within `{propext, Classical.choice, Quot.sound}`); CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts & HPC Proposal** | **10 refereed academic papers** (incl. upgraded **Paper 8 `v1.2`**, **Paper 9 `v1.4`**, **Paper 10 `v1.3`**) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF + `papers_README.md` + independent referee receipts | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)** | [`papers/`](papers/) |
| **Re-Certification Errata & Integrity** | Full `SHA256SUMS.txt` (`696` tracked files, max `21.62 MiB < 50 MiB`), **`CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`**, Referee #9A/#9B/#10A/#10B reports, and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML files and all `11` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. Verify NEW MIPLIB 2017 Closure #5 — `graph40-20-1rand` (`OPT_EXACT = -15`, Zero External Dependencies!)

Download canonical `graph40-20-1rand.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:

```bash
python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py \
  --mps graph40-20-1rand.mps.gz
```

*(Instructions for Closures #1–#4 — `genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre` — and `ns1690781` Tier-2 exact primal repair are in [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md). The full `50.28 MiB` `ns169_1404_lp_duals.json.gz` archive [SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`] is bundled bit-identically in the companion Zenodo `v1.3` Giga-Dump so every file in this GitHub repository stays strictly `< 50 MiB`.)*

### 2. Verify NEW Wave-18 Breaker J World Records (`C_103a`, `C_97a`, `C_30a` UB/LB, `C_15b`, `C_31a`)

```bash
cd teorth_world_records/wave18_breaker_j_6wr_sound_verified
python3 -O c103a_lb/verify_c103a_lb_independent.py c103a_lb/design_186pos_H185.json
python3 -O c97a_ub/verify_c97a_ub_independent.py c97a_ub/c97a_ub_D294_cert.json
python3 -O c30a_ub/verify_c30a_ub_independent.py c30a_ub/c30a_ub_cert.json
python3 -O c30a_lb/verify_c30a_lb_independent.py c30a_lb/c30a_lb_cert.json
python3 -O c15b_lb/verify_c15b_lb_independent.py c15b_lb/c15b_lb_cert.json
python3 -O c31a_ub/verify_c31a_ub_independent.py c31a_ub/c31a_ub_cert.json
```

### 3. Verify Any of the `135` Lean 4.33.1 Proof Modules

```bash
lake env lean lean4_modules/09_wave18_miner_k_erdos_ppr_ant_combinatorics/Erdos302UnitFractionTriplesClosure.lean
```

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/*.pdf`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
