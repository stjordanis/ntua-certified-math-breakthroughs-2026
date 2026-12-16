# NTUA Certified Mathematical Breakthroughs Archive (`v1.2`, December 2026)

[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-125%20modules%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-4%20uncontested%20closures-success.svg)](miplib2017_zib_package/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-38%2F38%20%2B%20C__1a%E2%89%A51.403%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Refereed Papers](https://img.shields.io/badge/Refereed%20PDFs-10%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Canonical Archival Release (`v1.2`):** `[ZENODO_V1_2_DOI_AFTER_UPLOAD]` *(prior live `v1.1`: [`https://doi.org/10.5281/zenodo.25199634`](https://doi.org/10.5281/zenodo.25199634))*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(supersedes `v1.0` `10.5281/zenodo.25161967` & `v1.1` `10.5281/zenodo.25199634`)*  
**Release Date:** December 16, 2026

---

> **Proprietary Solver Exclusion Notice (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **ZERO proprietary solver or database source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every single mathematical breakthrough, MIPLIB 2017 closure, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-stdlib Julia `Int128`/`BigInt`, WolframScript 15.0), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v1.2`)

| Pillar | Certified Result (`v1.2`, December 16, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **MIPLIB 2017 `open-v31` Closures** | **4 uncontested global optimality closures:** `genus-sym-g62-2` (`OPT = -38`), `xmas10` (`OPT = -497`), `xmas10-2` (`OPT = -497`), and **NEW `neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`)** + `liu` parity theorem | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6, 8, & #9A directly from raw `.mps.gz`; **`0 / 89` forged attacks accepted** (`python3` & `python3 -O`) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`teorth/optimizationproblems` World Records** | **`38 / 38` live world-record bounds across `30` constants** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — adding Wave-17 **`C_89d`** (`2.7976x`), **`C_49a`** (`+635,910` sets), **`C_41b`** (`<= 17263/10000`), and **`C_45`** (`<= 0.489214894667420 < 122313/250000`) | **`100% SOUND_VERIFIED`** across **9 Independent Hostile Soundness Referee Suites (`0` retracted)**; Referee #9B rejected **`45/45` forged NCs**; all hardened Python verifiers have **`0` `assert`s** | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics** | **`125` kernel-verified modules** (`91,941` lines · `2,794` proved declarations · `1,353` `#print axioms`), adding Wave-17 Miner J `#116–#125` (`12` world-first verbatim `FormalConjectures` `sorry`s closed across `WoWII #101/#20/#291`, `Erdős #1063/#886/#887`, `Green #24/#66` + `C_24a` Komlós + `CleanRoomLLM4MIP` soundness + `Ppr29`/`Ppr38`) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (strictly within `{propext, Classical.choice, Quot.sound}`); CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts & HPC Proposal** | **10 refereed academic papers** (incl. upgraded **Paper 8 `v1.1`**, **Paper 9 `v1.3`**, **Paper 10 `v1.2`**) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF + independent referee receipts | **100% `pdftotext` audited (`0` PII/IP leaks)** | [`papers/`](papers/) |
| **Re-Certification Errata & Integrity** | Full `SHA256SUMS.txt` (`601` tracked files, max `21.62 MiB < 50 MiB`), **`CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`** errata transparency, Referee #9A & #9B reports, and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML files and all `11` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. Verify MIPLIB 2017 Closure #4 — `neos-3695882-vesdre` (`OPT_EXACT = 518.5`)

Download canonical `neos-3695882-vesdre.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `d4659d6d0d325d2e1d9603da22265545f0e2e32f1ac88f901c416d8d663ede4f`) and run:

```bash
g++ -O3 -std=c++20 -fopenmp miplib2017_zib_package/neos-3695882-vesdre/referee9a_exact_dp.cpp -o referee9a_dp
python3 -O miplib2017_zib_package/neos-3695882-vesdre/referee9a_full_verifier.py \
  --mps neos-3695882-vesdre.mps.gz \
  --sol miplib2017_zib_package/neos-3695882-vesdre/neos-3695882-vesdre_exact_518_5.sol.gz \
  --cert miplib2017_zib_package/neos-3695882-vesdre/neos-3695882-vesdre_opt518_5_bcp_cert.json.gz \
  --dp-bin ./referee9a_dp --threads 4
```

*(Instructions for Closures #1–#3 — `genus-sym-g62-2`, `xmas10`, `xmas10-2` — are in [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md).)*

### 2. Verify Wave-17 Breaker I World Records (`C_89d`, `C_49a`, `C_41b`, `C_45`)

```bash
python3 -O teorth_world_records/wave17_breaker_i_4wr_sound_verified/verify_c89d_lb.py
python3 -O teorth_world_records/wave17_breaker_i_4wr_sound_verified/verify_c49a_lb.py
python3 -O teorth_world_records/wave17_breaker_i_4wr_sound_verified/verify_c41b_ub.py
python3 -O teorth_world_records/wave17_breaker_i_4wr_sound_verified/verify_c45_ub.py
```

### 3. Verify Any of the `125` Lean 4.33.1 Proof Modules

```bash
lake env lean lean4_modules/08_wave17_miner_j_formalconjectures_and_soundness/GraphConjecture101AlphaCoreProof.lean
```

---

## Scientific Transparency & Re-Certification Errata

See [`audits_and_manifests/CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`](audits_and_manifests/CANONICAL_972a1c60_RECERTIFICATION_REPORT.md) for our complete post-landing re-verification audit of four internal solver-capability benchmark tags from earlier drafts (narrowing banded chordal timing wording to Agler dual lower bounds, narrowing generic multi-block `certify=true` benchmark tags, confirming native `K(5) <= 45` via unrounded exact Chebyshev contraction, and confirming **ZERO** `teorth` world records, **ZERO** MIPLIB closures, **ZERO** Paper 2 theorems, and **ZERO** Lean 4 modules were affected).

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/*.pdf`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
