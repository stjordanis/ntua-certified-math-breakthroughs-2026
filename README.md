# NTUA Certified Mathematical Breakthroughs Archive (`v1.8`, December 2026)

[![Zenodo v1.7 Live DOI](https://img.shields.io/badge/Zenodo%20v1.7%20DOI-10.5281%2Fzenodo.25316224-007ec6.svg)](https://doi.org/10.5281/zenodo.25316224)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-174%20modules%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20certified%20closures-success.svg)](miplib2017_zib_package/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-66%2F66%20Across%2054%20Constants%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Refereed Papers](https://img.shields.io/badge/Refereed%20PDFs-10%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Canonical Archival Release (`v1.8`):** Historic **`66 / 66`** dual-certified `teorth/optimizationproblems` World Records across **`54`** distinct constants (**`12`** held on BOTH sides!) + **`174`** kernel-verified zero-`sorry` Lean `4.33.1` modules (`118,249` lines · `3,663` proved declarations) + **ALL `25 / 25` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** ([`#304537`](https://github.com/lefttosolve2/open-math-agents/pull/304537) .. [`#307444`](https://github.com/lefttosolve2/open-math-agents/pull/307444)) + queued PR #6 (`oeis-a362006.R1.H1`) under Zenodo Concept DOI [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(builds atop LIVE GitHub `v1.7` [`dcd78e74`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/releases/tag/v1.7) & LIVE Zenodo `v1.7` [`https://doi.org/10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224))*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(supersedes `v1.0` `10.5281/zenodo.25161967`, `v1.1` `10.5281/zenodo.25199634`, `v1.2` `10.5281/zenodo.25275957`, `v1.3` `10.5281/zenodo.25302519`, `v1.4` `10.5281/zenodo.25310143`, & LIVE `v1.7` `10.5281/zenodo.25316224`)*  
**Release Date:** December 17, 2026

---

> **Proprietary Solver Exclusion Notice (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **ZERO proprietary solver or database source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every single mathematical breakthrough, MIPLIB 2017 closure, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, SymPy exact `Poly.gcd`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-stdlib Julia `Int128`/`BigInt`/MPFR, WolframScript 15.0), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v1.8`)

| Pillar | Certified Result (`v1.8`, December 17, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **`teorth/optimizationproblems` World Records** | **`66 / 66` dual-certified live world-record bounds across `54` distinct constants (`12` held on BOTH sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — adding **NEW Wave-18J Hunter Eta `WR-63` – `WR-66`**: **`WR-63` `C_68a` LB** (Korenblum **`>= 5275503/10^7 = 0.5275503`**, **`+59×`** `[Tir2026-68a]` gain, cond. `[Wik2026b]`, `10,418` Rolle blocks), **`WR-64` `C_22a` UB** (Tight Knot **`<= 8568889/10^6 = 8.568889`** [`8.5688888344`], beats `[Gu2026]` `8.568893*`, **100% unconditional!**), **`WR-65` `C_89a` UB** (Ramsey Multiplicity $K_4$ **`<= 30138829/10^9 = 0.030138829`** [`0.0301388289534792`], beats `[Du2026-89a]` `0.030138830*`, **100% unconditional, MIT `SK2026` base!**), and **`WR-66` `C_81a` UB** (Brun's Constant $B_2$ **`<= 1038049/500000 = 2.076098`** [`2.07609677056389`], beats `[Tir2026-81a]` `2.076299*`, cond. ERH `[OAI26e]` + Chaffin/`[PT2018]`) | **`100% SOUND_VERIFIED`** across **16 Independent Hostile Soundness Referee Suites (`23` passes, `0` retracted)**; Referee #20 Pass 1–2 (`391bd046`) closed all `4` blocking verifier defects + Julia `\uXXXX` escape polish while proving all `4/4` raw cert JSONs `100%` immutable & sound via Clean-Room E3 (`mpmath.iv`, SymPy + Clenshaw–Curtis, uncompressed `7,680 x 7,680` trace + 16-prime CRT DFT), blocking **`47/47` hostile probes** (`94` runs) + **`110/110` built-in NCs** (`55/55` Py + `55/55` Jl, `0` `BigFloat`, `0` `assert`s) | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics & `lefttosolve` PRs** | **`174` kernel-verified modules** (`118,249` lines · `3,663` proved declarations · `1,626` `#print axioms`), adding **NEW Batches 4–6 `#160`–`#174`** (`15_wave18_lefttosolve_batch4/`, `16_wave18_lefttosolve_batch5/`, `17_wave18_lefttosolve_batch6/`, `+10,101` L, `+344` decls) + **ALL `25/25` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** (`#304537`, `#305030`, `#305035`, `#305040`, `#305048`, `#305765`, `#305767`, `#305770`, `#305775`, `#305780`, `#306399`, `#306403`, `#306416`, `#306421`, `#306423`, `#306835`, `#306841`, `#306846`, `#306850`, `#306856` [`7a5983e5`], `#307418`, `#307423`, `#307430`, `#307437`, `#307444`) + queued PR #6 (`oeis-a362006.R1.H1.lean`) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (`1,626/1,626` `#print axioms` + all `20/20` Batch 3–6 `main` theorems strictly within `{propext, Classical.choice, Quot.sound}`); CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **MIPLIB 2017 `open-v31` Closures & Honest Priority** | **5 certified global optimality closures:** **`genus-sym-g62-2` (`OPT = -38`)** and **`neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`)** remain **100% globally uncontested** across `open-v31`, Anthropic (`0/6` overlap with Nov 9 `anth61` / `@claudeai` X thread where proofs were "checked only by separate Claude agents so far"), LLM4MIP, Gurobi 14 LLM, and `AgenticGlobalizer` (Dekker–Lam–Le Bodic–Stuckey–Zhong, `arXiv:2612.25630`, `2026-12-15 23:37 UTC`); **`xmas10 = -497` & `xmas10-2 = -497`** predate `arXiv:2612.25630` via Zenodo `v1.0`–`v1.2` (`10.5281/zenodo.25161967`–`25275957`, Dec 12–15); **`graph40-20-1rand = -15`** provides an independent zero-trust double-engine machine-checked `lrat-check-strict` UNSAT proof (`3,047` pure-RUP `JordanSolver` steps / `330,440 B` raw LRAT beating `CaDiCaL`, `3,626`-var / `29,571`-clause CNF) vs `AgenticGlobalizer`'s uncertified `1.5 s` CP-SAT run. Plus **`ns1690781`** Tier-2 exact progress: `1,403/1,404` opening boxes ZIB `viprchk`-certified + `JordanSolver` 22-engine exotic metaheuristics kitchen-sink campaign (`>2.80M` LP evals, honest null result reinforcing `sol6`, 2 exact Tier-2 sub-MIP local optimality proofs, exact ramping dual bottlenecks `G1_DN(T2->T3)` & `G1_DN(T4->T5)`) + `liu` parity theorem | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6, 8, #9A, & #10A directly from raw `.mps.gz`; **`0` forged attacks accepted** (`59/59` total rejected under `python3 -O`) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts & HPC Proposal** | **10 refereed academic papers** (incl. **NEW Paper 9 `v1.9`** [`44` pp., `bafc11cb...`], **NEW Paper 10 `v1.8`** [`32` pp., `51f07511...`], **Paper 8 `v1.2`** [`32` pp.]) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF + `papers_README.md` + independent referee receipts (`1,230,614`-node / `2,907,086`-edge Black-Hole Math Graph across `538` sources) | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)**; `0` LaTeX warnings/overfulls (`380` total pages across 13 workspace PDFs) | [`papers/`](papers/) |
| **Re-Certification Errata & Integrity** | Full `SHA256SUMS.txt` (`957` entries across `958` tracked files, max `21.62 MiB < 50 MiB`), `CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`, Referee #9A/#9B/#10A/#10B/#12/#12B/#14/#16/#18/#20 (Pass 1 & 2) reports & receipts, `lefttosolve_submissions/` (all `25` LIVE PRs + PR #6 + Batch 1–6 reports), and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML files (`34` whitelisted `.jl` verifiers, `78` hardened `.py` verifiers) and all `11` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. Verify NEW Wave-18J Hunter Eta World Records (`WR-63` – `WR-66`: `C_68a`, `C_22a`, `C_89a`, `C_81a`)

```bash
cd teorth_world_records/wave18_hunter_eta_4wr_sound_verified
# Primary Engine 1 (zero-float pure-stdlib Python under -O):
python3 -O c81a_ub/verify_c81a_ub_independent.py  # Brun's B_2 (15 built-in NCs)
python3 -O c68a_lb/verify_c68a_lb_independent.py  # Korenblum (10,418 Rolle blocks + 14 built-in NCs)
python3 -O c89a_ub/verify_c89a_ub_independent.py  # Ramsey K_4 (100% exact integer + 13 built-in NCs)
python3 -O c22a_ub/verify_c22a_ub_independent.py  # Tight Knot (100% unconditional + 13 built-in NCs)

# Clean-Room Hardened Engine 3 (Referee #20 under -O; c68a/c81a mpmath, c22a sympy+mpmath, c89a numpy):
python3 -O referee20/cleanroom_e3_c81a.py
python3 -O referee20/cleanroom_e3_c68a.py
python3 -O referee20/cleanroom_e3_c89a.py
python3 -O referee20/cleanroom_e3_c22a.py
```

*(All 4 also ship with zero-`BigFloat` pure-stdlib Julia `1.12.7` Engine-2 verifiers `verify_*_engine2.jl`. See [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_66_WORLD_RECORDS_v1_8.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_66_WORLD_RECORDS_v1_8.md) for full details and honest scope disclosures. Prior `WR-59`–`WR-62` verifiers remain under [`teorth_world_records/wave18_hunter_zeta_4wr_sound_verified/`](teorth_world_records/wave18_hunter_zeta_4wr_sound_verified/), `WR-55`–`WR-58` under [`teorth_world_records/wave18_hunter_epsilon_4wr_sound_verified/`](teorth_world_records/wave18_hunter_epsilon_4wr_sound_verified/), `WR-51`–`WR-54` under [`teorth_world_records/wave18_hunter_delta_4wr_sound_verified/`](teorth_world_records/wave18_hunter_delta_4wr_sound_verified/), and `WR-45`–`WR-50` under [`teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/`](teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/).)*

### 2. Verify MIPLIB 2017 Closure #5 — `graph40-20-1rand` (`OPT_EXACT = -15`, Zero External Dependencies!)

Download canonical `graph40-20-1rand.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:

```bash
python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py \
  --mps graph40-20-1rand.mps.gz
```

*(Instructions for Closures #1–#4 — `genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre` — and `ns1690781` Tier-2 exact primal repair are in [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md). The full `50.28 MiB` `ns169_1404_lp_duals.json.gz` archive [SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`] is bundled bit-identically in the companion Zenodo `v1.8` Giga-Dump so every file in this GitHub repository stays strictly `< 50 MiB`.)*

### 3. Verify Any of the `174` Lean 4.33.1 Proof Modules (`118,249` Lines)

```bash
lake env lean lean4_modules/15_wave18_lefttosolve_batch4/OeisA386482EkgEvenDensityReduction.lean
lake env lean lean4_modules/16_wave18_lefttosolve_batch5/Arxiv210305659EinsteinMinVolReduction.lean
lake env lean lean4_modules/17_wave18_lefttosolve_batch6/OeisA224416CatalanPolyGaloisReduction.lean
```

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/*.pdf`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
