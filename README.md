# NTUA Certified Mathematical Breakthroughs Archive (`v1.6`, December 2026)

[![Zenodo v1.4 Live DOI](https://img.shields.io/badge/Zenodo%20v1.4%20DOI-10.5281%2Fzenodo.25310143-007ec6.svg)](https://doi.org/10.5281/zenodo.25310143)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-154%20modules%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20uncontested%20closures-success.svg)](miplib2017_zib_package/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-58%2F58%20Across%2047%20Constants%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Refereed Papers](https://img.shields.io/badge/Refereed%20PDFs-10%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Canonical Archival Release (`v1.6`):** Historic **`58 / 58`** dual-certified `teorth/optimizationproblems` World Records across **`47`** distinct constants (`11` held on both sides!) + **`154`** kernel-verified zero-`sorry` Lean `4.33.1` modules (`106,074` lines) + **ALL `5 / 5` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** ([`#304537`](https://github.com/lefttosolve2/open-math-agents/pull/304537), [`#305030`](https://github.com/lefttosolve2/open-math-agents/pull/305030), [`#305035`](https://github.com/lefttosolve2/open-math-agents/pull/305035), [`#305040`](https://github.com/lefttosolve2/open-math-agents/pull/305040), [`#305048`](https://github.com/lefttosolve2/open-math-agents/pull/305048)) + queued PR #6 (`oeis-a362006.R1.H1`) under Zenodo Concept DOI [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(builds atop LIVE GitHub `v1.5` [`50c48e11`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/releases/tag/v1.5) & LIVE Zenodo `v1.4` [`https://doi.org/10.5281/zenodo.25310143`](https://doi.org/10.5281/zenodo.25310143))*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(supersedes `v1.0` `10.5281/zenodo.25161967`, `v1.1` `10.5281/zenodo.25199634`, `v1.2` `10.5281/zenodo.25275957`, `v1.3` `10.5281/zenodo.25302519`, & `v1.4` `10.5281/zenodo.25310143`)*  
**Release Date:** December 17, 2026

---

> **Proprietary Solver Exclusion Notice (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **ZERO proprietary solver or database source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every single mathematical breakthrough, MIPLIB 2017 closure, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-stdlib Julia `Int128`/`BigInt`/MPFR, WolframScript 15.0), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v1.6`)

| Pillar | Certified Result (`v1.6`, December 17, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **`teorth/optimizationproblems` World Records** | **`58 / 58` dual-certified live world-record bounds across `47` distinct constants (`11` held on BOTH sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — adding **NEW Wave-18H Hunter Epsilon `WR-55` – `WR-58`** (`3` of `4` **100% unconditional!**): **`WR-55` `C_10b` UB** (Complex Grothendieck **`<= 14048973759/10^10 = 1.4048973759`**, **`7.6×`** larger gain than `[NW2026-10b]`, `14`-branch sub-convex Haagerup mixture, **100% unconditional!**), **`WR-56` `C_13b` UB** (Lebesgue Universal Covering **`< 844082253048/10^12 = 0.844082253048`**, exact `48×48` midpoint-tangent affine Chord Lemma, **100% unconditional!**), **`WR-57` `C_98a` LB** (No-Three-in-Line **`> 1568111390427/10^12 = 1.568111390427`**, two-patch sweep `292` exact boxes, cond. `[Pre2026a]` Thm 2 + pinned Kawane/Alswek123), and **`WR-58` `C_100a` UB** (Unit Equilateral Triangle Avoidance **`<= 546523451501/10^12 = 0.546523451501`**, **`4.92×`** larger gain than `[NW2026-100a]`, `132` triangles / `329` $E(2)$ transfers / `1,578` secants, **100% unconditional!**) | **`100% SOUND_VERIFIED`** across **14 Independent Hostile Soundness Referee Suites (`19` passes, `0` retracted)**; Referee #16 Pass 1–3 caught & closed **`11/11` verifier defects** (incl. Pass-2 `C100a-D3` Julia `Int64 -> BigInt` wraparound closure `f148ec42...`) across **`36` custom hostile probes** + **`73/73` built-in NCs** (`37/37` Py + `36/36` Jl) while keeping all `4/4` raw cert JSONs `100%` immutable (`0` floats, `0` `assert`s) | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics & `lefttosolve` PRs** | **`154` kernel-verified modules** (`106,074` lines · `3,240` proved declarations · `1,626` `#print axioms`), adding **NEW `#154`** (`13_wave18_lefttosolve_batch2/OeisA362006R1H1Proof.lean`, `395` L, `22` decls, `1` `#print axioms`, SHA-256 `ba92154e...`, all `100` finite cases $1 \le n \le 100$ up to $e^{100}$) + **ALL `5/5` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** (`#304537`, `#305030`, `#305035`, `#305040`, `#305048`) + queued PR #6 (`oeis-a362006.R1.H1.lean`, `288` L, `2261c2e5`) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (`1,626/1,626` `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`); CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **MIPLIB 2017 `open-v31` Closures** | **5 uncontested global optimality closures:** `genus-sym-g62-2` (`OPT = -38`), `xmas10` (`OPT = -497`), `xmas10-2` (`OPT = -497`), `neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`), and **`graph40-20-1rand` (`OPT_EXACT = -15`, where canonical `JordanSolver` beat `CaDiCaL` in conflicts & LRAT proof size)** + `ns1690781` Tier-2 exact primal repair (`-929.710622405999629`, `0/11,181` viols; global closure open) + `liu` parity theorem | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6, 8, #9A, & #10A directly from raw `.mps.gz`; **`0` forged attacks accepted** (`59/59` total rejected under `python3 -O`) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts & HPC Proposal** | **10 refereed academic papers** (incl. **NEW Paper 9 `v1.7`** [`42` pp., `1fe1697b...`], **NEW Paper 10 `v1.6`** [`30` pp., `d318fd61...`], **Paper 8 `v1.2`** [`32` pp.]) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF + `papers_README.md` + independent referee receipts | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)**; `0` LaTeX warnings/overfulls | [`papers/`](papers/) |
| **Re-Certification Errata & Integrity** | Full `SHA256SUMS.txt` (`843` tracked files, max `21.62 MiB < 50 MiB`), `CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`, Referee #9A/#9B/#10A/#10B/#12/#12B/#14/#16 reports & receipts, `lefttosolve_submissions/` (all 5 LIVE PRs + PR #6), and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML files (`26` whitelisted `.jl` verifiers, `62` hardened `.py` verifiers) and all `11` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. Verify NEW Wave-18H Hunter Epsilon World Records (`WR-55` – `WR-58`: `C_10b`, `C_13b`, `C_98a`, `C_100a`)

```bash
cd teorth_world_records/wave18_hunter_epsilon_4wr_sound_verified
# Primary Engine 1 (zero-float pure-stdlib Python under -O):
python3 -O c13b_ub/verify_c13b_ub_independent.py    # ~4 s (100% unconditional, 48x48 Chord Lemma)
python3 -O c100a_ub/verify_c100a_ub_independent.py  # ~35-45 s (100% unconditional, 132 tris + 1,578 secants)
python3 -O c10b_ub/verify_c10b_ub_independent.py    # ~50-70 s (100% unconditional, 14-branch Haagerup)
python3 -O c98a_lb/verify_c98a_lb_independent.py    # ~140-220 s (pinned SHA + 292 exact boxes)

# Clean-Room Hardened Engine 3 (Referee #16 under -O; requires mpmath):
python3 -O referee16/verify_ref16_c13b.py
python3 -O referee16/verify_ref16_c100a.py
python3 -O referee16/verify_ref16_c10b.py
python3 -O referee16/verify_ref16_c98a.py
```

*(All 4 also ship with bit-identical pure-stdlib Julia `1.11.9` Engine-2 verifiers `verify_*_engine2.jl`. See [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_58_WORLD_RECORDS_v1_6.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_58_WORLD_RECORDS_v1_6.md) for full details and honest scope disclosures. Prior `WR-51`–`WR-54` verifiers remain under [`teorth_world_records/wave18_hunter_delta_4wr_sound_verified/`](teorth_world_records/wave18_hunter_delta_4wr_sound_verified/) and `WR-45`–`WR-50` under [`teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/`](teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/).)*

### 2. Verify MIPLIB 2017 Closure #5 — `graph40-20-1rand` (`OPT_EXACT = -15`, Zero External Dependencies!)

Download canonical `graph40-20-1rand.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:

```bash
python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py \
  --mps graph40-20-1rand.mps.gz
```

*(Instructions for Closures #1–#4 — `genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre` — and `ns1690781` Tier-2 exact primal repair are in [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md). The full `50.28 MiB` `ns169_1404_lp_duals.json.gz` archive [SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`] is bundled bit-identically in the companion Zenodo `v1.6` Giga-Dump so every file in this GitHub repository stays strictly `< 50 MiB`.)*

### 3. Verify Any of the `154` Lean 4.33.1 Proof Modules (`106,074` Lines)

```bash
lake env lean lean4_modules/13_wave18_lefttosolve_batch2/OeisA362006R1H1Proof.lean
lake env lean lean4_modules/12_wave18_lefttosolve_7modules/OeisA362006TaylorFloorReduction.lean
```

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/*.pdf`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
