# NTUA Certified Mathematical Breakthroughs Archive (`v1.7`, December 2026)

[![Zenodo v1.4 Live DOI](https://img.shields.io/badge/Zenodo%20v1.4%20DOI-10.5281%2Fzenodo.25310143-007ec6.svg)](https://doi.org/10.5281/zenodo.25310143)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-159%20modules%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20uncontested%20closures-success.svg)](miplib2017_zib_package/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-62%2F62%20Across%2050%20Constants%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Refereed Papers](https://img.shields.io/badge/Refereed%20PDFs-10%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Canonical Archival Release (`v1.7`):** Historic **`62 / 62`** dual-certified `teorth/optimizationproblems` World Records across **`50`** distinct constants (**`12`** held on BOTH sides — `C_82a` joins both sides!) + **`159`** kernel-verified zero-`sorry` Lean `4.33.1` modules (`108,148` lines · `3,319` proved declarations) + **ALL `10 / 10` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** ([`#304537`](https://github.com/lefttosolve2/open-math-agents/pull/304537), [`#305030`](https://github.com/lefttosolve2/open-math-agents/pull/305030), [`#305035`](https://github.com/lefttosolve2/open-math-agents/pull/305035), [`#305040`](https://github.com/lefttosolve2/open-math-agents/pull/305040), [`#305048`](https://github.com/lefttosolve2/open-math-agents/pull/305048), [`#305765`](https://github.com/lefttosolve2/open-math-agents/pull/305765), [`#305767`](https://github.com/lefttosolve2/open-math-agents/pull/305767), [`#305770`](https://github.com/lefttosolve2/open-math-agents/pull/305770), [`#305775`](https://github.com/lefttosolve2/open-math-agents/pull/305775), [`#305780`](https://github.com/lefttosolve2/open-math-agents/pull/305780)) + queued PR #6 (`oeis-a362006.R1.H1`) under Zenodo Concept DOI [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(builds atop LIVE GitHub `v1.6` [`f884f13f`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/releases/tag/v1.6) & LIVE Zenodo `v1.4` [`https://doi.org/10.5281/zenodo.25310143`](https://doi.org/10.5281/zenodo.25310143))*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(supersedes `v1.0` `10.5281/zenodo.25161967`, `v1.1` `10.5281/zenodo.25199634`, `v1.2` `10.5281/zenodo.25275957`, `v1.3` `10.5281/zenodo.25302519`, & `v1.4` `10.5281/zenodo.25310143`)*  
**Release Date:** December 17, 2026

---

> **Proprietary Solver Exclusion Notice (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **ZERO proprietary solver or database source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every single mathematical breakthrough, MIPLIB 2017 closure, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, SymPy exact `Poly.gcd`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-stdlib Julia `Int128`/`BigInt`/MPFR, WolframScript 15.0), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v1.7`)

| Pillar | Certified Result (`v1.7`, December 17, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **`teorth/optimizationproblems` World Records** | **`62 / 62` dual-certified live world-record bounds across `50` distinct constants (`12` held on BOTH sides — `C_82a` joins both sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — adding **NEW Wave-18I Hunter Zeta `WR-59` – `WR-62`**: **`WR-59` `C_57c` UB** (Univalent Bloch **`< 65626791/10^8 = 0.65626791`**, **`150×`** `[NW2026-57c]` gain, 6-arc deg-28 Bernstein slits + `1,040`-split quadtree, **100% unconditional!**), **`WR-60` `C_57a` UB** (Classical Bloch **`log k < -2769/250000000`** [`-11076/10^9`], **`< 117964107/250000000 = 0.471856428`**, cond. Gu/NW tiling & variational theorems), **`WR-61` `C_4a` LB** (Ternary Cap Set in $\mathbb{F}_3^n$, 100% exact integer, **`2D > 111485823021/50000000000 = 2.22971646042`**, **`1D > 111485822181/50000000000 = 2.22971644362`**, cond. Lu recursion), and **`WR-62` `C_82a` UB** (Zhang–Zagier Height Essential Minimum **`<= 2518616293/10^10 = 0.2518616293`**, `37` SF nums + `3` deg-112 denoms + `8,500` dyadic panels, **100% unconditional `[Doc01b]`**, completing BOTH sides of `C_82a`!) | **`100% SOUND_VERIFIED`** across **15 Independent Hostile Soundness Referee Suites (`21` passes, `0` retracted)**; Referee #18 Pass 1–2 caught & closed all `5` verifier defect families across `7` patched verifiers (Trefethen 4× GL prefactor fix, `c4a` Julia `Int64 -> BigInt` wraparound closure, `c82a` monotone `M`-panel envelope, `load_strict_json`, `Int64` cast guards) across **`72/72` hostile probe runs** (`36` probes × E1/E2) + **`78/78` built-in NCs** (`45/45` Py + `33/33` Jl) & `218/218` `setrounding` blocks while keeping all `4/4` raw cert JSONs `100%` immutable (`0` floats, `0` `assert`s) | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics & `lefttosolve` PRs** | **`159` kernel-verified modules** (`108,148` lines · `3,319` proved declarations · `1,626` `#print axioms`), adding **NEW Batch-3 `#155`–`#159`** (`14_wave18_lefttosolve_batch3/`, `+2,074` L, `+79` decls: `OeisA379446`, `OeisA241605`, `OeisA341685`, `OeisA262136`, `OeisA246055`) + **ALL `10/10` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** (`#304537`, `#305030`, `#305035`, `#305040`, `#305048`, `#305765`, `#305767`, `#305770`, `#305775`, `#305780`) + queued PR #6 (`oeis-a362006.R1.H1.lean`, `288` L, `2261c2e5`) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (`1,626/1,626` `#print axioms` + all `5/5` Batch-3 `main` theorems strictly within `{propext, Classical.choice, Quot.sound}`); CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **MIPLIB 2017 `open-v31` Closures** | **5 uncontested global optimality closures:** `genus-sym-g62-2` (`OPT = -38`), `xmas10` (`OPT = -497`), `xmas10-2` (`OPT = -497`), `neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`), and **`graph40-20-1rand` (`OPT_EXACT = -15`, where canonical `JordanSolver` beat `CaDiCaL` in conflicts & LRAT proof size)** + `ns1690781` Tier-2 exact primal repair (`-929.710622405999629`, `0/11,181` viols; `Box (16,10,3)` `16/16` ZIB `viprchk` certified -> `1,403/1,404` exact boxes; final box ongoing) + `liu` parity theorem | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6, 8, #9A, & #10A directly from raw `.mps.gz`; **`0` forged attacks accepted** (`59/59` total rejected under `python3 -O`) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts & HPC Proposal** | **10 refereed academic papers** (incl. **NEW Paper 9 `v1.8`** [`42` pp., `388ddb9a...`], **NEW Paper 10 `v1.7`** [`30` pp., `f78788b8...`], **Paper 8 `v1.2`** [`32` pp.]) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF + `papers_README.md` + independent referee receipts | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)**; `0` LaTeX warnings/overfulls | [`papers/`](papers/) |
| **Re-Certification Errata & Integrity** | Full `SHA256SUMS.txt` (`886` entries across `887` tracked files, max `21.62 MiB < 50 MiB`), `CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`, Referee #9A/#9B/#10A/#10B/#12/#12B/#14/#16/#18 reports & receipts, `lefttosolve_submissions/` (all 10 LIVE PRs + PR #6), and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML files (`30` whitelisted `.jl` verifiers, `70` hardened `.py` verifiers) and all `11` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. Verify NEW Wave-18I Hunter Zeta World Records (`WR-59` – `WR-62`: `C_57c`, `C_57a`, `C_4a`, `C_82a`)

```bash
cd teorth_world_records/wave18_hunter_zeta_4wr_sound_verified
# Primary Engine 1 (zero-float pure-stdlib Python under -O):
python3 -O c4a_lb/verify_c4a_lb_independent.py    # ~28 s (100% exact integer, 12 NCs)
python3 -O c57c_ub/verify_c57c_ub_independent.py  # ~115 s (100% unconditional, 6-arc deg-28 Bernstein + 11 NCs)
python3 -O c82a_ub/verify_c82a_ub_independent.py  # ~185 s (100% unconditional [Doc01b], 8,500 panels + 11 NCs)
python3 -O c57a_ub/verify_c57a_ub_independent.py  # ~215 s (exact 4x Trefethen GL + 11 NCs)

# Clean-Room Hardened Engine 3 (Referee #18 under -O; c4a stdlib, c57c/c57a mpmath, c82a sympy+mpmath):
python3 -O referee18/cleanroom_e3_c4a.py
python3 -O referee18/cleanroom_e3_c57c.py
python3 -O referee18/cleanroom_e3_c82a.py
python3 -O referee18/cleanroom_e3_c57a.py
```

*(All 4 also ship with bit-identical pure-stdlib Julia `1.12.7` Engine-2 verifiers `verify_*_engine2.jl`. See [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_62_WORLD_RECORDS_v1_7.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_62_WORLD_RECORDS_v1_7.md) for full details and honest scope disclosures. Prior `WR-55`–`WR-58` verifiers remain under [`teorth_world_records/wave18_hunter_epsilon_4wr_sound_verified/`](teorth_world_records/wave18_hunter_epsilon_4wr_sound_verified/), `WR-51`–`WR-54` under [`teorth_world_records/wave18_hunter_delta_4wr_sound_verified/`](teorth_world_records/wave18_hunter_delta_4wr_sound_verified/), and `WR-45`–`WR-50` under [`teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/`](teorth_world_records/wave18_hunter_alpha_and_c71a_6wr_sound_verified/).)*

### 2. Verify MIPLIB 2017 Closure #5 — `graph40-20-1rand` (`OPT_EXACT = -15`, Zero External Dependencies!)

Download canonical `graph40-20-1rand.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:

```bash
python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py \
  --mps graph40-20-1rand.mps.gz
```

*(Instructions for Closures #1–#4 — `genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre` — and `ns1690781` Tier-2 exact primal repair are in [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md). The full `50.28 MiB` `ns169_1404_lp_duals.json.gz` archive [SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`] is bundled bit-identically in the companion Zenodo `v1.7` Giga-Dump so every file in this GitHub repository stays strictly `< 50 MiB`.)*

### 3. Verify Any of the `159` Lean 4.33.1 Proof Modules (`108,148` Lines)

```bash
lake env lean lean4_modules/14_wave18_lefttosolve_batch3/OeisA379446BinaryPopcountReduction.lean
lake env lean lean4_modules/14_wave18_lefttosolve_batch3/OeisA246055MeanMedianReduction.lean
lake env lean lean4_modules/13_wave18_lefttosolve_batch2/OeisA362006R1H1Proof.lean
```

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/*.pdf`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
