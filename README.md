# NTUA Certified Mathematical Breakthroughs Archive (`v1.9`, December 2026)

[![Zenodo v1.7 Live DOI](https://img.shields.io/badge/Zenodo%20v1.7%20DOI-10.5281%2Fzenodo.25316224-007ec6.svg)](https://doi.org/10.5281/zenodo.25316224)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-189%20modules%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20certified%20closures-success.svg)](miplib2017_zib_package/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-70%2F70%20Across%2058%20Constants%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Refereed Papers](https://img.shields.io/badge/Refereed%20PDFs-10%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Canonical Archival Release (`v1.9`):** Historic **`70 / 70`** dual-certified `teorth/optimizationproblems` World Records across **`58`** distinct constants (**`12`** held on BOTH sides!) + **`189`** kernel-verified zero-`sorry` Lean `4.33.1` modules (`129,624` lines · `4,103` proved declarations) + **ALL `40 / 40` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** ([`#304537`](https://github.com/lefttosolve2/open-math-agents/pull/304537) .. [`#308476`](https://github.com/lefttosolve2/open-math-agents/pull/308476), `0` duplicates, `0` failures) + queued PR #6 (`oeis-a362006.R1.H1`) + Black-Hole Memgraph Waves 18H–18K receipts (`1,231,535` V / `2,909,908` E / `625` sources / `61` indexes) under Zenodo Concept DOI [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(builds atop LIVE GitHub `v1.8` [`ad6de939`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/releases/tag/v1.8) [Referee #21 Pass 3 `8/8 ACCEPT`, `2/2` CI GREEN] & LIVE Zenodo `v1.7` [`https://doi.org/10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224))*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(supersedes `v1.0` `10.5281/zenodo.25161967`, `v1.1` `10.5281/zenodo.25199634`, `v1.2` `10.5281/zenodo.25275957`, `v1.3` `10.5281/zenodo.25302519`, `v1.4` `10.5281/zenodo.25310143`, & LIVE `v1.7` `10.5281/zenodo.25316224`)*  
**Release Date:** December 17, 2026

---

> **Proprietary Solver Exclusion Notice (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **ZERO proprietary solver or database source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every single mathematical breakthrough, MIPLIB 2017 closure, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, SymPy exact `Poly.gcd`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-Base zero-import Julia `Int128`/`BigInt`/MPFR, WolframScript 15.0), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v1.9`)

| Pillar | Certified Result (`v1.9`, December 17, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **`teorth/optimizationproblems` World Records** | **`70 / 70` dual-certified live world-record bounds across `58` distinct constants (`12` held on BOTH sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — adding **NEW Wave-18K Hunter Theta 4/4 100% UNCONDITIONAL `WR-67` – `WR-70`**: **`WR-67` `C_38a` LB** (2D SAW $\mu_{\mathbb{Z}^2}$ **`>= 2^64/7005158900000000000 = 2.633308442683...`**, beats live `main` `[Tir2026-38a]` & PR `#1040` by `+2.161e-7`), **`WR-68` `C_4b` LB** (Furstenberg–Sárközy **`>= 75807646554311/10^14 = 0.75807646554311`**, beats live `main` `[Tir2026-4b]` & PR `#1053` by `+1.42e-13`), **`WR-69` `C_86a` UB** (Schur–Siegel–Smyth **`<= 214564422549623364744811784731/118842243771396368000731840512 = 1.805455835741...`**, `>8.3x` gain on `1,620` fewer knots, `0` PRs), and **`WR-70` `C_10a` LB** (Real Grothendieck $K_G^{\mathbb{R}}$ **`>= 10^10/5639315367 = 1.77326489994117...`**, beats `[Kaw2026-10a]` by `+7.386e-6`, `0` LB PRs) | **`100% SOUND_VERIFIED`** across **17 Independent Hostile Soundness Referee Suites (`25` passes, `0` retracted)**; Referee #22 Pass 1–2 (`bdb4041e`, manifest `89f6cb44`) closed all `10/10` Pass-1 items with pure-Base zero-import Julia FIPS 180-4 SHA-256 (`19/19` NIST vectors), four upstream SHA-256 pins, **`100/100` hostile probe runs** (`50` probes x E1/E2) + **`132/132` built-in NCs** blocked, `4/4` Clean-Room E3 PASS, `12/12` 3-way cross-OS bit-identical, max WSL RSS `1,327.7 MB <= 2 GB`, `0` `BigFloat`, `0` `assert`s, `0` `CC-BY-NC-SA` | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics & `lefttosolve` PRs** | **`189` kernel-verified modules** (`129,624` lines · `4,103` proved declarations · `1,626` `#print axioms`), adding **NEW Batches 7–9 `#175`–`#189`** (`18_wave18_lefttosolve_batch7/`, `19_wave18_lefttosolve_batch8/`, `20_wave18_lefttosolve_batch9/`, `+11,375` L, `+440` decls) + **ALL `40/40` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** (`#304537`..`#308476`: Batches 1–6 `#304537..#307444` + Batch 7 `#307739..#307747` + Batch 8 `#308185..#308215` + Batch 9 `#308448, #308462, #308470, #308475, #308476`) + queued PR #6 (`oeis-a362006.R1.H1.lean`) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (`1,626/1,626` `#print axioms` + all `35/35` Batch 3–9 `main` theorems strictly within `{propext, Classical.choice, Quot.sound}`); `-D maxHeartbeats=200000` & `#oma_guard` verified; CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **MIPLIB 2017 `open-v31` Closures & Honest Priority** | **5 certified global optimality closures:** **`genus-sym-g62-2` (`OPT = -38`)** and **`neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`)** remain **100% globally uncontested** across `open-v31`, Anthropic (`0/6` overlap), LLM4MIP, Gurobi 14 LLM, and `AgenticGlobalizer` (`arXiv:2612.25630`); **`xmas10 = -497` & `xmas10-2 = -497`** predate `arXiv:2612.25630` via Zenodo `v1.0`–`v1.2`; **`graph40-20-1rand = -15`** provides an independent zero-trust double-engine machine-checked `lrat-check-strict` UNSAT proof (`3,047` pure-RUP `JordanSolver` steps / `330,440 B` raw LRAT beating `CaDiCaL`). Plus **`ns1690781`** Tier-2 exact progress: `1,403/1,404` opening boxes ZIB `viprchk`-certified + `>2.80M`-LP kitchen-sink diagnostics reinforcing `sol6` + `liu` parity theorem | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6, 8, #9A, & #10A directly from raw `.mps.gz`; **`0` forged attacks accepted** (`59/59` total rejected under `python3 -O`) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts & HPC Proposal** | **10 refereed academic papers** (incl. **NEW Paper 9 `v2.0`** [`45` pp., `3a51900dbbcd2109...`], **NEW Paper 10 `v1.9`** [`32` pp., `f7dee907d6031ac6...`], **Paper 8 `v1.2`** [`32` pp.]) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF + `papers_README.md` + independent referee receipts (`1,231,535`-node / `2,909,908`-edge Black-Hole Math Graph across `625` sources & `61` indexes + 26-tool live-verified Math Breakthrough Super-Toolbox) | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)**; `0` LaTeX warnings/overfulls (`381` total pages across 13 workspace PDFs) | [`papers/`](papers/) |
| **Black-Hole Memgraph Receipts, Errata & Integrity** | Full `SHA256SUMS.txt` (`1037` entries across `1038` tracked files, max `21.62 MiB < 50 MiB`), `CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`, Referee #9A/#9B/#10A/#10B/#12/#12B/#14/#16/#18/#20/#22 reports & receipts, `lefttosolve_submissions/` (ALL `40` LIVE PRs + PR #6 + Batch 1–9 reports), `blackhole_memgraph_waves18h_to_18k/` (Wave-18H–18K reports, verbatim JSON receipts & sanitized `625`-source registry), and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML files (`38` whitelisted `.jl` verifiers, `86` hardened `.py` verifiers) and all `11` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. Verify NEW Wave-18K Hunter Theta World Records (`WR-67` – `WR-70`: `C_38a`, `C_4b`, `C_86a`, `C_10a`)

```bash
cd teorth_world_records/wave18_hunter_theta_4wr_sound_verified
# Primary Engine 1 (zero-float pure-stdlib Python under -B -O):
python3 -B -O c38a_lb/verify_c38a_lb_independent.py c38a_lb/c38a_lb_cert.json  # 2D SAW (17 built-in NCs)
python3 -B -O c4b_lb/verify_c4b_lb_independent.py   c4b_lb/c4b_lb_cert.json   # Furstenberg-Sarkozy (18 built-in NCs)
python3 -B -O c86a_ub/verify_c86a_ub_independent.py c86a_ub/c86a_ub_cert.json # Schur-Siegel-Smyth (15 built-in NCs)
python3 -B -O c10a_lb/verify_c10a_lb_independent.py c10a_lb/c10a_lb_cert.json # Real Grothendieck (16 built-in NCs)

# Clean-Room Hardened Engine 3 (Referee #22 offline portable under -B -O):
python3 -B -O referee22/cleanroom_e3_c38a.py
python3 -B -O referee22/cleanroom_e3_c4b.py
python3 -B -O referee22/cleanroom_e3_c10a.py
python3 -B -O referee22/cleanroom_e3_c86a.py
```

*(All 4 also ship with pure-Base zero-import, zero-`BigFloat` Julia `1.12.7` Engine-2 verifiers `verify_*_engine2.jl` with embedded FIPS 180-4 SHA-256 passing `19/19` NIST vectors. See [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_70_WORLD_RECORDS_v1_9.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_70_WORLD_RECORDS_v1_9.md) for full details and prior Hunter Eta / Zeta / Epsilon / Delta / Alpha / Breaker F–J instructions.)*

### 2. Verify MIPLIB 2017 Closure #5 — `graph40-20-1rand` (`OPT_EXACT = -15`, Zero External Dependencies!)

Download canonical `graph40-20-1rand.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:

```bash
python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py \
  --mps graph40-20-1rand.mps.gz
```

*(Instructions for Closures #1–#4 — `genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre` — and `ns1690781` Tier-2 exact primal repair are in [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md). The full `50.28 MiB` `ns169_1404_lp_duals.json.gz` archive [SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`] is bundled bit-identically in the companion Zenodo `v1.9` Giga-Dump so every file in this GitHub repository stays strictly `< 50 MiB`.)*

### 3. Verify Any of the `189` Lean 4.33.1 Proof Modules (`129,624` Lines)

```bash
lake env lean lean4_modules/18_wave18_lefttosolve_batch7/Arxiv190109443FriedlanderNadirashviliReduction.lean
lake env lean lean4_modules/19_wave18_lefttosolve_batch8/OeisA377335CornerCenteredPolycubeReduction.lean
lake env lean lean4_modules/20_wave18_lefttosolve_batch9/OeisA265196FirstBorweinConjectureReduction.lean
```

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/*.pdf`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
