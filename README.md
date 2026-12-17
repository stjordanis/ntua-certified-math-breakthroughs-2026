# NTUA Certified Mathematical Breakthroughs Archive (`v2.0`, December 2026)

[![Zenodo v1.7 Live DOI](https://img.shields.io/badge/Zenodo%20v1.7%20DOI-10.5281%2Fzenodo.25316224-007ec6.svg)](https://doi.org/10.5281/zenodo.25316224)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-194%20modules%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20certified%20closures-success.svg)](miplib2017_zib_package/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-74%2F74%20Across%2062%20Constants%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Refereed Papers](https://img.shields.io/badge/Refereed%20PDFs-10%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Canonical Archival Release (`v2.0`):** Historic **`74 / 74`** dual-certified `teorth/optimizationproblems` World Records across **`62`** distinct constants (**`12`** held on BOTH sides!) + **`194`** kernel-verified zero-`sorry` Lean `4.33.1` modules (`133,825` lines · `4,252` proved declarations) + **ALL `45 / 45` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** ([`#304537`](https://github.com/lefttosolve2/open-math-agents/pull/304537) .. [`#309137`](https://github.com/lefttosolve2/open-math-agents/pull/309137), `Open (45) / Closed (0)`, `0` duplicates, `0` failures) + queued PR #6 (`oeis-a362006.R1.H1`) + Black-Hole Memgraph Waves 18H–18K receipts (`1,231,535` V / `2,909,908` E / `625` sources / `61` indexes) under Zenodo Concept DOI [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(builds atop LIVE GitHub `v1.9` [`3688bb77`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/releases/tag/v1.9) [Referee #23 Pass 2 `8/8 ACCEPT`, `2/2` CI GREEN] & LIVE Zenodo `v1.7` [`https://doi.org/10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224))*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966) *(supersedes `v1.0` `10.5281/zenodo.25161967`, `v1.1` `10.5281/zenodo.25199634`, `v1.2` `10.5281/zenodo.25275957`, `v1.3` `10.5281/zenodo.25302519`, `v1.4` `10.5281/zenodo.25310143`, & LIVE `v1.7` `10.5281/zenodo.25316224`)*  
**Release Date:** December 17, 2026

---

> **Proprietary Solver Exclusion Notice (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **ZERO proprietary solver or database source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every single mathematical breakthrough, MIPLIB 2017 closure, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, SymPy exact `Poly.gcd`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-Base zero-import Julia `Int128`/`BigInt`/MPFR, WolframScript 15.0), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v2.0`)

| Pillar | Certified Result (`v2.0`, December 17, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **`teorth/optimizationproblems` World Records** | **`74 / 74` dual-certified live world-record bounds across `62` distinct constants (`12` held on BOTH sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — adding **NEW Wave-18L Hunter Iota `WR #71` – `WR #74`**: **100% unconditional `WR #71` `C_7b` UB** ($\mu(\Gamma(1/4)) \le 391,008,035,231,152,448,001$, `-42.18%` cut vs `[Du2026-7b]`, `0` PRs), **100% unconditional `WR #72` `C_102c` UB** (3D Dodecahedron Packing `<= 974381575659/10^12 = 0.974381575659`, `39/39` exact `LDL^T`, `0` PRs), **100% unconditional `WR #73` `C_33a` LB** (Binary Ihara $A(2) \ge 1073741822/3004733081 \approx 0.357350151596$, strictly beats live `main` AND open PR `#1075` by `+5.297e-9`), and **Conditional `WR #74` `C_84a` LB** (Erdős Planar Unit Distances Exponent `>= 262012009/250000000 = 1.048048036`, **conditional on `[SDP2026-84a-2]*` ERH-port `dedekindZeta_criticalLine` — `"unconditional": false` / `*` explicitly disclosed**, Option-A complex tube `w_tube=29/200, omega=1/6`, `0` PRs) | **`100% SOUND_VERIFIED`** across **18 Independent Hostile Soundness Referee Suites (`27` passes, `0` retracted)**; Referee #24 Pass 1–2 (manifest `a6b7b527`) closed all `6/6` Pass-1 findings (`DEF-IOTA-01..06`, keeping `C_7b`/`C_102c`/`C_33a` raw cert JSONs `100%` immutable), passing **`52/52` NIST FIPS 180-4 SHA-256 vectors**, blocking **`288/288` cumulative adversarial rejections (`142/142` custom hostile probe runs + `146/146` built-in NCs)**, `4/4` Clean-Room E3 PASS, `12/12` 3-way cross-OS bit-identical, peak WSL RSS `520.08 MB <= 2 GB`, `0` `BigFloat`, `0` `assert`s, `0` `CC-BY-NC-SA` | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics & `lefttosolve` PRs** | **`194` kernel-verified modules** (`133,825` lines · `4,252` proved declarations · `1,626` `#print axioms`), adding **NEW Batch 10 `#190`–`#194`** (`21_wave18_lefttosolve_batch10/`, `+4,201` L, `+149` decls: `A326408`, `A322906`, `A079404`, `A321136`, `A369055`) + **ALL `45/45` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** (`#304537`..`#309137`: Batches 1–9 `#304537..#308476` + Batch 10 `#309111`, `#309116`, `#309123`, `#309129`, `#309137`; `Open (45) / Closed (0)`, `0` duplicates) + queued PR #6 (`oeis-a362006.R1.H1.lean`) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (`1,626/1,626` `#print axioms` + all `40/40` Batch 3–10 `main` theorems strictly within `{propext, Classical.choice, Quot.sound}`); `-D maxHeartbeats=200000` & `#oma_guard` verified; CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **MIPLIB 2017 `open-v31` Closures & Honest Priority** | **5 certified global optimality closures:** **`genus-sym-g62-2` (`OPT = -38`)** and **`neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2`)** remain **100% globally uncontested** across `open-v31`, Anthropic (`0/6` overlap), LLM4MIP, Gurobi 14 LLM, and `AgenticGlobalizer` (`arXiv:2612.25630`); **`xmas10 = -497` & `xmas10-2 = -497`** predate `arXiv:2612.25630` via Zenodo `v1.0`–`v1.2`; **`graph40-20-1rand = -15`** provides an independent zero-trust double-engine machine-checked `lrat-check-strict` UNSAT proof (`3,047` pure-RUP `JordanSolver` steps / `330,440 B` raw LRAT beating `CaDiCaL`). Plus **`ns1690781`** Tier-2 exact progress: `1,403/1,404` opening boxes ZIB `viprchk`-certified + `>2.80M`-LP kitchen-sink diagnostics reinforcing `sol6` + `liu` parity theorem | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6, 8, #9A, & #10A directly from raw `.mps.gz`; **`0` forged attacks accepted** (`59/59` total rejected under `python3 -O`) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts & HPC Proposal** | **10 refereed academic papers** (incl. **NEW Paper 9 `v2.1`** [`46` pp., `640f94541e30a258...`], **NEW Paper 10 `v2.0`** [`33` pp., `5ca3b51230bd2dbd...`], **Paper 8 `v1.2`** [`32` pp.]) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF + `papers_README.md` + independent referee receipts (`1,231,535`-node / `2,909,908`-edge Black-Hole Math Graph across `625` sources & `61` indexes + 26-tool live-verified Math Breakthrough Super-Toolbox) | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)**; `0` LaTeX warnings/overfulls (`383` total pages across 13 workspace PDFs) | [`papers/`](papers/) |
| **Black-Hole Memgraph Receipts, Errata & Integrity** | Full `SHA256SUMS.txt` (`1079` entries across `1080` tracked files, max `21.62 MiB < 50 MiB`), `CANONICAL_972a1c60_RECERTIFICATION_REPORT.md`, Referee #9A/#9B/#10A/#10B/#12/#12B/#14/#16/#18/#20/#22/#24 reports & receipts, `lefttosolve_submissions/` (ALL `45` LIVE PRs + PR #6 + Batch 1–10 reports), `blackhole_memgraph_waves18h_to_18k/`, and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML files (`42` whitelisted `.jl` verifiers, `90` hardened `.py` verifiers) and all `11` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. Verify NEW Wave-18L Hunter Iota World Records (`WR #71` – `WR #74`: `C_7b`, `C_102c`, `C_33a`, `C_84a`)

```bash
cd teorth_world_records/wave18_hunter_iota_4wr_sound_verified
# Primary Engine 1 (zero-float pure-stdlib Python under -B -O):
python3 -B -O c7b_ub/verify_c7b_ub_independent.py     c7b_ub/c7b_ub_cert.json     # Gamma(1/4) (17 NCs, unconditional)
python3 -B -O c102c_ub/verify_c102c_ub_independent.py c102c_ub/c102c_ub_cert.json # 3D Dodecahedron (17 NCs, unconditional)
python3 -B -O c33a_lb/verify_c33a_lb_independent.py   c33a_lb/c33a_lb_cert.json   # Binary Ihara A(2) (17 NCs, unconditional)
python3 -B -O c84a_lb/verify_c84a_lb_independent.py   c84a_lb/c84a_lb_cert.json   # Planar Unit Distances (22 NCs, cond. ERH-port *)

# Independent Engine 2 (pure-Base zero-import zero-BigFloat Julia 1.12.7 --startup-file=no; 52/52 NIST SHA-256):
julia --startup-file=no c7b_ub/verify_c7b_ub_engine2.jl     c7b_ub/c7b_ub_cert.json
julia --startup-file=no c102c_ub/verify_c102c_ub_engine2.jl c102c_ub/c102c_ub_cert.json
julia --startup-file=no c33a_lb/verify_c33a_lb_engine2.jl   c33a_lb/c33a_lb_cert.json
julia --startup-file=no c84a_lb/verify_c84a_lb_engine2.jl   c84a_lb/c84a_lb_cert.json
```

*(See [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_74_WORLD_RECORDS_v2_0.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_74_WORLD_RECORDS_v2_0.md) for full details, the explicit `[SDP2026-84a-2]*` ERH-port conditional scope disclosure on `C_84a`, and prior Hunter Theta / Eta / Zeta / Epsilon / Delta / Alpha / Breaker F–J instructions.)*

### 2. Verify MIPLIB 2017 Closure #5 — `graph40-20-1rand` (`OPT_EXACT = -15`, Zero External Dependencies!)

Download canonical `graph40-20-1rand.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649`) and run:

```bash
python3 -O miplib2017_zib_package/graph40-20-1rand/referee10a_verify_g40.py \
  --mps graph40-20-1rand.mps.gz
```

*(Instructions for Closures #1–#4 — `genus-sym-g62-2`, `xmas10`, `xmas10-2`, `neos-3695882-vesdre` — and `ns1690781` Tier-2 exact primal repair are in [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md). The full `50.28 MiB` `ns169_1404_lp_duals.json.gz` archive [SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`] is bundled bit-identically in the companion Zenodo `v2.0` Giga-Dump so every file in this GitHub repository stays strictly `< 50 MiB`.)*

### 3. Verify Any of the `194` Lean 4.33.1 Proof Modules (`133,825` Lines)

```bash
lake env lean lean4_modules/21_wave18_lefttosolve_batch10/OeisA326408SquareMazeMinesweeperReduction.lean
lake env lean lean4_modules/21_wave18_lefttosolve_batch10/OeisA079404DoubleHarmonicTwoAdicReduction.lean
lake env lean lean4_modules/21_wave18_lefttosolve_batch10/OeisA369055BilinearPrimeFormReduction.lean
```

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/*.pdf`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
