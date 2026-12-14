# NTUA Certified Mathematical Breakthroughs Archive (`v1.1`, December 2026)

[![Zenodo v1.1 DOI](https://img.shields.io/badge/Zenodo%20v1.1%20DOI-10.5281%2Fzenodo.25199634-007ec6.svg)](https://doi.org/10.5281/zenodo.25199634)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-115%20modules%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-3%20uncontested%20closures-success.svg)](miplib2017_zib_package/)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-34%2F34%20%2B%20C__1a%E2%89%A51.403%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![Peer Review](https://img.shields.io/badge/Independent%20Peer%20Review-10%2F10%20ACCEPT-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA)  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Canonical Archival Release (`v1.1`):** [`https://doi.org/10.5281/zenodo.25199634`](https://doi.org/10.5281/zenodo.25199634)  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966)  
**Release Date:** December 14, 2026

---

> **Proprietary Solver Exclusion Notice:**  
> This public repository contains **ZERO proprietary `JordanSolver` or `JordanK` source code** (and zero solver patches or compiled executables). Every single mathematical breakthrough, optimality closure, world-record bound, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, C99 `BigU+u256`, overflow-proof C++20 4-bit DP, WolframScript 15.0 `Interval[]`/`Rational`), and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Executive Highlights (`v1.1`)

| Pillar | Certified Result (`v1.1`, December 14, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **MIPLIB 2017 `open-v31` Closures** | **3 uncontested global optimality closures:** `genus-sym-g62-2` (`OPT = -38`), `xmas10` (`OPT = -497`), `xmas10-2` (`OPT = -497`) + `liu` parity obstruction theorem | **`100% SOUND_VERIFIED`** by zero-shared-code Hostile Referee Suites 6 & 8 directly from raw `.mps.gz`; overflow-proof 4-bit C++20 DP (`--selftest-9comp`); `0/43` forged attacks accepted | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`teorth/optimizationproblems` World Records** | **`34 / 34` live world-record bounds across `26` constants** + upgraded **`C_1a >= 1403/1000 = 1.403`** (Erdős #528), `C_83a` **300 exact digits**, `C_21b`/`C_21c` **100 exact digits** (unconditional de Bruijn–Newman LBs), `C_59a` UB **64 digits**, `C_16a` **52 digits**, `C_80a`/`C_55a`/`C_6a` **50 digits**, `C_24a <= 6.83842` | **`100% SOUND_VERIFIED`** across **8 Independent Hostile Soundness Referee Suites (`0` retracted)**; `15` hardened `v1.1` verifiers (`0` `assert`s under `python3 -O`) | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics** | **`115` kernel-verified modules** (`86,368` lines · `2,642` proved declarations · `1,264` `#print axioms`), including **World-First verbatim closure of Erdős #939** (`4` open `sorry` theorems) and **World-First formal disproof of `WrittenOnTheWallII` #23** (plus `#109`, `#327`, Kourovka `21.43`) & RH/spectral bridges | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (strictly within `{propext, Classical.choice, Quot.sound}`); CI-verified on every commit | [`lean4_modules/`](lean4_modules/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Cryptographic strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Academic Manuscripts** | **10 independently peer-reviewed manuscripts** (`279` total pages: Papers 1–8, Paper 9 `v1.2`, Paper 10 `v1.1`) + `12` independent referee verdict receipts | **`10 / 10` unconditional `ACCEPT`** (`0` blockers, `0` major revisions, `0` PII/IP leaks via `pdftotext`) | [`papers/`](papers/) |
| **Cryptographic & Zero-Leak Integrity** | Full repository SHA-256 manifest (`525` tracked files, max file `21.62 MiB < 50 MiB`), Zenodo `v1.1` provenance receipt, and GitHub Actions CI | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML files and all `10` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## Repository Structure

```text
ntua-certified-math-breakthroughs-2026/
├── papers/                                   # 10 peer-reviewed ACCEPT PDFs (279 pp.) + 12 referee verdict receipts
├── miplib2017_zib_package/                   # 3 MIPLIB 2017 open-v31 global closures + overflow-proof 4-bit C++20 DP + ZIB guide
├── teorth_world_records/                     # 34/34 SOUND_VERIFIED world records + C_1a >= 1.403 + 8 Referee Suites + 15 hardened v1.1 verifiers
├── lean4_modules/                            # 115 zero-sorry, zero-native_decide Lean 4.33.1 / Mathlib v4.33.1 modules + lakefile.toml
├── srg85_receipts/                           # Cryptographic manifests & reports for srg(85,42,20,21) strict-LRAT closures
├── audits_and_manifests/                     # SHA256SUMS.txt, ZERO_SOURCE_LEAK_AUDIT_RECEIPT_GITHUB.json, ZENODO_v1_1_PROVENANCE.json
├── .github/workflows/                        # Automated CI: SHA-256, Lean 4 sorry/native_decide, Python -O AST asserts, zero-leak scan
├── CITATION.cff                              # CFF 1.2.0 citation metadata (Zenodo v1.1 DOI + Concept DOI + ORCID)
├── LICENSE                                   # Dual license: CC-BY-4.0 (papers/data/certs) & MIT (verifiers/Lean 4)
├── SECURITY.md                               # Mathematical soundness & vulnerability disclosure policy
└── CONTRIBUTING.md                           # Guidelines for independent replication & cross-verification
```

---

## 1. Three Uncontested MIPLIB 2017 `open-v31` Global Optimality Closures

Full step-by-step instructions for ZIB maintainers and independent referees live in [`miplib2017_zib_package/ZIB_REVIEWER_INSTRUCTIONS_v1_1.md`](miplib2017_zib_package/ZIB_REVIEWER_INSTRUCTIONS_v1_1.md).

| MIPLIB 2017 Instance | Prior Status (`open-v31` / LLM4MIP) | Certified Global Optimum | Dual Optimality Certificate | Primal Witness | Independent Hostile Referee |
|---|---|---|---|---|---|
| **`genus-sym-g62-2`** | `open-v31` (COPT-10h `-54`; LLM4MIP `[-40, -38]`) | **`OPT = -38` (CLOSED)** | Corner-clique short-walk relaxation ($L=9$, `3,072` walks) + exact corner B&B (`24/24` subtrees, `1,056` integer dual leaves, worst margin `0.000304`) | `genus-sym-g62-2_sol5_38.sol.gz` (`EXACT_OBJ = -38`, `0/78,467` non-triangle violations) | **Suite 6 (`SOUND_VERIFIED`)** — `0/10` forged attacks accepted |
| **`xmas10`** | `open-v31` (COPT-10h `-516.34`; LLM4MIP `-507`; `v1.0` `-498`) | **`OPT = -497` (CLOSED)** | Root equality `R3742` + 10-leaf seam B&B (`192/192` truth-table states, `0` gaps/overlaps; worst leaf **`497,963,355 / 1,000,000 < 498`**) via overflow-proof **4-bit** $H=16$ DP | `xmas10_sol2_497.sol.gz` (`EXACT_OBJ = -497`, `0/9,080` exact `Fraction` violations) | **Suite 8 (`SOUND_VERIFIED`)** — 2 independent 4-bit C++20 engines, `0/33` forged attacks accepted |
| **`xmas10-2`** | `open-v31` (COPT-10h `-515.93`; LLM4MIP `-515`; `v1.0` `-498`) | **`OPT = -497` (CLOSED)** | Same 10-leaf `R3742` exact rational B&B verified bit-exact directly against raw `xmas10-2.mps.gz` under `python3 -O` | `xmas10-2_exact_497.sol.gz` (`EXACT_OBJ = -497`, `0/8,184` exact `Fraction` violations, eliminating ZIB `1e-11` drift) | **Suite 8 (`SOUND_VERIFIED`)** — bit-exact `10/10` leaves under `python3 -O` |
| **`liu`** *(Bonus Structural Theorem)* | `open-v31` (`[1074, 1172]`) | Parity Obstruction Proved | Every one of the 66 rectangle sides is even $\implies S^*$ is even, eliminating $S=1075$ and collapsing `liu` to a single `537 x 537` decision problem | Formalized in Lean 4.33.1 (`MiplibLiuParityAndCornerWalkSoundness.lean`) | Kernel-verified (`0 sorry`) |

---

## 2. `teorth/optimizationproblems` World Records (`34 / 34` + `C_1a >= 1.403`, `100% SOUND_VERIFIED`)

All **`34 / 34` live world-record bounds across `26` constants** plus the Wave-15 **`C_1a >= 1403/1000 = 1.403`** upgrade were audited across **8 Independent Hostile Zero-Shared-Code Soundness Referee Suites** (`0` retracted records; full reports & JSON receipts in [`teorth_world_records/00_independent_soundness_referee_audits_suites1_to_8/`](teorth_world_records/00_independent_soundness_referee_audits_suites1_to_8/)).

| Wave / Suite | Constant(s) | Certified Exact Rational / Analytic Record | Highlights & Independent Engines |
|---|---|---|---|
| **Wave 15 · Suite 8** | **`C_1a` LB** *(Erdős #528 Autoconvolution)* | **`>= 1403 / 1000 = 1.403`** *(upgrades Wave-9 `1.402`)* | `113` 14D leaves (`exact_vol = 8192`, `0/6,328` overlaps), `10,198` pivoted rational `LDL^T`, `31,554` integer Gram SOS blocks; Python `Fraction`, `mpmath.iv` 100-dps, Wolfram 15.0 `Rational`; **`11/11` forged attacks rejected under `python3 -O`** |
| **Wave 15 · Suite 7** *(Breaker H: +7 bounds / +5 constants)* | **`C_21b` & `C_21c`** *(de Bruijn–Newman $Q_15$, $D(s)$)*<br>**`C_55a`** *(Acyclic Chromatic Index)*<br>**`C_24a`** *(Komlós Discrepancy)*<br>**`C_6a`** *(Union-Closed Sets)* | `C_21b`, `C_21c` LB & UB: **100 exact digits** (`10^{70}x` tighter)<br>`C_55a` UB: **50 exact fractional digits** (`3.047766...`)<br>`C_24a` UB: **`<= 683842/100000 = 6.83842`**<br>`C_6a` LB: **50 exact digits** (`0.382885...`, within `5.52e-51` of $C_*$) | Unconditional Complex-Disc Banach contraction for `C_21b`/`C_21c` LBs; new Sharp 1D Extremal All-Dimension Komlós Theorem (`82%` of Fourier gap closed); **`60/60` adversarial negative controls rejected** |
| **Wave 13 · Suite 6** *(Breaker F + G)* | **`C_83a`** *(Wirsing GKW $\|\lambda_2\|$)*<br>**`C_59a` UB** *(Bidisc Bohr $K_2$)*<br>**`C_16a`** *(BGW $\mathbb{T}^2$)*<br>**`C_80a`** *(Ising Perceptron $\alpha_*$)*<br>**`C_42a`** *(Turán Power Sum)*<br>**`C_10c`** *(Spencer)* & **`C_91a`** *(Edit Dist.)* | `C_83a` LB & UB: **300 exact digits** (`gap = 1e-300`, `2e125x` tighter than Nisoli 2026)<br>`C_59a` UB: **64 exact digits** (`+25` digits)<br>`C_16a`: **52 exact digits** (`2e34x` tighter)<br>`C_80a`: **50 exact digits** (`1e37x` tighter)<br>`C_42a` UB: **`<= 1715901857/2500000000 = 0.6863607428`**<br>`C_10c` UB: `<= 1157/400 = 2.8925` (all-$n$); `C_91a` LB: `>= 5397/20000 = 0.269850` | Triple zero-float engines per constant (FLINT Arb, C99 `libmpfr` 2200-bit / `BigU+u256`, pure-Python `int`, WolframScript 15.0 symbolic proofs); all `v1.1` hardened verifiers in [`00_hardened_verifiers_v1_1_python_O_ready/`](teorth_world_records/00_hardened_verifiers_v1_1_python_O_ready/) have **`0` `assert`s** |
| **Waves 9–12 · Suites 1–5** | **`21 / 21` `SOUND_VERIFIED` records** | `C_1a` UB (`N=2^{24}`), `C_1b` Erdős #36 LB & UB, `C_59a` LB, `C_82a` LB, `C_3b` (+146 d), `C_3c` (+71 d), `C_3a` LB, `C_70a` LB, `C_89c` UB, `C_93a` UB, `C_97a` Dual LB, `C_51a` (Erdős #513) LB, `C_89b` ($K_5$) UB, `C_50a` (QMC) LB (both regimes), `C_3e` LB, plus triple-certified AlphaEvolve `C_2` (`4.64M` bins), 7 AlphaEvolve-2025 beats, Hexagons $n=13..17$, Tammes $n=15..20$, Smale 7th $N=15..100$ | Full witnesses, receipts, and standalone verifiers organized by wave in [`teorth_world_records/`](teorth_world_records/) |

---

## 3. 115 Kernel-Verified Lean 4.33.1 Modules (`0 sorry`, `0 native_decide`)

Located in [`lean4_modules/`](lean4_modules/) alongside [`lean-toolchain`](lean4_modules/lean-toolchain) (`leanprover/lean4:v4.33.1`) and [`lakefile.toml`](lean4_modules/lakefile.toml) (Mathlib `v4.33.1`).

- **Scale:** `115` `.lean` modules · `86,368` lines · `2,642` proved declarations · `1,264` `#print axioms` checks strictly within `{propext, Classical.choice, Quot.sound}` · **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms**.
- **Landmark `v1.1` Modules (`07_wave15_miners_hi_erdos939_wow23_rh_bridges/`):**
  - **World-First Verbatim Closure of Erdős Problem #939:** [`Erdos939PowerfulSumsClosure.lean`](lean4_modules/07_wave15_miners_hi_erdos939_wow23_rh_bridges/Erdos939PowerfulSumsClosure.lean) (closes all `4` open `sorry` theorems in `FormalConjectures/ErdosProblems/939.lean`).
  - **World-First Formal Disproof of `WrittenOnTheWallII` Conjecture #23:** [`GraphConjecture23Disproof.lean`](lean4_modules/07_wave15_miners_hi_erdos939_wow23_rh_bridges/GraphConjecture23Disproof.lean), plus `#109`, `#327`, and Kourovka `21.43` (Deaconescu).
  - **Frontier Literature & Spectral/RH Bridges:** `AlpogeWeilHermitianRankTrace.lean`, `BuckmasterNewtonKantorovichContraction.lean`, `ThiriosNestoridisBaireLineability.lean`, `Ppr27_BeurlingSelbergVaalerMajorants.lean`, `Ppr32_MontgomeryVaughanHilbertTuran.lean`, `Ppr36_IharaZetaRamanujanAlonBoppana.lean`, `Ppr37_WeilLiCriterionStieltjesPositivity.lean`, plus solver-soundness bridges (`MiplibLiuParityAndCornerWalkSoundness`, `Xmas10LagrangianSeamSoundness`, `C59aBidiscBohrSchurColligation`, `C83aGkwTempleInequalitySoundness`, `C10cConvexityAndC91aWalshZeroMean`).

---

## 4. Ten Independently Peer-Reviewed Academic Papers (`10 / 10 ACCEPT`, `279` Pages)

All `10` PDFs and all `12` independent adversarial referee verdict receipts are in [`papers/`](papers/).

| # | Manuscript PDF | Pages | Independent Peer-Review Verdict |
|---:|---|---:|---|
| 1 | [`Paper01_Erdos_Minimum_Overlap_Certified_Bounds.pdf`](papers/Paper01_Erdos_Minimum_Overlap_Certified_Bounds.pdf) — *Certified Double World-Record Bounds for Erdős's Minimum Overlap Problem* | 26 | **ACCEPT** ([receipt](papers/independent_peer_review_verdicts/paper1_referee_receipt.json)) |
| 2 | [`Paper02_CleanRoomCertSAT_Combinatorial_Frontiers.pdf`](papers/Paper02_CleanRoomCertSAT_Combinatorial_Frontiers.pdf) — *Exact Rational Conic, VIPR, and Strict-LRAT Certification Across Discrete and Geometric Frontiers* | 27 | **ACCEPT** ([receipt](papers/independent_peer_review_verdicts/paper2_referee_receipt.json)) |
| 3 | [`Paper03_Formal_Conjectures_OEIS_Refutations.pdf`](papers/Paper03_Formal_Conjectures_OEIS_Refutations.pdf) — *Kernel-Verified Formal Mathematics at Scale: Zero-`native_decide` Lean 4.33.1 Campaign* | 29 | **ACCEPT** ([receipt](papers/independent_peer_review_verdicts/paper3_referee_receipt.json)) |
| 4 | [`Paper04_BlackHole_Math_Graph_Universe_Audit.pdf`](papers/Paper04_BlackHole_Math_Graph_Universe_Audit.pdf) — *The 1.155-Million-Node Black-Hole Math Graph Universe: RH/GRH Proof-Dependency Architecture* | 29 | **ACCEPT** ([receipt](papers/independent_peer_review_verdicts/paper4_referee_receipt.json)) |
| 5 | [`Paper05_Autocorrelation_C1a_World_Record_and_JordanSolver.pdf`](papers/Paper05_Autocorrelation_C1a_World_Record_and_JordanSolver.pdf) — *Breaking Both Sides of the First Autocorrelation Constant ($C_{1a}$): Pure-Rational 14D SuperMuzwSDP B&B* | 26 | **ACCEPT** ([receipt](papers/independent_peer_review_verdicts/paper5_referee_receipt.json)) |
| 6 | [`Paper06_SRG85_Automorphism_Closure_and_Lean4.pdf`](papers/Paper06_SRG85_Automorphism_Closure_and_Lean4.pdf) — *Machine-Checked Automorphism Theory of $\mathrm{srg}(85,42,20,21)$: Lean 4 & Strict-LRAT Closures* | 27 | **ACCEPT** ([receipt](papers/independent_peer_review_verdicts/paper6_referee_receipt.json)) |
| 7 | [`Paper07_Teorth_Optimization_and_AlphaEvolve_Records.pdf`](papers/Paper07_Teorth_Optimization_and_AlphaEvolve_Records.pdf) — *Eleven Soundness-Refereed World Records on `teorth/optimizationproblems` & AlphaEvolve-68* | 27 | **ACCEPT** ([receipt](papers/independent_peer_review_verdicts/paper7_referee_receipt.json)) |
| 8 | [`Paper08_JordanSolver_v64_MOSEK_Parity_and_Wave12_Frontiers.pdf`](papers/Paper08_JordanSolver_v64_MOSEK_Parity_and_Wave12_Frontiers.pdf) — *JordanSolver v64: Sovereign MOSEK-Parity Sparse-Schur/Chordal Certification & Wave-12 Frontiers* | 27 | **ACCEPT** ([receipt](papers/independent_peer_review_verdicts/paper8_referee_receipt.json)) |
| 9 | [`Paper09_AI_Math_Discovery_Methodologies_and_Sovereign_Workflow_v1.2.pdf`](papers/Paper09_AI_Math_Discovery_Methodologies_and_Sovereign_Workflow_v1.2.pdf) — *Frontier AI-Lab Mathematical Discovery Methodologies (2024–2026) vs. a Sovereign Closed-Loop Architecture (`v1.2`)* | 36 | **ACCEPT** ([receipt](papers/independent_peer_review_verdicts/wave16_peer_review_receipt.json)) |
| 10 | [`Paper10_BlackHole_Math_Graph_Universe_Discovery_Engine_v1.1.pdf`](papers/Paper10_BlackHole_Math_Graph_Universe_Discovery_Engine_v1.1.pdf) — *The Black-Hole Mathematical Knowledge Graph Universe: Cross-Prover Ingestion & PPR Bridge Mining (`v1.1`)* | 25 | **ACCEPT** ([receipt](papers/independent_peer_review_verdicts/wave16_peer_review_receipt.json)) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
```

### 1. Verify MIPLIB 2017 `genus-sym-g62-2` (`OPT = -38`)

Download the canonical raw instance `genus-sym-g62-2.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (expected SHA-256 `fa5e5a27ac21e571f6561fc9a26b6148f0c88276e656baf1cd51633cd3168d2e`) and run:

```bash
python3 -O miplib2017_zib_package/genus-sym-g62-2/verify_genus_certificate.py \
  --mps genus-sym-g62-2.mps.gz \
  --cert miplib2017_zib_package/genus-sym-g62-2/genus-sym-g62-2_cert_bundle.json.gz \
  --sol miplib2017_zib_package/genus-sym-g62-2/genus-sym-g62-2_sol5_38.sol.gz
```

### 2. Verify MIPLIB 2017 `xmas10` & `xmas10-2` (`OPT = -497`, Overflow-Proof 4-Bit DP)

Download the canonical raw instances `xmas10.mps.gz` (`145390d1...`) and `xmas10-2.mps.gz` (`6d47c225...`) from [miplib.zib.de](https://miplib.zib.de/) and run:

```bash
g++ -O3 -std=c++20 miplib2017_zib_package/xmas10_and_xmas10-2/referee8_cleanroom_xmas10_dp.cpp -o referee8_dp
./referee8_dp --selftest-9comp

python3 -O miplib2017_zib_package/xmas10_and_xmas10-2/referee8_verify_xmas10_cleanroom.py \
  --mps xmas10.mps.gz \
  --cert miplib2017_zib_package/xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol miplib2017_zib_package/xmas10_and_xmas10-2/xmas10_sol2_497.sol.gz \
  --dp-bin ./referee8_dp --workers 4

python3 -O miplib2017_zib_package/xmas10_and_xmas10-2/referee8_verify_xmas10_cleanroom.py \
  --mps xmas10-2.mps.gz \
  --cert miplib2017_zib_package/xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol miplib2017_zib_package/xmas10_and_xmas10-2/xmas10-2_exact_497.sol.gz \
  --dp-bin ./referee8_dp --workers 4
```

### 3. Verify `C_1a >= 1403/1000 = 1.403` (100% Pure Python Stdlib `Fraction`, Zero Floats)

```bash
python3 -O teorth_world_records/wave15_c1a_1403_wr_sound_verified/referee8_verify_c1a_cleanroom.py \
  --cert teorth_world_records/wave15_c1a_1403_wr_sound_verified/c1a_1403_super_certs.json.gz \
  --workers 4
```

### 4. Verify `C_83a` Wirsing GKW Constant to **300 Exact Digits** (FLINT Arb or C99 + GNU MPFR)

```bash
# Engine 1 (python-flint 650-dps Arb ball arithmetic + 4/4 negative controls):
python3 -O teorth_world_records/wave13_breaker_f_5wr_300digits_sound_verified/scripts/verify_83a_engine1_flint.py

# Engine 2 (Standalone C99 + GNU libmpfr 2200-bit directed rounding + 4/4 negative controls):
gcc -O3 -Wall teorth_world_records/wave13_breaker_f_5wr_300digits_sound_verified/scripts/verify_83a_engine2_c99.c -lmpfr -lm -o verify_83a_c99
./verify_83a_c99 teorth_world_records/wave13_breaker_f_5wr_300digits_sound_verified/certificates/c83a_double_wr_cert.json /tmp/c83a_receipt.json
```

### 5. Verify Any of the `115` Lean 4.33.1 Proof Modules

Inside a Lake workspace configured with `lean4_modules/lean-toolchain` (`leanprover/lean4:v4.33.1`) and `lean4_modules/lakefile.toml` (Mathlib `v4.33.1`):

```bash
lake env lean lean4_modules/07_wave15_miners_hi_erdos939_wow23_rh_bridges/Erdos939PowerfulSumsClosure.lean
```

---

## Citation

If you use these proofs, certificates, Lean 4 modules, or manuscripts in academic research, please cite the archival Zenodo `v1.1` deposit (or use GitHub's "Cite this repository" widget powered by [`CITATION.cff`](CITATION.cff)):

```bibtex
@dataset{iordanis_2026_ntua_breakthroughs_v1_1,
  author       = {Iordanis, Stylianos},
  title        = {Certified Mathematical Breakthroughs Archive (v1.1): Three Uncontested MIPLIB 2017 Global Closures, 34 teorth/optimizationproblems World Records (C\_1a >= 1.403), 115 Kernel-Verified Lean 4.33.1 Modules, srg(85,42,20,21) Closures, and 10 Independently Refereed Papers},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {1.1},
  doi          = {10.5281/zenodo.25199634},
  url          = {https://doi.org/10.5281/zenodo.25199634},
  note         = {National Technical University of Athens (NTUA); ORCID: 0000-0002-1217-5591; Concept DOI: https://doi.org/10.5281/zenodo.25161966}
}
```

---

## License

This repository is dual-licensed (see [`LICENSE`](LICENSE)):
- **Creative Commons Attribution 4.0 International (`CC-BY-4.0`)** for all academic papers (`papers/*.pdf`), datasets, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT License (`MIT`)** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 formalization modules (`lean4_modules/**/*.lean`).
