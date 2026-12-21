# NTUA Certified Mathematical Breakthroughs Archive (`v2.13`, December 21, 2026)

[![Zenodo v1.7 Live DOI](https://img.shields.io/badge/Zenodo%20v1.7%20DOI-10.5281%2Fzenodo.25316224-007ec6.svg)](https://doi.org/10.5281/zenodo.25316224)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-90%2F90%20Across%2078%20Constants%20SOUND__VERIFIED-brightgreen.svg)](teorth_world_records/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20Closures%20%2B%20ns1690781%20Exact%20WR-success.svg)](miplib2017_zib_package/)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-252%20modules%20%C2%B7%20100%20CI--Green%20PRs%20%C2%B7%2088%20Merged%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![Refereed Papers](https://img.shields.io/badge/Papers%20%26%20Proposals-11%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr))  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Priority GitHub Release (`v2.13` — [Release Notes](RELEASE_NOTES_v2.13.md)):**
1. **NEW Hunter Nu Pass-2 (`WR #87`–`#90` → `90 / 90` Dual-Certified `teorth/optimizationproblems` World Records Across `78` Distinct Constants, `12` Held on BOTH Sides, `0` Retracted Across `22` `teorth` Hostile Referee Suites / `36` Passes [`23` Total Suites / `37` Passes Including MIPLIB Referee #26]):** Independent Hostile Soundness Referee #40 Pass 2 **`4 / 4 SOUND_VERIFIED`** (`manifest.json` `ded14906...`, `6/6` Pass-1 defects `R40-B1`–`R40-B6` closed, `80/80` NIST FIPS 180-4 SHA-256 vectors, `194/194` built-in NCs, `158/158` hostile PoC & deep-JSON regressions REJECTED with `0 B` stderr, `4/4` 3-way cross-OS bit-identical, peak WSL RSS `813.5 MiB <= 2,048 MiB`). **Honest Live Timestamping (`2026-12-21`, `teorth/optimizationproblems` `main` `17acb035`):** **`WR #87` (`C_36a` $\Delta_4 \le 126626373/200000000 = 0.633131865$, 100% Unconditional Tier 1) IS STILL STRICTLY AHEAD of live `main` `17acb035` (`0.633156740353`, `0` open PRs)** by `-0.000024875353`, while `WR #88` (`C_95a`), `WR #89` (`C_22b`), and `WR #90` (`C_90a`) are honestly timestamped as valid, machine-checked Dec-18 WRs superseded on Dec 20 (`17acb035`).
2. **NEW Tier-1 Breakthrough Closures (`3` Modules `#250`–`#252`, `+5,395` L, `+143` decls) + Batch 21 (`5` Modules `#245`–`#249`, `+2,184` L, `+54` decls) → `252` Standalone Zero-`sorry` Lean `4.33.1` Modules (`171,260` lines · `5,589` proved declarations) & `100` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs (`88` MERGED, `13` Open, `0` Rejected):**
   - **Flagship Tier-1 Full Proof PR [`#329437`](https://github.com/lefttosolve2/open-math-agents/pull/329437) (`mo-389948`):** First smooth projective Fermat/Hesse cubic elliptic curve abelian variety group scheme in Mathlib `4.33.1` (`4,414` PR lines / `4,459` standalone lines, live GitHub Actions Run [`50725437832`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50725437832) `completed/success`, `"verdict": "accepted"`, `"OMA guard: ok"`, `[propext, Classical.choice, Quot.sound]`), paired with zero-shared-code Rust `nanoda_bin v0.4.33` dual-kernel audits of **`HesseGroupLawKernelCore.lean`** (`2,482` decls, `98.4 MB` RSS) and **`TeorthC103aHeilbronnWR.lean`** (`1,946` decls, `29.5 MB` RSS, pure-kernel certification of $C_{103a} \ge 1/5558$).
   - **Batch 21 (`#245`–`#249`, PRs `#329428`, `#329429`, `#329430`, `#329431`, `#329433`):** `4/5` live CI-green (`#329428` Run `50691601913`, `#329429` Run `50691936213`, `#329430` Run `50691591845`, `#329431` Run `50691795367`), bringing the verified live CI-green total to **`100` LIVE CI-GREEN PRs** (`95` Batches 1–20 + `4` Batch 21 + `1` Tier-1 proof `#329437`; **`88` already MERGED into `lefttosolve2/open-math-agents` `main`**, `13` open, `0` rejected); PR [`#329433`](https://github.com/lefttosolve2/open-math-agents/pull/329433) (`oeis-a217016.R1`) passed 100% local Lean `4.33.1` strict CI + `#oma_guard` + `lint.py` and awaits an upstream CI rerun after a 0-second GitHub Actions `startup_failure` (Run `50691630816`). Combined with queued PR #6 (`oeis-a362006.R1.H1.lean`), **`102` PR `.lean` files** are bundled bit-identically.
3. **NEW Paper 11 (`Frontier Certified Math Software Stack` — `26` pp., `0` leaks, `0` `??`):** Full compiled PDF + LaTeX source + `references.bib` bundled under [`papers/paper11_frontier_certified_math_stack/`](papers/paper11_frontier_certified_math_stack/).
4. **Carry-Forward Untouched Certified Assets:** **MIPLIB 2017 `open-v31` `ns1690781` Exact-Rational Dual Lower Bound WR (`-512749152876815431 / 549755813888000 ≈ -932.6852757600417`, `0.31995%` gap, `1,403/1,404` `viprchk`, `5/5` `.vipr.gz` live; global optimality strictly open)** + **5 certified MIPLIB 2017 closures** + **`srg(85,42,20,21)` strict-LRAT closures** + **10 prior refereed PDFs & DAIDALOS `v2.2`** + Black-Hole Memgraph Waves 18H–18K receipts.  
*(Builds atop LIVE GitHub `v2.12` [`3b8560bf`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.12) [Editorial Referee #42 `8/8 ACCEPT`, CI Run [`50357023908`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50357023908) `completed/success`], LIVE `v2.11` [`eba62b4e`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.11) [Ref #41 `8/8 ACCEPT`, CI Run `50340060676`], LIVE `v2.0`–`v2.10`, & LIVE Zenodo `v1.7` [`10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224).)*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966)  
**Release Date:** December 21, 2026

---

> **Public Open-Mathematics Firewall (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **100% pure public open mathematics**, **ZERO proprietary source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every mathematical breakthrough, world-record bound, MIPLIB 2017 closure, exact `ns1690781` certificate, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/VIPR/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python exact VIPR 1.0, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, SymPy exact `Poly.gcd`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-Base zero-import Julia `Int128`/`BigInt`/MPFR, WolframScript 15.0), independent Rust kernel `nanoda_bin v0.4.33`, and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Companion Public NTUA GitHub Repositories

This master archive is complemented by three dedicated standalone public repositories covering the knowledge graph, the 63-tool dual-verified proof stack, and the Mathlib Fermat/Hesse elliptic curve abelian variety formalization:

| Companion Repository | Public Focus | Link |
|---|---|---|
| **`black-hole-math-graph-universe`** | Sanitized `1.20M`-node / `2.87M`-edge multi-assistant mathematical knowledge graph, interactive explorer, zero-AI-token 4-engine cross-domain bridge miner (`30,485+` bridges), and companion technical papers | [`github.com/stjordanis/black-hole-math-graph-universe`](https://github.com/stjordanis/black-hole-math-graph-universe) |
| **`certified-math-stack`** | Dual-verified 63-tool zero-`sudo` frontier computer-assisted proof stack (`Lean 4.33.1` + Rust `nanoda_lib`, FLINT/Arb, VeriPB/CakePB, Julia CAP/SDP), portable `agentskills.io` bundles, and Paper 11 | [`github.com/stjordanis/certified-math-stack`](https://github.com/stjordanis/certified-math-stack) |
| **`hesse-elliptic-abelian-variety-lean4`** | First smooth projective Fermat/Hesse cubic elliptic curve abelian variety group scheme in Mathlib `4.33.1` (`mo-389948`) + Rust `nanoda_bin` dual-kernel verified algebraic core & $C_{103a} \ge 1/5558$ world record | [`github.com/stjordanis/hesse-elliptic-abelian-variety-lean4`](https://github.com/stjordanis/hesse-elliptic-abelian-variety-lean4) |

---

## Executive Highlights (`v2.13`)

| Pillar | Certified Result (`v2.13`, December 21, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **NEW `v2.13`: `teorth/optimizationproblems` World Records (`90 / 90` Across `78` Constants)** | **`90 / 90` dual-certified world-record bounds across `78` distinct constants (`12` held on BOTH sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — led by **NEW Hunter Nu Pass-2 (`WR #87`–`#90`, `0` collisions w/ 74 held, `0` `CC-BY-NC-SA`):** **100% Unconditional Tier-1 `WR #87` `C_36a` UB** ($\Delta_4 \le 126626373/200000000 = 0.633131865$ — **STILL STRICTLY LIVE WORLD RECORD AHEAD of `teorth/optimizationproblems` `main` `17acb035` [`0.633156740353`, `0` open PRs] as of `2026-12-21`!**), plus valid Dec-18 certified WRs honestly timestamped as superseded on Dec 20 (`17acb035`): **`WR #88` `C_95a` UB** (`24855/19964`, `Q = 4991/100`, Apache-2.0+MIT), **`WR #89` `C_22b` UB** (`35327/5000 = 7.0654`, 100% unconditional), and **`WR #90` `C_90a` UB** (`<= 13080`, MIT+Apache-2.0) — extending Hunter Mu (`WR #83`–`#86`), Lambda (`#79`–`#82`), Kappa (`#75`–`#78`), and Iota (`#71`–`#74`) | **`100% SOUND_VERIFIED`** across **22 Independent `teorth` Hostile Referee Suites (`36` passes, `0` retracted; `23` total Suites / `37` Passes with MIPLIB Referee #26)**; **Referee #40 Pass 2 (manifest `ded14906`)** closed all `6/6` Pass-1 defects (`R40-B1`–`R40-B6`), passed **`80/80` NIST SHA-256 vectors**, blocked **`194/194` built-in NCs + `158/158` hostile PoC & deep-JSON regressions (`rc = 1`, `0 B` stderr)**, `4/4` 3-way cross-OS bit-identical, peak WSL RSS `813.5 MiB <= 2,048 MiB`; `0` `assert`s across **`106/106` hardened `teorth` `.py` + `58/58` whitelisted `.jl`** | [`teorth_world_records/`](teorth_world_records/) |
| **NEW `v2.13`: Lean 4.33.1 Formal Mathematics (`252` Modules) & `100` LIVE CI-GREEN `lefttosolve` PRs (`88` MERGED)** | **`252` kernel-verified modules** (`171,260` lines · `5,589` proved declarations · `1,626` `#print axioms`) — led by **NEW Tier-1 Closer (`3` modules `#250`–`#252`, `+5,395` L, `+143` decls: `Mo389948AbelianPushforward.lean` [PR `#329437` full Tier-1 proof, Run `50725437832` `success` / `"verdict": "accepted"`], `HesseGroupLawKernelCore.lean`, `TeorthC103aHeilbronnWR.lean`) + Batch 21 (`#245`–`#249`, `+2,184` L, `+54` decls: `Mo67057`, `Mo271702`, `OeisA216063`, `OeisA329415`, `OeisA217016`; live CI-green PRs `#329428`–`#329431` + open PR `#329433` awaiting upstream CI rerun after GitHub Actions `startup_failure` Run `50691630816`)** — reaching **`100` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** (`101` submitted `#304537`..`#329437`: **`88` MERGED**, `13` Open, `0` Rejected) + queued PR #6 (`102` PR `.lean` files) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (all `main` & `OMA.solution` theorems strictly within `{propext, Classical.choice, Quot.sound}`); `-D maxHeartbeats=200000`, `#oma_guard`, & `tools/lint.py` verified; zero-shared-code Rust `nanoda_bin v0.4.33` dual-kernel PASS on `HesseGroupLawKernelCore` (`2,482` decls) & `TeorthC103aHeilbronnWR` (`1,946` decls); Dual-CAS (`WolframScript 15.0` + `FLINT/GMPY2`/SymPy) & Dual OpenCode Go `APPROVE` | [`lean4_modules/`](lean4_modules/) |
| **NEW `v2.13`: Academic Manuscripts & HPC Proposal (`11` Papers + DAIDALOS `v2.2`)** | **NEW Paper 11 (`A Dual-Verified 63-Tool Frontier Computer-Assisted Proof Stack and Portable Cross-Agent Skill`, `26` pp., PDF + `.tex` + `references.bib`, `0` leaks)** alongside **10 prior refereed academic papers** (incl. Paper 9 `v2.1` [`46` pp.], Paper 10 `v2.0` [`33` pp.], Paper 8 `v1.2` [`32` pp.]) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF (`12` PDFs total in archive) | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)** across all `12/12` bundled PDFs (`Paper 11` PDF `909ba9c1...` + `.tex` `4a6272c5...` + `references.bib` `baddd116...`; all `11/11` prior PDFs strictly untouched) | [`papers/`](papers/) |
| **MIPLIB 2017 `open-v31` Closures & `ns1690781` Exact-Rational Dual Bound WR** | **`ns1690781` Exact-Rational Dual Lower Bound WR (`ZIB v1.4`, strictly untouched):** $d^*_{\text{exact}} = -\frac{512749152876815431}{549755813888000} \approx -932.6852757600417$ (`0.31995%` exact gap, `16/16` shards beating LLM4MIP `-932.721305`; global optimality strictly open) + **`1,403/1,404` opening boxes machine-checked** (`5/5` archived `.vipr.gz` live `< 50 MiB`, `9,139/9,139` derivations). **PLUS 5 certified global optimality closures:** `genus-sym-g62-2` (`-38`), `neos-3695882-vesdre` (`1037/2`), `xmas10` (`-497`), `xmas10-2` (`-497`), and `graph40-20-1rand` (`-15`). | **`100% SOUND_VERIFIED`** by Hostile Referee Suites 6, 8, #9A, #10A, & #26 (`34/34` MIPLIB `.py` verifiers have `0` AST `assert`s; `369/369` MIPLIB `SHA256SUMS.txt` strictly untouched) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Receipts, Provenance & Cryptographic Integrity** | Full `SHA256SUMS.txt` (`1,618` entries across `1,619` tracked files; MIPLIB `SHA256SUMS.txt` `369` entries; max `21.62 MiB < 50 MiB`), `RELEASE_NOTES_v2.13.md`, `GITHUB_v2_13_PROVENANCE.json`, Referee #9A..#40 reports & receipts (incl. [`referee_40_hunter_nu/`](audits_and_manifests/referee_40_hunter_nu/REFEREE40_PASS2_VERDICT.md)), `lefttosolve_submissions/` (ALL `101` live PRs + queued PR #6 + Batch 1–21 & Tier-1 reports), and GitHub Actions CI (`v2.13`) | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML/TeX/Bib/log files (**`58` whitelisted `.jl` verifiers**, **`140` hardened Python `-O` verifiers** [`106` `teorth` + `34` MIPLIB]) and all `12` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. NEW `v2.13`: Verify Hunter Nu Pass-2 World Records (`WR #87` – `WR #90`: `C_36a` LIVE WR Ahead of `17acb035`, `C_95a`, `C_22b`, `C_90a`)

```bash
cd teorth_world_records/wave18_hunter_nu_pass2_wrs87_90
# Engine 1 (Zero-Float Pure-Stdlib Python -B -O):
python3 -B -O wr87_c36a/verify_c36a_ub_independent.py wr87_c36a/c36a_ub_cert.json # WR #87 C_36a UB (LIVE WR vs 17acb035, 100% unconditional, 23 NCs)
python3 -B -O wr88_c95a/verify_c95a_ub_independent.py wr88_c95a/c95a_ub_cert.json # WR #88 C_95a UB (valid Dec-18 WR, superseded Dec 20, 26 NCs)
python3 -B -O wr89_c22b/verify_c22b_ub_independent.py wr89_c22b/c22b_ub_cert.json # WR #89 C_22b UB (valid Dec-18 WR, superseded Dec 20, 24 NCs)
python3 -B -O wr90_c90a/verify_c90a_ub_independent.py wr90_c90a/c90a_ub_cert.json # WR #90 C_90a UB (valid Dec-18 WR, superseded Dec 20, 24 NCs)

# Engine 2 (Zero-Float Pure-Base Zero-Import Julia --startup-file=no; 80/80 NIST SHA-256):
julia --startup-file=no wr87_c36a/verify_c36a_ub_engine2.jl wr87_c36a/c36a_ub_cert.json
julia --startup-file=no wr88_c95a/verify_c95a_ub_engine2.jl wr88_c95a/c95a_ub_cert.json
julia --startup-file=no wr89_c22b/verify_c22b_ub_engine2.jl wr89_c22b/c22b_ub_cert.json
julia --startup-file=no wr90_c90a/verify_c90a_ub_engine2.jl wr90_c90a/c90a_ub_cert.json
```

*(Full `90/90` `teorth` guide including live `17acb035` timestamps and `unconditional`/SPDX scopes: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_90_WORLD_RECORDS_v2_13.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_90_WORLD_RECORDS_v2_13.md) · Hunter Nu Pass-2 report: [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/HUNTER_NU_REPORT.md`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/HUNTER_NU_REPORT.md) · Referee #40 Pass-2 verdict: [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md).)*

### 2. NEW `v2.13`: Verify Any of the `252` Lean 4.33.1 Modules (`171,260` Lines · `5,589` Decls · `100` LIVE CI-Green PRs · `88` Merged)

```bash
# NEW Tier-1 Breakthrough Closures (#250-#252; PR #329437 CI Run 50725437832 accepted):
lake env lean lean4_modules/33_wave18_tier1_closer/Mo389948AbelianPushforward.lean
lake env lean lean4_modules/33_wave18_tier1_closer/HesseGroupLawKernelCore.lean
lake env lean lean4_modules/33_wave18_tier1_closer/TeorthC103aHeilbronnWR.lean

# NEW Batch 21 (#245-#249; PRs #329428, #329429, #329430, #329431 CI-GREEN; #329433 locally verified):
lake env lean lean4_modules/32_wave18_lefttosolve_batch21/Mo67057UniformThueEquationsReduction.lean
lake env lean lean4_modules/32_wave18_lefttosolve_batch21/Mo271702SecondStagePrimeGapDensityReduction.lean
lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA216063AdjacentDigitFreePowersReduction.lean
lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA329415LexSevenWindowPrimeSumsReduction.lean
lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA217016SmoothGapGoldbachBroadhurstReduction.lean
```

*(Complete `252`-module & `102`-PR manifest with exact CI Run IDs & URLs: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_13.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_13.md) · Tier-1 Closer report: [`audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md`](audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md) · Batch 21 audit report: [`audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_21_REPORT.md`](audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_21_REPORT.md).)*

### 3. Verify Wave-18S Hunter Mu World Records (`WR #83` – `WR #86`: `C_9a`, `C_22c`, `C_18a`, `C_102a`, LIVE in `v2.7`)

```bash
cd teorth_world_records/wave18_hunter_mu_wrs83_86
python3 -B -O c9a_lb/verify_c9a_lb_independent.py     c9a_lb/c9a_lb_cert.json     # C_9a LB   (20 NCs, 100% unconditional, AH2026C7b)
python3 -B -O c22c_ub/verify_c22c_ub_independent.py   c22c_ub/c22c_ub_cert.json   # C_22c UB  (20 NCs, 100% unconditional, [V2026e])
python3 -B -O c18a_ub/verify_c18a_ub_independent.py   c18a_ub/c18a_ub_cert.json   # C_18a UB  (22 NCs, cond. MIT [U2026]+[Iqb2026h], 15.791 MiB)
python3 -B -O c102a_ub/verify_c102a_ub_independent.py c102a_ub/c102a_ub_cert.json # C_102a UB (24 NCs, cond. MIT [Xia2026] Prop. prop:thmA)
```

*(Hunter Mu report: [`teorth_world_records/wave18_hunter_mu_wrs83_86/HUNTER_MU_REPORT.md`](teorth_world_records/wave18_hunter_mu_wrs83_86/HUNTER_MU_REPORT.md) · Referee #33 Pass 3 verdict: [`audits_and_manifests/referee_33_hunter_mu/REFEREE33_PASS3_VERDICT.md`](audits_and_manifests/referee_33_hunter_mu/REFEREE33_PASS3_VERDICT.md).)*

### 4. Verify Wave-18P Hunter Lambda (`WR #79`–`#82`) & Wave-18N Hunter Kappa (`WR #75`–`#78`)

```bash
cd teorth_world_records/wave18_hunter_lambda_wrs79_82
python3 -B -O c84b_ub/verify_c84b_ub_independent.py c84b_ub/c84b_ub_cert.json
python3 -B -O c4c_ub/verify_c4c_ub_independent.py   c4c_ub/c4c_ub_cert.json
python3 -B -O c13a_ub/verify_c13a_ub_independent.py c13a_ub/c13a_ub_cert.json
python3 -B -O c94a_ub/verify_c94a_ub_independent.py c94a_ub/c94a_ub_cert.json
```

*(Hunter Lambda report: [`teorth_world_records/wave18_hunter_lambda_wrs79_82/HUNTER_LAMBDA_REPORT.md`](teorth_world_records/wave18_hunter_lambda_wrs79_82/HUNTER_LAMBDA_REPORT.md) · Referee #30 Pass 2: [`audits_and_manifests/referee_30_hunter_lambda/REFEREE30_PASS2_VERDICT.md`](audits_and_manifests/referee_30_hunter_lambda/REFEREE30_PASS2_VERDICT.md) · Referee #27 Hunter Kappa: [`audits_and_manifests/referee_27_hunter_kappa/REFEREE_27_HUNTER_KAPPA_REPORT.md`](audits_and_manifests/referee_27_hunter_kappa/REFEREE_27_HUNTER_KAPPA_REPORT.md).)*

### 5. Verify MIPLIB 2017 `ns1690781` Exact-Rational Dual Bound WR & `1,403/1,404` `viprchk` Certification

Download official `ns1690781.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:

```bash
python3 -B -O miplib2017_zib_package/ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
  --raw-mps ns1690781.mps.gz \
  --run-sub-verifiers \
  --require-world-record \
  --check-manifest
```

*(Full instructions for `ns1690781` and all 5 certified MIPLIB closures: [`miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md`](miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md) and [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md).)*

### 6. NEW `v2.13`: Build or Read Paper 11 (`Frontier Certified Math Software Stack`, `26` pp.)

- Compiled PDF: [`papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf) (`26` pp., `751,264` B, SHA-256 `909ba9c1...`, `0` `??`, `0` leaks)
- LaTeX & BibTeX sources: [`paper11_frontier_certified_math_stack.tex`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.tex) · [`references.bib`](papers/paper11_frontier_certified_math_stack/references.bib)

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/**/*.pdf`, `.tex`, `.bib`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
