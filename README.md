# NTUA Certified Mathematical Breakthroughs Archive (`v2.16`, December 21, 2026)

[![Zenodo v1.7 Live DOI](https://img.shields.io/badge/Zenodo%20v1.7%20DOI-10.5281%2Fzenodo.25316224-007ec6.svg)](https://doi.org/10.5281/zenodo.25316224)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-97%2F97%20Across%2079%20Constants%20%C2%B7%209%20LIVE%20WRs-brightgreen.svg)](teorth_world_records/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20Closures%20%2B%20ns1690781%20Exact%20WR-success.svg)](miplib2017_zib_package/)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-252%20modules%20%C2%B7%20101%2F101%20CI--Green%20PRs%20%C2%B7%2088%20Merged%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![Refereed Papers](https://img.shields.io/badge/Papers%20%26%20Proposals-11%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr))  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**Priority GitHub Release (`v2.16` — [Release Notes](RELEASE_NOTES_v2.16.md)):**
1. **FOUR BRAND-NEW LIVE WORLD RECORDS — `WR #94` `C_51a` (`2,100` Digits, Unconditional Tier-1 LB), `WR #95` `C_21c` (`1,000` Digits, Unconditional Rouché LB + Disclosed Cond. `[Ray2026f]` Thm 2.2 UB), `WR #96` `C_48a` (`3,000` Digits, Unconditional Two-Sided, Brand-New 79th Constant!), & `WR #97` `C_59a` (`1,000` Digits, Unconditional Tier-1 UB) → `97 / 97` Historically Certified `teorth/optimizationproblems` World Records Across `79` Distinct Constants (`13` Held on BOTH Sides, `0` Retractions Across `25` Independent Referee Suites):**
   - **`WR #96` — `C_48a` (1D Convex Sub-Gaussian Comparison Constant `[DP2026]`, Brand-New 79th Constant, 100% Unconditional Tier 1 on BOTH Sides):** Self-contained positive-term Kummer `erfc` + all `[DP2026]` Theorem 1 sufficiency & explicit extremizer stop-loss checks certifying **`3,000` decimal digits (`2,999` shared fractional digits, `width = 10^-3000`, `+2,995` new certified digits on BOTH sides over live `[DP2026]` `≈ 5.33386`; `0` open PRs)**; dual zero-float verified on Windows `python-flint Arb` (`python3 -B -O`, `0` `assert`s) AND WSL Linux `Julia 1.12.7` `Arblib.jl` (`396.74 MiB` peak RSS) with **`10 / 10` adversarial negative controls REJECTED on BOTH engines**.
   - **`WR #94` — `C_51a` (Erdős Problem #513 Maximum-Term Constant, 100% Unconditional Tier-1 LB):** 5-pillar global concavity & complement proof for the explicit dyadic Gaussian witness $f_q$ (`|q| ≈ 0.280254 < 1`, `[HT2026]` Thm 2.8) certifying **`2,100` decimal digits (`+2,000` new digits over live `[Tir2026-51a-v2]` 100d LB and `+2,083`d over unstarred `[Du2026-51a]`; `0` open PRs)**; dual zero-float verified (`421.81 MiB` peak RSS, **`10 / 10` NCs REJECTED on BOTH engines**).
   - **`WR #95` — `C_21c` (de Bruijn–Newman Constant of Davenport–Heilbronn $D(s)$):** Self-contained analytic-strip Poisson summation (`eta = 1/4`, `h = 1/1950`, `N_q = 4193`) certifying **`1,000` decimal digits (`width = 10^-1000`)** — **100% Unconditional Tier-1 LB** via complex-disc Rouché (`+880` new digits over live `[Tir2026-21c-v2]` 120d LB, zero reliance on `[Ray2026f]`) + **companion 2D real Krawczyk double-zero UB** (`+970` new digits over `[Ray2026f]` 30d box, **explicitly disclosed conditional** on `[Ray2026f]` Theorem 2.2 global nonreal-zero exclusion; `0` open PRs); dual zero-float verified (`394.71 MiB` peak RSS, **`10 / 10` NCs REJECTED on BOTH engines**).
   - **`WR #97` — `C_59a` (Bohr Radius for the Bidisc $K_2$, 100% Unconditional Tier-1 UB):** Exact integer Pythagorean unitary colligation + explicit finite Schur witness $f_E \in S_2$ (`E = 10^1030`, `N = 2,000`, 560-digit exact rational $t$) certifying **`1,000` decimal digits (`+900` new digits over live `[Tir2026-59a-v3]` 100d UB and `+961`d over unstarred `[Feng2026g]`; `0` open PRs)**; dual zero-float verified (`374.25 MiB` peak RSS, **`10 / 10` NCs REJECTED on BOTH engines**).
   - Headlines **NINE STILL-LIVE UNCONTESTED WORLD RECORDS** verified against live `main` `5196f843` (`2026-12-21`, all `18/18` live open PRs audited, **`0` open PRs on all nine**): **`WR #96` `C_48a` (`3,000`d)**, **`WR #94` `C_51a` (`2,100`d)**, **`WR #92` `C_16a` (`2,058` frac d)**, **`WR #91` `C_83a` (`1,087`d)**, **`WR #93` `C_21b` (`1,000`d)**, **`WR #95` `C_21c` (`1,000`d)**, **`WR #97` `C_59a` (`1,000`d)**, **`WR #87` `C_36a <= 0.633131865`**, and **`WR #65` `C_89a <= 0.030138829`**!
2. **`101 / 101` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs (`88` MERGED, `13` Open, `0` Rejected) & `252` Standalone Zero-`sorry` Lean `4.33.1` Modules (`171,260` lines · `5,589` proved declarations):** Spotless **`101 / 101` LIVE CI-GREEN** record across all submitted PRs `#304537`..`#329437` — including flagship Tier-1 full proof PR [`#329437`](https://github.com/lefttosolve2/open-math-agents/pull/329437) (`mo-389948`, first smooth projective Fermat/Hesse cubic elliptic curve abelian variety group scheme in Mathlib `4.33.1`, Run [`50725437832`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50725437832) `"verdict": "accepted"`) and PR [`#329433`](https://github.com/lefttosolve2/open-math-agents/pull/329433) (`oeis-a217016.R1`, Run [`50739901407`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50739901407) `completed/success`), paired with Rust `nanoda_bin v0.4.33` dual-kernel audits of **`HesseGroupLawKernelCore.lean`** (`2,482` decls) and **`TeorthC103aHeilbronnWR.lean`** (`1,946` decls, $C_{103a} \ge 1/5558$). Combined with queued PR #6 (`oeis-a362006.R1.H1.lean`), **`102` PR `.lean` files** are bundled bit-identically.
3. **Academic Manuscripts (`11` Refereed Papers + DAIDALOS `v2.2`):** Includes **Paper 11 (`Frontier Certified Math Software Stack`, `26` pp., PDF + `.tex` + `references.bib`, `0` leaks, `0` `??`)** under [`papers/paper11_frontier_certified_math_stack/`](papers/paper11_frontier_certified_math_stack/) alongside all 10 prior refereed PDFs & DAIDALOS `v2.2`.
4. **Carry-Forward Untouched Certified Assets:** **MIPLIB 2017 `open-v31` `ns1690781` Exact-Rational Dual Lower Bound WR (`-512749152876815431 / 549755813888000 ≈ -932.6852757600417`, `0.31995%` gap, `1,403/1,404` `viprchk`, `5/5` `.vipr.gz` live; global optimality strictly open)** + **5 certified MIPLIB 2017 closures** + **`srg(85,42,20,21)` strict-LRAT closures** + Black-Hole Memgraph Waves 18H–18K receipts.  
*(Builds atop LIVE GitHub `v2.15` [`0000d101`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.15) [Editorial Referee #45 `8/8 ACCEPT`, CI Run [`50814816228`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50814816228) `completed/success`], LIVE `v2.14` [`32405b58`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.14) [Ref #44 `8/8 ACCEPT`, CI Run [`50795060111`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50795060111)], LIVE `v2.0`–`v2.13`, & LIVE Zenodo `v1.7` [`10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224).)*  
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

## Executive Highlights (`v2.16`)

| Pillar | Certified Result (`v2.16`, December 21, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **NEW `v2.16`: `teorth/optimizationproblems` World Records (`97 / 97` Across `79` Constants)** | **`97 / 97` historically certified world-record bounds across `79` distinct constants (`13` held on BOTH sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — headlined by **NINE STILL-LIVE UNCONTESTED WORLD RECORDS** against live `main` `5196f843` (`2026-12-21`, `0` open PRs on all nine): **NEW `WR #96` `C_48a` (`3,000`d, `width 10^-3000`, 100% Unconditional Tier 1 on BOTH sides, `+2,995`d on BOTH sides; brand-new 79th constant!)**, **NEW `WR #94` `C_51a` (`2,100`d, 100% Unconditional Tier-1 LB, `+2,000`d over `[Tir2026-51a-v2]`)**, **LIVE `WR #92` `C_16a` (`2,058` frac d, `width 3 × 10^-2060`, 100% Unconditional)**, **LIVE `WR #91` `C_83a` (`1,087`d, 100% Unconditional)**, **LIVE `WR #93` `C_21b` (`1,000`d: unconditional LB + cond. `[Ray2026e]` Thm 2.1 UB)**, **NEW `WR #95` `C_21c` (`1,000`d, `width 10^-1000`: 100% Unconditional Tier-1 Rouché LB `+880`d over `[Tir2026-21c-v2]` + disclosed cond. 2D Krawczyk UB `+970`d on `[Ray2026f]` Thm 2.2)**, **NEW `WR #97` `C_59a` (`1,000`d, 100% Unconditional Tier-1 UB, `+900`d over `[Tir2026-59a-v3]`)**, **LIVE `WR #87` `C_36a <= 0.633131865`**, and **LIVE `WR #65` `C_89a <= 0.030138829`** | **`0` retractions across `25` Independent Referee Suites** (`24` `teorth` + MIPLIB Referee #26); **`WR #94`–`#97`** dual zero-float verified in-repo on Windows `python-flint Arb` (`python3 -B -O`, `0` `assert`s) AND WSL Linux `Julia 1.12.7` `Arblib.jl` (peak RSS `374.25`–`421.81 MiB <= 2,048 MiB`) with **`10 / 10` adversarial negative controls REJECTED on all 8 runs**; `0` `assert`s across **`113/113` hardened `teorth` `.py` + `65/65` whitelisted `.jl`** | [`teorth_world_records/`](teorth_world_records/) |
| **Lean 4.33.1 Formal Mathematics (`252` Modules) & `101 / 101` LIVE CI-GREEN `lefttosolve` PRs (`88` MERGED)** | **`252` kernel-verified modules** (`171,260` lines · `5,589` proved declarations · `1,626` `#print axioms`) — led by **Tier-1 Closer (`3` modules `#250`–`#252`, `+5,395` L, `+143` decls: `Mo389948AbelianPushforward.lean` [PR `#329437` full Tier-1 proof, Run `50725437832` `"verdict": "accepted"`], `HesseGroupLawKernelCore.lean`, `TeorthC103aHeilbronnWR.lean`) + Batch 21 (`#245`–`#249`, `+2,184` L, `+54` decls; ALL `5/5` PRs `#329428`–`#329433` LIVE CI-GREEN incl. `#329433` Run `50739901407` `completed/success`)** — reaching **`101 / 101` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs** (`88` MERGED, `13` Open, `0` Rejected) + queued PR #6 (`102` PR `.lean` files) | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (all `main` & `OMA.solution` theorems strictly within `{propext, Classical.choice, Quot.sound}`); `-D maxHeartbeats=200000`, `#oma_guard`, & `tools/lint.py` verified; zero-shared-code Rust `nanoda_bin v0.4.33` dual-kernel PASS on `HesseGroupLawKernelCore` (`2,482` decls) & `TeorthC103aHeilbronnWR` (`1,946` decls); Dual-CAS (`WolframScript 15.0` + `FLINT/GMPY2`/SymPy) & Dual OpenCode Go `APPROVE` | [`lean4_modules/`](lean4_modules/) |
| **Academic Manuscripts & HPC Proposal (`11` Papers + DAIDALOS `v2.2`)** | **Paper 11 (`A Dual-Verified 63-Tool Frontier Computer-Assisted Proof Stack and Portable Cross-Agent Skill`, `26` pp., PDF + `.tex` + `references.bib`, `0` leaks)** alongside **10 prior refereed academic papers** (incl. Paper 9 `v2.1` [`46` pp.], Paper 10 `v2.0` [`33` pp.], Paper 8 `v1.2` [`32` pp.]) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF (`12` PDFs total in archive) | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)** across all `12/12` bundled PDFs (`Paper 11` PDF `909ba9c1...` + `.tex` `4a6272c5...` + `references.bib` `baddd116...`; all `12/12` PDFs strictly untouched in `v2.16`) | [`papers/`](papers/) |
| **MIPLIB 2017 `open-v31` Closures & `ns1690781` Exact-Rational Dual Bound WR** | **`ns1690781` Exact-Rational Dual Lower Bound WR (`ZIB v1.4`, strictly untouched):** $d^*_{\text{exact}} = -\frac{512749152876815431}{549755813888000} \approx -932.6852757600417$ (`0.31995%` exact gap, `16/16` shards beating LLM4MIP `-932.721305`; global optimality strictly open) + **`1,403/1,404` opening boxes machine-checked** (`5/5` archived `.vipr.gz` live `< 50 MiB`, `9,139/9,139` derivations). **PLUS 5 certified global optimality closures:** `genus-sym-g62-2` (`-38`), `neos-3695882-vesdre` (`1037/2`), `xmas10` (`-497`), `xmas10-2` (`-497`), and `graph40-20-1rand` (`-15`). | **`100% SOUND_VERIFIED`** by Hostile Referee Suites 6, 8, #9A, #10A, & #26 (`34/34` MIPLIB `.py` verifiers have `0` AST `assert`s; `369/369` MIPLIB `SHA256SUMS.txt` strictly untouched) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Receipts, Provenance & Cryptographic Integrity** | Full `SHA256SUMS.txt` (`1,663` entries across `1,664` tracked files; MIPLIB `SHA256SUMS.txt` `369` entries; max `21.62 MiB < 50 MiB`), `RELEASE_NOTES_v2.16.md`, `GITHUB_v2_16_PROVENANCE.json`, Referee #9A..#40 reports & receipts (incl. [`referee_40_hunter_nu/`](audits_and_manifests/referee_40_hunter_nu/REFEREE40_PASS2_VERDICT.md)), `lefttosolve_submissions/` (ALL `101` live CI-green PRs + queued PR #6 + Batch 1–21 & Tier-1 reports), and GitHub Actions CI (`v2.16`) | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML/TeX/Bib/log files (**`65` whitelisted `.jl` verifiers**, **`147` hardened Python `-O` verifiers** [`113` `teorth` + `34` MIPLIB]) and all `12` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. BRAND-NEW `v2.16` LIVE WRs #94–#97: Verify `C_51a` (2,100d), `C_21c` (1,000d), `C_48a` (3,000d, New 79th Constant!), & `C_59a` (1,000d)

```bash
# WR #94 — C_51a (Erdos #513 Maximum-Term Constant, 2,100 digits, 100% unconditional Tier-1 LB):
cd teorth_world_records/wave24_wr94_c51a_erdos513_2100digits
python3 -B -O verify_c51a_independent.py cert_c51a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c51a_engine2.jl cert_c51a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

# WR #95 — C_21c (Davenport-Heilbronn de Bruijn-Newman, 1,000d: unconditional Rouche LB + cond. [Ray2026f] Thm 2.2 UB):
cd ../wave24_wr95_c21c_davenport_heilbronn_1000digits
python3 -B -O verify_c21c_independent.py cert_c21c.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c21c_engine2.jl cert_c21c.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

# WR #96 — C_48a (1D Convex Sub-Gaussian [DP2026], 3,000 digits, width 10^-3000, 100% unconditional BOTH sides):
cd ../wave25_wr96_c48a_subgaussian_3000digits
python3 -B -O verify_c48a_independent.py cert_c48a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c48a_engine2.jl cert_c48a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

# WR #97 — C_59a (Bohr Radius for the Bidisc K_2, 1,000 digits, 100% unconditional Tier-1 UB):
cd ../wave25_wr97_c59a_bidisc_bohr_1000digits
python3 -B -O verify_c59a_independent.py cert_c59a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c59a_engine2.jl cert_c59a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)
```

*(Exact endpoints & receipts: [`wave24_wr94_c51a_erdos513_2100digits/README.md`](teorth_world_records/wave24_wr94_c51a_erdos513_2100digits/README.md) · [`wave24_wr95_c21c_davenport_heilbronn_1000digits/README.md`](teorth_world_records/wave24_wr95_c21c_davenport_heilbronn_1000digits/README.md) · [`wave25_wr96_c48a_subgaussian_3000digits/README.md`](teorth_world_records/wave25_wr96_c48a_subgaussian_3000digits/README.md) · [`wave25_wr97_c59a_bidisc_bohr_1000digits/README.md`](teorth_world_records/wave25_wr97_c59a_bidisc_bohr_1000digits/README.md) · Full `97/97` `teorth` guide: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_97_WORLD_RECORDS_v2_16.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_97_WORLD_RECORDS_v2_16.md).)*

### 2. LIVE `v2.15` WRs #92 & #93: Verify `C_16a` (2,058 Frac Digits, Unconditional) & `C_21b` (1,000 Digits)

```bash
# WR #92 — C_16a (Brezis-Gallouet-Wainger on T^2, 2,058 shared frac digits, width 3e-2060, 100% unconditional):
cd teorth_world_records/wave23_wr92_c16a_bgw_2058digits
python3 -B -O verify_c16a_independent.py cert_c16a.json   # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c16a_engine2.jl cert_c16a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

# WR #93 — C_21b (Epstein Zeta Q_15 de Bruijn-Newman, 1,000 digits, unconditional Rouche LB + cond. 2D Krawczyk UB):
cd ../wave23_wr93_c21b_epstein_1000digits
python3 -B -O verify_c21b_independent.py cert_c21b.json   # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c21b_engine2.jl cert_c21b.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)
```

*(Exact endpoints & receipts: [`wave23_wr92_c16a_bgw_2058digits/README.md`](teorth_world_records/wave23_wr92_c16a_bgw_2058digits/README.md) · [`wave23_wr93_c21b_epstein_1000digits/README.md`](teorth_world_records/wave23_wr93_c21b_epstein_1000digits/README.md) · Full `97/97` `teorth` guide: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_97_WORLD_RECORDS_v2_16.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_97_WORLD_RECORDS_v2_16.md).)*

### 3. LIVE `v2.14` WR #91: Verify `C_83a` (Wirsing Constant — 1,087 Shared Digits, Width `252 × 10^-1090`)

```bash
cd teorth_world_records/wave20_wr91_c83a_wirsing_1087digits
# Engine 1 (Zero-Float, Zero-Assert python-flint Arb under -B -O; 10/10 NCs):
python3 -B -O verify_c83a_independent.py cert_c83a.json

# Engine 2 (Independent Zero-Float Julia Arblib.jl; 10/10 NCs):
julia --startup-file=no verify_c83a_engine2.jl cert_c83a.json
```

*(Certificate summary with exact 1,090-digit lower & upper endpoints & dual receipts: [`teorth_world_records/wave20_wr91_c83a_wirsing_1087digits/README.md`](teorth_world_records/wave20_wr91_c83a_wirsing_1087digits/README.md) · Full `97/97` `teorth` guide including live `5196f843` timestamps: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_97_WORLD_RECORDS_v2_16.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_97_WORLD_RECORDS_v2_16.md).)*

### 4. Verify Hunter Nu Pass-2 World Records (`WR #87` – `WR #90`: `C_36a` STILL LIVE WR Ahead of `5196f843`, `C_95a`, `C_22b`, `C_90a`)

```bash
cd teorth_world_records/wave18_hunter_nu_pass2_wrs87_90
# Engine 1 (Zero-Float Pure-Stdlib Python -B -O):
python3 -B -O wr87_c36a/verify_c36a_ub_independent.py wr87_c36a/c36a_ub_cert.json # WR #87 C_36a UB (LIVE WR vs 5196f843, 100% unconditional, 23 NCs)
python3 -B -O wr88_c95a/verify_c95a_ub_independent.py wr88_c95a/c95a_ub_cert.json # WR #88 C_95a UB (valid Dec-18 WR, superseded Dec 20, 26 NCs)
python3 -B -O wr89_c22b/verify_c22b_ub_independent.py wr89_c22b/c22b_ub_cert.json # WR #89 C_22b UB (valid Dec-18 WR, superseded Dec 20, 24 NCs)
python3 -B -O wr90_c90a/verify_c90a_ub_independent.py wr90_c90a/c90a_ub_cert.json # WR #90 C_90a UB (valid Dec-18 WR, superseded Dec 20, 24 NCs)

# Engine 2 (Zero-Float Pure-Base Zero-Import Julia --startup-file=no; 80/80 NIST SHA-256):
julia --startup-file=no wr87_c36a/verify_c36a_ub_engine2.jl wr87_c36a/c36a_ub_cert.json
julia --startup-file=no wr88_c95a/verify_c95a_ub_engine2.jl wr88_c95a/c95a_ub_cert.json
julia --startup-file=no wr89_c22b/verify_c22b_ub_engine2.jl wr89_c22b/c22b_ub_cert.json
julia --startup-file=no wr90_c90a/verify_c90a_ub_engine2.jl wr90_c90a/c90a_ub_cert.json
```

*(Hunter Nu Pass-2 report: [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/HUNTER_NU_REPORT.md`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/HUNTER_NU_REPORT.md) · Referee #40 Pass-2 verdict: [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md).)*

### 5. Verify Any of the `252` Lean 4.33.1 Modules (`171,260` Lines · `5,589` Decls · `101/101` LIVE CI-Green PRs · `88` Merged)

```bash
# Tier-1 Breakthrough Closures (#250-#252; PR #329437 CI Run 50725437832 accepted):
lake env lean lean4_modules/33_wave18_tier1_closer/Mo389948AbelianPushforward.lean
lake env lean lean4_modules/33_wave18_tier1_closer/HesseGroupLawKernelCore.lean
lake env lean lean4_modules/33_wave18_tier1_closer/TeorthC103aHeilbronnWR.lean

# Batch 21 (#245-#249; ALL 5/5 PRs #329428-#329433 LIVE CI-GREEN incl. #329433 Run 50739901407):
lake env lean lean4_modules/32_wave18_lefttosolve_batch21/Mo67057UniformThueEquationsReduction.lean
lake env lean lean4_modules/32_wave18_lefttosolve_batch21/Mo271702SecondStagePrimeGapDensityReduction.lean
lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA216063AdjacentDigitFreePowersReduction.lean
lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA329415LexSevenWindowPrimeSumsReduction.lean
lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA217016SmoothGapGoldbachBroadhurstReduction.lean
```

*(Complete `252`-module & `102`-PR manifest with exact CI Run IDs & URLs: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_16.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_16.md) · Tier-1 Closer report: [`audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md`](audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md) · Batch 21 audit report: [`audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_21_REPORT.md`](audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_21_REPORT.md).)*

### 6. Verify Wave-18S Hunter Mu World Records (`WR #83` – `WR #86`: `C_9a`, `C_22c`, `C_18a`, `C_102a`, LIVE in `v2.7`)

```bash
cd teorth_world_records/wave18_hunter_mu_wrs83_86
python3 -B -O c9a_lb/verify_c9a_lb_independent.py     c9a_lb/c9a_lb_cert.json     # C_9a LB   (20 NCs, 100% unconditional, AH2026C7b)
python3 -B -O c22c_ub/verify_c22c_ub_independent.py   c22c_ub/c22c_ub_cert.json   # C_22c UB  (20 NCs, 100% unconditional, [V2026e])
python3 -B -O c18a_ub/verify_c18a_ub_independent.py   c18a_ub/c18a_ub_cert.json   # C_18a UB  (22 NCs, cond. MIT [U2026]+[Iqb2026h], 15.791 MiB)
python3 -B -O c102a_ub/verify_c102a_ub_independent.py c102a_ub/c102a_ub_cert.json # C_102a UB (24 NCs, cond. MIT [Xia2026] Prop. prop:thmA)
```

*(Hunter Mu report: [`teorth_world_records/wave18_hunter_mu_wrs83_86/HUNTER_MU_REPORT.md`](teorth_world_records/wave18_hunter_mu_wrs83_86/HUNTER_MU_REPORT.md) · Referee #33 Pass 3 verdict: [`audits_and_manifests/referee_33_hunter_mu/REFEREE33_PASS3_VERDICT.md`](audits_and_manifests/referee_33_hunter_mu/REFEREE33_PASS3_VERDICT.md).)*

### 7. Verify Wave-18P Hunter Lambda (`WR #79`–`#82`) & Wave-18N Hunter Kappa (`WR #75`–`#78`)

```bash
cd teorth_world_records/wave18_hunter_lambda_wrs79_82
python3 -B -O c84b_ub/verify_c84b_ub_independent.py c84b_ub/c84b_ub_cert.json
python3 -B -O c4c_ub/verify_c4c_ub_independent.py   c4c_ub/c4c_ub_cert.json
python3 -B -O c13a_ub/verify_c13a_ub_independent.py c13a_ub/c13a_ub_cert.json
python3 -B -O c94a_ub/verify_c94a_ub_independent.py c94a_ub/c94a_ub_cert.json
```

*(Hunter Lambda report: [`teorth_world_records/wave18_hunter_lambda_wrs79_82/HUNTER_LAMBDA_REPORT.md`](teorth_world_records/wave18_hunter_lambda_wrs79_82/HUNTER_LAMBDA_REPORT.md) · Referee #30 Pass 2: [`audits_and_manifests/referee_30_hunter_lambda/REFEREE30_PASS2_VERDICT.md`](audits_and_manifests/referee_30_hunter_lambda/REFEREE30_PASS2_VERDICT.md) · Referee #27 Hunter Kappa: [`audits_and_manifests/referee_27_hunter_kappa/REFEREE_27_HUNTER_KAPPA_REPORT.md`](audits_and_manifests/referee_27_hunter_kappa/REFEREE_27_HUNTER_KAPPA_REPORT.md).)*

### 8. Verify MIPLIB 2017 `ns1690781` Exact-Rational Dual Bound WR & `1,403/1,404` `viprchk` Certification

Download official `ns1690781.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:

```bash
python3 -B -O miplib2017_zib_package/ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
  --raw-mps ns1690781.mps.gz \
  --run-sub-verifiers \
  --require-world-record \
  --check-manifest
```

*(Full instructions for `ns1690781` and all 5 certified MIPLIB closures: [`miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md`](miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md) and [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md).)*

### 9. Build or Read Paper 11 (`Frontier Certified Math Software Stack`, `26` pp.)

- Compiled PDF: [`papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf) (`26` pp., `751,264` B, SHA-256 `909ba9c1...`, `0` `??`, `0` leaks)
- LaTeX & BibTeX sources: [`paper11_frontier_certified_math_stack.tex`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.tex) · [`references.bib`](papers/paper11_frontier_certified_math_stack/references.bib)

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/**/*.pdf`, `.tex`, `.bib`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
