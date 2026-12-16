# ZIB / MIPLIB 2017 Reviewer Verification Guide — `v1.3` (FIVE Uncontested Global Closures + `ns1690781` Exact Primal Repair — `100% SOUND_VERIFIED`)

**Author:** Stylianos Iordanis (National Technical University of Athens, NTUA · ORCID `0000-0002-1217-5591`)  
**Date:** December 16, 2026 (`v1.3` upgrade under Concept DOI `https://doi.org/10.5281/zenodo.25161966`, superseding `v1.0` `10.5281/zenodo.25161967`, `v1.1` `10.5281/zenodo.25199634`, and `v1.2` `10.5281/zenodo.25275957`)  
**Scope:** **FIVE (5)** uncontested MIPLIB 2017 `open-v31` global optimality closures (`genus-sym-g62-2 = -38`, `xmas10 = -497`, `xmas10-2 = -497`, `neos-3695882-vesdre = 518.5`, and **NEW #5 `graph40-20-1rand = -15`**), PLUS Tier-2 exact zero-violation primal repair (`-929.710622405999629`, `0 / 11,181` row violations) and `1,402 / 1,404`-box exact rational partial refutation on **`ns1690781`** (global closure explicitly open/in progress). Zero proprietary solver code is required or included; every closure is independently `SOUND_VERIFIED` by zero-shared-code Hostile Referee Suites 6, 8, #9A, & #10A directly from raw `.mps.gz` (`0` `assert` statements across all bundled Python scripts; verified identically under `python3` and `python3 -O`).

---

## 0. Verify Bundle Cryptographic Integrity

```bash
sha256sum -c SHA256SUMS.txt
```

---

## 1. NEW GLOBAL OPTIMALITY CLOSURE #5: `graph40-20-1rand` (`OPT_EXACT = -15` — `SOUND_VERIFIED` Referee Suite #10A)

- **MIPLIB 2017 Attribution:** Submitter **Michael Bastubbe**; M. Bergner, M. E. Lübbecke, and J. T. Witt, *"A Branch-Price-and-Cut Algorithm for Packing Cuts in Undirected Graphs"*, ACM J. Exp. Algorithmics **21** (2016), Article 1.2, `doi:10.1145/2851492`.
- **Official Instance SHA-256 (`graph40-20-1rand.mps.gz`):**
  - Compressed: `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649` (`3,013,954` B)
  - Decompressed: `51e65fd80117bfa399b769e8a57d86e1e715386fdaa7164122f316cb4b5ca6ba` (`35,014,192` B)
- **Prior Standing:** `open-v31` (`miplib2017-v38.solu`: `=best= -15`; `LLM4MIP` Oct 2026: `open`, `final_primal = -15`, `final_dual = null`, `"-15 published, graph identity not certified"`; `COPT-10h` dual `-134.42884`, `88.8%` gap).
- **Exact Structural Equivalence (`0 / 99,067` Raw Rows Unaccounted):** Exhaustive `fractions.Fraction` audit of all `99,067` raw MPS rows, `31,243` binary columns, and **`345,557` constraint nonzeros** (`345,714` total including `157` objective nonzeros) proves exact equivalence to Maximum Disjoint Cut Packing on a `40`-vertex, `151`-unique-edge (`157` edge slots, `6` reverse-parallel pairs) graph, with every objective coefficient an integer (`OPT in Z`).
- **Exact Primal Witness (`graph40-20-1rand_exact_neg15.sol.gz`, `624` B, SHA-256 `ecc0b4238a47afea7f035f67cd16daff3692d59bc4abb7a15cca89df53ce8599`):** `EXACT_OBJ = -15`, `0 / 99,067` row violations, `0 / 31,243` bound/integrality violations.
- **Bit-Exact CNF & Dual Strict-LRAT Refutation of `K = 16` (Two Independent Proofs):**
  - Independently reconstructed `K = 16` CNF (`3,626` variables, `29,571` clauses: anchor + nonempty + XOR + AMO + strict-lex) matches `graph40-20-1rand_k16.cnf.gz` (`100,083` B, raw SHA-256 `16d853c6732ef50e0a2c7d942b9a01557efb8246d672d07e5a17564523db0937`) byte-for-byte.
  - **Proof A (`JordanSolver` canonical CertSAT, `graph40-20-1rand_k16_jordansolver.lrat.gz`, `93,966` B, raw `330,440` B, SHA-256 `28a6b37ea4543896d28a7424e0350d2d525f87650b4fa0334acb78cb90d6969e`):** `0.724 s`, `1,088` conflicts (`-10.0%` vs `CaDiCaL`), `330,440 B` raw LRAT (`-20.3%` smaller than `CaDiCaL`!).
  - **Proof B (`CaDiCaL` cross-check, `graph40-20-1rand_k16.lrat.gz`, `133,705` B, raw `414,634` B, SHA-256 `9e7e981275452be2a35f146d5ea3b022748e8683bd8f8ea214c6fc1fa81fc707`):** `1,209` conflicts.
  - Both proofs are verified in **zero-dependency pure Python stdlib** (strict pure-RUP LRAT verifier inside `referee10a_verify_g40.py`, ~`0.3 s`, plus optional `--lrat-bin /path/to/lrat-check-strict` for triple C verification); Referee #10A rejected **`12 / 12` forged certificate attacks** under `python3 -O` (and Closer C's independent canary rejected `18 / 18` runs across `python3` & `-O`).

```bash
# Zero-dependency pure-Python strict RUP + exact Fraction raw-MPS verification (~8-12 s):
python3 -O graph40-20-1rand/referee10a_verify_g40.py \
  --mps graph40-20-1rand.mps.gz \
  --sol graph40-20-1rand/graph40-20-1rand_exact_neg15.sol.gz \
  --cnf graph40-20-1rand/graph40-20-1rand_k16.cnf.gz \
  --lrat-js graph40-20-1rand/graph40-20-1rand_k16_jordansolver.lrat.gz \
  --lrat-cad graph40-20-1rand/graph40-20-1rand_k16.lrat.gz \
  --cert graph40-20-1rand/graph40-20-1rand_opt_neg15_cert.json

# Optional: add `--lrat-bin /path/to/lrat-check-strict` to also run external C LRAT checkers.
# Adversarial forgery canary suite (expected: 2/2 clean PASS, 12/12 forged attacks REJECTED):
python3 -O graph40-20-1rand/referee10a_canary_g40.py --mps graph40-20-1rand.mps.gz
```

---

## 2. TIER-2 PARTIAL PROGRESS (GLOBAL CLOSURE OPEN): `ns1690781` Exact Primal Repair & `1,402 / 1,404`-Box Refutation (`SOUND_VERIFIED` Referee #10A)

- **Epistemic Disclosure:** `ns1690781` is **NOT** claimed globally closed in `v1.3` — global closure remains explicitly open/in progress; ONLY two surviving open boxes remain: **`Box (15, 10, 3)`** and **`Box (16, 10, 3)`** (indices `0` and `78` in `ns169_1404_sweep.json`).
- **Certified Zero-Violation Exact Primal Repair (`ns1690781_partial_exact/ns1690781_exact_primal_sol6_repaired.json`, `4,653` B, SHA-256 `a281902945e143571adb6c53999533b6e0c9fff882a797f13d15aeb0d12d80f1`):** Repairs official MIPLIB `sol6` (`3.05e-17` decimal-truncation drift) to **`EXACT_OBJ = -738552211289458219712349696281 / 794389343834921233334000000` (`-929.710622405999629`)** with **`0 / 11,181` exact rational row violations** and **`0 / 5,736` bound/integrality violations** against raw `ns1690781.mps.gz` (`73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`).
- **Certified `1,402 / 1,404`-Box Exact Rational Refutation:** Full `50.28 MiB` LP dual certificate `ns169_1404_lp_duals.json.gz` (SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`) is bundled bit-identically inside the companion Zenodo `v1.3` Giga-Dump (`02b_NS1690781_FULL_1404_DUALS_ARCHIVE/`), proving `1,402 / 1,404` boxes (`249` Pigeonhole Farkas + `1,153` Neumaier–Shcherbina LP duals, tightest refuted `Box (17, 10, 3)` margin `+1.694925`) strictly exceed `-929.710622405999629` and establishing certified exact rational global floor **`-935.3798517091583`** (Referee #10A independent outward exact `-935.3798517090489`; `6 / 6` forged attacks rejected under `python3 -O`).

```bash
# With ns169_1404_lp_duals.json.gz from Zenodo v1.3 Giga-Dump (02b_NS1690781_FULL_1404_DUALS_ARCHIVE/):
python3 -O ns1690781_partial_exact/referee10a_verify_ns169.py \
  --mps ns1690781.mps.gz \
  --primal ns1690781_partial_exact/ns1690781_exact_primal_sol6_repaired.json \
  --duals ns169_1404_lp_duals.json.gz

# Adversarial forgery canary suite (expected: 2/2 clean PASS, 6/6 forged attacks REJECTED):
python3 -O ns1690781_partial_exact/referee10a_canary_ns169.py \
  --mps ns1690781.mps.gz \
  --primal ns1690781_partial_exact/ns1690781_exact_primal_sol6_repaired.json \
  --duals ns169_1404_lp_duals.json.gz
```

---

## 3. GLOBAL OPTIMALITY CLOSURES #1–#4 (Carry-Forward from `v1.0`–`v1.2`, `100% SOUND_VERIFIED`)

### Closure #1: `genus-sym-g62-2` (`OPT = -38` — `SOUND_VERIFIED` Referee Suite 6)
- **Official Instance SHA-256 (`genus-sym-g62-2.mps.gz`):** `fa5e5a27ac21e571f6561fc9a26b6148f0c88276e656baf1cd51633cd3168d2e`
- *Positional arguments (`raw_model.mps.gz cert_bundle.json.gz`):*
```bash
python3 -O genus-sym-g62-2/verify_genus_certificate.py \
  genus-sym-g62-2.mps.gz \
  genus-sym-g62-2/genus-sym-g62-2_cert_bundle.json.gz
```

### Closures #2 & #3: `xmas10` & `xmas10-2` (`OPT = -497` — `SOUND_VERIFIED` Referee Suite 8)
- **Official Instance SHA-256s:** `xmas10.mps.gz` `145390d17984c22c426e82b45f63ede4e311f5f064a1e99c3222b9fee87ef414`; `xmas10-2.mps.gz` `6d47c225fcef5745db70fd0f6adbeafc6a0b23f6edbd253be895c16042e5ee45`
- **Option A — Hostile Referee #8 Clean-Room Verifier (checks raw MPS, exact primal `.sol.gz`, 192-state Boolean B&B partition, and 4-bit C++20 DP replay):**
```bash
g++ -O3 -std=c++20 xmas10_and_xmas10-2/referee8_cleanroom_xmas10_dp.cpp -o referee8_dp && ./referee8_dp --selftest-9comp
python3 -O xmas10_and_xmas10-2/referee8_verify_xmas10_cleanroom.py \
  --mps xmas10.mps.gz --cert xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol xmas10_and_xmas10-2/xmas10_sol2_497.sol.gz --dp-bin ./referee8_dp --workers 4
python3 -O xmas10_and_xmas10-2/referee8_verify_xmas10_cleanroom.py \
  --mps xmas10-2.mps.gz --cert xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol xmas10_and_xmas10-2/xmas10-2_exact_497.sol.gz --dp-bin ./referee8_dp --workers 4
```
- **Option B — Standalone Single-File Zero-Trust B&B Dual Verifier (`verify_xmas10_bb_w15.py`):**
```bash
g++ -O3 -std=c++17 xmas10_and_xmas10-2/xmas10_half16_replay_hardened_v1_1.cpp -o xmas10_replay
python3 -O xmas10_and_xmas10-2/verify_xmas10_bb_w15.py \
  xmas10.mps.gz xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json ./xmas10_replay 4
python3 -O xmas10_and_xmas10-2/verify_xmas10_bb_w15.py \
  xmas10-2.mps.gz xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json ./xmas10_replay 4
```

### Closure #4: `neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2` — `SOUND_VERIFIED` Referee Suite #9A)
- **Official Instance SHA-256 (`neos-3695882-vesdre.mps.gz`):** `d4659d6d0d325d2e1d9603da22265545f0e2e32f1ac88f901c416d8d663ede4f`
- *Epistemic precision note:* Closes the exact zero-violation integer MIP (`518.5`, matching `LLM4MIP`'s `[517.4, 518.5]` lattice convention); explicitly distinguished from `v38.solu`'s `1e-6 × M=30,000` floating-point big-M relaxation (`518.0526`).
```bash
g++ -O3 -std=c++20 -fopenmp neos-3695882-vesdre/referee9a_exact_dp.cpp -o referee9a_dp
python3 -O neos-3695882-vesdre/referee9a_full_verifier.py \
  --mps neos-3695882-vesdre.mps.gz \
  --sol neos-3695882-vesdre/neos-3695882-vesdre_exact_518_5.sol.gz \
  --cert neos-3695882-vesdre/neos-3695882-vesdre_opt518_5_bcp_cert.json.gz \
  --dp-bin ./referee9a_dp --threads 4
```

### Bonus Structural Theorem: `liu` Parity Obstruction
Formalized in Lean 4.33.1 (`MiplibLiuParityAndCornerWalkSoundness.lean`): every one of the 66 rectangle sides is even, proving $S^*$ is even, eliminating $S = 1075$, and collapsing `liu` to a single `537 x 537` decision problem.
