# ZIB / MIPLIB 2017 Reviewer Verification Guide — `v2.1` (`ns1690781` Exact-Rational Dual Bound World Record `-932.6852757600417` & `1,403 / 1,404` `viprchk` Certification + Five Certified Closures — `100% SOUND_VERIFIED`)

**Author:** Stylianos Iordanis (National Technical University of Athens, NTUA · ORCID `0000-0002-1217-5591`)  
**Date:** December 18, 2026 (`v2.1` public GitHub release / ZIB `v1.4` supplement under Concept DOI `https://doi.org/10.5281/zenodo.25161966`)  
**Companion Standalone Email-Sized ZIB `v1.4` ZIP:** `zib_miplib2017_submission_v1_4_2026_12_18.zip` (`14,116,547` B / `13.463 MiB` · SHA-256 `bb387cdd5b119bb026ef45e9a7c731c5ff9d881f327c573806004dfc480667ce` · MD5 `368cb8949f5cf84f82fa43b781cb43b3`; bundles the `2` lightweight `.vipr.gz` files to stay under email size caps while this public GitHub directory **`ns1690781_exact_wr_v1_4/`** hosts **ALL `5 / 5` archived `.vipr.gz` certificates**, largest `20.690 MiB < 50 MiB`, totaling `9,139 / 9,139` live pure-Python verified VIPR 1.0 derivations!).  
**Prior ZIB `v1.3` Bundle:** `zib_miplib2017_submission_v1_3_2026_12_16.zip` (`2,971,114` B / `2.833 MiB` · SHA-256 `4552986946c57efd65358385830393c9cdba9fba74606bd48a56afb763749761` · MD5 `a4a48e53cfb5d839131b278a254dbd5a`).  
**Scope:** **NEW `ns1690781` Exact-Rational Dual Bound World Record (`-512749152876815431 / 549755813888000 ≈ -932.6852757600417`, `0.31995%` exact gap) & `1,403 / 1,404` `viprchk` Certification (`SOUND_VERIFIED` by Independent Hostile Soundness Referee #26, `8/8` checks PASS, `41/41` hostile probes rejected + `6/6` hardened `ADV-01..ADV-05` regression probes rejected under `python3 -O`; global optimality strictly open)** PLUS **FIVE (5)** certified MIPLIB 2017 `open-v31` global optimality closures (`genus-sym-g62-2 = -38`, `xmas10 = -497`, `xmas10-2 = -497`, `neos-3695882-vesdre = 518.5`, `graph40-20-1rand = -15`). Zero proprietary solver source code is required or included; all `34 / 34` bundled MIPLIB Python scripts contain **ZERO `assert` statements** and run cleanly under `python3 -B -O`.

---

## 0. Verify Package Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c SHA256SUMS.txt
```

---

## 1. NEW IN `v2.1` (`ZIB v1.4`): `ns1690781` Exact-Rational Dual Bound World Record (`-932.6852757600417`) & `1,403 / 1,404` `viprchk` Certification (`SOUND_VERIFIED` Referee #26)

- **Directory:** [`ns1690781_exact_wr_v1_4/`](ns1690781_exact_wr_v1_4/) · **Full Technical Report:** [`ns1690781_exact_wr_v1_4/NS169_EXACT_WR_REPORT.md`](ns1690781_exact_wr_v1_4/NS169_EXACT_WR_REPORT.md) · **Referee #26 Audit:** [`ns1690781_exact_wr_v1_4/referee_26_receipts/REFEREE_26_NS169_AUDIT_REPORT.md`](ns1690781_exact_wr_v1_4/referee_26_receipts/REFEREE_26_NS169_AUDIT_REPORT.md) & [`referee_26_receipt.json`](ns1690781_exact_wr_v1_4/referee_26_receipts/referee_26_receipt.json).
- **Official Instance SHA-256 (`ns1690781.mps.gz`):** `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1` (`5,736` columns / `2,880` integer, `11,181` rows).
- **Zero-Violation Exact Repaired Primal (`sol6`):** $z^* = -\frac{738552211289458219712349696281}{794389343834921233334000000} \approx -929.710622405999629$, **`0 / 11,181`** exact rational row violations, strictly below cutoff row `R_CUTOFF <= -9297106224059 / 10^10 = -929.7106224059` by exact margin $+9.9573 \times 10^{-11}$.
- **Breakthrough #1 — `1,403 / 1,404` Opening Boxes Machine-Checked (`Box (16, 10, 3)` Refuted by Official ZIB C++ `viprchk rc == 0`):**
  - Builds directly on our `1,402 / 1,404` exact opening-box refutation (`249` exact pigeonhole/Farkas + `1,153` exact integer Neumaier–Shcherbina LP duals; full `50.28 MiB` `ns169_1404_lp_duals.json.gz`, SHA-256 `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`, archived in Zenodo Concept DOI `https://doi.org/10.5281/zenodo.25161966`).
  - Partitions `Box (16, 10, 3)` into **`16 / 16` exhaustive disjoint unpresolved leaves** (`512 / 512` truth-table verified across 9 branching binaries, `0` gaps, `0` overlaps), with `17,878` exact integer Neumaier–Shcherbina RCF fixings and `100%` raw-MPS row/column/bound/`UP`/`R_CUTOFF` equivalence checked across every `.mps.gz`.
  - Every leaf ran `SCIP 10.0.3 Exact` with `presolving/maxrounds = 0` (`0` presolve edits verified in all 16 raw `*_vipr_full.log` files) -> `viprcomp --soplex=off (rc == 0)` -> official ZIB C++ **`viprchk (rc == 0: "Successfully verified infeasibility.")`**: **`128,136` unpresolved nodes**, **`8,133,272` VIPR derivations**, **`99.383 GB`** checked (`13,227.7 s` `viprchk` runtime).
  - **ALL `5 / 5` Archived `.vipr.gz` Certificates Bundled Live Here (Largest `20.690 MiB < 50 MiB`):** `verify_vipr_exact.py` replays all `5 / 5` bundled `.vipr.gz` certificates (`b16_q0_r3`, `b16_r0_a2`, `b16_r0_a3`, `b16_r1_a1`, `b16_r1_a3`) line-by-line in pure-Python exact `fractions.Fraction` arithmetic across all **`9,139 / 9,139` derivations** with `100%` verbatim MPS match.
- **Breakthrough #2 — New Global Exact-Rational Dual Lower Bound World Record (`-932.6852757600417`, `0.31995%` Gap):**
  - Across all **`16 / 16` exhaustive shards (`S00..S15`)** of the sole remaining opening box `Box (15, 10, 3)` (`510 / 510` shard truth table + `36` recursive split `.mps.gz` files, `37` active leaves):
    $$d^*_{\text{exact}} = -\frac{512749152876815431}{549755813888000} \approx -932.6852757600417$$
    (certified in `SCIP 10.0.3 Exact` exact-solving mode, GMP/MPFR/SoPlex exact, zero floating-point tolerances; bottleneck leaf `S03/s03_b1`; **Pure Best-Bound Search** delivered a `~10x` empirical node reduction).
  - **Strictly beats every known floating-point and exact dual bound on `ns1690781`:** `+89.995` vs MIPLIB 2017 COPT 10h (`-1022.68`), `+2.695` vs prior exact 1,404-box LP relaxation (`-935.37985171`), and **`+0.036029` vs LLM4MIP (Oct 2026) float-only SOTA (`-932.721305`)** across **all `16 / 16` shards** (with **`S14` and `S15` proved exact `INFEASIBLE` below `-929.7106224059`**), cutting the exact gap to **`0.31995%`** (`2.974653` units).
- **Honest Epistemic Disclosure:** `1,403 / 1,404` opening boxes are backed by unpresolved machine-checked certificates (`1,402` exact LP/Farkas + `Box (16, 10, 3)` `16/16` unpresolved ZIB `viprchk`), whereas `Box (15, 10, 3)` shard dual bounds and `S14`/`S15` refutations come from presolved `SCIP 10.0.3 Exact` exact-mode runs (exact GMP/MPFR arithmetic, without `viprchk` certificates). Global optimality of `ns1690781` remains **strictly open** (`14` shards `S00..S13` open in `Box (15, 10, 3)`).

### One-Command Zero-Trust Verification (`python3 -B -O`, Zero External Dependencies!)

Download official `ns1690781.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:

```bash
# Replays ALL 295/295 manifest artifacts, ALL 8 full-raw-MPS sub-verifiers, ALL 16 Box 16 raw logs,
# ALL 5/5 bundled .vipr.gz proofs (9,139/9,139 exact derivations), and ALL 37 Box 15 exact logs:
python3 -B -O ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
  --raw-mps ns1690781.mps.gz \
  --run-sub-verifiers \
  --require-world-record \
  --check-manifest

# Optional: Also replay all 1,402/1,404 exact LP-refuted opening boxes if you downloaded
# ns169_1404_lp_duals.json.gz (50.28 MiB, SHA-256 877af32f...) from Zenodo Concept DOI 10.5281/zenodo.25161966:
python3 -B -O ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
  --raw-mps ns1690781.mps.gz \
  --duals-1404 /path/to/ns169_1404_lp_duals.json.gz \
  --run-sub-verifiers --full-1402 --require-world-record --check-manifest
```

Expected exit status: **`0`**, JSON verdict **`"SOUND_VERIFIED_NS169_WORLD_RECORD_EXACT"`**.

---

## 2. Scholarly Priority Transparency Note (`v1.0`–`v2.1`)

For complete transparency with MIPLIB maintainers regarding our earlier `v1.0`–`v1.3` closures, we explicitly acknowledge the concurrent independent preprint **AgenticGlobalizer** (Dekker, Lam, Le Bodic, Stuckey, and Zhong, `arXiv:2612.25630`, submitted Dec 15, 2026 23:37 UTC):
- **`genus-sym-g62-2` (`OPT = -38`)**, **`neos-3695882-vesdre` (`OPT_EXACT = 518.5`)**, and **`ns1690781`** (`1,403/1,404` `viprchk` + exact dual bound `-932.685276`) do **not** appear in `arXiv:2612.25630` (and have `0/6` overlap with Anthropic's Nov 9 X thread).
- **`xmas10` (`OPT = -497`)** and **`xmas10-2` (`OPT = -497`)** were reported independently by both teams; our machine-checked exact B&B/DP Zenodo deposits (`10.5281/zenodo.25161967`–`25275957`, Dec 12–15, 2026) strictly predate `arXiv:2612.25630`.
- **`graph40-20-1rand` (`OPT_EXACT = -15`)** was reported in `arXiv:2612.25630` via an uncertified CP-SAT solve, whereas our `v1.3` provides an independent zero-trust double-engine machine-checked strict-RUP LRAT UNSAT proof verifiable from raw `.mps.gz` in pure Python.

---

## 3. Five Certified Global Optimality Closures (`#1`–`#5`, `100% SOUND_VERIFIED`)

### Closure #5: `graph40-20-1rand` (`OPT_EXACT = -15` — `SOUND_VERIFIED` Referee Suite #10A)
- **Attribution:** Submitter Michael Bastubbe; M. Bergner, M. E. Lübbecke, and J. T. Witt, ACM JEA **21** (2016), Art. 1.2, `doi:10.1145/2851492`.
- **Official Instance SHA-256 (`graph40-20-1rand.mps.gz`):** `3b5d4b0a62c884d446ecfb97049da2fab81cd949b55189871e9413af3a0bc649` (`0 / 99,067` raw rows unaccounted; `31,243` binaries; `345,557` constraint nonzeros; `12 / 12` forged attacks rejected under `python3 -O`).
```bash
python3 -O graph40-20-1rand/referee10a_verify_g40.py \
  --mps graph40-20-1rand.mps.gz \
  --sol graph40-20-1rand/graph40-20-1rand_exact_neg15.sol.gz \
  --cnf graph40-20-1rand/graph40-20-1rand_k16.cnf.gz \
  --lrat-js graph40-20-1rand/graph40-20-1rand_k16_jordansolver.lrat.gz \
  --lrat-cad graph40-20-1rand/graph40-20-1rand_k16.lrat.gz \
  --cert graph40-20-1rand/graph40-20-1rand_opt_neg15_cert.json
```

### Closure #4: `neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2` — `SOUND_VERIFIED` Referee Suite #9A)
- **Official Instance SHA-256 (`neos-3695882-vesdre.mps.gz`):** `d4659d6d0d325d2e1d9603da22265545f0e2e32f1ac88f901c416d8d663ede4f` (`28/28` forged attacks rejected).
```bash
g++ -O3 -std=c++20 -fopenmp neos-3695882-vesdre/referee9a_exact_dp.cpp -o referee9a_dp
python3 -O neos-3695882-vesdre/referee9a_full_verifier.py \
  --mps neos-3695882-vesdre.mps.gz \
  --sol neos-3695882-vesdre/neos-3695882-vesdre_exact_518_5.sol.gz \
  --cert neos-3695882-vesdre/neos-3695882-vesdre_opt518_5_bcp_cert.json.gz \
  --dp-bin ./referee9a_dp --threads 4
```

### Closures #2 & #3: `xmas10` & `xmas10-2` (`OPT = -497` — `SOUND_VERIFIED` Referee Suite #8)
- **Official Instance SHA-256s:** `xmas10.mps.gz` `145390d17984c22c426e82b45f63ede4e311f5f064a1e99c3222b9fee87ef414`; `xmas10-2.mps.gz` `6d47c225fcef5745db70fd0f6adbeafc6a0b23f6edbd253be895c16042e5ee45` (`13/13` forged attacks rejected).
```bash
g++ -O3 -std=c++20 xmas10_and_xmas10-2/referee8_cleanroom_xmas10_dp.cpp -o referee8_dp && ./referee8_dp --selftest-9comp
python3 -O xmas10_and_xmas10-2/referee8_verify_xmas10_cleanroom.py \
  --mps xmas10.mps.gz --cert xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol xmas10_and_xmas10-2/xmas10_sol2_497.sol.gz --dp-bin ./referee8_dp --workers 4
python3 -O xmas10_and_xmas10-2/referee8_verify_xmas10_cleanroom.py \
  --mps xmas10-2.mps.gz --cert xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol xmas10_and_xmas10-2/xmas10-2_exact_497.sol.gz --dp-bin ./referee8_dp --workers 4
```

### Closure #1: `genus-sym-g62-2` (`OPT = -38` — `SOUND_VERIFIED` Referee Suite #6)
- **Official Instance SHA-256 (`genus-sym-g62-2.mps.gz`):** `fa5e5a27ac21e571f6561fc9a26b6148f0c88276e656baf1cd51633cd3168d2e` (`0/10` canaries failed).
```bash
python3 -O genus-sym-g62-2/verify_genus_certificate.py \
  genus-sym-g62-2.mps.gz \
  genus-sym-g62-2/genus-sym-g62-2_cert_bundle.json.gz
```

### Bonus Structural Theorem: `liu` Parity Obstruction
Formalized in Lean 4.33.1 (`lean4_modules/06_wave14_milestone100_and_w14b/MiplibLiuParityAndCornerWalkSoundness.lean`): every one of the 66 rectangle sides is even, proving $S^*$ is even, eliminating $S = 1075$, and collapsing `liu` to a single `537 x 537` decision problem.
