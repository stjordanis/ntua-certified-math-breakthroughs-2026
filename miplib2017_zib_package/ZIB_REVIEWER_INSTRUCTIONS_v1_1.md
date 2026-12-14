# ZIB / MIPLIB 2017 Reviewer Verification Guide — `v1.1` (THREE Uncontested Global Closures — `100% SOUND_VERIFIED`)

**Author:** Stylianos Iordanis (National Technical University of Athens, NTUA · ORCID `0000-0002-1217-5591`)  
**Date:** December 14, 2026 (`v1.1` DOI `https://doi.org/10.5281/zenodo.25199634` · Concept DOI `https://doi.org/10.5281/zenodo.25161966`)  
**Scope:** THREE (3) uncontested MIPLIB 2017 `open-v31` global optimality closures (`genus-sym-g62-2`, `xmas10`, `xmas10-2` — all `open` in MIPLIB 2017 `open-v31` and LLM4MIP Oct 2026). Zero proprietary solver code is required or included; every closure is independently `SOUND_VERIFIED` by zero-shared-code Hostile Referee Suites 6 & 8 directly from raw `.mps.gz`.

---

## 1. GLOBAL OPTIMALITY CLOSURE #1: `genus-sym-g62-2` (`OPT = -38` — `SOUND_VERIFIED` Referee Suite 6)

- **Previous Status:** `open-v31`, COPT 10h dual `-54`, LLM4MIP Oct 2026 `open` `[-40, -38]`.
- **Official Instance SHA-256 (`genus-sym-g62-2.mps.gz`):** `fa5e5a27ac21e571f6561fc9a26b6148f0c88276e656baf1cd51633cd3168d2e`
- **Dual Optimality Proof:** Strengthened corner-clique short-walk relaxation ($L=9$, `3,072` walks, `684` corners, threshold `needed = 172` for `F >= 40`) + exact corner-branching B&B (`24/24` subtrees, `2,088` nodes, `1,056` exact-integer dual leaves). Every leaf is strictly certified below `172` (worst margin `0.000304`), proving `F(pi) <= 38` (`OPT >= -38`).
- **Primal Witness (`genus-sym-g62-2_sol5_38.sol.gz`):** `EXACT_OBJ = -38`, `0` integrality/bound violations, `0 / 78,467` non-triangle row violations, and exact `1e-15` residual on the 5 triangle-face rows strictly due to Beyer's raw MPS `-0.333333333333333` decimal truncation of `-1/3` (matching `TC` grade).

```bash
python3 -O genus-sym-g62-2/verify_genus_certificate.py \
  --mps genus-sym-g62-2.mps.gz \
  --cert genus-sym-g62-2/genus-sym-g62-2_cert_bundle.json.gz \
  --sol genus-sym-g62-2/genus-sym-g62-2_sol5_38.sol.gz

python3 genus-sym-g62-2/canary_genus_verifier.py \
  --mps genus-sym-g62-2.mps.gz \
  --cert genus-sym-g62-2/genus-sym-g62-2_cert_bundle.json.gz
# Expected: 0 / 10 forged runs accepted
```

---

## 2. GLOBAL OPTIMALITY CLOSURES #2 & #3: `xmas10` & `xmas10-2` (`OPT = -497` — `SOUND_VERIFIED` Referee Suite 8)

- **Previous Status:** Both `open-v31` (`xmas10`: COPT-10h `-516.34`, LLM4MIP `-507`, our `v1.0` `-498`; `xmas10-2`: COPT-10h `-515.93`, LLM4MIP `-515`, our `v1.0` `-498`) -> **NOW BOTH CLOSED TO GLOBAL OPTIMALITY `OPT = -497`!**
- **Official Instance SHA-256s:**
  - `xmas10.mps.gz`: `145390d17984c22c426e82b45f63ede4e311f5f064a1e99c3222b9fee87ef414`
  - `xmas10-2.mps.gz`: `6d47c225fcef5745db70fd0f6adbeafc6a0b23f6edbd253be895c16042e5ee45`
- **Dual Optimality Proof (`xmas10_and_xmas10_2_opt497_bb_cert.json`, SHA-256 `85bc6c23c363682c0be30e804eaf77fab3b8673fa111d0cb545b15e30367c7fd`):**
  - Branches at the root on verbatim raw MPS equality `R3742` (`C314 + C429 + C492 == 2`, i.e., `x(10,14)+x(14,9)+x(16,12)=2`), verified identically in BOTH raw MPS files, followed by a compact 10-leaf seam-branching B&B tree (depths `1–5`, `0` open leaves; `192/192` truth-table states covered with `0` gaps and `0` overlaps).
  - Worst leaf exact rational upper bound: **`497,963,355 / 1,000,000 = 497.963355 < 498`** -> integer ceiling `497` -> **`OPT >= -497`**.
- **Overflow-Proof 4-Bit Broken-Profile Replay Upgrade (`v1.1`):**
  - Replaces the legacy `v1.0` 3-bit packing (caught by our own Hostile Referee Suite 6 at `max_nc = 9` on $H=16$) with **two completely independent overflow-proof 4-bit C++ replay engines** (`xmas10_half16_replay_hardened_v1_1.cpp` and Referee Suite 8's zero-shared-code `referee8_cleanroom_xmas10_dp.cpp` with built-in `--selftest-9comp` + `__int128` overflow guard).
  - All `10/10` leaves verified bit-for-bit identical directly from raw `xmas10.mps.gz` (`python3`) and raw `xmas10-2.mps.gz` (`python3 -O`), with **`0/20` (closer) and `0/13` (Referee 8) forged canaries accepted**.
- **Exact Zero-Violation `-497` Primals:** `xmas10_sol2_497.sol.gz` (`0/9,080` row violations) and `xmas10-2_exact_497.sol.gz` (`0/8,184` row violations, exact integer flows `1..496`, eliminating ZIB's `1e-11` floating-point drift on `xmas10-2`).

```bash
# 1. Compile independent overflow-proof 4-bit DP replay engine (either engine):
g++ -O3 -std=c++20 xmas10_and_xmas10-2/referee8_cleanroom_xmas10_dp.cpp -o referee8_dp
./referee8_dp --selftest-9comp   # Confirms 9-component H=16 exactness without overflow!

# 2. Verify all 10 leaves + exact -497 primal on BOTH raw MIPLIB .mps.gz instances (under python3 -O):
python3 -O xmas10_and_xmas10-2/referee8_verify_xmas10_cleanroom.py \
  --mps xmas10.mps.gz \
  --cert xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol xmas10_and_xmas10-2/xmas10_sol2_497.sol.gz \
  --dp-bin ./referee8_dp --workers 4

python3 -O xmas10_and_xmas10-2/referee8_verify_xmas10_cleanroom.py \
  --mps xmas10-2.mps.gz \
  --cert xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol xmas10_and_xmas10-2/xmas10-2_exact_497.sol.gz \
  --dp-bin ./referee8_dp --workers 4

# 3. Run all 13 hostile forged-certificate attacks under python3 -O:
python3 -O xmas10_and_xmas10-2/referee8_canary_xmas10.py \
  --mps xmas10.mps.gz \
  --cert xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol xmas10_and_xmas10-2/xmas10_sol2_497.sol.gz \
  --dp-bin ./referee8_dp
# Expected: 13 / 13 forged attacks REJECTED (0 accepted)
```

---

## 3. BONUS STRUCTURAL THEOREM: `liu` Parity Obstruction
Formalized both in standalone Python and kernel-verified Lean 4.33.1 (`MiplibLiuParityAndCornerWalkSoundness.lean`): every one of the 66 rectangle sides is even, proving $S^*$ is even, eliminating $S = 1075$, and collapsing `liu` to a single `537 x 537` decision problem.
