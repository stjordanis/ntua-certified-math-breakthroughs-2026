# ZIB / MIPLIB 2017 Reviewer Verification Guide — `v1.2` (FOUR Uncontested Global Closures — `100% SOUND_VERIFIED`)

**Author:** Stylianos Iordanis (National Technical University of Athens, NTUA · ORCID `0000-0002-1217-5591`)  
**Date:** December 16, 2026 (`v1.2` upgrade under Concept DOI `https://doi.org/10.5281/zenodo.25161966`, superseding `v1.0` `10.5281/zenodo.25161967` and `v1.1` `10.5281/zenodo.25199634`)  
**Scope:** FOUR (4) uncontested MIPLIB 2017 `open-v31` global optimality closures (`genus-sym-g62-2`, `xmas10`, `xmas10-2`, **`neos-3695882-vesdre`**). Zero proprietary solver code is required or included; every closure is independently `SOUND_VERIFIED` by zero-shared-code Hostile Referee Suites 6, 8, & #9A directly from raw `.mps.gz` (`0` `assert` statements; verified identically under `python3` and `python3 -O`).

---

## 0. Verify Bundle Cryptographic Integrity

```bash
sha256sum -c SHA256SUMS.txt
```

---

## 1. GLOBAL OPTIMALITY CLOSURE #1: `genus-sym-g62-2` (`OPT = -38` — `SOUND_VERIFIED` Referee Suite 6)

- **Official Instance SHA-256 (`genus-sym-g62-2.mps.gz`):** `fa5e5a27ac21e571f6561fc9a26b6148f0c88276e656baf1cd51633cd3168d2e`
- **Dual Proof:** $L=9$ corner-clique short-walk relaxation + exact corner-branching B&B (`24/24` subtrees, `1,056` exact-integer leaves, worst margin `0.000304`), proving `OPT >= -38`.
- **Primal Witness (`genus-sym-g62-2_sol5_38.sol.gz`):** `EXACT_OBJ = -38`, `0 / 78,467` non-triangle row violations (`1e-15` on 5 triangle rows from raw MPS `-0.333333333333333` truncation of `-1/3`).

```bash
python3 -O genus-sym-g62-2/verify_genus_certificate.py \
  --mps genus-sym-g62-2.mps.gz \
  --cert genus-sym-g62-2/genus-sym-g62-2_cert_bundle.json.gz \
  --sol genus-sym-g62-2/genus-sym-g62-2_sol5_38.sol.gz

python3 genus-sym-g62-2/canary_genus_verifier.py \
  --mps genus-sym-g62-2.mps.gz \
  --cert genus-sym-g62-2/genus-sym-g62-2_cert_bundle.json.gz
# Expected: 0 / 10 forged attacks accepted
```

---

## 2. GLOBAL OPTIMALITY CLOSURES #2 & #3: `xmas10` & `xmas10-2` (`OPT = -497` — `SOUND_VERIFIED` Referee Suite 8)

- **Official Instance SHA-256s:**
  - `xmas10.mps.gz`: `145390d17984c22c426e82b45f63ede4e311f5f064a1e99c3222b9fee87ef414`
  - `xmas10-2.mps.gz`: `6d47c225fcef5745db70fd0f6adbeafc6a0b23f6edbd253be895c16042e5ee45`
- **Dual Proof (`xmas10_and_xmas10_2_opt497_bb_cert.json`, SHA-256 `85bc6c23c363682c0be30e804eaf77fab3b8673fa111d0cb545b15e30367c7fd`):** Root equality `R3742` + 10-leaf seam B&B (`192/192` states covered, `0` gaps/overlaps; worst leaf `497,963,355 / 1,000,000 < 498`) replayed by two independent overflow-proof **4-bit** C++20 engines (`--selftest-9comp`, `__int128`).
- **Primal Witnesses:** `xmas10_sol2_497.sol.gz` (`0 / 9,080` exact `Fraction` violations) & `xmas10-2_exact_497.sol.gz` (`0 / 8,184` violations).

```bash
g++ -O3 -std=c++20 xmas10_and_xmas10-2/referee8_cleanroom_xmas10_dp.cpp -o referee8_dp
./referee8_dp --selftest-9comp

python3 -O xmas10_and_xmas10-2/referee8_verify_xmas10_cleanroom.py \
  --mps xmas10.mps.gz \
  --cert xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol xmas10_and_xmas10-2/xmas10_sol2_497.sol.gz --dp-bin ./referee8_dp --workers 4

python3 -O xmas10_and_xmas10-2/referee8_verify_xmas10_cleanroom.py \
  --mps xmas10-2.mps.gz \
  --cert xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol xmas10_and_xmas10-2/xmas10-2_exact_497.sol.gz --dp-bin ./referee8_dp --workers 4

python3 -O xmas10_and_xmas10-2/referee8_canary_xmas10.py \
  --mps xmas10.mps.gz \
  --cert xmas10_and_xmas10-2/xmas10_and_xmas10_2_opt497_bb_cert.json \
  --sol xmas10_and_xmas10-2/xmas10_sol2_497.sol.gz --dp-bin ./referee8_dp
# Expected: 13 / 13 forged attacks REJECTED (0 accepted)
```

---

## 3. NEW GLOBAL OPTIMALITY CLOSURE #4: `neos-3695882-vesdre` (`OPT_EXACT = 518.5 = 1037/2` — `SOUND_VERIFIED` Referee Suite #9A)

- **Official Instance SHA-256 (`neos-3695882-vesdre.mps.gz`):**
  - Compressed: `d4659d6d0d325d2e1d9603da22265545f0e2e32f1ac88f901c416d8d663ede4f` (`3,141,364` B)
  - Decompressed: `76edcc47cf037cdc0f2e9d4b255e91e334eb93b6ca5e7747ba2aa60d21fadc7d` (`22,972,067` B)
- **Epistemic Precision Note (`518.5` Exact Zero-Violation MIP vs. `v38.solu` `518.052609`):** Published `v38.solu` (`518.0526087188509`) relies on MIPLIB's `1e-6` integrality tolerance multiplied by the model's `M = 30,000` big-M travel-time constraints (`0.03` duration shortcut per fractional arc). Matching `LLM4MIP`'s exact-integer lattice convention (`[517.4, 518.5]`), our certificate proves exact zero-violation global optimality (`OPT_EXACT = 518.5 = 1037/2`, `0` primal/row/integrality tolerance); it does not bound `1e-6`-infeasible fractional solutions below `518.5`.
- **Exact `0.1`-Lattice & Total Unimodularity (TU) Proof:** Verified directly across all `191,504` raw MPS rows, `598,125` nonzeros, and `6,135` variable bounds (`5,955` difference rows + `205` unit rows on $T \ge 0$, all data in $\frac{1}{10}\mathbb{Z}$) $\implies \mathrm{OPT}_{\mathrm{EXACT}} \in \frac{1}{10}\mathbb{Z}$.
- **Dual Proof (`neos-3695882-vesdre_opt518_5_bcp_cert.json.gz`, `5,254` B, SHA-256 `65505045818a60c9439d67ed7f22c69a19878a71ae1819e04ca563e06c923b96`):** `31` nodes (`15` arc branches, `16` leaves, max depth `7`, partition measure `1/1`), `205` rank-1 3-customer Subset-Row cuts ($\mu_S \le 0$, `v_row_int = 0 <= 0`), worst exact Lagrangian bound **`5,184,004,245 / 10,000,000 = 518.4004245 > 518.4`** (strict margin `+0.0004245`), verified using sound `ng+prev` relaxation $M_{\mathrm{new}} = (M \cap N(v)) \cup \{v\} \cup \{u\} \subseteq \mathrm{visited}(P)$ and exact `(E, D, U)` minimum-duration DP (`__int128` checked integer arithmetic, zero heuristics, zero `U == 1500` shortcut).
- **Primal Witness (`neos-3695882-vesdre_exact_518_5.sol.gz`, `387` B, SHA-256 `c0ff216873ec5f4811bfc90afddcf65fff2cc8eba9770b254257dc3372639722`):** `EXACT_OBJ = 1037/2 = 518.5`, `0 / 191,504` row violations, `0 / 6,135` bound violations, `0 / 5,955` binary violations.

```bash
# Engine A (Independent Zero-Shared-Code Referee #9A — C++20 __int128 DP + Python Fraction, ~22-25 s):
g++ -O3 -std=c++20 -fopenmp neos-3695882-vesdre/referee9a_exact_dp.cpp -o referee9a_dp
python3 -O neos-3695882-vesdre/referee9a_full_verifier.py \
  --mps neos-3695882-vesdre.mps.gz \
  --sol neos-3695882-vesdre/neos-3695882-vesdre_exact_518_5.sol.gz \
  --cert neos-3695882-vesdre/neos-3695882-vesdre_opt518_5_bcp_cert.json.gz \
  --dp-bin ./referee9a_dp --threads 4

# Optional Brute-Force Check (ZERO backward completion pruning, exact match on all 16 leaves):
python3 -O neos-3695882-vesdre/referee9a_full_verifier.py \
  --mps neos-3695882-vesdre.mps.gz \
  --sol neos-3695882-vesdre/neos-3695882-vesdre_exact_518_5.sol.gz \
  --cert neos-3695882-vesdre/neos-3695882-vesdre_opt518_5_bcp_cert.json.gz \
  --dp-bin ./referee9a_dp --threads 4 --no-bwd

# Engine B (Second Disjoint Textbook Verifier + 18-Run Forgery Canary Suite):
g++ -O3 -std=c++20 neos-3695882-vesdre/vesdre_replay_independent.cpp -o vesdre_replay
python3 -O neos-3695882-vesdre/verify_vesdre_bcp_certificate.py \
  neos-3695882-vesdre.mps.gz neos-3695882-vesdre/vesdre_opt_cert.json ./vesdre_replay 4
python3 -O neos-3695882-vesdre/canary_vesdre_verifier.py \
  neos-3695882-vesdre.mps.gz neos-3695882-vesdre/vesdre_opt_cert.json \
  neos-3695882-vesdre/verify_vesdre_bcp_certificate.py ./vesdre_replay
# Expected: 2/2 clean PASS, 0/18 forged runs accepted
```

---

## 4. BONUS STRUCTURAL THEOREM: `liu` Parity Obstruction

Formalized in Lean 4.33.1 (`MiplibLiuParityAndCornerWalkSoundness.lean`): every one of the 66 rectangle sides is even, proving $S^*$ is even, eliminating $S = 1075$, and collapsing `liu` to a single `537 x 537` decision problem.
