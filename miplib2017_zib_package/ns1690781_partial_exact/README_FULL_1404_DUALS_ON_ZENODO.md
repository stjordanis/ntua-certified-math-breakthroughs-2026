# `ns1690781` Full 1,404-Box Exact Rational LP Dual Certificate Archive (Tier-2 Partial Progress)

- **File:** `ns169_1404_lp_duals.json.gz` (`52,719,344` bytes / `50.28 MiB`)
- **SHA-256:** `877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa`
- **Epistemic Status (`MATH-INV-01`):** **Tier 2 Certified Partial Progress (`SOUND_VERIFIED` Hostile Referee #10A)** — certifies `1,402 / 1,404` exact rational box refutations (`249` Pigeonhole Farkas infeasible + `1,153` Neumaier–Shcherbina LP duals strictly above exact primal `-929.710622405999629`, tightest refuted `Box (17, 10, 3)` margin `+1.694925`), leaving ONLY two surviving open boxes **`Box (15, 10, 3)`** and **`Box (16, 10, 3)`** (indices `0` and `78` in `ns169_1404_sweep.json`) with certified exact rational global floor **`-935.3798517091583`** (Referee #10A independent outward exact `-935.3798517090489`). **Global optimality closure of `ns1690781` remains explicitly OPEN / IN PROGRESS.**
- **Why in `02b_NS1690781_FULL_1404_DUALS_ARCHIVE/`:** Bundled bit-identically in the Zenodo `v1.3` Giga-Dump while keeping the companion ZIB submission ZIP compact (`~3 MiB`) and keeping every file in the mirrored GitHub repository strictly under GitHub's `50 MiB` cap.
- **Independent Verification & Canary Commands (`python3 -O`):**
  ```bash
  python3 -O 02_MIPLIB_2017_ZIB_REVIEWER_PACKAGE_v1_3/ns1690781_partial_exact/referee10a_verify_ns169.py \
    --mps ns1690781.mps.gz \
    --primal 02_MIPLIB_2017_ZIB_REVIEWER_PACKAGE_v1_3/ns1690781_partial_exact/ns1690781_exact_primal_sol6_repaired.json \
    --duals 02b_NS1690781_FULL_1404_DUALS_ARCHIVE/ns169_1404_lp_duals.json.gz

  python3 -O 02_MIPLIB_2017_ZIB_REVIEWER_PACKAGE_v1_3/ns1690781_partial_exact/referee10a_canary_ns169.py \
    --mps ns1690781.mps.gz \
    --primal 02_MIPLIB_2017_ZIB_REVIEWER_PACKAGE_v1_3/ns1690781_partial_exact/ns1690781_exact_primal_sol6_repaired.json \
    --duals 02b_NS1690781_FULL_1404_DUALS_ARCHIVE/ns169_1404_lp_duals.json.gz
  ```
