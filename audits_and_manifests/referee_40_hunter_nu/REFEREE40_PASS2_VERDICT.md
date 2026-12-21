# Independent Hostile Soundness Referee #40 — Pass-2 Final Verdict Report

**Target Deliverable (Pass-2 Remediated):** [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/`](../../teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/manifest.json) (`15` deliverable files, `0` `__pycache__`)  
**Pinned Pass-2 `manifest.json` SHA-256 (LF):** `ded1490672177bdabacf04d6eb323fa0292448eb3b3e08702ce3dd3de6ca5cca` (`15,648` bytes)  
**Pass-1 Baseline Read-Only Integrity Verified:** `opencode_hunter_nu/` (Pass-1 baseline, unbundled) (`manifest.json` SHA-256 `1493183848aeb866ab5a666cdae8f2354f1191200bbe692f41dd711c4662c609` — 100% unmodified)  
**Audit Date (Pass 2):** `2026-12-21`  
**Live `teorth/optimizationproblems` Baseline Checked:** `main` HEAD `17acb035c4fe21598e2c83649810c93ddb005643` (`2026-12-20T21:35:57Z`, `24` live open PRs scanned)  
**Audit Evidence:** `pass2_final_audit.py`, `stage_static_nist.json`, `stage_replay.json`, `stage_pocs.json`, `win_py_replay.json`, `teorth_live_audit.json`

---

## Executive Verdict: **`4 / 4 SOUND_VERIFIED`** (All `6 / 6` Pass-1 Defects Closed; Verifiers Hardened)

> [!IMPORTANT]
> **HONEST LIVE `teorth/optimizationproblems` STATUS (`main` `17acb035c4fe21598e2c83649810c93ddb005643`, `2026-12-20T21:35:57Z`, `24` open PRs):**
> - **`WR #87` (`C_36a` $\Delta_4 \le 126626373/200000000 = 0.633131865$, Unconditional Tier 1): STILL STRICTLY LIVE WORLD RECORD!** Strictly beats live `main` `17acb035` SOTA `0.633156740353*` (`[Tir2026-36a]`) by **`24875353/1000000000000` (`0.000024875353`)**, with **`0` live open PRs** on `36a`. Ready for immediate publish-first submission!
> - **`WR #88` (`C_95a`), `WR #89` (`C_22b`), `WR #90` (`C_90a`):** Mathematically valid, machine-checked Dec-18 world records (beating Dec-18 `main` `49382f8b` and all `101` open PRs on Dec 18) whose Pass-2 verifiers are now 100% hardened and `SOUND_VERIFIED`, **but superseded on `teorth/optimizationproblems` `main` on Dec 20 (`17acb035`)** by `[Tir2026-95a-v2]` (`24405/19604`), `[Tir2026-22b-v2]` (`69828/10000`), and `[Zhou2026-90a]` (`<= 12999`, plus open `PR #1362 <= 12996*`). Per `MATH-INV-01`, do NOT claim `WR #88–#90` beat live `17acb035`.

### Pass-2 Gate Summary

| Verification Gate | Result | Hard Metric / Evidence |
|---|---|---|
| **Pass-1 Read-Only Integrity** | **PASS** | `opencode_hunter_nu/` `manifest.json` (`14931838...`) and all 12 Pass-1 files bit-identical untouched |
| **Static Hygiene (All 4 WRs + `manifest.json`)** | **PASS** | `0` floats, `0` `assert`/`@assert`, `0` `eval`/`exec`/`compile`/`Meta.parse`, `0` Julia `using`/`import`, `0` non-stdlib Python imports (strictly `copy`, `fractions`, `hashlib`, `math`, `pathlib`, `sys`), `0` JSON duplicate keys, max file `155,848 B` (`0.149 MiB <= 40 MiB`) |
| **NIST FIPS 180-4 SHA-256 Vectors** | **`80 / 80 PASS`** | `40 / 40` Python E1 + `40 / 40` WSL Julia `1.12.7` E2 across all `10` NIST boundary/multi-block/`10^6`'a' vectors |
| **3-Way Cross-OS Bit-Identical Replay (`flock`-locked)** | **`4 / 4 PASS` (`12 / 12` runs)** | `Win Python3 == WSL Python3 == WSL Julia 1.12.7` exact LF stdout SHA-256 match, `rc = 0`, `0 B` stderr on all 12 runs; peak WSL replay RSS `804,552 KB` (`785.7 MiB <= 2,048 MiB`) |
| **Pass-1 Defect Closure (`R40-B1`–`R40-B6`)** | **`6 / 6 CLOSED`** | All 3 Pass-1 `rc == 0` bypasses, 1 cross-engine divergence, 4 stderr tracebacks, uncovered `[2^60, 384·2^60)` tail, Pillar-1 1-ULP midpoint asymmetry, and `Int128` shift/arithmetic guards closed in both E1 and E2 |
| **Hostile PoC & Deep-JSON Regression Suite (`flock`-locked)** | **`158 / 158 PASS` (`0` FAIL)** | Every file in `poc_exploits/` (verbatim + semantically rebased onto Pass-2 certs), all Stage-7 R40 probes, deep JSON bomb (`"["*1200+"0"+"]"*1200`) on all 4 WRs, and 18 boundary overflow probes: **`rc = 1` AND `0 B` stderr on all `158 / 158` runs**, peak RSS `833,024 KB` (`813.5 MiB <= 2,048 MiB`) |
| **Built-In Negative Controls (Per Engine / Both)** | **`97 / 97` (`194 / 194`)** | `WR #87: 23/23`, `WR #88: 26/26`, `WR #89: 24/24`, `WR #90: 24/24` (identical on E1 & E2) |

---

## Per-WR Pass-2 Verdict & Live `17acb035` Status Matrix

| WR | Constant | Certified Bound (Tier) | Math E3 Verdict | Pass-2 Verifier Verdict | Live `teorth` `main` `17acb035` / Open PRs | Live Publish Status (`2026-12-21`) |
|---|---|---|---|---|---|---|
| **WR #87** | `C_36a` ($\Delta_4$) | `126626373/200000000` (`0.633131865`, Unconditional Tier 1) | **`SOUND_VERIFIED`** | **`SOUND_VERIFIED`** (`R40-B4` closed) | `0.633156740353*` `[Tir2026-36a]`, **`0` open PRs** | **LIVE WORLD RECORD** (`-0.000024875353` below `17acb035`) — **PUBLISH NOW** |
| **WR #88** | `C_95a` (Ring Loading) | `24855/19964` (`Q = 4991/100`, Apache-2.0+MIT Tier 1) | **`SOUND_VERIFIED`** | **`SOUND_VERIFIED`** (`R40-B6` closed) | `24405/19604*` `[Tir2026-95a-v2]`, `0` open PRs | Valid Dec-18 WR (`< 24895/19996`), superseded Dec 20 |
| **WR #89** | `C_22b` (Tight Alt. Knot) | `35327/5000` (`7.0654`, Unconditional Tier 1) | **`SOUND_VERIFIED`** | **`SOUND_VERIFIED`** (`R40-B3` closed) | `69828/10000*` `[Tir2026-22b-v2]`, `0` open PRs | Valid Dec-18 WR (`< 7.06712445`), superseded Dec 20 |
| **WR #90** | `C_90a` (Erdős Covering) | `<= 13080` (excludes $d_1 \ge 13081$, MIT+Apache-2.0 Tier 1) | **`SOUND_VERIFIED`** | **`SOUND_VERIFIED`** (`R40-B1/B2/B5/B6` closed) | `<= 12999*` `[Zhou2026-90a]`, open `PR #1362 <= 12996*` | Valid Dec-18 WR (`< 13098`, `< PR #1143 13081`), superseded Dec 20 |

---

## Closure Audit of All Six Pass-1 Defects (`R40-B1` through `R40-B6`)

1. **`R40-B1` (WR #90 `parent_cutoff_K` Bypass) — CLOSED:**
   - Both E1 and E2 enforce `K_parent == sc["K_parent"]` and `1 <= target_upper_bound < K_parent`, plus a built-in negative control.
   - Live regression: `poc1_wr90_skip_13082_13099.json`, `poc_r40_b1_wr90_forged_13078.json`, `poc_r40_b1b_wr90_forged_13070.json`, `wr90_02_R40_B1_cutoff_bypass.json`, and `extra:target_eq_K_parent` all exit **`rc = 1`, `0 B` stderr** on BOTH E1 and E2 (verbatim AND semantically rebased onto the Pass-2 cert: `REJECTED: parent_cutoff_K does not match pinned sonny_schedule K_parent`).
2. **`R40-B2` (WR #90 `tilt_scale_bits` / `perturb_scale_bits` / `H` Overflow & Stderr Tracebacks) — CLOSED:**
   - Both E1 and E2 strictly enforce `32 <= tilt_scale_bits <= 62`, `32 <= perturb_scale_bits <= 112`, `10^10 <= smooth_credit_upper_H <= 10^16`, safe support parameter ranges, `Int128` multiply for `p * n_val`, and catch-all `0 B` stderr exception handling.
   - Live regression: `wr90_03_R40_B2_sbits_65.json`, `wr90_04_R40_B2_pbits_neg5.json`, `poc_r40_b2_pbits_neg5.json`, `sbits_128`, `sbits_neg5`, `pbits_113`, `H_1e17`, `tilt_A_max_2pow100`, `tilt_E_min_neg1000`, `tilt_M_sub_0` all exit **`rc = 1`, `0 B` stderr** on BOTH E1 and E2 with zero cross-engine divergence.
3. **`R40-B3` (WR #89 Julia E2 `Int128` Wraparound, `Int64` Overflows & 1-ULP Pillar-1 Asymmetry) — CLOSED:**
   - Both E1 and E2 strictly enforce `1 <= N <= 10^6`, `1 <= K_ORD <= 64`, `4 <= body_delta_tail_int <= cap_u_hi_int <= 10000`, `1 <= |braid_proj[0]| + |braid_proj[1]| <= 10^6`, `Base.Checked.checked_add`/`checked_sub`/`checked_mul` and explicit `BigInt` overflow bounds in Julia E2, symmetric Pillar-1 derivative evaluation, and `24/24` built-in negative controls.
   - Live regression: `poc3a_wr89_dt_overflow.json`, `poc_r40_b3_exploit_dt9.json`, `wr89_05_R40_B3_dt_overflow.json`, `wr89_11_proj_overflow.json`, `N_2pow62_twists0`, `N_2pow21`, `dt_10001`, `K_ORD_65` all exit **`rc = 1`, `0 B` stderr** on BOTH E1 and E2.
4. **`R40-B4` (WR #87 Julia E2 Unchecked `Int128` Shift & Fixed-Point Guards) — CLOSED:**
   - `verify_c36a_ub_engine2.jl` and `verify_c36a_ub_independent.py` enforce explicit pre-shift magnitude caps on `A_entry`, strict basis bounds (`D2` odd in `[5, 127]`, `L in [1, 64]`, `m in [2, 32]`), `Base.Checked` arithmetic in `add256`/`sceil_shr80`/`mul_up`/`mul_dn`/`iv_add`/`iv_sub`/`iv_scale_int`, `sfloor_shr80` high-word bounds, `BigInt` `A_abs_sum`, and `23/23` built-in negative controls.
   - Live regression: `poc4a_wr87_shift91.json`, `poc_r40_b4_shift92.json`, `wr87_12_R40_B4_shift92.json`, `D2_129`, `A_entry_2pow92` all exit **`rc = 1`, `0 B` stderr** (`REJECTED: A_entry magnitude exceeds safe pre-shift cap`) on BOTH E1 and E2.
5. **`R40-B5` (WR #90 Uncovered `[2^60, 384·2^60)` Tail Domain & Provenance Attribution) — CLOSED:**
   - Both E1 and E2 enforce `(1 << A_max) * (3^B_max) * d2_max * d3_max < (1 << E_max)`; `c90a_ub_cert.json` sets `tilt_E_max = 69` and corrects `mpfr.txt`/`arb.txt` provenance to `Foundation-0/math0` (`Apache-2.0`, `ee0ff6c6...`).
   - Live regression: `poc_r40_b5_*`, `extra:tilt_E_max_60_pass1`, and `extra:tilt_E_max_66` all exit **`rc = 1`, `0 B` stderr** (`REJECTED: E_max too small to cover full tilted averaging support`) on BOTH E1 and E2.
6. **`R40-B6` (WR #88 Disconnected `k_split` Parameter & WR #88/#90 Deep JSON `RecursionError` Tracebacks) — CLOSED:**
   - `c95a_ub_cert.json` replaces hardcoded `"419/10"` in `lra_margin_blocks[18]` & `[43]` with symbolic `"K_SPLIT"` (`EXPECTED_LRA_SHA256 = 928cca93743d5416acb34efdc53956a866a3d9f6ed33416756a6745d46e9bd3d`), binds `K_SPLIT` into both `p_tight` and `p_form`, enforces `k_split >= 418/10 > 0`, adds 2 built-in negative controls (`26/26`), and caps JSON nesting depth at `<= 64` across all 4 WRs (E1 & E2) with catch-all `0 B` stderr handling.
   - Live regression: `poc_r40_b6a_wr88_ksplit_neg1000.json`, `poc_r40_b6b_wr88_forged_Q4981..4990.json`, `wr88_03_ksplit_too_low.json`, `extra:ksplit_0`, `extra:ksplit_417_10`, and all `8` deep JSON bombs (`"["*1200+"0"+"]"*1200` on WR87–WR90 × Py/Jl) exit **`rc = 1`, `0 B` stderr** (`REJECTED: JSON nesting depth exceeded`).

---

## 3-Way Cross-OS Bit-Identical Replay Table (`4 / 4 PASS`, `0 B` Stderr)

| WR | Constant | Win `python -B -O` E1 | WSL `python3 -B -O` E1 (Peak RSS) | WSL Julia `1.12.7` E2 (Peak RSS) | Stderr (3-Way) | Built-In Controls | 3-Way Bit-Identical LF Stdout SHA-256 |
|---|---|---|---|---|---|---|---|
| **WR #87** | `C_36a` (**LIVE WR**) | `rc=0`, `1095.19s` | `rc=0`, `1455.06s` (`24.4 MiB`) | `rc=0`, `103.18s` (`500.7 MiB`) | `0 B / 0 B / 0 B` | `23 / 23` | `c1d8c0cb50a65bec6abc7e64da3a4c8f242b955e73c4ad9291b3ba2c6ae7afea` |
| **WR #88** | `C_95a` | `rc=0`, `48.94s` | `rc=0`, `28.81s` (`26.7 MiB`) | `rc=0`, `17.11s` (`572.7 MiB`) | `0 B / 0 B / 0 B` | `26 / 26` | `5c0bb9b583371e61b5a21c4ce8302d9f910f47c2101448e8d2fa54033e102ca5` |
| **WR #89** | `C_22b` | `rc=0`, `192.89s` | `rc=0`, `103.01s` (`25.3 MiB`) | `rc=0`, `74.17s` (`736.9 MiB`) | `0 B / 0 B / 0 B` | `24 / 24` | `4c6e2f1540b36c5356a7592addfaa26d7b592ecc514f941e2c57e867ea68225c` |
| **WR #90** | `C_90a` | `rc=0`, `189.81s` | `rc=0`, `104.69s` (`85.9 MiB`) | `rc=0`, `116.36s` (`785.7 MiB`) | `0 B / 0 B / 0 B` | `24 / 24` | `f63b83bc098a8866311f7f31e37c70eff5e7c69718129eba54acf6d38269634b` |

- **Hostile PoC Suite Breakdown (`158 / 158 PASS`, `0` FAIL, peak RSS `833,024 KB` = `813.5 MiB <= 2,048 MiB`):**
  - Per-WR: `WR87: 16/16` (`8 Py + 8 Jl`), `WR88: 32/32` (`16 Py + 16 Jl`), `WR89: 34/34` (`17 Py + 17 Jl`), `WR90: 76/76` (`38 Py + 38 Jl`).
  - Per-category: `poc_verbatim: 56/56`, `poc_rebased: 30/30`, `s7_verbatim: 14/14`, `s7_rebased: 14/14`, `deep_json_1200: 8/8`, `extra: 36/36`.

---

## Verified Pass-2 Deliverable Inventory (`15 / 15` Files)

| Relative Path (`opencode_hunter_nu_pass2/`) | Bytes | Verified SHA-256 |
|---|---:|---|
| `manifest.json` | 15,648 | `ded1490672177bdabacf04d6eb323fa0292448eb3b3e08702ce3dd3de6ca5cca` |
| `HUNTER_NU_REPORT.md` | 14,234 | `c73d109101bbe7a6b06e1f2310a49b56bc6876e6253f91d0545651dd17cf5d48` |
| `opencode_nu_receipts.jsonl` | 1,074 | `532b8712ceda7687729ff746d7b2b6d7b7c4c01fdc0290817b43ce5e53c5db68` |
| `wr87_c36a/c36a_ub_cert.json` | 33,148 | `75aace664794eef544b0cb4c6c272a389aad20f8253e63972a7ef4a0ebe140c4` |
| `wr87_c36a/verify_c36a_ub_independent.py` | 54,130 | `222bf901d5619767090cbac9edc8abce6827fad8519c6ae5866104ad3518aebf` |
| `wr87_c36a/verify_c36a_ub_engine2.jl` | 65,724 | `a9b93a564f5160a3fc28549bea9cad81aae74957c01d72110fcd23b625588c15` |
| `wr88_c95a/c95a_ub_cert.json` | 155,848 | `df43d2bc854218bf983311bd0364ee43c5848a82e7c1058d9c5233e6a66f4b7f` |
| `wr88_c95a/verify_c95a_ub_independent.py` | 43,406 | `29869b4be146412d7bd814c32b4a2d88b5a3839c6b954f5fbe4838259589e414` |
| `wr88_c95a/verify_c95a_ub_engine2.jl` | 54,368 | `40808b959ae8c5cf2b4f39ab7e17654fa7eecee2fd37185986546f0556b2be8d` |
| `wr89_c22b/c22b_ub_cert.json` | 70,109 | `bf455b5e22c76fb6163b5c4a5d7c3aaab721cd94f916bf27fba9183362730a3e` |
| `wr89_c22b/verify_c22b_ub_independent.py` | 63,401 | `a4da78c540955162c86c940bac1f829124624cb571cceed59d7c60ac0541ded6` |
| `wr89_c22b/verify_c22b_ub_engine2.jl` | 72,077 | `e05087bb7b3c66cfd5aaf9777831058ca58e8625d03ad718933eb8ade6f3b3eb` |
| `wr90_c90a/c90a_ub_cert.json` | 152,453 | `ae89b80b62e925508c070eb4bd245b3da9a0555d83aaa51e478b09ae881e871a` |
| `wr90_c90a/verify_c90a_ub_independent.py` | 54,598 | `3342bc9cb1b28077c375a452f2164ba0173473d3a1f690e21f36a637d8fd8b6b` |
| `wr90_c90a/verify_c90a_ub_engine2.jl` | 65,545 | `899e403b47a972b20c062d10f1e238ac6fe72b5f3556696e6dbfeaea3d991e37` |

---
**Signed:** *Independent Hostile Soundness Referee #40 (Pass 2)*  
**Timestamp:** `2026-12-21` | **Verdict:** **`4 / 4 SOUND_VERIFIED`** *(Mathematically certified & verifier-hardened; **`C_36a <= 0.633131865` CLEARED FOR IMMEDIATE PUBLISH-FIRST RELEASE** as a live world record ahead of `teorth/optimizationproblems` `main` `17acb035` with `0` open PRs; `C_95a`, `C_22b`, `C_90a` honestly flagged as valid Dec-18 WRs superseded on Dec 20)*
