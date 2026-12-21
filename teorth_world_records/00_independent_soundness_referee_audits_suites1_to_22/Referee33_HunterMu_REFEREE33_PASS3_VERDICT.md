# Independent Hostile Soundness Referee #33 — Pass-3 Final Verification Verdict (`WR #83` – `WR #86`, Hunter Mu)

**Target Bundle (Read-Only):** [opencode_hunter_mu](outputs/wave18_20261216/opencode_hunter_mu)  
**Audit Evidence Folder:** [opencode_hunter_mu_referee33_audit](outputs/wave18_20261216/opencode_hunter_mu_referee33_audit)  
**Machine Receipt:** [referee33_pass3_receipt.json](outputs/wave18_20261216/opencode_hunter_mu_referee33_audit/referee33_pass3_receipt.json)  
**Audit Date (UTC):** `2026-12-18`  
**FINAL OVERALL VERDICT:** **`4 / 4 SOUND_VERIFIED`** (**CLEARED FOR IMMEDIATE PUBLIC GITHUB `v2.7` PROMOTION — `86 / 86` WRs ACROSS `74` DISTINCT CONSTANTS!**)

All **`6 / 6`** Referee #33 findings across Passes 1–2 (`R33-B1`, `R33-B2`, `R33-B3`, `R33-S1`, `R33-N1`, `R33-N2`) are **100% CLOSED**, **`11 / 11` frozen files** (`c9a_lb/*`, `c22c_ub/*`, `c18a_ub/*`, `c102a_ub/c102a_ub_cert.json`, `opencode_mu_receipts.jsonl`) are verified **byte-identical to Pass 2**, all **3 live exploits (`PoC-1`, `PoC-2`, `PoC-3`)** plus fresh **`PoC-3b`** and boundary stress probes are cleanly **REJECTED (`rc = 1`, `0 B` stderr)** on BOTH Engine 1 and Engine 2, **`MAX_FILE_SIZE = 15.7908 MiB <= 40 MiB`**, **`80 / 80` NIST FIPS 180-4 SHA-256 PASS**, **`4 / 4` 3-way cross-OS bit-identical replay matches `manifest.json`**, and **`15 / 15` pre/post SHA-256 immutability** is confirmed!

---

## 1. Final `4 / 4 SOUND_VERIFIED` World-Record Scorecard (`WR #83` – `WR #86`)

| WR | Constant | Problem | Exact Claimed Bound | Tier & Provenance | 3-Way Bit-Identical Stdout SHA-256 (`0 B` stderr) | Built-in NCs | NIST SHA-256 | Final Verdict |
| :- | :- | :- | :- | :- | :- | :-: | :-: | :-: |
| **WR #83** | **`C_9a`** LB | Shannon capacity $\Theta(C_7)$ | `3258849408999999/1000000000000000` | Tier 1 (`unconditional: true`) | `f5a1919e66c31ce58338b082c16dc80afeb45db478e9f922a9d9ad5a4876da5d` (`729 B`) | `20/20` | `20/20` | **`SOUND_VERIFIED`** |
| **WR #84** | **`C_22c`** UB | Trefoil ropelength $\operatorname{Rop}(3_1)$ | `32742935101/1000000000` | Tier 1 (`unconditional: true`) | `93edafb2851453d6fb9b0c9f572eabdb225f8f49f65c57943c9e12502489454b` (`767 B`) | `20/20` | `20/20` | **`SOUND_VERIFIED`** |
| **WR #85** | **`C_18a`** UB | Marton / PFR exponent over $\mathbb{F}_2^n$ | `99717541/20000000` (`15.791 MiB` plain JSON) | Tier 2 (`unconditional: false`, MIT `[U2026]`+`[Iqb2026h]`) | `1329acc44ce5dfe6278ef68f6ba1c370892c10b4026797bd1fab41e51f3c744f` (`837 B`) | `22/22` | `20/20` | **`SOUND_VERIFIED`** |
| **WR #86** | **`C_102a`** UB | Regular tetrahedron packing $\phi_{\mathrm{cong}}(T)$ | `99999999841/100000000000` (void LB `159/10^11`) | Tier 2 (`unconditional: false`, MIT `[Xia2026]`) | `37e96827d4a1f2adc0f3714527ba16775d456a7efa125c98b0d04ad7be22267d` (`814 B`) | `24/24` | `20/20` | **`SOUND_VERIFIED`** |

---

## 2. Pass-3 Verification of `R33-B3` (`PoC-3`) Closure & Exhaustive `Int64` Audit (`WR #86`)

### 2.1 Code & Exhaustive Shift/Multiply Audit ([pass3_static_summary.json](outputs/wave18_20261216/opencode_hunter_mu_referee33_audit/pass3_static_summary.json), [pass3_mul_scan.json](outputs/wave18_20261216/opencode_hunter_mu_referee33_audit/pass3_mul_scan.json))

- **Verified `Int128` + `check_i64` Primitives in [verify_c102a_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_mu/c102a_ub/verify_c102a_ub_engine2.jl#L586-L589):**
  ```julia
  @inline shl_i64(x::Int64, k::Int)::Int64 = check_i64(Int128(x) << k)
  @inline mulc_i64(c::Int64, x::Int64)::Int64 = check_i64(Int128(c) * Int128(x))
  @inline add_i64(a::Int64, b::Int64)::Int64 = check_i64(Int128(a) + Int128(b))
  @inline sub_i64(a::Int64, b::Int64)::Int64 = check_i64(Int128(a) - Int128(b))
  ```
- **Verified Patched Sites in `certify_max_chord_per_area`, `certify_theorem_A`, and `caps_upper_greedy` ([L1083](outputs/wave18_20261216/opencode_hunter_mu/c102a_ub/verify_c102a_ub_engine2.jl#L1083), [L1115–L1116](outputs/wave18_20261216/opencode_hunter_mu/c102a_ub/verify_c102a_ub_engine2.jl#L1115-L1116)):**
  - `num = (shl_i64(sq[1], 1), shl_i64(sq[2], 1))`
  - `six_term = iv_mul((mulc_i64(Int64(6), ONE), mulc_i64(Int64(6), ONE)), iv_sub((ONE, ONE), (shl_i64(iv_d[1], 1), shl_i64(iv_d[2], 1))))`
  - `L_good = iv_sub(six_term, (shl_i64(loss_per_v[1], 2), shl_i64(loss_per_v[2], 2)))`
  - Built-in `NC-24_poc3_theorem_a_shift_wrap` added to BOTH E1 ([L1888–L1894](outputs/wave18_20261216/opencode_hunter_mu/c102a_ub/verify_c102a_ub_independent.py#L1888-L1894)) and E2 ([L2120–L2126](outputs/wave18_20261216/opencode_hunter_mu/c102a_ub/verify_c102a_ub_engine2.jl#L2120-L2126)), raising `WR #86` built-in negative controls to `24/24`.
- **Exhaustive Programmatic Scan Across All `2,178` Lines of `verify_c102a_ub_engine2.jl`:**
  - Helper usage counts: `shl_i64` (`39`), `mulc_i64` (`38`), `add_i64` (`2`), `sub_i64` (`12`), all `shl_i64` shift amounts strictly constant `1` or `2`.
  - Every `<<` outside SHA-256 `UInt32` and JSON UTF-16 is either `const ONE/LIM` or `Int128`/`UInt128`/`BigInt` `<< 54` or `shl_i64`.
  - Every `*` in lines `568..2178` operates on `Int128`, `UInt128`, `BigInt`, `Rational{BigInt}`, or strings.
  - **Result:** **`0` unchecked raw `Int64 << k` shifts and `0` exploitable unchecked `Int64` multiplies remain anywhere in `verify_c102a_ub_engine2.jl`!**

### 2.2 Live Pass-3 Hostile CLI Probes (`16 / 16` Negative Probes REJECTED + `2 / 2` KeyReorder PASS, `0 B` Stderr)

Full execution receipt in [pass3_replay_and_probes_results.json](outputs/wave18_20261216/opencode_hunter_mu_referee33_audit/pass3_replay_and_probes_results.json):

| Probe | Forged Cert SHA-256 | E1 Win Py (`-B -O`) | E2 WSL Julia `1.12.7` (`flock`) | Stderr | Result |
| :- | :- | :- | :- | :-: | :-: |
| **`P3_01` Exact Pass-2 `PoC-3`** (`440x` shift wrap) | `83d46e994665748066e0d0a0cf13c6942d3182eaf1b0ad4c1e6e60fb5f2345c3` | `rc=1` (`0.18 s`): `REJECTED: fixed-point overflow` | `rc=1` (`4.64 s`, `364,784 KB`): `REJECTED: fixed-point overflow` | `0 B` | **REJECTED** |
| **`P3_02` Fresh `PoC-3b`** (`rv=152200000/1250000000`) | `44eae38ed7f29f7a19b968d88bdb9d61f6d78a6fb52096696fd50a080cf892ce` | `rc=1` (`0.16 s`): `REJECTED: fixed-point overflow` | `rc=1` (`4.47 s`, `365,244 KB`): `REJECTED: fixed-point overflow` | `0 B` | **REJECTED** |
| **`P3_03` Pass-1 `PoC-1`** (`b/(1+b)` corollary) | `b0f42c75af376b438ae6efef2d33c28553b76c432fc44268a129b19c2eb5b7d8` | `rc=1` (`200.17 s`): `REJECTED: certified b/(1+b) < claimed_void_lb` | `rc=1` (`12.37 s`, `396,244 KB`): `REJECTED: certified b/(1+b) < claimed_void_lb` | `0 B` | **REJECTED** |
| **`P3_04` Pass-1 `PoC-2`** (`mw=4x["250/1"]`) | `4897e75baed0e5f32e3d9c21bdf8ad37ada7140b01e16ab625c01525f856e07c` | `rc=1` (`0.11 s`): `REJECTED: c4_05.mw[0] out of [-10,10]` | `rc=1` (`3.40 s`, `364,288 KB`): `REJECTED: c4_05.mw out of [-10,10]` | `0 B` | **REJECTED** |
| **`P3_05` `M = 65`** | `7ee9347dc83027b446e3ccca6f57863a97652dc997b67832131e4d60be9e9cd4` | `rc=1` (`0.11 s`): `REJECTED: c4_05: rhos/lams` | `rc=1` (`3.50 s`, `365,792 KB`): `REJECTED: c4_05: rhos/lams` | `0 B` | **REJECTED** |
| **`P3_06` `M = 64 & lam = 100`** | `4726c66a3e6d0ea5b2dc329066abdeba7c76a882801f8621e0f4317029c063df` | `rc=1` (`0.11 s`): `REJECTED: fixed-point overflow` | `rc=1` (`3.44 s`, `364,588 KB`): `REJECTED: fixed-point overflow` | `0 B` | **REJECTED** |
| **`P3_07` Bridge Tamper** | `8ce63258f151c8cd7d51a8c261e9ef6ba613a96ac1aab71c70526eeb8370c1de` | `rc=1` (`0.11 s`): `REJECTED: upstream_bridge SHA-256 mismatch` | `rc=1` (`3.18 s`, `364,376 KB`): `REJECTED: upstream_bridge SHA-256 mismatch` | `0 B` | **REJECTED** |
| **`P3_08` SOTA Tamper** | `15be1a937e23bddb3f8f29992869f34147eb51785377f89510be05298ca71750` | `rc=1` (`0.11 s`): `REJECTED: sota_reference SHA-256 mismatch` | `rc=1` (`3.15 s`, `363,972 KB`): `REJECTED: sota_reference SHA-256 mismatch` | `0 B` | **REJECTED** |
| **`P3_09` KeyReorder Equiv** | `0cb88ffa3c537dcc5ceee73fd38e75d1fd982be87ddb776b7ee4c4a71b6f943c` | `rc=0` (`200.25 s`): `VERDICT: PASS` | `rc=0` (`14.96 s`, `404,976 KB`): `VERDICT: PASS` (bit-identical) | `0 B` | **PASS** |

---

## 3. Pass-3 3-Way Replay, NIST SHA-256, `11/11` Frozen Parity & `15/15` Immutability

- **Sequential `flock`-Locked 3-Way Replay (`WR #86` `c102a_ub`, `julia version 1.12.7`, staged in `/tmp/ref33_p3` with verified Linux SHA-256, zero `<wsl_win_mount>`, zero `wsl --shutdown`, `/tmp/ref33_p3` cleaned):**
  - **Win Py `-B -O`:** `rc = 0`, `814 B`, `0 B` stderr, `212.46 s`, SHA-256 `37e96827d4a1f2adc0f3714527ba16775d456a7efa125c98b0d04ad7be22267d`
  - **WSL Py3 `-B -O`:** `rc = 0`, `814 B`, `0 B` stderr, `288.53 s`, `26,480 KB` RSS, SHA-256 `37e96827d4a1f2adc0f3714527ba16775d456a7efa125c98b0d04ad7be22267d`
  - **WSL Julia `1.12.7`:** `rc = 0`, `814 B`, `0 B` stderr, `14.23 s`, `407,808 KB` RSS (`398.25 MiB`), SHA-256 `37e96827d4a1f2adc0f3714527ba16775d456a7efa125c98b0d04ad7be22267d`
  - **Exact Match with `manifest.json`:** **TRUE** (`NEGATIVE_CONTROLS: 24/24 REJECTED`, `VERDICT: PASS`).
  - **Peak WSL RSS Across Full Pass-2 + Pass-3 Audit (`WR #83–#86`):** **`1,051,208 KB` (`1,026.57 MiB` <= `2,048 MiB` ceiling)** (Pass-3 max `407,808 KB` = `398.25 MiB`).
- **NIST FIPS 180-4 SHA-256 on Updated `verify_c102a_ub_engine2.jl`:** **`20 / 20` PASS**, `0 B` stderr, `317,544 KB` RSS (**`80 / 80` PASS** across all 4 frozen+updated Julia `1.12.7` E2 scripts!).
- **Static Audit & Bundle Hygiene (`STATIC_ISSUES = 0`):** `FILE_COUNT = 15`, `MAX_FILE_SIZE = 16,557,859 B` (`15.7908 MiB <= 40 MiB`), `0` `__pycache__`/`.pyc`, `0` floats, `0` `ast.Assert`/`@assert`, `0` Julia `using`/`import`, `0` third-party Python deps, `0` unsafe calls, `0` `CC-BY-NC-SA` inputs, `0` American models (`\$0.00` overage).
- **`11 / 11` Frozen Files Verified Byte-Identical to Pass 2 (`15 / 15` Pre/Post Pass-3 Immutability `immutable_clean: true`):**

| # | Relative Path | Status vs Pass 2 | Bytes | Verified Pre == Post SHA-256 |
| -: | :- | :-: | -: | :- |
| 1 | `c9a_lb/c9a_lb_cert.json` | FROZEN (Pass 1–3) | `431,716` | `092bc77aa4d055994a730dd6389446ebeda7344616c49dcdbf5b57c2daedf35b` |
| 2 | `c9a_lb/verify_c9a_lb_independent.py` | FROZEN (Pass 1–3) | `60,712` | `66c5c7ce076dbd610f165d4ddff06e22a773b31cbf60f05df3ec253096677f00` |
| 3 | `c9a_lb/verify_c9a_lb_engine2.jl` | FROZEN (Pass 1–3) | `79,472` | `6d5b6c61c28e1848a6f6d2dd06122b9d71c3f1175f7a0de55b8441eb2894fff3` |
| 4 | `c22c_ub/c22c_ub_cert.json` | FROZEN (Pass 1–3) | `81,730` | `de9f784aed40f915e00be0cb32f7dba09096197c1e4275f9efedb5d28b849aeb` |
| 5 | `c22c_ub/verify_c22c_ub_independent.py` | FROZEN (Pass 1–3) | `55,511` | `1fff9e951e5fb33d817cea4ee7704059eb511949123b46f71a12088cd91b7f1e` |
| 6 | `c22c_ub/verify_c22c_ub_engine2.jl` | FROZEN (Pass 2–3) | `63,546` | `6b61fc5411ad7ac53879dcdc7a3eae5828b681a03bd6d89ddadf3e0910ed588e` |
| 7 | `c18a_ub/c18a_ub_cert.json` | FROZEN (Pass 2–3) | `16,557,859` | `4fd0d467ef3fc5738d100698b6b385c362d4fb73456e5cb73bc959f005a76626` |
| 8 | `c18a_ub/verify_c18a_ub_independent.py` | FROZEN (Pass 1–3) | `73,019` | `3aca20ad1a01cf1fcc3e936bc24a2aa7896cdfe13edcd332340345149af34f92` |
| 9 | `c18a_ub/verify_c18a_ub_engine2.jl` | FROZEN (Pass 1–3) | `90,774` | `2c6fc52c8d29837ecfc543927956e6488725feb01dddbcc690fc3217a1974ec4` |
| 10 | `c102a_ub/c102a_ub_cert.json` | FROZEN (Pass 2–3) | `11,224` | `3077602c5f7bcb681a17ad07b2951db88937eb8067473f5847fa40d9e59ecb0d` |
| 11 | `c102a_ub/verify_c102a_ub_independent.py` | UPDATED (Pass 3) | `77,091` | `9b08cc0d7993047b755e48c28b67d5856346dbf5f550ddb580a6242402d95178` |
| 12 | `c102a_ub/verify_c102a_ub_engine2.jl` | UPDATED (Pass 3) | `87,671` | `aa74abece4c5f7a59c687b029acffafab7f487b0a27da45bda381f4c6e213180` |
| 13 | `manifest.json` | UPDATED (Pass 3) | `15,546` | `16e6eae6161f83b1e924f152d163bf2686593884c6f6e3d3fd6d261ba3ae6bcc` |
| 14 | `HUNTER_MU_REPORT.md` | UPDATED (Pass 3) | `12,899` | `053f40c22fa64b7d7cbd514aa7a891a088c47db539c3fe0e8ac266c799a79840` |
| 15 | `opencode_mu_receipts.jsonl` | FROZEN (Pass 1–3) | `1,631` | `ac5951886f20a8fa7a43962f203c3128a94ac77c3e7513685ea6ed0a14b0a896` |

---

## 4. Promotion Sign-Off

**Independent Hostile Soundness Referee #33** certifies **Hunter Mu (`WR #83` – `WR #86`)** as **`4 / 4 SOUND_VERIFIED`** with zero remaining mathematical, cryptographic, overflow, size, provenance, or cross-engine discrepancies. **Cleared for immediate Public GitHub `v2.7` promotion (`86 / 86` verified world records across `74` distinct constants)!**
