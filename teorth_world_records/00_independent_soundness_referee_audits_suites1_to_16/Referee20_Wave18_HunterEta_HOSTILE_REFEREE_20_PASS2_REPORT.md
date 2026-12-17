# Independent Hostile Soundness Referee #20 — Pass-2 Final Adversarial Re-Audit Report (`WR #63` – `WR #66`, Hunter Eta)

**Audit Date (UTC):** `2026-12-17`  
**Audit Cycle:** **Pass-2 Binding Re-Audit — `4 / 4 SOUND_VERIFIED` (`0` Remaining Blocking Defects, `0` Live Exploits, `0` Valid-JSON Crashes)**  
**Audited Package (STRICT READ-ONLY):** [`opencode_hunter_eta/`](outputs/wave18_20261216/opencode_hunter_eta/)  
**Pass-2 Manifest SHA-256 (`6,570 B`, `0` JSON floats, `0` dup keys, `13/13` exact matches):** `db4d3e64e34fa263e2902a24790d28d45412aad5ecf21ec95fb0ed65f9adad95`  
**Pass-1 Report (Historical Baseline):** [`HOSTILE_REFEREE_20_REPORT.md`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/HOSTILE_REFEREE_20_REPORT.md)  
**Pass-2 Zero-Float Machine Receipt (`34,880 B`, `0` floats, `0` dup keys):** [`referee20_pass2_receipt.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/referee20_pass2_receipt.json)

---

## 1. Pass-2 Binding Verdict Summary (`4 / 4 SOUND_VERIFIED`)

> **PASS-2 BINDING RULING:**
> - **ALL FOUR WORLD-RECORD CANDIDATES (`WR #63` – `WR #66`) ARE HEREBY STAMPED `SOUND_VERIFIED`!**
> - **ALL FOUR RAW CERTIFICATE JSONS ARE 100% BYTE-FOR-BYTE IDENTICAL TO PASS-1** (previously certified `4 / 4 PASS` by our zero-shared-code Clean-Room Engine-3 verifiers: `cleanroom_e3_c68a.py`, `cleanroom_e3_c22a.py`, `cleanroom_e3_c89a.py`, `cleanroom_e3_c81a.py`).
> - **ALL FOUR PASS-1 BLOCKING DEFECTS (`DEF-ETA-C22A-1`, `DEF-ETA-C81A-1`, `DEF-ETA-C81A-2`, `DEF-ETA-C81A-3`) ARE CLOSED AND VERIFIED** against both the original `33` Pass-1 hostile probes and `14` brand-new Pass-2 adversarial regression probes (**`47 / 47` probes rejected `rc = 1` on BOTH E1 and E2 — `0` `EXIT 0` exploits, `0` logic crashes, `47 / 47` clean `CertRejectError` on Julia E2, `45 / 47` clean `CertRejectError` + `2` stdlib `JSONDecodeError` `rc = 1` on malformed `\u` syntax in `C_81a` E1**).
> - **ALL `110 / 110` BUILT-IN NEGATIVE CONTROLS (`55 / 55` E1 + `55 / 55` E2)** and **ALL SEQUENTIAL CROSS-OS REPLAYS** (`Win -B -O`, `WSL -B -O`, `WSL Julia 1.12.7`) PASS bit-identically with Max Peak RSS **`1,748.6 MB <= 2,048 MB`**.

| WR # | Constant | Side | Exact Certified Bound (Raw Cert 100% Unchanged) | Live `teorth` SOTA Beaten | Pass-1 Verdict | Pass-2 Verifier Replays (`E1` / `E2`) | Built-in NCs (`E1` / `E2`) | Peak RSS (`WSL Julia 1.12.7`) | Hostile Probes (`47` Total: `E1` / `E2`) | **Pass-2 Binding Verdict** |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **#63** | `C_68a` | **LB** | `>= 5275503 / 10^7` (`0.5275503`) | `0.527550005*` (`[Tir2026-68a]`) | `SOUND_VERIFIED` | E1 unchanged / E2 **PASS** (`55.91s`) | `14/14` / `14/14` | **`1,748.6 MB`** (`1,790,608 KB`) | **`10/10`** / **`10/10`** clean | **`SOUND_VERIFIED`** |
| **#64** | `C_22a` | **UB** | `<= 8568889 / 10^6` (`8.5688888344`) | `8.568893*` (`[Gu2026]`) | `REJECTED` (`DEF-ETA-C22A-1`) | Win `36.40s`, WSL `26.15s`, E2 `44.82s` (**3-way bit-identical**, `sep_BU=11`) | `13/13` / `13/13` | **`1,557.2 MB`** (`1,594,580 KB`) | **`12/12`** / **`12/12`** clean | **`SOUND_VERIFIED`** |
| **#65** | `C_89a` | **UB** | `<= 30138829 / 10^9` (`0.0301388289534792`) | `0.0301388301229196*` (`[Du2026-89a]`) | `SOUND_VERIFIED` | E1 unchanged / E2 **PASS** (`13.85s`) | `13/13` / `13/13` | **`1,094.7 MB`** (`1,121,000 KB`) | **`9/9`** / **`9/9`** clean | **`SOUND_VERIFIED`** |
| **#66** | `C_81a` | **UB** | `<= 1038049 / 500000` (`2.07609677056389`) | `2.076299*` (`[Tir2026-81a]`) | `REJECTED` (`DEF-ETA-C81A-1/2/3`) | Win `24.43s`, WSL `24.55s`, E2 `8.05s` (**3-way bit-identical**) | `15/15` / `15/15` | **`615.3 MB`** (`630,060 KB`) | **`16/16`** (`14` clean + `2` stdlib `JSONDecodeError` `rc=1`) / **`16/16`** clean | **`SOUND_VERIFIED`** |

---

## 2. Gate 1: Cryptographic Immutability, Manifest & Cert-Equivalence Audit

1. **Strict Read-Only Tree Immutability (`279 / 279` Files 100% Unchanged During Pass-2 Audit):**
   - Pre-Pass-2 snapshot: [`pass2_pre_audit_hashes.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/pass2_pre_audit_hashes.json) (`279` files).
   - Post-Pass-2 snapshot: [`pass2_post_audit_hashes.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/pass2_post_audit_hashes.json) (`279` files).
   - Diff: **`added = 0, deleted = 0, modified = 0`**.
2. **Manifest Verification:**
   - [`manifest.json`](outputs/wave18_20261216/opencode_hunter_eta/manifest.json): exact `6,570 B`, SHA-256 `db4d3e64e34fa263e2902a24790d28d45412aad5ecf21ec95fb0ed65f9adad95`, **`13 / 13` exact SHA-256 & byte-length matches**, `0` JSON floats, `0` non-finite constants, `0` duplicate keys.
3. **All `4 / 4` Raw Certificate JSONs Confirmed Byte-for-Byte Identical to Pass-1:**
   - `c68a_lb/c68a_lb_cert.json`: `779,625 B`, SHA-256 `0e7a816c1de0130ced8787aa757f9ae85629d6726edf8d475e0eb0c549b84ff2` (`identical_to_pass1 = true`, `0` floats, `0` dups).
   - `c22a_ub/c22a_ub_cert.json`: `47,183 B`, SHA-256 `25226e8b70e29f9ffe7da29a5b5fe6fdc711885f7ca436e673eb2905cb87df4b` (`identical_to_pass1 = true`, `0` floats, `0` dups).
   - `c89a_ub/c89a_ub_cert.json`: `433,450 B`, SHA-256 `7bbfe6a4cca9e2bef312d3f92c6a3c55a919f98feb11784d1ad8ee3d271b9f7d` (`identical_to_pass1 = true`, `0` floats, `0` dups).
   - `c81a_ub/c81a_ub_cert.json`: `1,605 B`, SHA-256 `a2297e7312297619fb65947b20b0b1a778b29bf6fa359d839606394214542bbe` (`identical_to_pass1 = true`, `0` floats, `0` dups).
4. **Static, Security & Zero-`BigFloat` Re-Audit Across ALL 8 Verifiers (Including All 6 Pass-2 Modified Files via [`pass2_gate1.py`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/pass2_gate1.py)):**
   - **Python E1 (`4/4` files):** `0` `ast.Assert`, `0` float literals, `0` `float()` calls, `0` non-stdlib imports, `0` `eval`/`exec`/`compile`/`pickle`/`shell=True`, `0` hardcoded OS paths, `0` IP-firewall hits; every `json.loads` enforces `parse_float`, `parse_constant`, `object_pairs_hook`.
   - **Julia E2 (`4/4` files):** `0` `@assert`, `0` `Float16..64`/`AbstractFloat`/`float()`, `0` float/scientific literals, **`0` `BigFloat`, `0` `setrounding`**, `0` `using`/`import`, `0` `eval`/`include`/`Meta.parse`/`run`, **`0` unsafe `parse(UInt32, ...)`**, `0` hardcoded OS paths, `0` IP-firewall hits.

---

## 3. Pass-1 Defect Closure & Line-by-Line Code Review Verification

| Pass-1 Defect | Severity | Pass-2 Remediation Audited | Closure Evidence (`E1` & `E2`) | Status |
| :--- | :--- | :--- | :--- | :--- |
| **`DEF-ETA-C22A-1`** | BLOCKING Crash | [`verify_c22a_ub_independent.py#L583-L584`](outputs/wave18_20261216/opencode_hunter_eta/c22a_ub/verify_c22a_ub_independent.py#L583-L584) & [`verify_c22a_ub_engine2.jl#L817-L819`](outputs/wave18_20261216/opencode_hunter_eta/c22a_ub/verify_c22a_ub_engine2.jl#L817-L819) enforce `Nu % 2 == 0`; [`bern_separate`](outputs/wave18_20261216/opencode_hunter_eta/c22a_ub/verify_c22a_ub_independent.py#L363-L388) & [`verify_c22a_ub_engine2.jl#L577-L604`](outputs/wave18_20261216/opencode_hunter_eta/c22a_ub/verify_c22a_ub_engine2.jl#L577-L604) enforce strict `B > 0` on `U = 0`; `main()` wraps `CertRejectError` cleanly; `NC11` (even `854`) + `NC13_odd_Nu` (`857`) -> `13/13` NCs. | `probe_c22a_05_odd_Nu857_crash.json` & `probe_p2_c22a_odd_Nu859.json` both cleanly reject `rc=1` (`Nu_fejer must be even`); `probe_p2_c22a_B_le0_on_U0.json` (valid `G,lam,p,E > 0`, `B <= 0` on `U=0`) cleanly rejects `rc=1` in `bern_separate`; `probe_p2_c22a_equal_sota.json` (`8568893/10^6`) cleanly rejects `rc=1`; valid cert preserves exact `sep_BU = 11` leaves matching Clean-Room E3! | **CLOSED & VERIFIED** |
| **`DEF-ETA-C81A-1`** | CRITICAL Live `EXIT 0` Exploit | [`verify_c81a_ub_independent.py#L778`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_independent.py#L778) & [`verify_c81a_ub_engine2.jl#L902`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_engine2.jl#L902) enforce `q_shift_lo >= 0` ahead of `J1..J3` & SOTA check; `NC13_neg_q_shift` added. | `probe_c81a_07_LIVE_EXPLOIT_neg_qshift_wedge.json` AND sneaky combined beating-SOTA `probe_p2_c81a_neg_qshift_beats_sota.json` (`w0_psi=50000`, `claimed_ub=2076298/10^6`) both cleanly reject `rc=1` with `q_shift_lo must be >= 0` on BOTH E1 and E2! | **CLOSED & VERIFIED** |
| **`DEF-ETA-C81A-2`** | CRITICAL Live `EXIT 0` Exploit | [`verify_c81a_ub_independent.py#L675`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_independent.py#L675) & [`verify_c81a_ub_engine2.jl#L831`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_engine2.jl#L831) enforce `shift_G_lo >= 0` ahead of `pole_ub` & SOTA check; `NC14_neg_shift_G` added. | `probe_c81a_08_LIVE_EXPLOIT_neg_shiftG_wedge.json` AND sneaky combined beating-SOTA `probe_p2_c81a_neg_shiftG_beats_sota.json` (`c_shift=-7/10`, `claimed_ub=2076298/10^6`) both cleanly reject `rc=1` with `shift_G_lo must be >= 0` on BOTH E1 and E2! | **CLOSED & VERIFIED** |
| **`DEF-ETA-C81A-3`** | HIGH Live `EXIT 0` Bypass | [`verify_c81a_ub_independent.py#L900-L901`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_independent.py#L900-L901) & [`verify_c81a_ub_engine2.jl#L1028`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_engine2.jl#L1028) enforce strict `claimed_ub < 2076299/1000000`; [`parse_exact_rat`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_engine2.jl#L234-L253) rejects raw `BigInt` & enforces 512-bit cap; `NC15_worse_than_sota` added. | `probe_c81a_09_LIVE_EXPLOIT_worse_than_sota.json`, `probe_p2_c81a_equal_sota.json`, `probe_p2_c81a_raw_bigint_rat.json`, and `probe_p2_c81a_rat_over_512bit.json` all cleanly reject `rc=1` with exact expected messages on BOTH E1 and E2! | **CLOSED & VERIFIED** |
| *Pass-1 Advisory `\u` Polish* | Non-blocking | `tryparse(UInt32, hex; base=16)` + `CertRejectError` applied in [`verify_c68a_lb_engine2.jl#L72-L75`](outputs/wave18_20261216/opencode_hunter_eta/c68a_lb/verify_c68a_lb_engine2.jl#L72-L75), [`verify_c22a_ub_engine2.jl#L71-L74`](outputs/wave18_20261216/opencode_hunter_eta/c22a_ub/verify_c22a_ub_engine2.jl#L71-L74), [`verify_c89a_ub_engine2.jl#L73-L76`](outputs/wave18_20261216/opencode_hunter_eta/c89a_ub/verify_c89a_ub_engine2.jl#L73-L76) (and hex-digit loop in `verify_c81a_ub_engine2.jl#L70-L79`). | All 4 Julia E2 verifiers cleanly reject `\uZZZZ` and truncated `\u12` with `REJECTED:` (`rc=1`, `0` uncaught `ArgumentError`). | **CLOSED & VERIFIED** |

---

## 4. Complete Hostile Probe Matrix (`47` Probes = `33` Pass-1 + `14` Pass-2; `94 / 94` Rejected `rc = 1`)

Executed via [`run_pass2_probes.py`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/run_pass2_probes.py); full per-probe logs saved in [`pass2_probes_e1_results.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/pass2_probes_e1_results.json) and [`pass2_probes_e2_results.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/pass2_probes_e2_results.json):

- **Pass-1 Re-Attack Suite (`33` probes in [`forged_probes/`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/forged_probes/)):**
  - **Python E1 (`-B -O`):** **`33 / 33` `CLEAN_CertRejectError` (`rc = 1`)**, `0` `EXIT 0`, `0` crashes.
  - **WSL Julia `1.12.7` E2:** **`33 / 33` `CLEAN_CertRejectError` (`rc = 1`)**, `0` `EXIT 0`, `0` crashes.
- **Pass-2 New Adversarial Regression Suite (`14` probes in [`forged_probes_pass2/`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/forged_probes_pass2/)):**

| # | WR | Pass-2 Probe File | Attack Vector | E1 (`python -B -O`) | E2 (`WSL Julia 1.12.7`) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | `WR #63` | `probe_p2_wr63_bad_u_escape.json` | Malformed `\uZZZZ` escape | `rc=1` `CLEAN_CertRejectError` | `rc=1` `CLEAN_CertRejectError` |
| 2 | `WR #64` | `probe_p2_wr64_bad_u_escape.json` | Malformed `\uZZZZ` escape | `rc=1` `CLEAN_CertRejectError` | `rc=1` `CLEAN_CertRejectError` |
| 3 | `WR #65` | `probe_p2_wr65_bad_u_escape.json` | Malformed `\uZZZZ` escape | `rc=1` `CLEAN_CertRejectError` | `rc=1` `CLEAN_CertRejectError` |
| 4 | `WR #66` | `probe_p2_wr66_bad_u_escape.json` | Malformed `\uZZZZ` escape | `rc=1` stdlib `JSONDecodeError`\* | `rc=1` `CLEAN_CertRejectError` |
| 5 | `WR #63` | `probe_p2_wr63_trunc_u_escape.json` | Truncated `\u12` escape | `rc=1` `CLEAN_CertRejectError` | `rc=1` `CLEAN_CertRejectError` |
| 6 | `WR #66` | `probe_p2_wr66_trunc_u_escape.json` | Truncated `\u12` escape | `rc=1` stdlib `JSONDecodeError`\* | `rc=1` `CLEAN_CertRejectError` |
| 7 | `WR #66` | `probe_p2_c81a_raw_bigint_rat.json` | Raw integer `1` where rational string required | `rc=1` `CLEAN_CertRejectError` | `rc=1` `CLEAN_CertRejectError` |
| 8 | `WR #66` | `probe_p2_c81a_rat_over_512bit.json` | `>512`-bit rational string equal to valid bound | `rc=1` `CLEAN_CertRejectError` | `rc=1` `CLEAN_CertRejectError` |
| 9 | `WR #66` | `probe_p2_c81a_equal_sota.json` | `claimed_ub == 2076299/10^6` (exact SOTA) | `rc=1` `CLEAN_CertRejectError` | `rc=1` `CLEAN_CertRejectError` |
| 10 | `WR #66` | `probe_p2_c81a_neg_shiftG_beats_sota.json` | Combined `shift_G_lo = -0.062 < 0` + `ub < SOTA` | `rc=1` `CLEAN_CertRejectError` (`shift_G_lo`) | `rc=1` `CLEAN_CertRejectError` (`shift_G_lo`) |
| 11 | `WR #66` | `probe_p2_c81a_neg_qshift_beats_sota.json` | Combined `q_shift_lo = -0.59 < 0` + `ub < SOTA` | `rc=1` `CLEAN_CertRejectError` (`q_shift_lo`) | `rc=1` `CLEAN_CertRejectError` (`q_shift_lo`) |
| 12 | `WR #64` | `probe_p2_c22a_odd_Nu859.json` | Odd `Nu_fejer = 859 >= D_u+1` | `rc=1` `CLEAN_CertRejectError` (`even`) | `rc=1` `CLEAN_CertRejectError` (`even`) |
| 13 | `WR #64` | `probe_p2_c22a_equal_sota.json` | `claimed_ub == 8568893/10^6` (exact `[Gu2026]`) | `rc=1` `CLEAN_CertRejectError` (`SOTA`) | `rc=1` `CLEAN_CertRejectError` (`SOTA`) |
| 14 | `WR #64` | `probe_p2_c22a_B_le0_on_U0.json` | Valid `G,lam,p,E > 0`, `B <= 0` on `U=0` | `rc=1` `CLEAN_CertRejectError` (`separation`) | `rc=1` `CLEAN_CertRejectError` (`separation`) |

*\*Minor non-blocking UX consistency observation:* `verify_c81a_ub_independent.py#L57` allows Python stdlib `json.loads` to raise `json.JSONDecodeError` (`rc=1`) directly on syntactically malformed JSON (`\uZZZZ` / `\u12`) instead of wrapping it into `CertRejectError` like `c68a`/`c22a`/`c89a` E1. Zero soundness, security, or valid-JSON crash impact.

---

## 5. Final Certification Sign-Off

Every mathematical certificate (`4 / 4`), every Python E1 verifier (`4 / 4`), every Julia `1.12.7` E2 verifier (`4 / 4`), every Clean-Room Engine-3 verifier (`4 / 4`), every built-in negative control (`110 / 110`), every hostile forged probe (`94 / 94` rejected `rc = 1`, `0` `EXIT 0`), every live `teorth/optimizationproblems` SOTA & collision gate, every static/security/zero-`BigFloat` gate, and every Peak RSS (`<= 1,748.6 MB <= 2,048 MB`) and read-only immutability gate (`279 / 279` files unchanged) has **PASSED**.

**BINDING PASS-2 VERDICT: `WR #63 SOUND_VERIFIED`, `WR #64 SOUND_VERIFIED`, `WR #65 SOUND_VERIFIED`, `WR #66 SOUND_VERIFIED` (`4 / 4 SOUND_VERIFIED`) — CLEARED FOR PROMOTION.**
