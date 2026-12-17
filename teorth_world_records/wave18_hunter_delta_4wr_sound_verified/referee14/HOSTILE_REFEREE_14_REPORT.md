# Independent Hostile Soundness Referee #14 — Final Pass-1 & Pass-2 Audit Report (`WR #51` – `WR #54`)

- **Audit Date (UTC):** 2026-12-17 (Pass 1 + Pass 2 Regression Re-Verification Complete)
- **Audited Package (Strict Read-Only):** [opencode_hunter_delta/](outputs/wave18_20261216/opencode_hunter_delta/) (`13/13` files match [manifest.json](outputs/wave18_20261216/opencode_hunter_delta/manifest.json); all 5 raw certificate/basis JSONs 100% immutable & bit-identical to Pass 1)
- **Referee Artifacts & Clean-Room Engine-3 Verifiers:** [soundness_referee_14_hunter_delta/](outputs/wave18_20261216/soundness_referee_14_hunter_delta/)
- **Machine-Readable Receipt:** [referee14_receipt.json](outputs/wave18_20261216/soundness_referee_14_hunter_delta/referee14_receipt.json)

---

## 1. Final Executive Verdict (`4/4 SOUND_VERIFIED` — Cleared for v1.5 Public Release)

In **Pass 1**, our zero-trust hostile audit proved that all 4 raw mathematical certificates (`WR #51` – `WR #54`) were **100% mathematically sound** under zero-shared-code Clean-Room Engine-3 verification, while exposing **6 blocking verifier defects** (`C96a-D1..D3`, `C57b-D1..D3`) backed by **4 live forged exploits** that bypassed Hunter Delta's Pass-1 verifiers with `EXIT 0`, plus non-blocking polish items on `C_17a`, `C_47a`, `manifest.json`, and `HUNTER_DELTA_REPORT.md`.

In **Pass 2**, Hunter Delta patched all 6 verifiers without touching a single byte of the 5 raw mathematical certificate/basis JSONs. Our independent Pass-2 hostile audit verified **line-by-line closure of every single Pass-1 defect and polish item**, confirmed **zero newly introduced rounding or logic bugs**, re-executed all 6 patched verifiers across Windows `python`, Windows `python -O`, WSL `python3 -O`, and WSL Julia `--startup-file=no`, passed a **160-case 400-bit/700-bit positive & negative rational opposite-direction MPFR rounding stress test**, and **re-attacked with all 4 Pass-1 live exploits plus 8 brand-new Pass-2 probes — achieving `12/12` (`24/24` engine runs, `100%`) clean `CertError` rejections!**

| Slot | Constant | Claimed Bound vs. Live `teorth` WR | Pass-1 Verdict | Raw Cert (Clean-Room E3) | Pass-2 Engine 1 (Python) | Pass-2 Engine 2 (Julia) | Pass-2 Probes (E1 / E2) | **Final Pass-2 Verdict** |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **WR #51** | **`C_96a` UB** | `< 33839/100000` vs `< 0.33841*` (`[NW2026-96a]`) | `REJECTED` | **SOUND** (`124.7s`, blind Bareiss PD, immutable) | **SOUND_VERIFIED** (3-way bit-id, `10/10` NC) | **SOUND_VERIFIED** (`48.6s`, `1.32 GB` RSS, `3/3` graphons, `7/7` e2e NC) | **`6/6`** / **`6/6`** | **`SOUND_VERIFIED`** |
| **WR #52** | **`C_17a` UB** | `< 3421997331/10^9` vs `< 3.424434455*` (`[NW2026-17a]`) | `SOUND_VERIFIED` | **SOUND** (`200.5s`, `mpmath.iv` 120d, immutable) | **SOUND_VERIFIED** (3-way bit-id, `10/10` NC) | **SOUND_VERIFIED** (`208.7s`, `3.07 GB` RSS, 60d flr/ceil, `5/5` NC) | **`4/4`** / **`4/4`** (Pass 1) + 700b stress | **`SOUND_VERIFIED`** |
| **WR #53** | **`C_57b` LB** | `>= 209/400` vs `>= 0.5220*` (`[NW2026-57b]`) | `REJECTED` | **SOUND** (`437.8s`, SymPy + `iv` + $2^{80}$, immutable) | **SOUND_VERIFIED** (3-way bit-id, `10/10` NC) | **SOUND_VERIFIED** (`45.8s`, `709 MB` RSS, fixed MPFR, `10/10` NC) | **`4/4`** / **`4/4`** + 400b stress | **`SOUND_VERIFIED`** |
| **WR #54** | **`C_47a` LB** | `> 17074484668471/10^13` vs `> 1.7072190420678*` (`[NW2026-47a]`) | `SOUND_VERIFIED` | **SOUND** (`40.6s`, grid+brute+X==Y, immutable) | **SOUND_VERIFIED** (3-way bit-id, `11/11` NC) | **SOUND_VERIFIED** (`9.4s`, `649 MB` RSS, exact `summary`, `5/5` NC) | **`2/2`** / **`2/2`** (+ `4/4` Pass 1) | **`SOUND_VERIFIED`** |

---

## 2. Pass-2 Line-by-Line Closure Verification of Every Pass-1 Defect & Polish Item

### A. `WR #51` (`C_96a` UB) — All 3 Blocking Defects CLOSED
1. **`C96a-D1` (Inverted CKLS $\beta$ guard) — CLOSED:**
   - [verify_c96a_ub_independent.py:643](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_independent.py#L643) & [L1208-L1213](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_independent.py#L1208-L1213): Enforces `Fraction(1077, 1250) <= b_frac <= Fraction(1, 1)` and upgrades `NC9` to `NC9_unsound_beta_below_ckls` (`beta = [1076, 1250]`).
   - [verify_c96a_ub_engine2.jl:654](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_engine2.jl#L654) & [L1320-L1324](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_engine2.jl#L1320-L1324): Enforces `1077//1250 <= b_rat && b_rat <= 1//1` and tests `NC5_unsound_beta_below_ckls_e2e` through `verify_c96a`.
   - **Pass-2 Live Re-Attack (`P96a_1_unsound_beta_1076_1250`):** **REJECTED** by BOTH Engine 1 (`54.27s`) and Engine 2 (`30.25s`, `CertError("VERIFICATION_FAILED: unsound beta below CKLS 1077/1250 or above 1")`).
2. **`C96a-D2` (Duplicate `ckls_g2` index overwrite) — CLOSED:**
   - [verify_c96a_ub_engine2.jl:701-740](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_engine2.jl#L701-L740) & [L925-L932](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_engine2.jl#L925-L932): Enforces `Set`-backed duplicate rejection across ALL FOUR sparse multiplier arrays (`lin_f6_nz`, `ckls_g2`, `ckls_g3`, `lin_f5_nz`) plus entry-shape validation.
   - **Pass-2 Live Re-Attack & New Probes (`P96a_2`, `P96a_5`, `P96a_6`):** All **REJECTED** by BOTH Engine 1 and Engine 2 (`duplicate ckls_g2 index`, `duplicate ckls_g3 index`, `duplicate lin_f6_nz index`).
3. **`C96a-D3` (Basis completeness, exact schema keys, 3 adversarial graphons, genuine e2e NCs) — CLOSED:**
   - [verify_c96a_ub_engine2.jl:306-368](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_engine2.jl#L306-L368): Full inductive canonical $C_3$-free flag enumeration (`enumerate_flags_inductive`) proving exact canonical bijection `Set(keys(mp)) == expected` across all `6,583` $F_6$ graphs and all rooted bases (`F3..F6`, `F2_lam..F5_lam`, `F3_beta..F5_beta`, `F4_ne`, `t3`, `t4`).
   - [L642, L671, L681](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_engine2.jl#L642-L681): Exact-key whitelisting (`check_exact_keys`) on `root`, `L_f6_sos`, and `L_f6_wsos`.
   - [L608-L628, L1271-L1281](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_engine2.jl#L1271-L1281): Exact rational evaluation of all 3 adversarial out-regular graphons (`iter_C4`, `G8_wt`, `iter_G5`).
   - [L1288-L1336](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_engine2.jl#L1288-L1336): All `7/7` NCs now invoke `verify_c96a` end-to-end and specifically catch `CertError` (rethrowing unexpected errors).
   - **Pass-2 New Probes (`P96a_7_extra_schema_key`, `P96a_8_c3_injected_F6_basis`):** Both **REJECTED** by E1 and E2.

### B. `WR #53` (`C_57b` LB) — All 3 Blocking Defects in Engine 2 CLOSED
1. **`C57b-D1` (Vacuous `K = 0` / `f = 0` leaf acceptance) — CLOSED:**
   - [verify_c57b_lb_engine2.jl:937, 977, 1117, 1137](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_engine2.jl#L1111-L1141): Enforces `req(Kb >= 4 && fs >= 1, ...)` in `check_node` on both `3pt` and `4pt` leaves AND defensively inside `sector_bins_vec!` / `sector_bins_3pt!`.
   - **Pass-2 Live Re-Attacks (`P57b_1_vacuous_4pt_K0`, `P57b_1b_vacuous_4pt_f0`):** Both **REJECTED** by Engine 1 and Engine 2 (`CertError("4pt requires K >= 4 and f >= 1")`).
2. **`C57b-D2` (Outward-rounding denominator-squaring inversion) — CLOSED:**
   - Audited **every `setrounding` block** across all 1,245 lines of [verify_c57b_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_engine2.jl):
     - `q_point_iv` ([L294-L302](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_engine2.jl#L294-L302)): precomputes `H2_hi` in `RoundUp` and `H2_lo` in `RoundDown` BEFORE divisions `BF1 / H2_hi` (`RoundDown`) and `BF1 / H2_lo` (`RoundUp`), with sign-aware `pen_lo`/`pen_hi`.
     - `certify_lemma1_mpfr` ([L451-L454](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_engine2.jl#L451-L454)): precomputes `Hmin2_lo` in `RoundDown` BEFORE `(BF2 * K_iv.hi) / Hmin2_lo` in `RoundUp`.
     - `get_row!` ([L702-L715](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_engine2.jl#L702-L715)): precomputes `H2_lo[m] = hl * hl` inside `RoundDown` BEFORE `pen_hi[m] = K_hi * (BF1 / H2_lo[m] - BF1)` inside `RoundUp`.
     - Zero remaining rounding inversions anywhere in the file!
3. **`C57b-D3` (Arbitrary-bit rational conversion, exact schema keys, explicit `prune` check, expanded NCs) — CLOSED:**
   - `bf_dn`/`bf_up` ([L240-L263](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_engine2.jl#L240-L263)): sign-aware opposite-direction conversion for BOTH `n >= 0` and `n < 0` (independently stress-tested across `80` 400-bit positive & negative rationals at 256-bit precision with `0` violations).
   - `check_exact_keys` enforced on `root`, `table`, `summary`, AND every tree node type (`prune`, `split`, `2pt`, `3pt`, `4pt`) + explicit `t == "prune"` emptiness verification ([L1077-L1083](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_engine2.jl#L1077-L1083)) + `10/10` end-to-end NCs ([L1211-L1232](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_engine2.jl#L1211-L1232)).
   - **Pass-2 New Probes (`P57b_5_leaf_extra_key`, `P57b_6_illegal_prune_nonempty`):** Both **REJECTED** by E1 and E2.

### C. Polish Items on `WR #52` (`C_17a`), `WR #54` (`C_47a`), `manifest.json`, & `HUNTER_DELTA_REPORT.md` — ALL CLOSED
- **`C_17a` Engine 2 ([verify_c17a_ub_engine2.jl:337-376, 597-598](outputs/wave18_20261216/opencode_hunter_delta/c17a_ub/verify_c17a_ub_engine2.jl#L337-L376)):** Implemented sign-aware opposite-direction `rat_to_bf_up_cur`/`rat_to_bf_down_cur` (independently stress-tested across `80` 700-bit positive & negative rationals at 512-bit precision -> `0` violations!) and exact 60-digit floor/ceiling `fmt_bf_dec` (`exp_lo = ...358208`, `exp_hi = ...358209`).
- **`C_17a` Engine 1 ([verify_c17a_ub_independent.py:733](outputs/wave18_20261216/opencode_hunter_delta/c17a_ub/verify_c17a_ub_independent.py#L733)):** Dead overwritten NC9 line removed cleanly.
- **`C_47a` Engine 2 ([verify_c47a_lb_engine2.jl:465-487](outputs/wave18_20261216/opencode_hunter_delta/c47a_lb/verify_c47a_lb_engine2.jl#L465-L487)):** Added exact `summary` key-set check, `fixed_measure_area_ceiling`, and `claim_decimal_13` verification (both verified by new Pass-2 probes `P47a_5` & `P47a_6`).
- **`manifest.json:295` & `HUNTER_DELTA_REPORT.md:124`:** `C_47a` prose aligned to exact $N \times N$ formula `((N - 2h)^2 / N^2) * q`; WSL Julia peak RSS transparently documented across all 4 constants (`C_17a` `2.99–3.22 GB`).

---

## 3. Pass-2 Cryptographic Integrity, Raw-Cert Immutability & Static Audit Table

Verified via [audit_pass2_crypto_and_static.py](outputs/wave18_20261216/soundness_referee_14_hunter_delta/audit_pass2_crypto_and_static.py) ([pass2_static_audit.json](outputs/wave18_20261216/soundness_referee_14_hunter_delta/pass2_static_audit.json)):
- **Raw Cert Immutability:** **`5/5` raw mathematical certificate/basis JSONs 100% bit-identical to Pass 1.**
- **Manifest Match:** **`13/13` files match `manifest.json`** (`sha256: b5cff4645cb441e2ebcb050b24fc62e142bca6146ac56d184a402d67bc982f86`); `HUNTER_DELTA_REPORT.md` (`sha256: af5d75f5e7315bb90ab0d147a660cde34c0f0638ba0e67104ba53ced9ab44434`).
- **Zero-Float / Zero-Assert / Security / IP Firewall:** `0` JSON floats across `6/6` JSONs; `0` `ast.Assert`/`@assert`, `0` float literals/types/`float()`, `0` `eval`/`exec`/`compile`/`pickle`/`shell=True`, `0` hardcoded paths, `0` IP hits across all 8 Hunter Delta verifiers, all 4 Clean-Room Engine-3 verifiers, and `HUNTER_DELTA_REPORT.md`.

| WR Slot | File | Bytes | Pass-2 SHA-256 | Status vs Pass 1 |
| :--- | :--- | ---: | :--- | :--- |
| WR #51 | [c96a_ub/c96a_ub_cert.json](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/c96a_ub_cert.json) | 587,753 | `f4a96d091763a8f6bd1ca721ff8308f3cb3fc910cce5b61d2f984a6dcb5faa87` | **IMMUTABLE** (`0` floats) |
| WR #51 | [c96a_ub/f6_basis_graphs.json](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/f6_basis_graphs.json) | 618,013 | `307cdb46cce615566bfb38e0e026ddcf47b480527767f33fe61edb1c06401515` | **IMMUTABLE** (`0` floats) |
| WR #51 | [c96a_ub/verify_c96a_ub_independent.py](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_independent.py) | 53,048 | `cbda6105dfb509acc6246b46d2f9fc8bc79a25aef73a527da831ee46d6dbb9fe` | Patched (`C96a-D1` closed) |
| WR #51 | [c96a_ub/verify_c96a_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_engine2.jl) | 55,720 | `1a1d4a3e4d1c8a15a3a64f92eec26560d738269faa53a50af9defaeae783a4d8` | Patched (`C96a-D1..D3` closed) |
| WR #52 | [c17a_ub/c17a_ub_cert.json](outputs/wave18_20261216/opencode_hunter_delta/c17a_ub/c17a_ub_cert.json) | 4,564 | `d2c2b0e77976048ba9789839973baf4b53b1f07291fd3f1d50b2aa28ce845729` | **IMMUTABLE** (`0` floats) |
| WR #52 | [c17a_ub/verify_c17a_ub_independent.py](outputs/wave18_20261216/opencode_hunter_delta/c17a_ub/verify_c17a_ub_independent.py) | 32,880 | `8619d1325c10861af31d8c2dbf8b49a862cc318f14483f3a3560646109b2f3b7` | Polished (dead line removed) |
| WR #52 | [c17a_ub/verify_c17a_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_delta/c17a_ub/verify_c17a_ub_engine2.jl) | 23,978 | `38993e1f33813901a015d171fb0c9cb4e1722dc4a2235a8e16b9cb2998d975a7` | Hardened (arbitrary-bit MPFR + 60d ceil) |
| WR #53 | [c57b_lb/c57b_lb_cert.json](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/c57b_lb_cert.json) | 325,932 | `c2e36a017d0dbd3a9430103921ccc318cd242d02b72d251703b39d35a1d931b2` | **IMMUTABLE** (`0` floats) |
| WR #53 | [c57b_lb/verify_c57b_lb_independent.py](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_independent.py) | 44,739 | `701cfe34ed37705fcda27a559ea461d589a7d4eba9a7b2f206b5df78ab914691` | **IMMUTABLE** (`SOUND_VERIFIED`) |
| WR #53 | [c57b_lb/verify_c57b_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_engine2.jl) | 55,337 | `c0bb79034fd0c9125591767c85d15690cc4a3f4fc41392751c9fc4a6e34c235d` | Patched (`C57b-D1..D3` closed) |
| WR #54 | [c47a_lb/c47a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_delta/c47a_lb/c47a_lb_cert.json) | 8,895,533 | `7a4373dc9164f50a7a0455b0558edf4eb23dd528aad82631576aa493a77b107a` | **IMMUTABLE** (`0` floats) |
| WR #54 | [c47a_lb/verify_c47a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_delta/c47a_lb/verify_c47a_lb_independent.py) | 23,644 | `8b06906d589d8c58de56309521f49e79177df6e27a86d74ee1345ad66d3af1e0` | **IMMUTABLE** (`SOUND_VERIFIED`) |
| WR #54 | [c47a_lb/verify_c47a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_delta/c47a_lb/verify_c47a_lb_engine2.jl) | 20,306 | `c1f1affb92324397cbbe88d1f610b7fdebf9d727b5f685600cbbcc564590e6ad` | Hardened (exact `summary` + `claim_decimal_13`) |

---

## 4. Pass-2 Execution Replays, High-Bit Rounding Stress Test & Adversarial Probe Matrix

### A. Execution Replays (Cross-Flag & Cross-OS Bit-Identical)
- **Patched Python E1 (`c96a_ub`, `c17a_ub`):** Both `EXIT 0` across Windows `python` (`100.3s` / `690.5s`), Windows `python -O` (`121.9s` / `721.9s`), and WSL `python3 -O` (`91.5s`, `70 MB` RSS / `735.0s`, `364 MB` RSS) — **3-way bit-identical**! Combined with unchanged `c57b_lb` & `c47a_lb` from Pass 1, **all `4/4` Engine-1 verifiers are 3-way cross-OS bit-identical with `41/41` built-in NCs rejected.**
- **All 4 Patched Julia Engine-2 Verifiers (`julia --startup-file=no`):**
  - `c47a_lb`: `EXIT 0`, `9.39s` wall (`4.23s` internal), `649 MB` RSS, `5/5` NC
  - `c96a_ub`: `EXIT 0`, `48.63s` wall (`35.00s` internal), `1.32 GB` RSS, `3/3` graphons, `7/7` e2e NC
  - `c57b_lb`: `EXIT 0`, `45.76s` wall (`41.60s` internal), `709 MB` RSS, `10/10` NC
  - `c17a_ub`: `EXIT 0`, `208.70s` wall (`201.26s` internal), `3.07 GB` RSS, exact `60d flr`/`60d ceil`, `5/5` NC
  - Total Julia built-in NCs: **`27/27` REJECTED** (upgraded from `21/21` in Pass 1).
- **High-Bit Opposite-Direction Rational-to-MPFR Stress Test:** `HIGH_BIT_ROUNDING_STRESS_PASS: 256b/400b=80 512b/700b=80` (`160/160` exact dyadic `Rational{BigInt}(lo) <= q <= Rational{BigInt}(hi)` checks across positive and negative 400-bit & 700-bit rationals!).

### B. Pass-2 Adversarial Probe Re-Attack & New Probes (`12/12` = `24/24` REJECTED!)
Recorded verbatim in [pass2_wsl_and_probes.json](outputs/wave18_20261216/soundness_referee_14_hunter_delta/pass2_wsl_and_probes.json) & [pass2_julia_err_heads.json](outputs/wave18_20261216/soundness_referee_14_hunter_delta/pass2_julia_err_heads.json):

| Probe ID | Category | Engine 1 (`python -O`) | Engine 2 (Julia `--startup-file=no`) — Verbatim Rejection |
| :--- | :--- | :--- | :--- |
| **`P96a_1_unsound_beta_1076_1250`** | Pass-1 Live Exploit #1 | **REJECT** (`54.27s`) | **REJECT** (`30.25s`): `CertError("VERIFICATION_FAILED: unsound beta below CKLS 1077/1250 or above 1")` |
| **`P96a_2_dup_ckls_g2_overwrite`** | Pass-1 Live Exploit #2 | **REJECT** (`69.03s`) | **REJECT** (`45.71s`): `CertError("VERIFICATION_FAILED: duplicate ckls_g2 index")` |
| `P96a_5_dup_ckls_g3` | NEW Pass-2 Probe | **REJECT** (`52.53s`) | **REJECT** (`41.97s`): `CertError("VERIFICATION_FAILED: duplicate ckls_g3 index")` |
| `P96a_6_dup_lin_f6_nz` | NEW Pass-2 Probe | **REJECT** (`69.49s`) | **REJECT** (`63.05s`): `CertError("VERIFICATION_FAILED: duplicate lin_f6_nz index")` |
| `P96a_7_extra_schema_key` | NEW Pass-2 Probe | **REJECT** (`60.00s`) | **REJECT** (`25.45s`): `CertError("VERIFICATION_FAILED: root: unexpected extra keys [\"rogue_pass2_key\"]")` |
| `P96a_8_c3_injected_F6_basis` | NEW Pass-2 Probe | **REJECT** (`0.28s`) | **REJECT** (`17.94s`): `VERIFICATION_FAILED: directed C3 found` |
| **`P57b_1_vacuous_4pt_K0`** | Pass-1 Live Exploit #3 | **REJECT** (`2.16s`) | **REJECT** (`10.53s`): `CertError("4pt requires K >= 4 and f >= 1")` |
| **`P57b_1b_vacuous_4pt_f0`** | Pass-1 Live Exploit #4 | **REJECT** (`2.06s`) | **REJECT** (`10.46s`): `CertError("4pt requires K >= 4 and f >= 1")` |
| `P57b_5_leaf_extra_key` | NEW Pass-2 Probe | **REJECT** (`2.17s`) | **REJECT** (`11.86s`): `CertError("4pt: unexpected extra keys [\"rogue_leaf_key\"]")` |
| `P57b_6_illegal_prune_nonempty` | NEW Pass-2 Probe | **REJECT** (`2.18s`) | **REJECT** (`11.35s`): `CertError("illegal prune on non-empty box")` |
| `P47a_5_summary_extra_key` | NEW Pass-2 Probe | **REJECT** (`9.00s`) | **REJECT** (`13.60s`): `VERIFICATION_FAILED: summary exact keys mismatch` |
| `P47a_6_bad_claim_dec13` | NEW Pass-2 Probe | **REJECT** (`8.50s`) | **REJECT** (`13.57s`): `VERIFICATION_FAILED: claim_decimal_13 mismatch` |

---

## 5. Retained Pass-1 Clean-Room Engine-3, Live Leaderboard & Epistemic Verification Summary
Because all 5 raw mathematical certificate/basis JSON files are **100% bit-identical to Pass 1**, all Pass-1 Clean-Room Engine-3 proofs remain directly valid on the Pass-2 package:
- **Live `teorth/optimizationproblems` Leaderboard & Non-Collision:** `19` open PRs scanned, `0` competing open PRs, `0` collisions with held `WR #1..#50`, all 4 rational bounds strictly beat live records.
- **Clean-Room Engine-3 Receipts (`4/4 CERTIFIED_PASS`):**
  - [verify_ref14_c96a.py](outputs/wave18_20261216/soundness_referee_14_hunter_delta/verify_ref14_c96a.py) (`124.7s`, blind exact Bareiss Sylvester PD + full 6,583 $F_6$ re-enumeration + $\beta \ge 1077/1250$): exact root `2491571271111778070519/7363017350750646920000 < 33839/100000`.
  - [verify_ref14_c17a.py](outputs/wave18_20261216/soundness_referee_14_hunter_delta/verify_ref14_c17a.py) (`200.5s`, exact `Fraction` + `mpmath.iv` `dps=120`): $\exp(c^*) < 3421997331/10^9 < 3.422$, `max_L_arg_bitlen = 70`, `max_L_val_bitlen = 51`.
  - [verify_ref14_c57b.py](outputs/wave18_20261216/soundness_referee_14_hunter_delta/verify_ref14_c57b.py) (`437.8s`, SymPy symbolic Degree-6 Lagrange inversion + `mpmath.iv` `dps=80` + scale-$2^{80}$ exact integers): `4,142` nodes, `2,074` leaves, `0` pruned, `0` empty-sector 4pt leaves, `L >= 209/400`.
  - [verify_ref14_c47a.py](outputs/wave18_20261216/soundness_referee_14_hunter_delta/verify_ref14_c47a.py) (`40.6s`, 2D spatial grid + 505-box brute check + X==Y sweep): `finite_ratio > 17074484668471/10^13` (100% unconditional).
- **Epistemic Tiering (`MATH-INV-01`):** All 4 records are accurately classified as **Tier 2** with transparent, non-overclaiming upstream dependency disclosures (`[CKLS2015]`+`[Xia2026b]` for `C_96a`; `[CFW2026]`+`[Gu2026]` for `C_17a`; `[Gu2026]`/`[Kaw2026-57b]` for `C_57b`; 100% unconditional finite tiling for `C_47a`).

**Final Referee #14 Pass-2 Sign-Off:** **`WR #51` (`C_96a` UB), `WR #52` (`C_17a` UB), `WR #53` (`C_57b` LB), and `WR #54` (`C_47a` LB) are ALL `SOUND_VERIFIED` — CLEARED FOR `v1.5` PUBLIC RELEASE.**
