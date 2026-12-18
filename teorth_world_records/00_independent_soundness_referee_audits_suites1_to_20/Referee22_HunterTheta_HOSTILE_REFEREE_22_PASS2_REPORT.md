# Hostile Soundness Referee #22 Pass-2 Report — Wave-18 Pure-Math Hunter Theta (`WR #67`–`#70`)

> **Audit Target (READ-ONLY):** [opencode_hunter_theta/](outputs/wave18_20261216/opencode_hunter_theta/)  
> **Pass-2 Manifest:** [manifest.json](outputs/wave18_20261216/opencode_hunter_theta/manifest.json) (SHA-256 `89f6cb4499ba73ac9bf3926b2fd0992625569b8b5b1ca4f8663ad6ffc500a6e6`, verified bit-identical pre- and post-audit)  
> **Pass-2 Machine-Readable Receipt:** [referee22_pass2_receipt.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/referee22_pass2_receipt.json)  
> **Pass-1 Baseline Report:** [HOSTILE_REFEREE_22_REPORT.md](outputs/wave18_20261216/soundness_referee_22_hunter_theta/HOSTILE_REFEREE_22_REPORT.md)  
> **Timestamp (UTC):** `2026-12-17T19:18:00Z`  
> **Epistemic Standard:** `AGENTS.md` (`MATH-INV-01..04`, `SEC-INV-01..03`, `PLAN-INV-01..02`) & `solver-independent-validation`

---

## Executive Verdict: **`4 / 4 SOUND_VERIFIED`** (Cleared for `v1.9` Packaging)

| Audit Gate | Pass-2 Result | Status |
| :--- | :--- | :---: |
| **Gate 1: Hash, Pass-1 Cert Immutability, Provenance, Firewall & Live Upstream PRs** | Manifest `89f6cb44...` exact; `13/13` indexed files intact pre- & post-audit; `c38a`/`c86a`/`c10a` certs **100% bit-identical to Pass 1**; `c4b` upgraded (`d776dd82...`); `0` CC-BY-NC-SA; `0` IP-firewall; `0` American OpenCode models; `0` WR #1..#66 collisions; **all 4 WRs strictly beat live `main` AND all live open PRs (`39` checked, incl. PR #1040 & PR #1053)** | **PASS** |
| **Gate 2: Static Zero-Float / Zero-Assert / FIPS 180-4 SHA-256 & Upstream Pin Audit** | `0` AST/regex/JSON issues across all 4 Python E1s, 4 Julia E2s, 4 certs (`0` bare `.isdigit()`, `0` floats, `0` `BigFloat`, `0` `setrounding`, `0` asserts, `0` Julia `using`/`import`); pure-Base Julia `Sha256Ctx` passed **`19/19` NIST FIPS 180-4 vectors**; all 4 hardcoded SHA-256 pins recomputed and verified directly against authentic upstream sources | **PASS** |
| **Gate 3: Sequential 3-Way Cross-OS Replay (`WSL RSS <= 2,048 MB`)** | **`12 / 12` `rc=0`**, **3-way bit-identical** (`Win python -B -O`, `WSL python3 -B -O`, `WSL julia 1.12.7`), **`66/66` E1 + `66/66` E2 = `132/132` built-in NCs cleanly rejected**, peak WSL RSS **`1,327.7 MB`** (`1,359,520 KB <= 2,048 MB`) | **PASS** |
| **Gate 4: Zero-Shared-Code Clean-Room E3 Verification** | **`4 / 4` PASS**: upgraded `C_4b` (`75807646554311/10^14`) independently certified in 80-digit outward `Decimal` (`moment_lo = 1.0000000000000002 > 1`, `max_achievable = 0.7580764655431332`); `C_38a` direct analytic `w=1` at `q_cert` matches E3 `TOTAL_MASS = 1.000026650869` to all 12 decimals; `C_86a` & `C_10a` immutable Pass-1 E3 verified | **PASS** |
| **Gate 5: Expanded Hostile Forgery Probe Suite (`50` probes × `2` engines = `100` runs)** | **`50/50` E1 (`100%`) AND `50/50` E2 (`100%`) = `100/100` CLEAN `rc=1` `REJECTED:`** (`0` false accepts, `0` timeouts, `0` unexpected errors, `0` tracebacks); ALL 8 Pass-1 exploits (`P10`, `P11`, `P17b`, `P22`, `P23`, `P24b`, `P36`, `P37`) + 10 new Pass-2 pin/distinctness/retiming/whitelist probes cleanly rejected with bit-identical E1/E2 mismatch hashes | **PASS** |
| **Pass-1 Defect & Advisory Closure** | **`8 / 8` Defects + `2 / 2` Advisories = `10 / 10` `CLOSED_VERIFIED`** | **PASS** |

---

## Per-WR Final Scorecard (`WR #67`–`#70`)

| WR | Constant | Certified Exact Bound (Decimal) | Live `main` SOTA | Live Open PRs (`39` checked) | Clean-Room E3 | Gate 5 (`100` Runs) | Final Verdict |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: | :---: |
| **#67** | `C_38a` LB (2D SAW $\mu_{\mathbb{Z}^2}$) | `9007199254740992/3420487744140625` (`2.633308442683...`) | `[Tir2026-38a]` (`2.63330775*`) — **BEATEN** (`+6.917e-7`) | **PR #1040** (`2.633308226535349*`) — **BEATEN** (`+2.161e-7`) | **PASS** (`E1=E2=E3` `TOTAL_MASS=1.000026650869`) | **100% REJECT** | **`SOUND_VERIFIED`** |
| **#68** | `C_4b` LB (Furstenberg–Sárközy) | `75807646554311/100000000000000` (`0.75807646554311`) | `[Tir2026-4b]` (`0.7580764655425*`) — **BEATEN** (`+6.10e-13`) | **PR #1053** (`0.758076465542968*`) — **BEATEN** (`+1.42e-13`) | **PASS** (`surplus 1991/2.5e15`, `max=0.7580764655431332`) | **100% REJECT** | **`SOUND_VERIFIED`** |
| **#69** | `C_86a` UB (Schur–Siegel–Smyth) | `214564422549623364744811784731/118842243771396368000731840512` (`1.805455835741...`) | `[NW2026-86aC]` (`1.8054617859*`) — **BEATEN** (`-5.950e-6`) | `0` open PRs | **PASS** (100% self-contained) | **100% REJECT** | **`SOUND_VERIFIED`** |
| **#70** | `C_10a` LB (Real Grothendieck $K_G^{\mathbb{R}}$) | `10000000000/5639315367` (`1.77326489994117...`) | `[Kaw2026-10a]` (`1.77325751406846*`) — **BEATEN** (`+7.386e-6`) | `0` open LB PRs (`PR #1068` is UB) | **PASS** (`b_max_hi=0.563931536507359`) | **100% REJECT** | **`SOUND_VERIFIED`** |

---

## Gate 1: Hash Integrity, Pass-1 Immutability & Live Upstream Audit

Audit script: [pass2_gate1_and_gate2.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/pass2_gate1_and_gate2.py) -> [pass2_gate1_report.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/pass2_gate1_report.json).

- **Pass-2 Manifest & All `13/13` Indexed Files (Pre- & Post-Audit Bit-Identical):**
  - [manifest.json](outputs/wave18_20261216/opencode_hunter_theta/manifest.json): `89f6cb4499ba73ac9bf3926b2fd0992625569b8b5b1ca4f8663ad6ffc500a6e6` (EXACT).
  - **Immutable Pass-1 Certificates Confirmed 100% Bit-Identical:**
    - `c38a_lb/c38a_lb_cert.json`: `8fed3528e65897f4fdb60647a20e20a59f4452dd6d76412aa3f6c5b8e122b64c` (`4,130,592` B) — **UNCHANGED**.
    - `c86a_ub/c86a_ub_cert.json`: `afb54f31d40be8dce77f6d4b51ea73749cabbda6afe69b2aceb1eb07228f421e` (`115,003` B) — **UNCHANGED**.
    - `c10a_lb/c10a_lb_cert.json`: `31d388fd2ba9d359cf3070f1a62f4b4cbc519810e550d36d1343380f7e30f3f2` (`388,617` B) — **UNCHANGED**.
  - **Pass-2 Upgraded `C_4b` Certificate:** `c4b_lb/c4b_lb_cert.json`: `d776dd82b400006d32ad759d3dbc6a81775b1bc73c16a46586299254d0b43b2f` (`2,641,477` B) — **EXACT**.
  - **Unindexed Receipt File:** `opencode_theta_receipts.jsonl`: `c38d188166b4d7dfbf3e72f7aeb26bcc4b90da5dd9d721a821b74ac8b6423942` (`750` B, `3` Chinese/Free Go-plan calls, `0` American models).
- **Hygiene:** `0` CC-BY-NC-SA hits, `0` IP-firewall hits, `0` collisions with `WR #1..#66`.
- **Live Upstream (`teorth/optimizationproblems`, `2026-12-17T19:01Z`, `39` open PRs):**
  - All four `main/constants/{38a,4b,86a,10a}.md` files remain unchanged (`36c4c1b2...`, `530d501b...`, `c5a007eb...`, `1693194a...`).
  - Only `3` open PRs touch our four constants: **PR #1040** (`38a`, `2.633308226535349*`, strictly beaten by WR #67), **PR #1053** (`4b`, `0.758076465542968*`, strictly beaten by upgraded WR #68 `0.75807646554311`), and **PR #1068** (`10a`, opposite-side UB `1.7796664913*`). `C_86a` has `0` open PRs.

---

## Gate 2: Static Audit, Pure-Base FIPS 180-4 SHA-256 & Upstream Pin Audit

Audit scripts: [pass2_gate1_and_gate2.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/pass2_gate1_and_gate2.py) -> [pass2_gate2_static_audit.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/pass2_gate2_static_audit.json), [pass2_audit_sha256_and_pins.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/pass2_audit_sha256_and_pins.py) -> [pass2_sha256_and_pins_audit.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/pass2_sha256_and_pins_audit.json).

- **Static AST / Regex / JSON Checks (`0` issues across all 12 files):**
  - Python E1 (`4/4`): `0` `ast.Assert`, `0` float literals, `0` `float`/`eval`/`exec`/`compile`, `0` bare `.isdigit()` (every `.isdigit()` strictly guarded by `.isascii()`), pure stdlib only (`math.isqrt` only in `C_10a`), `0` hardcoded OS paths.
  - Julia E2 (`4/4`): `0` `BigFloat`, `0` `Float16/32/64`, `0` `setrounding`, `0` `@assert`, `0` `using`/`import` (pure Julia Base), `0` `Int/Int` float divisions.
  - Raw cert JSONs (`4/4`): `0` floats, `0` constants, `0` duplicate keys, `0` lone surrogates.
- **Pure-Base Julia FIPS 180-4 `Sha256Ctx` Audit (`19/19` NIST Vectors PASS):**
  - Core FIPS 180-4 code (`SHA256_K`, `Sha256Ctx`, `sha256_compress!`, `sha256_update_str!`, `sha256_hexdigest!`) is identical across `c38a`, `c4b`, and `c10a` Julia E2 verifiers.
  - Executed directly in WSL Julia `1.12.7` against `19` test vectors (`""`, `"abc"`, 448-bit 2-block, 896-bit, padding boundaries `55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129` bytes, multi-chunk streaming across 64-byte boundaries, 1-byte streaming, multi-byte UTF-8, and NIST `1,000,000 × 'a'` = `cdc76e5c...`): **`19/19` bit-identical to Python `hashlib.sha256`**.
- **Independent Upstream Recomputation of All `4` Hardcoded Canonical SHA-256 Pins (Zero Bogus Pins, Unambiguous Delimited Serialization):**
  - `C_38a` `PIN_MIT_BASE_TABLES_SHA256 = 91f06df5e4a51f46...`: **MATCH (`true`)** recomputed directly from `[Son2026-38a]`/`[Tir2026-38a]` `base.json.gz` + verified `F_hi[2..17]`.
  - `C_38a` `PIN_MIT_FRESH_TABLES_SHA256 = be316d0ba7ad62aa...`: **MATCH (`true`)** recomputed from Pass-1 immutable `c38a_lb_cert.json` (audited by E3 raw 2D DFS + width-2 transfer DP + monotone sandwich).
  - `C_4b` `PIN_CHORDS_437_SHA256 = 3ae319e8c1ca2497...`: **MATCH (`true`)** recomputed directly from upstream `[Chen2026]`/`[Tir2026-4b]` `nested_goal_interleaved_chords.txt.gz` (uncompressed SHA-256 `1dd111dc9ebaf0bf...`).
  - `C_10a` `PIN_HJM_UYAR_16ROWS_SHA256 = 2343481817b8ca87...`: **MATCH (`true`)** recomputed directly from upstream `[HJM2026]` `frozen_rows.json` (`7ab01d11`) + Pass-1 bit-verified `[Uyar2026]` `verify_r2.py` fibre receipts, covering all `14` canonical reduced-fraction fields across all `16` rows.

---

## Gate 3: Sequential 3-Way Cross-OS Replay (`WSL RSS <= 2,048 MB`)

Audit script: [pass2_gate3_replay.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/pass2_gate3_replay.py) -> [pass2_gate3_replay_results.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/pass2_gate3_replay_results.json).

| WR | Win E1 (`python -B -O`) | WSL E1 (`python3 -B -O`) | WSL E1 Peak RSS | WSL E2 (`julia 1.12.7`) | WSL E2 Peak RSS | Built-In NCs (E1 / E2) | 3-Way Bit-Identical |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`C_38a` LB** | `rc=0` (`3,819 ms`) | `rc=0` (`3,614 ms`) | `68,992 KB` (`67.4 MB`) | `rc=0` (`8,198 ms`) | `722,052 KB` (`705.1 MB`) | `17/17` / `17/17` | **YES** (`TOTAL_MASS=1.000026650869`) |
| **`C_10a` LB** | `rc=0` (`2,952 ms`) | `rc=0` (`2,937 ms`) | `25,156 KB` (`24.6 MB`) | `rc=0` (`10,218 ms`) | `555,804 KB` (`542.8 MB`) | `16/16` / `16/16` | **YES** (`b_max_hi=0.563931536507359`) |
| **`C_4b` LB** | `rc=0` (`8,897 ms`) | `rc=0` (`8,153 ms`) | `77,684 KB` (`75.9 MB`) | `rc=0` (`14,740 ms`) | `1,359,520 KB` (`1,327.7 MB`) | `18/18` / `18/18` | **YES** (`0.75807646554311`, `1991/2.5e15`) |
| **`C_86a` UB** | `rc=0` (`109,402 ms`) | `rc=0` (`96,117 ms`) | `30,116 KB` (`29.4 MB`) | `rc=0` (`72,383 ms`) | `1,305,448 KB` (`1,274.9 MB`) | `15/15` / `15/15` | **YES** (`1.805455835741`, `39587` leaves) |

- **Totals:** `12/12` `rc=0`, **`66/66` E1 + `66/66` E2 = `132/132` built-in NCs cleanly rejected**, peak WSL RSS **`1,359,520 KB` (`1,327.7 MB`, `720.3 MB` headroom under `2,048 MB`)**.

---

## Gate 4: Independent Clean-Room E3 Re-Verification

- **Upgraded `C_4b` LB (`WR #68`, `d776dd82...`) — [e3_c4b_lb.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c4b_lb.py) (`80`-digit outward `Decimal`, `EXIT 0`):**
  - Verified `alpha = 75807646554311/100000000000000 = 0.758076465543110` with exact CRT budget surplus **`1991/2500000000000000`**.
  - All `6` Paley prime chains (`3, 7, 11, 31, 59, 103`): strict positive margins `1.084e-16 .. 2.820e-16`.
  - Pass-2 re-optimized `(5, 43)` retimed schedule: exact word lengths `{3}`, `{3}`, `4,913` pairwise distinct words, `6,031,254` rebuilt directed edges all verified under the upgraded retiming grid, log margin **`+4.486e-16 > 0`**.
  - `(19, 23)` `chords_437` (upstream pin verified): log margin **`+7.461e-16 > 0`**.
  - Depth-32 binary dictionary (`452` leaves, `66,435` rebuilt 2-adic precedence edges): **`binary return moment lo = 1.0000000000000002`** (surplus **`+1.853e-16 > 0`**).
  - Exact maximum achievable $\alpha$ of Pass-2 schedule: **`0.7580764655431332`**, cleanly defeating external PR #1053 (`0.758076465542968*`) by `+1.42e-13` with `+2.32e-14` remaining margin.
- **`C_38a` LB (`WR #67`, immutable Pass-1 cert):** Pass-2 E1 and E2 direct analytic $w=1$ evaluation at `q_cert` (`compute_analytic_w1_exact(G, q2)`, zero finite-degree transport on infinite series) yields `PURE_MASS_DECIMAL=0.999937759025` and **`TOTAL_MASS_DECIMAL=1.000026650869`**, matching our Pass-1 clean-room E3 (`1.000026650869667`) to all 12 printed decimal places!
- **`C_86a` UB (`WR #69`) & `C_10a` LB (`WR #70`):** Both raw certificates are 100% bit-identical to Pass 1 (already E3-certified from first principles in Pass 1); `C_10a` Pass-2 exact $2^{N-1}$ angular enumeration (`exact_angular_cap_cost`) matches E3 (`CERTIFIED_B_MAX_HI_DECIMAL=0.563931536507359`).

---

## Gate 5: Pass-2 Hostile Forgery Probe Suite (`50` Probes × `2` Engines = `100` Sequential Runs)

Audit harness: [pass2_gate5_hostile_probes.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/pass2_gate5_hostile_probes.py) -> [pass2_gate5_probe_results.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/pass2_gate5_probe_results.json).

- **Result:** **`50/50` E1 (`100%`) AND `50/50` E2 (`100%`) = `100/100` CLEAN `rc=1` `REJECTED:`** (`0` false accepts, `0` timeouts, `0` unexpected errors, `0` tracebacks).
- **Exact Closure Verification on All `19` Pass-1 Exploit & New Pass-2 Pin/Whitelist Probes:**

| Probe ID | WR | Attack Vector | E1 Exact Rejection (`rc=1`) | E2 Exact Rejection (`rc=1`) |
| :--- | :---: | :--- | :--- | :--- |
| `P10_unicode_arabic_digits` | `C_38a` | Pass-1 exploit: Arabic-Indic `\u0661\u0666\u0663` | `lam_num: invalid integer` (`180 ms`) | `lam_num: invalid unsigned integer` (`4.8 s`) |
| `P11_unicode_superscript_digit` | `C_10a` | Pass-1 exploit: superscript `\u00b2` | `claimed_b_upper: invalid denominator` (`93 ms`) | `claimed_b_upper: invalid denominator` (`5.6 s`) |
| `P37_c86a_unicode_arabic_digits` | `C_86a` | Pass-1 exploit: Arabic-Indic `knot_ints[0]` | `knot_ints[0]: invalid integer` (`110 ms`) | `knot_ints: invalid unsigned integer` (`5.4 s`) |
| `P40_c4b_unicode_arabic_digits` | `C_4b` | New: Arabic-Indic `budget_den` | `budget_den: invalid integer` (`149 ms`) | `budget_den: invalid unsigned integer` (`5.6 s`) |
| `P46_c10a_unicode_arabic_digits` | `C_10a` | New: Arabic-Indic `claimed_b_upper` | `claimed_b_upper: invalid numerator` (`107 ms`) | `claimed_b_upper.num: invalid unsigned integer` (`6.3 s`) |
| `P17b_c38a_EXPLOIT_forged_I2_mu2635` | `C_38a` | Pass-1 exploit: forged `I_fresh[2]` (`mu>2.63525`) | Fresh SHA-256 mismatch `3af965e9...` (`760 ms`) | Fresh SHA-256 mismatch `3af965e9...` (`5.8 s`) |
| `P17c_c38a_forged_tables_mu2712` | `C_38a` | Forged multi-table (`mu>2.71275`) | Base SHA-256 mismatch `d1621b02...` (`745 ms`) | Base SHA-256 mismatch `d1621b02...` (`5.2 s`) |
| `P42_c38a_Vbase_1lsb_pin_tamper` | `C_38a` | New: `+1` LSB on `V_base[4][0]` | Base SHA-256 mismatch `f9757b7d...` (`767 ms`) | Base SHA-256 mismatch `f9757b7d...` (`5.8 s`) |
| `P43_c38a_Fhi17_1lsb_pin_tamper` | `C_38a` | New: `+1` LSB on `F_hi[17][0]` | Base SHA-256 mismatch `f51047b3...` (`759 ms`) | Base SHA-256 mismatch `f51047b3...` (`5.2 s`) |
| `P22_c4b_EXPLOIT_forged_chords437_07586` | `C_4b` | Pass-1 exploit: 1-row `chords_437` (`0.7586`) | `chords_437` SHA-256 mismatch `ec71305b...` (`1.3 s`) | `chords_437` SHA-256 mismatch `ec71305b...` (`6.0 s`) |
| `P23_c4b_EXPLOIT_q215_word_len4` | `C_4b` | Pass-1 exploit: length-4 `(5,43)` words | `word length must be (3, 3)` (`150 ms`) | `word length must be (3, 3)` (`5.7 s`) |
| `P24b_c4b_EXPLOIT_paley_int64_prime_hang` | `C_4b` | Pass-1 exploit: prime `p=2^63-25` | `Paley p=... not in allowed prime set` (`160 ms`) | `Paley p not in allowed prime set` (`5.8 s`) |
| `P38_c4b_duplicate_q215_word_pair` | `C_4b` | New: duplicate `(5,43)` word pair | `duplicate word pair under modulus 215^3` (`143 ms`) | `duplicate word pair under modulus 215^3` (`6.0 s`) |
| `P39_c4b_nonmonotone_retimed_grid` | `C_4b` | New: swapped `retimed_grid[100..101]` | `Non-monotone (5,43) retiming grid at 100` (`1.4 s`) | `Non-monotone (5,43) retiming grid` (`5.7 s`) |
| `P41_c4b_chords437_subtle_count_swap` | `C_4b` | New: sum-preserving `±1` count swap | `chords_437` SHA-256 mismatch `d3c4db6b...` (`1.9 s`) | `chords_437` SHA-256 mismatch `d3c4db6b...` (`6.2 s`) |
| `P47_c4b_paley_nonwhitelist_p19` | `C_4b` | New: non-whitelisted prime `p=19` | `Paley p=19 not in allowed prime set` (`147 ms`) | `Paley p not in allowed prime set` (`5.8 s`) |
| `P36_c10a_EXPLOIT_forged_fibre_kg100` | `C_10a` | Pass-1 exploit: forged `fibre_receipt` (`K_G>100`) | 16-row SHA-256 mismatch `31e84ae9...` (`695 ms`) | 16-row SHA-256 mismatch `31e84ae9...` (`7.5 s`) |
| `P44_c10a_row0_t_subtle_pin_tamper` | `C_10a` | New: `+1e-15` tweak on `rows[0].t` | 16-row SHA-256 mismatch `a44b1b86...` (`730 ms`) | 16-row SHA-256 mismatch `a44b1b86...` (`7.4 s`) |
| `P45_c10a_angular_weight_pin_tamper` | `C_10a` | New: `+1e-12` tweak on angular weight | 16-row SHA-256 mismatch `658c0999...` (`772 ms`) | 16-row SHA-256 mismatch `658c0999...` (`7.3 s`) |

*(All remaining `31` parser/math probes `P01b`, `P02`–`P09`, `P12`–`P17`, `P18`–`P21`, `P24`, `P25`–`P35` also returned `100%` clean `rc=1` `REJECTED:` on BOTH E1 and E2 — full `50`-probe JSON matrix recorded in [referee22_pass2_receipt.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/referee22_pass2_receipt.json).)*

---

## Pass-1 Defect & Advisory Closure Table (`10 / 10 CLOSED_VERIFIED`)

| ID | Pass-1 Severity | Pass-2 Closure Evidence | Status |
| :--- | :---: | :--- | :---: |
| `DEF-THETA-C38A-01` | BLOCKING | Hardcoded canonical MIT base & fresh SHA-256 pins verified against upstream `base.json.gz` & Pass-1 immutable cert; `P17b`/`P17c`/`P42`/`P43` rejected with bit-identical E1/E2 mismatch hashes | **`CLOSED_VERIFIED`** |
| `DEF-THETA-C38A-02` | BLOCKING | Removed finite-degree transport on infinite-height $w=1$; direct `compute_analytic_w1_exact(G, q2)` at `q_cert`; `TOTAL_MASS=1.000026650869` matches clean-room E3 | **`CLOSED_VERIFIED`** |
| `DEF-THETA-C4B-01` | BLOCKING | Hardcoded canonical `PIN_CHORDS_437_SHA256` recomputed directly from `[Chen2026]` `.txt.gz`; `P22` & `P41` rejected with bit-identical E1/E2 mismatch hashes | **`CLOSED_VERIFIED`** |
| `DEF-THETA-C4B-02` | BLOCKING | Enforced `len(w0) == 3 && len(w1) == 3` + pairwise distinctness of all `4,913` pairs; `P23` & `P38` cleanly rejected on E1 & E2 | **`CLOSED_VERIFIED`** |
| `DEF-THETA-C4B-03` | BLOCKING | Enforced `{3,7,11,31,59,103}` whitelist before `is_prime_int` + overflow-safe `d <= div(n, d)`; `P24`, `P24b` (`2^63-25`), `P47` (`p=19`) rejected in `<160 ms` E1 / `<6 s` E2 | **`CLOSED_VERIFIED`** |
| `DEF-THETA-C10A-01` | BLOCKING | Hardcoded canonical `PIN_HJM_UYAR_16ROWS_SHA256` covering all `14` fields × `16` rows recomputed from `[HJM2026]`/`[Uyar2026]`; `P36`, `P44`, `P45` rejected with bit-identical E1/E2 mismatch hashes | **`CLOSED_VERIFIED`** |
| `DEF-THETA-C10A-02` | MODERATE | Replaced negative `-1` sentinels on `max_env_hi` and `min_piv_global` in Julia E2 with explicit `has_max::Bool = false` / `has_min_piv::Bool = false` | **`CLOSED_VERIFIED`** |
| `DEF-THETA-PARSER-01` | BLOCKING | All `4` Python E1 verifiers enforce `s.isascii() and s.isdigit()`; `0` bare `.isdigit()` remain; `P10`, `P11`, `P37`, `P40`, `P46` cleanly rejected on E1 & E2 | **`CLOSED_VERIFIED`** |
| `ADVISORY-UPSTREAM-PR1053` | ADVISORY | Pass-2 upgraded `C_4b` (`75807646554311/10^14`) strictly beats external PR #1053 (`0.758076465542968*`) by `+1.42e-13`, independently certified by 80-digit E3 | **`CLOSED_VERIFIED`** |
| `ADVISORY-C10A-PROVENANCE-HASH` | ADVISORY | Upgraded angular cap check to exact $2^{N-1}$ sign enumeration (`exact_angular_cap_cost`) in E1 & E2 + canonical 16-row SHA-256 pin verified directly from upstream HJM | **`CLOSED_VERIFIED`** |

---

## Final Sign-Off

**Independent Hostile Soundness Referee #22 Pass 2 stamps `4 / 4 SOUND_VERIFIED`** for **Wave-18 Hunter Theta (`WR #67` `C_38a` LB, `WR #68` `C_4b` LB, `WR #69` `C_86a` UB, `WR #70` `C_10a` LB)**. All four records satisfy every mathematical, clean-room E3, 3-way cross-OS, WSL RSS, provenance, and adversarial forgery soundness requirement and are cleared for `v1.9` packaging.
