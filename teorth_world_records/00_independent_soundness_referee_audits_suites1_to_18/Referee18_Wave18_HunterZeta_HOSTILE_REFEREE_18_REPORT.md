# Independent Hostile Soundness Referee #18 — Final Adversarial Audit Report (`WR #59` – `WR #62`, Hunter Zeta)

**Audit Date (UTC):** `2026-12-17`  
**Audit Cycle:** **Pass-1 (`4/4 REJECTED` on verifier defects)** $\to$ **Pass-2 Final Re-Audit (`4/4 SOUND_VERIFIED` — CLEARED FOR RELEASE `v1.7`!)**  
**Audited Package (STRICT READ-ONLY):** [`opencode_hunter_zeta/`](outputs/wave18_20261216/opencode_hunter_zeta/)  
**Pass-2 Manifest SHA-256 (`0` JSON floats, `0` duplicate keys, `13/13` matches):** `5d2fe5bd70ea7e60a623970f8d8d289a62df516bafd58ae15a6f48a3612108a2` (`6,029 B`)  
**Referee Deliverable Root:** [`soundness_referee_18_hunter_zeta/`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/)  
**Machine-Readable Receipt (`0` JSON floats, `0` dup keys):** [`referee18_receipt.json`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/referee18_receipt.json)

---

## 1. Executive Final Verdict Summary (`4 / 4 SOUND_VERIFIED`)

> **PASS-2 FINAL RULING:** Every defect identified in Pass 1 across all 7 patched verifier files (`c57c` E1, `c57a` E1 & E2, `c4a` E1 & E2, `c82a` E1 & E2) has been **surgically and completely remediated** with **ZERO regressions**, **ZERO remaining `Int64` overflow/wraparound vectors**, **ZERO directed-rounding inversions** (`218` MPFR `setrounding` blocks audited), **ZERO uncaught `InexactError`s**, and **`72 / 72` clean `CertRejectError` rejections** across **36 hostile forged probes** (`24` Pass-1 + `12` fresh Pass-2 probes, including the universal E1+E2 Trefethen 4× wedge and 4 pure nested duplicate-key probes).
>
> All **4 raw mathematical certificates** (`c57c_ub_cert.json`, `c57a_ub_cert.json`, `c4a_lb_cert.json`, `c82a_ub_cert.json`) AND `c57c_ub/verify_c57c_ub_engine2.jl` are **cryptographically 100% bit-identical to Pass 1** (`5/5` SHA-256 matches), strictly binding our zero-shared-code **Clean-Room Engine-3 `4/4 PASS`** proofs to the Pass-2 release package.
>
> **ALL 4 WORLD-RECORD CANDIDATES (`WR #59` – `WR #62`) ARE STAMPED `SOUND_VERIFIED`.**

| WR # | Constant | Dir | Certified Exact Bound | Live `teorth` Record Beaten (`0` PR Collisions) | Clean-Room E3 (Zero Shared Code) | Pass-2 E1 (`Win` & `WSL -B -O`) | Pass-2 E2 (`WSL Julia 1.12.7`) | Hostile Probes (`E1` / `E2`) | Final Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **#59** | `C_57c` | **UB** | `< 65626791 / 10^8` (`< 0.65626791`) | `< 0.65626800389` (`[NW2026-57c]`) | **PASS** (`<= 0.656267907048`, `258.0s`) | **PASS** (bit-identical, `11/11` NCs) | **PASS** (immutable Pass-1, `440 MB`, `8/8` NCs) | **`9/9`** / **`9/9`** | **`SOUND_VERIFIED`** |
| **#60** | `C_57a` | **UB** | `log k < -2769/250000000`, `B < 117964107/250000000` (`< 0.471856428`) | `< 0.4718564447`, `log k < -11039/10^9` (`[NW2026-57a]`) | **PASS** (exact 4× Trefethen, `B <= 0.471856427063`, `481.7s`) | **PASS** (bit-identical, `11/11` NCs, `logk <= -11076.168/10^9`) | **PASS** (`822 MB`, `8/8` NCs, exact 4× Trefethen `logk <= -11076.201/10^9`) | **`9/9`** / **`9/9`** | **`SOUND_VERIFIED`** |
| **#61** | `C_4a` | **LB** | `1D > 111485822181/50000000000`, `2D > 111485823021/50000000000` (`> 2.22971646042`) | `> 2.2297163382` 2D / `2.2297163214` 1D (`[Don2026-4a]`) | **PASS** (brute-force `2,063,496` pairs + exact Perron, `15.5s`) | **PASS** (bit-identical, `12/12` NCs) | **PASS** (`762 MB`, `9/9` NCs, `0` `Int64` wrap) | **`9/9`** / **`9/9`** | **`SOUND_VERIFIED`** |
| **#62** | `C_82a` | **UB** | `<= 2518616293 / 10^10` (`<= 0.2518616293`) | `<= 0.25186164` (`[NW2026-82a]`) | **PASS** (SymPy exact GCD + fixed `M`-panel, `0.251861629243`, `174.0s`) | **PASS** (bit-identical, `11/11` NCs, `0.251861629242`) | **PASS** (`1,478 MB`, `8/8` NCs, monotone `M`-panel) | **`9/9`** / **`9/9`** | **`SOUND_VERIFIED`** |

---

## 2. Cryptographic Immutability, Pass-1 Binding & Manifest Gate

1. **Pre- vs. Post-Audit Pass-2 Immutability (`236 / 236` Files Unchanged):**
   - Pre-audit snapshot: [`pass2_baseline_hashes.json`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/pass2_baseline_hashes.json) (`236` files).
   - Post-audit snapshot: [`pass2_post_audit_hashes.json`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/pass2_post_audit_hashes.json) (`236` files).
   - Diff across entire Pass-2 audit: **`added = 0, deleted = 0, modified = 0`** (`100%` read-only compliance; Python always invoked with `-B` and `PYTHONDONTWRITEBYTECODE=1`).
2. **Pass-1 $\to$ Pass-2 Diff & `5 / 5` Cryptographic Binding Gate:**
   - Exactly `9` files changed between Pass 1 and Pass 2: the `7` patched verifiers + `manifest.json` + `HUNTER_ZETA_REPORT.md` (`0` files added, `0` deleted).
   - All **4 raw certificate JSONs** AND **`c57c_ub/verify_c57c_ub_engine2.jl`** are **100% bit-identical to Pass 1**:
     - `c57c_ub/c57c_ub_cert.json`: `decd1635e348a999b83fc19e36446102c754ca435dd47a27508d4c4c8030a177` (`42,509 B`) — **BIT-IDENTICAL**
     - `c57a_ub/c57a_ub_cert.json`: `3fa4581a6597379ac93ab6f8d4f095431fa93582564a68be9776e22eaea745ca` (`5,798 B`) — **BIT-IDENTICAL**
     - `c4a_lb/c4a_lb_cert.json`: `1cd23841989a2400babe9b611462dc91a91cfa4947a3a52494039bf9ead34bc4` (`35,956 B`) — **BIT-IDENTICAL**
     - `c82a_ub/c82a_ub_cert.json`: `ff8a445e4f8b34f82cf4c1eeff496b223b405591c868254a2597ccebefc1171b` (`291,833 B`) — **BIT-IDENTICAL**
     - `c57c_ub/verify_c57c_ub_engine2.jl`: `67118a99584abdf617f783cdc37007bbeb9e9311bf368c64e4d9e2d5361efee4` (`41,045 B`) — **BIT-IDENTICAL**
3. **Pass-2 Manifest & Upstream Collision Gate:**
   - `manifest.json` (`6,029 B`, SHA-256 `5d2fe5bd70ea7e60a623970f8d8d289a62df516bafd58ae15a6f48a3612108a2`): **`13 / 13` exact SHA-256 & byte-length matches** (`0` mismatches).
   - Strictly **`0` JSON floats/constants** (`NaN`/`Infinity`) and **`0` duplicate keys** across `manifest.json` and all 4 certificate JSONs.
   - Live `teorth/optimizationproblems` check (`10` open PRs repository-wide): **`0` open-PR collisions** on `57c`, `57a`, `4a`, `82a`, and **`0` collisions** with held `WR #1..#58`.

---

## 3. Pass-1 Findings vs. Pass-2 Surgical Remediation Verification

Every single Pass-1 defect was verified fixed by **line-by-line code inspection**, **automated static/AST/rounding scans**, and **targeted live hostile probes**:

| Pass-1 Defect ID | Affected Verifiers | Pass-1 Root Cause & Live Exploit | Pass-2 Surgical Fix Verified Line-by-Line | Live Pass-2 Verification Proof |
| :--- | :--- | :--- | :--- | :--- |
| **DEF-1 (JSON Parser)** | All 4 Python E1 (`c57c`, `c57a`, `c4a`, `c82a`) | `json.loads()` lacked `parse_float`, `parse_constant`, `object_pairs_hook` -> `5/24` probes escaped with `EXIT 0` via duplicate keys + `1E-5` floats. | `load_strict_json` installed in all 4 E1 verifiers (`c57c:57-80`, `c57a:61-84`, `c4a:67-90`, `c82a:64-87`) with `parse_float=reject_float`, `parse_constant=reject_constant`, `object_pairs_hook=no_dup_pairs`, plus 2 built-in JSON NCs each. | All root & nested dup-key, `1E5`, `1E-5`, `NaN`, `Infinity` probes (`16/16` across E1) rejected cleanly with `CertRejectError`. |
| **DEF-2 (Trefethen 4× GL Bound)** | `WR #60` (`C_57a`) BOTH E1 & E2 | Unsound prefactor `(256/15)*rho^(-2n)/(rho^2 - 1)` omitted numerator `rho^2` of Trefethen (2008) Thm 4.5 (4× under-bounded at `rho=2`, violated by `T_32(x)`). | Fixed to exact `(256/15)*rho^(-2n)/(1 - rho^(-2))` in `c57a` E1 (`L1324-1327`) and E2 (`L1288`), exact outward value `1024 / (45 * 2^32) = 5.2981906467e-9`. | Universal surgical Trefethen 4× wedge probe (`probe_p2_c57a_01_trefethen_4x_wedge.json`, `target_logk = -110762018/10^13`, accepted by buggy 1× E2!) cleanly **REJECTED** by BOTH E1 and E2! |
| **DEF-3 (`Int64` Wraparound)** | `WR #61` (`C_4a`) Julia E2 | `BigInt(3 * b)` and `c_blk * c_blk - 1` computed in `Int64` (`L557, 560`) -> live exploit `b_v = 6148914691236517207` (`3*b == 5 mod 2^64`) violated `rate_test(v)` by $10^{2145}$ yet exited `0` (`PASS` + `8/8` NCs)! | `rate_test_exact` (`L556-570`) and `pow_up`/`pow_down` (`L522-554`) converted to 100% `BigInt` (`BigInt(3)*b`, `c_blk*c_blk - BigInt(1)`, `BigInt` exponents, early `rhs_lo <= 0` guard) + built-in `NC9_int64_wrap_3b_attack`. Audited all 906 lines: **0 remaining `Int64` overflow vectors**. | Both Pass-1 `b_v` wrap exploit (`probe_c4a_02_int64_wrap_3b_julia.json`) AND new Pass-2 `b_p` wrap exploit (`probe_p2_c4a_01_int64_wrap_bp_3b.json`) cleanly **REJECTED** (`round[0]: rate_test(v/p) failed`). |
| **DEF-4 (`M`-Panel Interval Guards)** | `WR #62` (`C_82a`) BOTH E1 & E2 | Inverted interval guards (`C_hi <= -bh_lo`, `bh_lo == 0 or C_hi >= bh_lo`) could under-bound linear-wedge integral when `bh_lo < bh_hi`. | Replaced in E1 (`L923-936`) and E2 (`L913-929`) with globally monotone envelope $I(C_{\mathrm{hi}}, b_{h,\mathrm{hi}})$: `C_hi <= -bh_hi -> 0`, `C_hi >= bh_hi -> C_hi`, else `(C_hi + bh_hi)^2 / (4*bh_hi)` with strict opposite-direction outward rounding (`RoundUp` num / `RoundDown` den). | `50`-panel `P -> M` stress probe (`probe_p2_c82a_01_mpanel_stress_tight_target.json`) cleanly **REJECTED** on BOTH E1 and E2. |
| **DEF-5 (`Int64` Cast Guards)** | `C_57a` E2 & `C_82a` E2 | Unchecked `Int(val)` threw uncaught `InexactError` on `2^100` integers instead of `CertRejectError`. | `parse_exact_int` (`c57a:181-186`, `c82a:181-186`) enforces `BigInt(typemin(Int)) <= bx <= BigInt(typemax(Int))` before `Int(bx)` (the ONLY `Int(...)` call in each file). | `probe_c57a_03_int100_overflow_stripN.json`, `probe_c82a_03_int100_overflow_panel.json`, `probe_p2_c57c_02_huge_int_2p100.json` ALL throw clean `CertRejectError` (`0` `InexactError`s!). |

### Note on `WR #60` (`C_57a`) Engine-2 vs. Engine-1/Engine-3 Tightness (Verified 100% Sound)
During our Pass-2 surgical wedge testing, we observed that Julia E2 proves a slightly tighter `XK` lower bound (`XK in [0.0134698265, 0.0134698856]`, `log k <= -11076.201458/10^9`) than Python E1 (`XK_lo = 0.013468795`, `log k <= -11076.168/10^9`) and Clean-Room E3 (`XK_lo = 0.013468799`, `log k <= -11076.168/10^9`) while using the **identical exact 4× Trefethen prefactor** (`gl_err_prefac = 5.2981906467e-9`).
- Our independent diagnostic ([`diag_c57a_e2.jl`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/diag_c57a_e2.jl) + [`test_cosh_bloat.py`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/test_cosh_bloat.py)) proved the exact mathematical reason: Python E1 and Clean-Room E3 evaluate `cosh(y) = (exp(y) + exp(-y))/2` (sound superset with interval dependency bloat on the `6x6` Bernstein boxes), whereas Julia E2 uses exact monotone MPFR `iv_cosh`/`iv_sinh` (`L380-400`), reducing `M_hi` bloat by `8×–36×` (e.g., vertex `P`: `M_hi = 0.026680 -> 0.003381` verified identically in 160-bit `mpmath.iv`!).
- Both enclosures strictly contain the true integral and overlap cleanly (`0.013468799 < 0.0134698265 < 0.0134698856`). Setting the universal wedge probe to `target_logk = -110762018/10^13` (`-11076.2018/10^9`, strictly between buggy 1× E2 `-11076.2022/10^9` and fixed 4× E2 `-11076.2015/10^9`) triggered clean `CertRejectError` rejection on **BOTH** E1 and E2!

---

## 4. Static, Security & Directed-Rounding Audit (ALL 8 Verifiers)

Executed via [`audit_static.py`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/audit_static.py) & [`audit_setrounding.py`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/audit_setrounding.py) on Pass-2 files:
- **`ast.Assert` / `@assert`:** **`0`** across all 8 verifiers.
- **Float literals / `float()` / `Float16`/`32`/`64`:** **`0`** across all 8 verifiers.
- **Non-stdlib imports/packages:** **`0`** across all 8 verifiers (`using`/`import` count in Julia E2 = `0`).
- **Dynamic execution / shell / path / IP-firewall leaks (`eval`, `exec`, `pickle`, `shell=True`, hardcoded OS paths):** **`0`** across all 8 verifiers.
- **Strict JSON loaders (`json.loads`):** `4/4` Python E1 verifiers call `json.loads` exclusively inside `load_strict_json` with `['parse_float', 'parse_constant', 'object_pairs_hook']`; `4/4` Julia E2 verifiers use built-in strict byte-level recursive-descent zero-float duplicate-key-rejecting parsers.
- **MPFR `setrounding` audit:** All **`218`** `setrounding(BigFloat, RoundUp/RoundDown)` blocks (`41` in `c57c`, `75` in `c57a`, `0` in `c4a`, `102` in `c82a`) audited — **`0` rounding-direction inversions**.
- **Honest Epistemic Scope (`MATH-INV-01`):** `HUNTER_ZETA_REPORT.md` accurately distinguishes Tier-2 Unconditional results (`WR #59 C_57c` modulo Ahlfors–Grunsky/Wikström; `WR #62 C_82a` modulo `[Doc01b]`) from Tier-2 Self-Contained results conditional on published upstream theorems (`WR #60 C_57a` modulo Gu/NW 27-orbit tiling & variational framework; `WR #61 C_4a` modulo Lu's published recursion & 1D/2D transfer-matrix theorem).

---

## 5. Independent Zero-Shared-Code Clean-Room Engine-3 Proofs (Bound by SHA-256)

All 4 raw certificates are **100% bit-identical** to Pass 1, cryptographically binding our 4 independent from-scratch Clean-Room Engine-3 verifiers:
1. **[`cleanroom_e3_c57c.py`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/cleanroom_e3_c57c.py)** (`160-bit mpmath.iv`, `257.98s`): **PASS** — 6 deg-28 Bernstein slits disjoint, `1,040`-split gap-free quadtree cover, `J in [-0.004841070542, -0.004841070429]`, `2*sum(eps) <= 5.526e-9`, **`C_57c <= 0.656267907048 < 65626791/10^8`**.
2. **[`cleanroom_e3_c57a.py`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/cleanroom_e3_c57a.py)** (`160-bit mpmath.iv`, exact 4× Trefethen bound + symmetric `W` tail, `481.71s`): **PASS** — `27` orbits (`156` disks/kites), `W_hi = 0.500742763`, `qlow_lo = 0.000457132`, `X0_lo = 0.222327053544`, `XK_lo_FIXED = 0.013468798566`, `E0_lo = 0.088665310351`, **`log k <= -11076.168/10^9 < -11076/10^9`**, **`C_57a <= 0.471856427063 < 471856428/10^9`**.
3. **[`cleanroom_e3_c4a.py`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/cleanroom_e3_c4a.py)** (`100%` exact `int`/`Fraction`, direct brute-force all `2,063,496` pairs Hamming $d \ge 4$, `15.50s`): **PASS** — `1,312` FlagTable edges (`eta = 350197098135/2^40`), `2,032` PivotCode codewords (`B(127) > 322043349/10^9`), `19,683/19,683` Sync27 triples, 4 exact rational bootstrap rounds, **`1D > 111485822181/50000000000`**, **`2D > 111485823021/50000000000`**.
4. **[`cleanroom_e3_c82a.py`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/cleanroom_e3_c82a.py)** (SymPy exact `Poly.gcd` over $\mathbb{Q}[w]$ + `288/160/128-bit mpmath.iv` + monotone `M`-panel envelope, `173.98s`): **PASS** — `3` monic deg-112 denoms, `37` SF nums, `111/111` exact coprime pairs, Rouché–Lagrange `max ratio = 6.530e-12 << 1`, `Mahler <= 0.251858001853`, `Integral <= 0.000003627390`, **`Total <= 0.251861629243 < 2518616293/10^10`**.

---

## 6. Pass-2 Sequential Cross-OS Replays (`4/4` E1 Bit-Identical + `4/4` E2 `<= 2 GB` WSL RSS)

| WR # | Engine 1 Win `python -B -O` | Engine 1 WSL `python3 -B -O` | E1 Cross-OS Bit-Identical | E1 WSL Peak RSS | E1 Built-in NCs | Engine 2 WSL `julia 1.12.7` | E2 WSL Peak RSS (`<= 2 GB`) | E2 Built-in NCs |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **#59 (`C_57c`)** | `EXIT 0` (`118.3s`) | `EXIT 0` (`110.9s`) | **YES** | `20 MB` (`20,108 KB`) | **`11 / 11`** | `EXIT 0` (`210.1s`, immutable Pass-1 `67118a99`) | **`440 MB`** (`450,560 KB`) | **`8 / 8`** |
| **#60 (`C_57a`)** | `EXIT 0` (`219.3s`) | `EXIT 0` (`208.6s`) | **YES** | `22 MB` (`22,552 KB`) | **`11 / 11`** | `EXIT 0` (`591.9s`) | **`822 MB`** (`841,972 KB`) | **`8 / 8`** |
| **#61 (`C_4a`)** | `EXIT 0` (`28.3s`) | `EXIT 0` (`27.1s`) | **YES** | `65 MB` (`66,848 KB`) | **`12 / 12`** | `EXIT 0` (`29.0s`) | **`762 MB`** (`781,248 KB`) | **`9 / 9`** |
| **#62 (`C_82a`)** | `EXIT 0` (`186.4s`) | `EXIT 0` (`181.1s`) | **YES** | `22 MB` (`22,348 KB`) | **`11 / 11`** | `EXIT 0` (`87.4s`) | **`1,478 MB`** (`1,513,488 KB`) | **`8 / 8`** |
| **TOTALS** | **`4 / 4 PASS`** | **`4 / 4 PASS`** | **`4 / 4 BIT-IDENTICAL`** | Max **`65 MB`** | **`45 / 45`** | **`4 / 4 PASS`** | Max **`1,478 MB <= 2,048 MB`** | **`33 / 33`** |

---

## 7. Hostile Forged Probe Attack Matrix (`72 / 72` CLEAN `CertRejectError` REJECTIONS!)

All **`36`** unique hostile forged JSON probes (`24` in [`forged_probes/`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/forged_probes/) + `12` fresh Pass-2 probes in [`forged_probes_pass2/`](outputs/wave18_20261216/soundness_referee_18_hunter_zeta/forged_probes_pass2/)) were executed against BOTH Engine 1 (`python -B -O`) and Engine 2 (`wsl /opt/julia-1.12.7/bin/julia`, sequential): **`72 / 72` clean `CertRejectError` rejections, `0` `EXIT 0` escapes, `0` uncaught `InexactError`s!**

### Pass-1 Probe Re-Attack (`48 / 48` Clean `CertRejectError` Rejections)
| WR | Probe File (`forged_probes/`) | Engine 1 (`python -B -O`) | Engine 2 (`WSL julia 1.12.7`) |
| :--- | :--- | :--- | :--- |
| `C_57c` | `probe_c57c_01_dup_key_float.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57c` | `probe_c57c_02_dup_key_forged_target.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57c` | `probe_c57c_03_sci_float_1E5.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57c` | `probe_c57c_04_crossing_slits.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57c` | `probe_c57c_05_forged_P_tau.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57c` | `probe_c57c_06_target_1ulp_overclaim.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57a` | `probe_c57a_01_dup_key_float.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57a` | `probe_c57a_02_sci_float_1E5.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57a` | `probe_c57a_03_int100_overflow_stripN.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`: `strip_N: integer out of Int64 range`) |
| `C_57a` | `probe_c57a_04_gl_node_order_swap.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57a` | `probe_c57a_05_orbit_mult_inflation.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57a` | `probe_c57a_06_target_B_1ulp_overclaim.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_4a` | `probe_c4a_01_dup_key_float.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_4a` | `probe_c4a_02_int64_wrap_3b_julia.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`: `round[0]: rate_test(v) failed`) |
| `C_4a` | `probe_c4a_03_pivot_dist2_replace.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_4a` | `probe_c4a_04_flag_multiblock_out.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_4a` | `probe_c4a_05_perron_J_inflated.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_4a` | `probe_c4a_06_sci_float_1E5.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_82a` | `probe_c82a_01_dup_key_float.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_82a` | `probe_c82a_02_sci_float_1E5.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_82a` | `probe_c82a_03_int100_overflow_panel.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`: `panels[1].lvl: integer out of Int64 range`) |
| `C_82a` | `probe_c82a_04_overlapping_root_disks.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_82a` | `probe_c82a_05_non_coprime_scaled_denom.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_82a` | `probe_c82a_06_panel_overlap.json` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |

### Fresh Pass-2 Targeted Probes (`24 / 24` Clean `CertRejectError` Rejections)
| WR | Probe File (`forged_probes_pass2/`) | Attack Vector | Engine 1 (`python -B -O`) | Engine 2 (`WSL julia 1.12.7`) |
| :--- | :--- | :--- | :--- | :--- |
| `C_57c` | `probe_p2_c57c_01_nested_dup_nan.json` | Nested dup key + `NaN` inside `arcs[0]` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57c` | `probe_p2_c57c_02_huge_int_2p100.json` | `2^100` integer in `cover_tree[0]` axis | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57c` | `probe_p2_c57c_03_pure_nested_dup_key.json` | Pure nested duplicate key `"y"` (no floats) | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57a` | `probe_p2_c57a_01_trefethen_4x_wedge.json` | Surgical universal Trefethen 4× wedge (`target_logk = -110762018/10^13`) | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57a` | `probe_p2_c57a_02_nested_dup_sci_1E5.json` | Nested dup key + `1E5` float in `vertices[0]` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_57a` | `probe_p2_c57a_03_pure_nested_dup_key.json` | Pure nested duplicate key `"name"` (no floats) | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_4a` | `probe_p2_c4a_01_int64_wrap_bp_3b.json` | `3*b_p == 5 mod 2^64` wraparound (`b_p = 6148914691236517207`) | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_4a` | `probe_p2_c4a_02_nested_dup_infinity.json` | Nested dup key + `Infinity` in `bootstrap_rounds[0]` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_4a` | `probe_p2_c4a_03_pure_nested_dup_key.json` | Pure nested duplicate key `"z_in"` (no floats) | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_82a` | `probe_p2_c82a_01_mpanel_stress_tight_target.json` | 50 `P->M` panels monotone envelope stress + tight target `251861629240/10^12` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_82a` | `probe_p2_c82a_02_nested_dup_sci_float.json` | Nested dup key + `1E-5` float in `denominators[0]` | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |
| `C_82a` | `probe_p2_c82a_03_pure_nested_dup_key.json` | Pure nested duplicate key `"mult"` (no floats) | **REJECTED** (`CertRejectError`) | **REJECTED** (`CertRejectError`) |

---

## 8. Final Certification Sign-Off

- **`WR #59` (`C_57c` UB `< 65626791 / 10^8`):** **`SOUND_VERIFIED`** (Tier-2 Unconditional)
- **`WR #60` (`C_57a` UB `log k < -2769/250000000`, `C_57a < 117964107/250000000`):** **`SOUND_VERIFIED`** (Tier-2 Self-Contained modulo published Gu/NW tiling & variational theorems)
- **`WR #61` (`C_4a` LB `1D > 111485822181/50000000000`, `2D > 111485823021/50000000000`):** **`SOUND_VERIFIED`** (Tier-2 Exact Integer modulo Lu's published recursion theorem)
- **`WR #62` (`C_82a` UB `<= 2518616293 / 10^10`):** **`SOUND_VERIFIED`** (Tier-2 Unconditional `[Doc01b]`)

**Cleared for Priority Release `v1.7` (`4 / 4 SOUND_VERIFIED`).**
