# Hostile Soundness Referee #22 Report — Wave-18 Pure-Math Hunter Theta (`WR #67`–`#70`)

> **Audit Target (READ-ONLY):** [opencode_hunter_theta/](outputs/wave18_20261216/opencode_hunter_theta/)  
> **Target Manifest:** [manifest.json](outputs/wave18_20261216/opencode_hunter_theta/manifest.json) (SHA-256 `4842008142e00e51f6334e3ed092b3a46cc92b629765d26c909fe3e8664462c9`, verified bit-identical pre- and post-audit)  
> **Machine-Readable Receipt:** [referee22_receipt.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/referee22_receipt.json)  
> **Timestamp (UTC):** `2026-12-17T18:28:49Z`  
> **Epistemic Standard:** `AGENTS.md` (`MATH-INV-01..04`, `SEC-INV-01..03`, `PLAN-INV-01..02`) & `solver-independent-validation`

---

## Executive Verdict: **`NEEDS_FIX`** (Do Not Package into `v1.9` Until Pass-2 Remediation)

| Metric | Result | Gate Status |
| :--- | :--- | :---: |
| **Underlying Mathematical Data Authenticity (Clean-Room E3)** | **`4 / 4` AUTHENTIC** (all 4 certificates verified from first principles / bit-for-bit upstream provenance) | **PASS** |
| **Gate 1: Hash, Provenance, License, IP Firewall, Live SOTA & PRs** | `13/13` hashes match; `0` CC-BY-NC-SA; `0` IP-firewall; `0` American OpenCode models; `0` WR #1..#66 collisions; **open PR #1053 surpasses `C_4b` LB by `+6.8e-14`** | **PASS w/ PR #1053 ADVISORY** |
| **Gate 2: Static Zero-Float / Zero-Assert / Strict-JSON Audit** | `0` floats, `0` asserts, `0` BigFloats, `0` external deps, `0` duplicate keys/surrogates in all 4 certs & 8 verifiers | **PASS** |
| **Gate 3: 3-Way Cross-OS Sequential Replay (`<= 2,048 MB` WSL RSS)** | `12 / 12` runs `rc=0`, 3-way bit-identical, `56/56` E1 + `56/56` E2 built-in NCs, peak WSL RSS `1,333.2 MB` | **PASS** |
| **Gate 4: Zero-Shared-Code Clean-Room E3 Verification** | **`4 / 4` PASS** (`C_38a`, `C_4b`, `C_86a`, `C_10a` underlying claims genuinely hold) | **PASS** |
| **Gate 5: Hostile Custom Forgery Probes (`40` probes × `2` engines = `80` runs)** | **E1: `32/40` clean rejects (`6` FALSE ACCEPTS, `1` TIMEOUT, `1` UNEXPECTED ERROR)**<br>**E2: `35/40` clean rejects (`4` FALSE ACCEPTS, `1` TIMEOUT, `0` UNEXPECTED ERRORS)** | **FAIL (`7 BLOCKING`, `1 MODERATE`)** |

> **Core Distinction (Zero Rubber-Stamping):**  
> The **underlying mathematical bounds and witness data** in all four records (`WR #67`–`#70`) are **100% genuine** (Tier 2 certified finite/analytic reductions verified by clean-room E3 scripts and bit-for-bit upstream table cross-checks).  
> However, **BOTH E1 (Python) and E2 (Julia) verifiers for `WR #67` (`C_38a`), `WR #68` (`C_4b`), and `WR #70` (`C_10a`) contain live-reproduced forgery holes** where a maliciously tampered certificate passes **both** engines with `EXIT 0` (`VERIFIED: ... PASS`) while certifying **bogus or mathematically impossible bounds** (e.g., `K_G^R > 100` on `C_10a` vs Krivine's UB `1.7822`, `mu > 2.63525` on `C_38a`, and `C_4b >= 0.7586` on `C_4b`).  
> Meanwhile, **`WR #69` (`C_86a` UB) is 100% mathematically self-contained and airtight** (zero unpinned tables, zero mathematical exploits found), failing Gate 5 **solely** due to a 1-line Python `str.isdigit()` non-ASCII Unicode parser defect (`DEF-THETA-PARSER-01`) shared across all four Python E1 verifiers.

---

## Per-WR Scorecard (`WR #67`–`#70`)

| WR | Constant | Claimed Exact Bound (Decimal) | Live `main` SOTA | Live Open PRs (`teorth/optimizationproblems`) | Clean-Room E3 Data | Gate 5 Hostile Probes | Per-WR Verdict | Defects |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| **#67** | `C_38a` LB (2D SAW $\mu_{\mathbb{Z}^2}$) | $2^{64} / 7005158900000000000$ (`2.633308442683...`) | `[Tir2026-38a]` (`2.63330775*`) — **BEATEN** (`+6.917e-7`) | **PR #1040** (`@d3lefts`, `2.633308226535349*`) — **BEATEN** (`+2.161e-7`) | **AUTHENTIC** | **FAIL** (`P10`, `P17b`) | **`NEEDS_FIX`** | `DEF-THETA-C38A-01`, `DEF-THETA-C38A-02`, `DEF-THETA-PARSER-01` |
| **#68** | `C_4b` LB (Furstenberg–Sárközy) | $7580764655429 / 10^{13}$ (`0.75807646554290`) | `[Tir2026-4b]` (`0.7580764655425*`) — **BEATEN** (`+4.0e-13`) | **PR #1053** (`@d3lefts`, `0.758076465542968*`, opened `17:37:54Z`) — **TRAILS** (`-6.8e-14`) | **AUTHENTIC** | **FAIL** (`P22`, `P23`, `P24b`) | **`NEEDS_FIX`** | `DEF-THETA-C4B-01`, `DEF-THETA-C4B-02`, `DEF-THETA-C4B-03`, `DEF-THETA-PARSER-01` + `ADVISORY-UPSTREAM-PR1053` |
| **#69** | `C_86a` UB (Schur–Siegel–Smyth trace) | $214564422549623364744811784731 / 118842243771396368000731840512$ (`1.805455835741...`) | `[NW2026-86aC]` (`1.8054617859*`) — **BEATEN** (`-5.950e-6`) | `0` open PRs | **AUTHENTIC** (100% self-contained) | **FAIL** (E1 parser only: `P37`) | **`NEEDS_FIX_MINOR_PARSER_ONLY`** | `DEF-THETA-PARSER-01` (1-line `.isascii()` fix) |
| **#70** | `C_10a` LB (Real Grothendieck $K_G^{\mathbb{R}}$) | $10^{10} / 5639315367$ (`1.773264899941...`) | `[Kaw2026-10a]` (`1.77325751406846*`) — **BEATEN** (`+7.386e-6`) | `0` open PRs | **AUTHENTIC** | **FAIL** (`P11`, `P36`) | **`NEEDS_FIX`** | `DEF-THETA-C10A-01`, `DEF-THETA-C10A-02`, `DEF-THETA-PARSER-01` + `ADVISORY-C10A-PROVENANCE-HASH` |

---

## Gate 1: Hash, Provenance, Licensing, IP-Firewall & Live Upstream Audit

Audit scripts: [gate1_hash_provenance.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate1_hash_provenance.py), [inspect_prs_and_ledger.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/inspect_prs_and_ledger.py), [build_referee22_receipt.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/build_referee22_receipt.py) -> [gate1_report.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate1_report.json).

### 1.1 Pre- and Post-Audit SHA-256 Immutability Verification (`13 / 13` Indexed Files + Manifest + Receipts)
The target directory [opencode_hunter_theta/](outputs/wave18_20261216/opencode_hunter_theta/) remained **100% read-only and bit-identical** before and after all audit runs:

| File (relative to `opencode_hunter_theta/`) | Bytes | Verified SHA-256 (Pre- & Post-Audit) | Match |
| :--- | ---: | :--- | :---: |
| [manifest.json](outputs/wave18_20261216/opencode_hunter_theta/manifest.json) | 2,000 | `4842008142e00e51f6334e3ed092b3a46cc92b629765d26c909fe3e8664462c9` | EXACT |
| [HUNTER_THETA_REPORT.md](outputs/wave18_20261216/opencode_hunter_theta/HUNTER_THETA_REPORT.md) | 15,310 | `d709f2e214411e361f3bd20ba89bab214a526d89935b261dec84bb20db498802` | EXACT |
| [c38a_lb/c38a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_theta/c38a_lb/c38a_lb_cert.json) | 4,130,592 | `8fed3528e65897f4fdb60647a20e20a59f4452dd6d76412aa3f6c5b8e122b64c` | EXACT |
| [c38a_lb/verify_c38a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c38a_lb/verify_c38a_lb_independent.py) | 26,927 | `391fe629c9d5397eddf312819a3a5bd2151091808140157d8f2cb14c1d02b23f` | EXACT |
| [c38a_lb/verify_c38a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c38a_lb/verify_c38a_lb_engine2.jl) | 32,744 | `9acc4404eb4a41cb087066ed47336515c78c6f1fc6c58fb8a0a3e5a8fffd7def` | EXACT |
| [c4b_lb/c4b_lb_cert.json](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/c4b_lb_cert.json) | 2,641,362 | `b0d430178dd3a8a34ffb61d6b85ce3605756d5855423ab32523c47a96b0d82cb` | EXACT |
| [c4b_lb/verify_c4b_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_independent.py) | 30,359 | `e9074f8df4687782532334e35ebfeb801572a61b68eb7652dbc6fa01058fb506` | EXACT |
| [c4b_lb/verify_c4b_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_engine2.jl) | 42,278 | `799c393583ec79d89d614eafdf86de3398f173d6b5d387078b648798c56190ad` | EXACT |
| [c86a_ub/c86a_ub_cert.json](outputs/wave18_20261216/opencode_hunter_theta/c86a_ub/c86a_ub_cert.json) | 115,003 | `afb54f31d40be8dce77f6d4b51ea73749cabbda6afe69b2aceb1eb07228f421e` | EXACT |
| [c86a_ub/verify_c86a_ub_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c86a_ub/verify_c86a_ub_independent.py) | 65,316 | `53360d57433d5d57a93eda76963bb4157fe166a6b230d5c9d68bb9cef3809c2f` | EXACT |
| [c86a_ub/verify_c86a_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c86a_ub/verify_c86a_ub_engine2.jl) | 73,004 | `035bb38731ec0ab176dcc6ea2e96c592f2aec06d8a01cc0a9c78eb037ff9050a` | EXACT |
| [c10a_lb/c10a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_theta/c10a_lb/c10a_lb_cert.json) | 388,617 | `31d388fd2ba9d359cf3070f1a62f4b4cbc519810e550d36d1343380f7e30f3f2` | EXACT |
| [c10a_lb/verify_c10a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c10a_lb/verify_c10a_lb_independent.py) | 38,578 | `d717a635937e56f308a7cb8a9daa74ff4ae76124d86000180754ec809d57b34c` | EXACT |
| [c10a_lb/verify_c10a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c10a_lb/verify_c10a_lb_engine2.jl) | 40,403 | `c68afaaefb26e2fbd2246d4a67332c3cac9357fe6460d36e83714b21b3aa3e1c` | EXACT |
| [opencode_theta_receipts.jsonl](outputs/wave18_20261216/opencode_hunter_theta/opencode_theta_receipts.jsonl) *(unindexed)* | 750 | `c38d188166b4d7dfbf3e72f7aeb26bcc4b90da5dd9d721a821b74ac8b6423942` | INTACT |

### 1.2 Provenance, Licensing, Firewall & Collision Checks
- **CC-BY-NC-SA Hygiene:** `0` provenance violations (the sole substring hit is Hunter Theta's own negative hygiene attestation in `HUNTER_THETA_REPORT.md`).
- **IP-Firewall Hygiene:** `0` proprietary solver / clean-room firewall terms found across all 15 files.
- **OpenCode Go Compliance:** `3` calls logged in `opencode_theta_receipts.jsonl`: `opencode-go/glm-5.3-flash`, `opencode-go/beam-contributor`, `opencode-go/kimi-k3.1-pro` (`0` American models, `\$0.00` overage).
- **WR #1..WR #66 Ledger Collisions:** `0` collisions with previously held constants (`C_38a`, `C_4b`, `C_86a`, `C_10a` are strictly fresh slots).
- **Live Upstream `teorth/optimizationproblems` Snapshot (`2026-12-17`):**
  - `constants/38a.md` (`sha256=36c4c1b2...`): live `main` is `[Tir2026-38a]` (`2.63330775*`). Open external **PR #1040** (`@d3lefts`, `2026-12-17T17:15:10Z`, `2.633308226535349*`) is **strictly beaten** by WR #67 (`2.633308442683...`, `+2.161e-7`).
  - `constants/4b.md` (`sha256=530d501b...`): live `main` is `[Tir2026-4b]` (`0.7580764655425*`). **CRITICAL DISCOVERY (`ADVISORY-UPSTREAM-PR1053`):** external **PR #1053** (`@d3lefts`, opened `2026-12-17T17:37:54Z` — 54 seconds after Hunter Theta's `17:37:00Z` re-audit!) raises `C_4b` to **`0.758076465542968*`** via `(5, 43)` retiming. WR #68 (`0.75807646554290`) trails PR #1053 by `-6.8e-14`, and even the E3-computed theoretical ceiling of WR #68's current `(5, 43)` + depth-32 binary schedules (`0.7580764655429600`) trails PR #1053 by `-8.0e-15`.
  - `constants/86a.md` (`sha256=c5a007eb...`): live `main` is `[NW2026-86aC]` (`1.8054617859*`); `0` open PRs. WR #69 (`1.805455835741...`) strictly beats live `main` by `-5.950e-6`.
  - `constants/10a.md` (`sha256=1693194a...`): live `main` is `[Kaw2026-10a]` (`1.77325751406846*`); `0` open PRs. WR #70 (`1.773264899941...`) strictly beats live `main` by `+7.386e-6`.

---

## Gate 2: Static Zero-Float / Zero-Assert / Strict-JSON Code Audit

Audit script: [gate2_static_audit.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate2_static_audit.py) -> [gate2_static_audit.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate2_static_audit.json).

- **All 4 Python E1 Verifiers (AST + Regex):**
  - `0` `ast.Assert` nodes; `0` float literals; `0` calls to `float`, `eval`, `exec`, `compile`, `pickle.loads`.
  - `0` external dependencies (pure stdlib only: `fractions`, `hashlib`, `json`, `pathlib`, `sys`, `time`, plus `math.isqrt` only in `C_10a`).
  - `0` hardcoded OS paths.
  - *Manual Deep-Code Inspection Finding:* All 4 Python E1 verifiers call Python `str.isdigit()` without `.isascii()`, exposing `DEF-THETA-PARSER-01` (confirmed live by `P10`, `P11`, `P37`).
- **All 4 Julia E2 Verifiers (Regex + Manual Full-File Audit):**
  - `0` `BigFloat`, `0` `Float16`/`Float32`/`Float64`, `0` `setrounding`, `0` `@assert`, `0` `using`/`import` (pure Julia Base), `0` `Int/Int` float-producing `/` divisions (all `/` operate on `Rational{BigInt}` or character literals).
  - *Manual Deep-Code Inspection Findings:* `C_4b` E2 `is_prime_int` computes `d * d <= n` in signed `Int64` before the prime whitelist check (`DEF-THETA-C4B-03`, confirmed live by `P24b`); `C_10a` E2 initializes `max_env_hi = BigInt(-1)` as a negative sentinel (`DEF-THETA-C10A-02`, confirmed live by `P36`).
- **All 4 Raw Certificate JSONs:** `0` JSON floats, `0` scientific-notation numbers, `0` `NaN`/`Infinity`, `0` duplicate keys, `0` lone UTF-16 surrogates.

---

## Gate 3: 3-Way Cross-OS Sequential Replay (`WSL RSS <= 2,048 MB`)

Audit script: [gate3_replay.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate3_replay.py) -> [gate3_replay_results.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate3_replay_results.json).  
All 12 verification runs executed **strictly sequentially** (one process at a time) across Windows `python -B -O`, WSL `python3 -B -O`, and WSL `/usr/bin/time -v /opt/julia-1.12.7/bin/julia --startup-file=no`:

| WR | Win E1 (`python -B -O`) | WSL E1 (`python3 -B -O`) | WSL E1 Peak RSS | WSL E2 (`julia 1.12.7`) | WSL E2 Peak RSS | Built-In NCs (E1 / E2) | 3-Way Bit-Identical |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`C_38a` LB** | `rc=0` (`2,917 ms`) | `rc=0` (`3,116 ms`) | `68,792 KB` (`67.2 MB`) | `rc=0` (`7,867 ms`) | `654,476 KB` (`639.1 MB`) | `14/14` / `14/14` | **YES** |
| **`C_10a` LB** | `rc=0` (`2,295 ms`) | `rc=0` (`2,366 ms`) | `25,168 KB` (`24.6 MB`) | `rc=0` (`10,536 ms`) | `531,836 KB` (`519.4 MB`) | `14/14` / `14/14` | **YES** |
| **`C_4b` LB** | `rc=0` (`10,460 ms`) | `rc=0` (`9,565 ms`) | `76,072 KB` (`74.3 MB`) | `rc=0` (`17,156 ms`) | `1,365,196 KB` (`1,333.2 MB`) | `14/14` / `14/14` | **YES** |
| **`C_86a` UB** | `rc=0` (`124,755 ms`) | `rc=0` (`112,255 ms`) | `29,912 KB` (`29.2 MB`) | `rc=0` (`87,311 ms`) | `1,305,404 KB` (`1,274.8 MB`) | `14/14` / `14/14` | **YES** |

- **Total Built-In Negative Controls Passed:** `56 / 56` E1 + `56 / 56` E2 (`112 / 112`).
- **Peak WSL RSS Across All 12 Runs:** `1,365,196 KB` (`1,333.2 MB <= 2,048 MB` budget).

---

## Gate 4: Independent Zero-Shared-Code Clean-Room E3 Mathematical Verification (`4 / 4` Authentic)

Four completely independent clean-room E3 scripts (zero code copied from Hunter Theta's E1/E2) verified the mathematical validity of each certificate directly from first principles and cross-checked every inherited upstream table byte-for-byte:

1. **`WR #67` (`C_38a` LB) — [e3_c38a_lb.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c38a_lb.py), [e3_c38a_lb_h1_and_w2.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c38a_lb_h1_and_w2.py), [cross_check_upstream_tables.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/cross_check_upstream_tables.py):**
   - **Upstream Base Tables:** `U`, `I_base[16..19]`, `F_base[16..18]`, `V_base[4..18]`, `K_base[11..14]` match `[Son2026-38a]`/`[Tir2026-38a]` `base.json.gz` **100% bit-for-bit**.
   - **First-Principles Width-2 Cross-Check:** Clean-room raw 2D-lattice DFS (`n = 1..18`) + exact 2-column strip transfer-matrix DP (`H = 120`) confirmed `I_fresh["2"] = 0.0522679883584344` is strictly below exact $I_2(q_1) = 0.0522679883584587$ (diff `2.421861e-14 > 0`, outward-safe).
   - **Monotone Fresh Table Sandwich:** `0 / 61,440` `F_fresh` and `0 / 40,960` `K_fresh` monotonicity violations against Sonny `q0`; empirical mean strip lengths (`1.89, 9.07, ..., 132.64`) are physically consistent.
   - **Direct Analytic $w=1$ at `q_cert` (Bypassing `DEF-THETA-C38A-02`):** Using 80-digit outward-downward `Decimal` arithmetic with exact closed-form $B_1(q_{\mathrm{cert}})$ and $C_1(q_{\mathrm{cert}}; a, b)$ directly at `q_cert` (zero transport on infinite series!), all 4,096 subsolution/contraction inequalities, Sec. 4.1(a)–(c) inequalities, and Sec. 4.2 row inequalities hold strictly with **`total_mass = 1.000026650869667 > 1`** (pure mass alone is `0.999937759 < 1`, confirming that $h=1$ refilling is genuinely necessary and sufficient).

2. **`WR #68` (`C_4b` LB) — [e3_c4b_lb.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c4b_lb.py), [cross_check_more.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/cross_check_more.py):**
   - **Upstream `(19, 23)` Chords:** All `23,908` rows and span of `chords_437` match `[Chen2026]`/`[Tir2026-4b]` `nested_goal_interleaved_chords.txt.gz` (compressed SHA-256 `fcf6ce6d...`, uncompressed SHA-256 `1dd111dc9ebaf0bf8ed679beacc6bb7c06fd4fa611b84e52d6a8f98a9b7205bc`) **100% bit-for-bit**.
   - **80-Digit Outward-Directed `Decimal` Verification:** Independently re-verified all 6 Paley prime chains (`3, 7, 11, 31, 59, 103`), exact length-3 & pairwise distinctness of all `4,913` `(5, 43)` words and all `6,031,254` rebuilt edges, all `23,908` `(19, 23)` chords, all `452` depth-32 binary prefix leaves, all `66,435` rebuilt 2-adic precedence edges, binary moment lower bound **`1.0000000000000199 > 1`**, and exact CRT budget surplus `49 / 25000000000000`.
   - **Competitive Ceiling Check:** E3 computed the maximum achievable $\alpha$ of WR #68's current schedules as **`0.7580764655429600`** (`+6.0e-14` above WR #68's claimed `0.75807646554290`, but `-8.0e-15` **below** external PR #1053's `0.758076465542968*`).

3. **`WR #69` (`C_86a` UB) — [e3_c86a_ub.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c86a_ub.py):**
   - **100% Self-Contained Proof (Zero Unpinned External Tables!):** Directly verifies Smith `[Smi24]` Prop. 5.15 / Thm. 1.5 with exact `Fraction` Layer A (`m = 1`, `T/m = 214564422549623364744811784731 / 118842243771396368000731840512 ≈ 1.805455835741011 < 1.8054617859`, `deg_sum/m = 0.9017672995 < 1`).
   - **Independent Irreducibility:** Verified all `27` integer polynomials irreducible via **Distinct-Degree Factorization (DDF)** over $\mathbb{F}_p[x]$ (independent algorithm from E1/E2 Rabin test).
   - **Direct Non-Multipole Layer B:** Verified exact rational Gershgorin pairwise disjoint root disks for all `223` roots (`191` real + `32` non-real conjugate pairs), and integrated every root potential directly via `mpmath.iv` without multipole expansion (`65.2 s`, **`min_int_lo = 0.000000499997 > 0`**, strictly tighter than E1/E2's outward `0.000000284471`).
   - **Direct Non-Taylor Layer C:** Dense `18,985`-point scan found global minimum `4.329834842332e-07` at cell `2849`; direct non-Taylor `mpmath.iv` branch-and-bound certified all `41/41` tightest+strided cells (`852` leaves in `1,014.4 s`, **`min_f_lo = 1.349646179831e-10 > 0`**). Every outward-rounding direction and Taylor remainder bound in E1/E2 was audited and confirmed mathematically sound.

4. **`WR #70` (`C_10a` LB) — [e3_c10a_lb.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c10a_lb.py), [audit_c10a_angular_and_uyar.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/audit_c10a_angular_and_uyar.py), [cross_check_more.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/cross_check_more.py):**
   - **Upstream HJM & Uyar Rows:** All `16` rows' `(H0, H1, K0, K1, ell_h, ell_k, t, angular)` match `[HJM2026]` `frozen_rows.json` (`7ab01d11`) **100% bit-for-bit**, and all `16` `fibre_receipt` triplets match `[Uyar2026]` `verify_r2.py` (SHA-256 `0aa8cfec...`) **100% bit-for-bit**.
   - **70-Digit Outward-Directed `Decimal` Intervals + Independent Algorithms:** Independently verified exact $2^{N-1}$ brute-force angular cap maximization (also fuzzed across `5,000` random + extreme grid `N=9` weight profiles with `0` underbounds), Neumann-series certified matrix inverses, exact $LDL^\top$ PD certification of all `768` Gram blocks (`min_pivot_lo = 1.251e-06`), and direct monomial-to-Bernstein conversion over all `120` gap-free panels on `[0, 1]`, yielding **`b_max_hi = 0.563931536507360 < 0.5639315367`** ($K_G^{\mathbb{R}} > 1.773264899941178$).

---

## Gate 5: Hostile Custom Forgery Probes (`40` Valid Probes × `2` Engines = `80` Sequential Runs)

Audit harnesses: [gate5_hostile_probes.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate5_hostile_probes.py) -> [gate5_probe_results.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate5_probe_results.json), and [gate5_followup_probes.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate5_followup_probes.py) -> [gate5_followup_results.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate5_followup_results.json).  
*(Note: Two initial harness construction mistakes — `P01` space-mismatch on compact JSON and `P15` perturbation smaller than `U[0]` slack — were transparently excluded and replaced by valid probes `P01b` and `P15b`.)*

### 5.1 Complete `40`-Probe × `2`-Engine Matrix (`80` Runs)

| Probe ID | WR | Hostile Mutation / Attack Vector | E1 (Python) | E2 (Julia) | Outcome |
| :--- | :---: | :--- | :---: | :---: | :---: |
| `P01b_float_literal_fixed` | `C_38a` | JSON float literal `500.0` | `REJECT_OK` (`116 ms`) | `REJECT_OK` (`4,711 ms`) | PASS |
| `P02_sci_int_literal` | `C_4b` | Scientific notation integer `1E2` | `REJECT_OK` (`99 ms`) | `REJECT_OK` (`4,452 ms`) | PASS |
| `P03_nan_constant` | `C_86a` | Non-finite JSON `NaN` | `REJECT_OK` (`108 ms`) | `REJECT_OK` (`5,601 ms`) | PASS |
| `P04_nested_dup_key` | `C_10a` | Nested duplicate JSON key | `REJECT_OK` (`96 ms`) | `REJECT_OK` (`5,698 ms`) | PASS |
| `P05_malformed_u_escape` | `C_38a` | Malformed `\uGGGG` unicode escape | `REJECT_OK` (`102 ms`) | `REJECT_OK` (`4,734 ms`) | PASS |
| `P06_lone_surrogate` | `C_4b` | Lone UTF-16 surrogate `\uD800` | `REJECT_OK` (`108 ms`) | `REJECT_OK` (`4,180 ms`) | PASS |
| `P07_bitcap_2pow600` | `C_86a` | Integer bit-cap overflow `2^600` in `knot_ints[0]` | `REJECT_OK` (`114 ms`) | `REJECT_OK` (`5,789 ms`) | PASS |
| `P08_int64_wrap_2pow63` | `C_10a` | `Int64` wraparound `2^63` in `angular.N` | `REJECT_OK` (`115 ms`) | `REJECT_OK` (`6,566 ms`) | PASS |
| `P09_trailing_garbage` | `C_86a` | Trailing garbage after root JSON object | `REJECT_OK` (`111 ms`) | `REJECT_OK` (`5,930 ms`) | PASS |
| **`P10_unicode_arabic_digits`** | `C_38a` | **Arabic-Indic `\u0661\u0666\u0663` in `lam_num`** | **`FALSE_ACCEPT` (`rc=0`, `1,233 ms`)** | `REJECT_OK` (`5,123 ms`) | **FAIL (`DEF-THETA-PARSER-01`)** |
| **`P11_unicode_superscript_digit`** | `C_10a` | **Superscript `\u00b2` in rational denominator** | **`UNEXPECTED_ERR` (`ValueError`, `100 ms`)** | `REJECT_OK` (`5,717 ms`) | **FAIL (`DEF-THETA-PARSER-01`)** |
| `P12_c38a_sota_equal` | `C_38a` | Exact Live SOTA equality `q_cert = Tir2026-38a` | `REJECT_OK` (`186 ms`) | `REJECT_OK` (`4,975 ms`) | PASS |
| `P13_c38a_fugacity_offby1` | `C_38a` | Off-by-1 fugacity `q_cert = q1 + 1` | `REJECT_OK` (`203 ms`) | `REJECT_OK` (`4,462 ms`) | PASS |
| `P14_c38a_w1_b1lo_tamper` | `C_38a` | Inflated analytic `B1_lo` + `I_fresh[1]` | `REJECT_OK` (`536 ms`) | `REJECT_OK` (`4,727 ms`) | PASS |
| `P15b_c38a_subsolution_U0x2` | `C_38a` | `U[0] * 2` breaks subsolution slack | `REJECT_OK` (`841 ms`) | `REJECT_OK` (`5,751 ms`) | PASS |
| `P16_c38a_contraction_fail` | `C_38a` | Contraction ratio `r = 1/2` violation | `REJECT_OK` (`810 ms`) | `REJECT_OK` (`5,337 ms`) | PASS |
| `P17_c38a_EXPLOIT_forged_I2_impossible_mu` | `C_38a` | Forged `I_fresh[2]` at `q2=6.8e18` (rejected on `v_sum` sign) | `REJECT_OK` (`766 ms`) | `REJECT_OK` (`5,222 ms`) | PASS |
| **`P17b_c38a_EXPLOIT_forged_I2_mu2635`** | `C_38a` | **Forged unpinned `I_fresh["2"]` claiming bogus `mu > 2.63525`** | **`FALSE_ACCEPT` (`rc=0`, `1,222 ms`)** | **`FALSE_ACCEPT` (`rc=0`, `5,831 ms`)** | **FAIL (`DEF-THETA-C38A-01`)** |
| `P17c_c38a_EXPLOIT_forged_tables_mu2712_above_UB` | `C_38a` | Forged multi-table `mu > 2.71275` (rejected on `v_sum <= 0`) | `REJECT_OK` (`843 ms`) | `REJECT_OK` (`5,461 ms`) | PASS |
| `P18_c4b_sota_equal` | `C_4b` | Exact Live SOTA equality `alpha = Tir2026-4b` | `REJECT_OK` (`164 ms`) | `REJECT_OK` (`4,298 ms`) | PASS |
| `P19_c4b_paley_qnr` | `C_4b` | Paley chain mod 7 QNR forward difference | `REJECT_OK` (`187 ms`) | `REJECT_OK` (`4,266 ms`) | PASS |
| `P20_c4b_binary_2adic_precedence` | `C_4b` | Binary leaf shifted to violate 2-adic precedence | `REJECT_OK` (`2,175 ms`) | `REJECT_OK` (`6,945 ms`) | PASS |
| `P21_c4b_binary_dropped_leaf` | `C_4b` | Dropped 1 binary leaf breaking DFA completeness | `REJECT_OK` (`1,997 ms`) | `REJECT_OK` (`7,487 ms`) | PASS |
| **`P22_c4b_EXPLOIT_forged_chords437_07586`** | `C_4b` | **Forged 1-row `chords_437` claiming bogus `C_4b >= 0.7586`** | **`FALSE_ACCEPT` (`rc=0`, `2,729 ms`)** | **`FALSE_ACCEPT` (`rc=0`, `8,552 ms`)** | **FAIL (`DEF-THETA-C4B-01`)** |
| **`P23_c4b_EXPLOIT_q215_word_len4`** | `C_4b` | **Length-4 `(5, 43)` words (mod `215^4`) under `215^3` modulus** | **`FALSE_ACCEPT` (`rc=0`, `6,890 ms`)** | **`FALSE_ACCEPT` (`rc=0`, `14,038 ms`)** | **FAIL (`DEF-THETA-C4B-02`)** |
| `P24_c4b_EXPLOIT_paley_int64_dos` | `C_4b` | Composite `p = 2^63 - 1` (divisible by 7, caught fast) | `REJECT_OK` (`165 ms`) | `REJECT_OK` (`4,895 ms`) | PASS |
| **`P24b_c4b_EXPLOIT_paley_int64_prime_hang`** | `C_4b` | **Prime `p = 2^63 - 25 = 9223372036854775783` (`== 3 mod 4`)** | **`TIMEOUT` (`8,024 ms`)** | **`TIMEOUT` (`23,012 ms`)** | **FAIL (`DEF-THETA-C4B-03`)** |
| `P25_c86a_worse_than_sota` | `C_86a` | Tight worse-than-SOTA measure (`~1.805462`) | `REJECT_OK` (`127 ms`) | `REJECT_OK` (`6,280 ms`) | PASS |
| `P26_c86a_reducible_p_div_lc` | `C_86a` | Reducible `3x^2 - 4x + 1` with `inert_prime = 3` dividing lc | `REJECT_OK` (`242 ms`) | `REJECT_OK` (`6,018 ms`) | PASS |
| `P27_c86a_reducible_deg4` | `C_86a` | Reducible `x^4 + 4 = (x^2 - 2x + 2)(x^2 + 2x + 2)` | `REJECT_OK` (`266 ms`) | `REJECT_OK` (`6,030 ms`) | PASS |
| `P28_c86a_non_primitive_poly` | `C_86a` | Non-primitive polynomial `2x` (`content = 2`) | `REJECT_OK` (`230 ms`) | `REJECT_OK` (`6,096 ms`) | PASS |
| `P29_c86a_broken_conjugate_root` | `C_86a` | Perturbed non-real root breaking conjugate pair | `REJECT_OK` (`1,981 ms`) | `REJECT_OK` (`6,698 ms`) | PASS |
| `P30_c86a_zero_left_knot` | `C_86a` | Leftmost knot `= 0` violating support in `(0, inf)` | `REJECT_OK` (`104 ms`) | `REJECT_OK` (`5,050 ms`) | PASS |
| `P31_c86a_subtle_layer_c_fail` | `C_86a` | Subtle `+5%` bump on `b[0]` passing Layers A+B, failing Layer C | `REJECT_OK` (`23,144 ms`) | `REJECT_OK` (`20,071 ms`) | PASS |
| **`P37_c86a_EXPLOIT_unicode_arabic_digits`** | `C_86a` | **Arabic-Indic Unicode digits in `knot_ints[0]`** | **`FALSE_ACCEPT` (`rc=0`, `125,834 ms`)** | `REJECT_OK` (`7,084 ms`) | **FAIL (`DEF-THETA-PARSER-01`)** |
| `P32_c10a_sota_equal` | `C_10a` | Exact Live SOTA equality `K_G^R = Kaw2026-10a` | `REJECT_OK` (`108 ms`) | `REJECT_OK` (`6,001 ms`) | PASS |
| `P33_c10a_asymmetric_gram` | `C_10a` | Asymmetric Gram matrix `H0[0][1] != H0[1][0]` | `REJECT_OK` (`104 ms`) | `REJECT_OK` (`6,384 ms`) | PASS |
| `P34_c10a_ldlt_nonpos_pivot` | `C_10a` | Perturbed `H1` diagonal breaking $LDL^\top$ PD | `REJECT_OK` (`269 ms`) | `REJECT_OK` (`7,419 ms`) | PASS |
| `P35_c10a_panel_gap` | `C_10a` | Panel 50 coverage gap on `[0, 1]` | `REJECT_OK` (`824 ms`) | `REJECT_OK` (`9,169 ms`) | PASS |
| **`P36_c10a_EXPLOIT_forged_fibre_kg100`** | `C_10a` | **Forged `fibre_receipt` claiming IMPOSSIBLE `K_G^R > 100`** | **`FALSE_ACCEPT` (`rc=0`, `1,038 ms`)** | **`FALSE_ACCEPT` (`rc=0`, `9,292 ms`)** | **FAIL (`DEF-THETA-C10A-01`, `DEF-THETA-C10A-02`)** |

### 5.2 Verbatim Reproduced Exploit Transcripts

- **`P17b_c38a_EXPLOIT_forged_I2_mu2635` (BOTH E1 & E2 `rc=0`, bogus `mu > 2.63525`):**
  ```text
  CLAIMED_MU_DECIMAL=2.635249153387
  PURE_MASS_DECIMAL=551.273738275488
  TOTAL_MASS_DECIMAL=551.273738275488
  MIN_SUBSOLUTION_SLACK=986963498047397085936577
  VERIFIED: C_38a_LB PASS
  ```
- **`P22_c4b_EXPLOIT_forged_chords437_07586` (BOTH E1 & E2 `rc=0`, bogus `C_4b >= 0.7586`):**
  ```text
  CLAIMED_ALPHA_EXACT=3793/5000
  CLAIMED_ALPHA_DECIMAL=0.75860000000000
  BUDGET_SURPLUS_EXACT=243/2000
  BINARY_MOMENT_DECIMAL=1.11948551114932
  VERIFIED: C_4b_LB PASS
  ```
- **`P23_c4b_EXPLOIT_q215_word_len4` (BOTH E1 & E2 `rc=0`, length-4 words under `215^3` modulus):**
  ```text
  CLAIMED_ALPHA_DECIMAL=0.75807646554290
  BUDGET_SURPLUS_EXACT=49/25000000000000
  VERIFIED: C_4b_LB PASS
  ```
- **`P36_c10a_EXPLOIT_forged_fibre_kg100` (BOTH E1 & E2 `rc=0`, IMPOSSIBLE `K_G^R > 100` + E1/E2 divergence!):**
  ```text
  # E1 (Python):
  CLAIMED_KG_LOWER=100
  CERTIFIED_B_MAX_HI_DECIMAL=-9.502403976277414
  VERIFIED: C_10a_LB PASS

  # E2 (Julia):
  CLAIMED_KG_LOWER=100
  CERTIFIED_B_MAX_HI_DECIMAL=-10.440757694846688
  VERIFIED: C_10a_LB PASS
  ```
- **`P10_unicode_arabic_digits` & `P37_c86a_EXPLOIT_unicode_arabic_digits` (E1 `rc=0` vs E2 `rc=1` divergence):**
  ```text
  # P37 E1 (Python): VERIFIED: C_86a_UB PASS
  # P37 E2 (Julia):  REJECTED: knot_ints: invalid unsigned integer
  ```
- **`P11_unicode_superscript_digit` (E1 unhandled `ValueError` vs E2 clean reject):**
  ```text
  # E1 (Python): REJECTED: unexpected error: ValueError: invalid literal for int() with base 10: '1000000000²'
  # E2 (Julia):  REJECTED: claimed_b_upper: invalid denominator
  ```

---

## Defect Registry (`8` Total: `7 BLOCKING`, `1 MODERATE`) & Pass-2 Remediation Blueprint

### `DEF-THETA-C38A-01` — `[BLOCKING]` Unpinned External Strip & Kernel Tables Forgery Hole (`WR #67`)
- **Locations:** [verify_c38a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c38a_lb/verify_c38a_lb_independent.py#L355-L417), [verify_c38a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c38a_lb/verify_c38a_lb_engine2.jl#L511-L607)
- **Root Cause:** Neither E1 nor E2 computes `I_fresh[2..15]`, `I_base[16..19]`, `F_fresh[2..15]`, `F_base[16..18]`, `V_base[4..18]`, `K_fresh[1..10]`, `K_base[11..14]`, or `F_hi[2..17]` from first principles, nor pins them against hardcoded canonical SHA-256 digests.
- **Reproduced Exploit:** `P17b_c38a_EXPLOIT_forged_I2_mu2635` — tampering only `I_fresh["2"]` (with `f_cert=1, lam=1/1000`) makes BOTH E1 and E2 certify bogus `mu > 2.635249153387`.
- **Required Pass-2 Fix:** Hardcode canonical SHA-256 digests pinning both the `[Son2026-38a]` base tables (`I_base[16..19]`, `F_base[16..18]`, `V_base[4..18]`, `K_base[11..14]`, `F_hi[2..17]`) and the recomputed MIT strip/kernel fresh tables (`I_fresh[2..15]`, `F_fresh[2..15]`, `K_fresh[1..10]`) inside BOTH E1 and E2, ship the reproducible fresh-table generator receipt, and add a negative control that mutates `I_fresh["2"]` and asserts clean rejection.

### `DEF-THETA-C38A-02` — `[BLOCKING]` Finite-Degree Transport Applied to Infinite-Height $w=1$ Series (`WR #67`)
- **Locations:** [verify_c38a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c38a_lb/verify_c38a_lb_independent.py#L379-L406), [verify_c38a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c38a_lb/verify_c38a_lb_engine2.jl#L550-L581)
- **Root Cause:** Applies finite-degree length-cap transport `sc1(..., strip_cap(1, g)) = (q2/q1)^strip_cap` to `I_fresh[1] == B1_lo(q1)` and `F_fresh[1] == C1_lo(q1)`. Because $B_1(x)$ and $C_1(x; a, b)$ are **infinite-height** rational generating functions (not degree-capped polynomials), `(q2/q1)^strip_cap` is not a mathematically valid general transport rule (explicitly warned against in `[NW2026-38a]` `PROOF.md`).
- **Required Pass-2 Fix:** Verify the closed-form analytic $w=1$ bounds `B_1(q_cert)` and `C_1(q_cert; a, b)` **directly at `q_cert`** (`check_analytic_w1(G, q2, ...)`) with zero length transport in BOTH E1 and E2. (As a bonus, E3 verified this strictly improves `total_mass` from `1.000022706` to `1.000026651`.)

### `DEF-THETA-C4B-01` — `[BLOCKING]` Unpinned `chords_437` Table Forgery Hole (`WR #68`)
- **Locations:** [verify_c4b_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_independent.py#L401-L432), [verify_c4b_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_engine2.jl#L703-L741)
- **Root Cause:** `verify_chords_437_module` accepts any list of `[low, high, cnt, hw]` rows whose counts sum to `3645^2` without verifying the `(19, 23)` DAG or checking a hardcoded SHA-256 digest pinning `chords_437` to `[Chen2026]` (`1dd111dc9ebaf0bf8ed679beacc6bb7c06fd4fa611b84e52d6a8f98a9b7205bc`).
- **Reproduced Exploit:** `P22_c4b_EXPLOIT_forged_chords437_07586` — replacing `chords_437.rows` with 1 fake row causes BOTH E1 and E2 to certify bogus `C_4b >= 3793/5000 = 0.7586`.
- **Required Pass-2 Fix:** Hardcode the exact canonical SHA-256 digest of `[Chen2026]`'s verified `chords_437` span + rows inside BOTH E1 and E2 (matching `[Tir2026-4b]`'s SHA-pinning standard) and add a built-in negative control verifying tamper rejection.

### `DEF-THETA-C4B-02` — `[BLOCKING]` Unchecked `(5, 43)` Word Length Under Hardcoded `215^3` Modulus (`WR #68`)
- **Locations:** [verify_c4b_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_independent.py#L324), [L589](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_independent.py#L589); [verify_c4b_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_engine2.jl#L566), [L948](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_engine2.jl#L948)
- **Root Cause:** `verify_215_module` only checks `len(w0) >= 1 and len(w1) >= 1` instead of `len(w0) == 3 and len(w1) == 3`, even though the moment check hardcodes modulus `215^3 = 5^3 * 43^3`.
- **Reproduced Exploit:** `P23_c4b_EXPLOIT_q215_word_len4` — BOTH E1 and E2 accepted length-4 `(5, 43)` words (mod `215^4`) under modulus `215^3`.
- **Required Pass-2 Fix:** Require `len(w0) == 3 and len(w1) == 3` and verify pairwise distinctness of all `4,913` `(w0, w1)` word pairs in BOTH E1 and E2.

### `DEF-THETA-C4B-03` — `[BLOCKING]` DoS Hang & `Int64` Overflow Before Paley Prime Whitelist (`WR #68`)
- **Locations:** [verify_c4b_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_independent.py#L253-L265), [verify_c4b_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_engine2.jl#L399), [L415-L433](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_engine2.jl#L415-L433)
- **Root Cause:** `verify_paley_chains` executes trial division `is_prime_int(p)` and loops `1..p-1` **before** checking `p in {3, 7, 11, 31, 59, 103}`; additionally, Julia E2's `d * d <= n` overflows signed `Int64` for `p > 2^62`.
- **Reproduced Exploit:** `P24b_c4b_EXPLOIT_paley_int64_prime_hang` — prime `p = 9223372036854775783` (`2^63 - 25 == 3 mod 4`) timed out BOTH E1 (`8,024 ms`) and E2 (`23,012 ms`).
- **Required Pass-2 Fix:** Check `p in {3, 7, 11, 31, 59, 103}` **first** (before `is_prime_int(p)` and before allocating/looping residue sets), and guard `d <= div(n, d)` in `is_prime_int`.

### `DEF-THETA-C10A-01` — `[BLOCKING]` Unpinned `fibre_receipt` & HJM/Uyar Row Forgery Hole (`WR #70`)
- **Locations:** [verify_c10a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c10a_lb/verify_c10a_lb_independent.py#L545-L557), [verify_c10a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c10a_lb/verify_c10a_lb_engine2.jl#L681-L690)
- **Root Cause:** Neither E1 nor E2 verifies the continuous 1-variable fibre inequality tying `(H0, H1, K0, K1, ell_h, ell_k, t)` to `fibre_receipt`, nor pins the 16 immutable `[HJM2026]`/`[Uyar2026]` row payloads + `fibre_receipt` against a hardcoded SHA-256 digest.
- **Reproduced Exploit:** `P36_c10a_EXPLOIT_forged_fibre_kg100` — replacing `fibre_receipt` with `{"base":"-10","interior":"0","exterior":"0"}` caused BOTH E1 (`rc=0`) and E2 (`rc=0`) to certify **impossible `K_G^R > 100`** (`56×` above Krivine's upper bound `1.7822`).
- **Required Pass-2 Fix:** Hardcode the canonical SHA-256 digest pinning all 16 `[HJM2026]`/`[Uyar2026]` row payloads (`index`, `H0`, `H1`, `K0`, `K1`, `ell_h`, `ell_k`, `t`, `angular`, `fibre_receipt`) inside BOTH E1 and E2 (or verify the 1-variable fibre inequality directly from first principles) and add a built-in negative control mutating `fibre_receipt`.

### `DEF-THETA-C10A-02` — `[MODERATE]` Negative Sentinel Bug in Julia E2 `max_env_hi` (`WR #70`)
- **Locations:** [verify_c10a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_theta/c10a_lb/verify_c10a_lb_engine2.jl#L878-L884)
- **Root Cause:** Initializes `max_env_hi = BigInt(-1)` and tests `if max_env_hi < 0 || val_iv.hi > max_env_hi`, causing negative envelope values to overwrite `max_env_hi` on every evaluation instead of taking the maximum (exposed by `P36`: E1 `-9.502403976277414` vs E2 `-10.440757694846688`).
- **Required Pass-2 Fix:** Replace the negative sentinel with an explicit `has_max::Bool = false` flag (matching `C_86a` E2).

### `DEF-THETA-PARSER-01` — `[BLOCKING]` Non-ASCII Unicode Digits Accepted/Crash in Python E1 `str.isdigit()` (ALL 4 WRs)
- **Locations:**
  - [verify_c38a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c38a_lb/verify_c38a_lb_independent.py#L113)
  - [verify_c4b_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c4b_lb/verify_c4b_lb_independent.py#L109)
  - [verify_c86a_ub_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c86a_ub/verify_c86a_ub_independent.py#L117)
  - [verify_c10a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_theta/c10a_lb/verify_c10a_lb_independent.py#L124-L134)
- **Root Cause:** Python's `str.isdigit()` returns `True` for non-ASCII Unicode digits (Arabic-Indic `\u0661`, superscript `\u00b2`, etc.). `int()` silently parses Arabic-Indic digits while Julia E2 cleanly rejects them (E1/E2 divergence on `P10` and `P37`), and superscript `\u00b2` passes `.isdigit()` then throws `ValueError` in `int()` (`REJECTED: unexpected error: ValueError` on `P11`).
- **Required Pass-2 Fix:** Replace every `s.isdigit()` check with `s.isascii() and s.isdigit()` across all 4 Python E1 verifiers.

---

## Advisories (Non-Verifier-Bug Action Items for Pass 2)

1. **`ADVISORY-UPSTREAM-PR1053` (`WR #68`, `C_4b` LB — Competitive Collision):** External PR #1053 (`@d3lefts`, `2026-12-17T17:37:54Z`, `0.758076465542968*` via `(5, 43)` retiming) exceeds both WR #68 (`0.75807646554290`, by `+6.8e-14`) and WR #68's E3 theoretical ceiling (`0.7580764655429600`, by `+8.0e-15`). Pass 2 should combine Hunter Theta's depth-32 binary prefix dictionary with `(5, 43)` endpoint retiming to surpass **`0.7580764655434+`** and clear both `main` and PR #1053 cleanly.
2. **`ADVISORY-C10A-PROVENANCE-HASH` (`WR #70`, `C_10a` LB — Metadata & Angular Hardening):** `c10a_lb_cert.json`'s `provenance.hjm_lower_rows_sha256` (`225b35c0...`) does not match the raw `frozen_rows.json` hash at commit `7ab01d11` (`dda3aede...`), even though E3 confirmed all 16 extracted rows are bit-identical. Document the exact canonical serialization hashed (or hash the canonical pinned payload directly). Additionally, replacing the closed-form `N = 9` angular cap formula with an exact $2^{N-1} = 256$ sign-enumeration check takes `< 0.5 ms` and removes any algebra trust in the angular step.

---

## Referee #22 Output Inventory

All audit artifacts are stored cleanly in [soundness_referee_22_hunter_theta/](outputs/wave18_20261216/soundness_referee_22_hunter_theta/):
- [HOSTILE_REFEREE_22_REPORT.md](outputs/wave18_20261216/soundness_referee_22_hunter_theta/HOSTILE_REFEREE_22_REPORT.md) — This report
- [referee22_receipt.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/referee22_receipt.json) — Full machine-readable audit receipt (`40,728` B)
- [gate1_report.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate1_report.json), [gate2_static_audit.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate2_static_audit.json), [gate3_replay_results.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate3_replay_results.json)
- [gate5_probe_results.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate5_probe_results.json), [gate5_followup_results.json](outputs/wave18_20261216/soundness_referee_22_hunter_theta/gate5_followup_results.json)
- Clean-room E3 verifiers: [e3_c38a_lb.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c38a_lb.py), [e3_c38a_lb_h1_and_w2.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c38a_lb_h1_and_w2.py), [e3_c4b_lb.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c4b_lb.py), [e3_c86a_ub.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c86a_ub.py), [e3_c10a_lb.py](outputs/wave18_20261216/soundness_referee_22_hunter_theta/e3_c10a_lb.py)
