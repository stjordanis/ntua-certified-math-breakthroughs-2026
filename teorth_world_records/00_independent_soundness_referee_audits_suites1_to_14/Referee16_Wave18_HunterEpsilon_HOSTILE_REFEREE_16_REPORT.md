# Independent Hostile Soundness Referee #16 — Pass 1, Pass 2 & Pass 3 Final Audit Report (`WR #55` – `WR #58`)

> [!IMPORTANT]
> **PASS-3 FINAL RELEASE VERDICT (`2026-12-17`, Manifest `b975124a0f03dbdd054b267b2291b8b5bd23f782e228c47bc2030676346fdad5`): `4 / 4 SOUND_VERIFIED` — CLEARED FOR RELEASE `v1.6` (`58/58` WRs)!**
> - **Surgical Immutability Gate (`100%` Verified):** Only `c100a_ub/verify_c100a_ub_engine2.jl` (`f148ec423351cdeafed42db8ff63e1cda482a567a7ea2031e103f781d67cf91e`, `54,693` B) and `manifest.json` (`b975124a0f03dbdd...`, `17,514` B, `0` JSON floats) changed vs Pass 2. All **`12` other deliverables** (including all `4` raw JSON certificates, `100%` bit-identical to Pass 1, binding Clean-Room Engine-3 `4/4 PASS` proofs!) are `100%` bit-identical to Pass 2, and `13/13` deliverables match `manifest.json` SHA-256 & exact byte sizes.
> - **`C100a-D3` (`11/11` Total Defects Across Pass 1 + Pass 2) `100%` CLOSED:** Every Euclidean geometry, coordinate, hypermetric (`grid2d_hm`/`tri7_hm`), `sqrt_rat_key_int`, `W_map`, and secant dyadic numerator path in `verify_c100a_ub_engine2.jl` is promoted to exact `BigInt` (`0` `@assert`, `0` floats, `0` IP leaks, `38` `setrounding` blocks with `0` inversions).
> - **Pass-3 Live Replay & 12-Probe Re-Attack (`100%` Clean):** WSL `julia 1.11.9` on `c100a_ub_cert.json` exited `0` in `67.95s` (`59.1s` inner, RSS `1,647,968 KB` = `1.65 GB <= 2 GB`, **`10/10` built-in NCs rejected** — total across all 4 WRs now **`73/73`** = `37/37` Python + `36/36` Julia) and rejected **`12/12` (`100%`)** hostile `C_100a` probes (`5` Pass-1 + `4` Pass-2 including `P100a_P2_3` & `P100a_P2_4` + `3` fresh Pass-3 `2^127` / `tri7_hm` / `den=2^63-1` probes)!
> - **FINAL VERDICTS:** **`WR #55` (`C_10b` UB — 100% unconditional): `SOUND_VERIFIED`** | **`WR #56` (`C_13b` UB — 100% unconditional): `SOUND_VERIFIED`** | **`WR #57` (`C_98a` LB — Tier 2 conditional on `[Pre2026a]` Thm 2 + pinned Kawane/Alswek123): `SOUND_VERIFIED`** | **`WR #58` (`C_100a` UB — 100% unconditional): `SOUND_VERIFIED`**. See **Section 9** below.

- **Audit Date (UTC):** `2026-12-17`
- **Audited Package (Strict Read-Only):** [opencode_hunter_epsilon/](outputs/wave18_20261216/opencode_hunter_epsilon/) (`13/13` deliverable files verified untouched & bit-identical SHA-256 before and after both Pass 1 and Pass 2)
- **Referee #16 Clean-Room Verifiers & Artifacts:** [soundness_referee_16_hunter_epsilon/](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/)
- **Machine-Readable Audit Receipt:** [referee16_receipt.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/referee16_receipt.json)

---

## 1. Executive Verdict Summary (Zero-Trust Hostile Gate)

**Crucial Mathematical vs. Verifier-Engineering Distinction:**

1. **All `4` Raw Mathematical Certificates (`WR #55` – `WR #58`) Are `100%` Mathematically Sound (`4/4` Clean-Room Engine-3 `PASS`).**
   - Every certificate passed our zero-shared-code Clean-Room Engine-3 Python verifiers (`verify_ref16_{c10b,c13b,c98a,c100a}.py`, built from scratch on `fractions.Fraction` + arbitrary-precision `int` + `mpmath.iv` at `dps = 100–120`) with `EXIT 0`, bit-for-bit identical rational bounds, and **`20/20` (`100%`) custom hostile probe rejections**.
   - **Zero outward-rounding direction inversions** were found across all `89` `setrounding(BigFloat, RoundUp/RoundDown)` blocks across the 4 Julia Engine-2 verifiers (`37` in `C_10b`, `14` in `C_13b`, `0` in `C_98a`, `38` in `C_100a`), and **zero hidden `int / int` float divisions** across all 4 Python Engine-1 verifiers.
   - All `4` certificates strictly beat the live `teorth/optimizationproblems` records with `0` competing open PRs (`19` scanned live) and `0` collisions against held `WR #1..#54`.
2. **However, Hunter Epsilon's Shipped Verifiers Contain `10` Live Exploitable Soundness & Schema Bugs Across All `4` Targets** — empirically proved by **`10` live forged certificates** that bypassed Hunter Epsilon's shipped verifiers (`4/20` accepted by Engine 1 Python `-O`; **`10/20` accepted by Engine 2 Julia `1.11.9`**; `0/20` accepted by Clean-Room Engine 3 `-O`), including **three catastrophic false-world-record exploits**:
   - `P100a_1`: **Engine 2 Julia accepts impossible `C_100a <= 1 / 10^12`** (trivial lower bound is `1/2`!) via duplicate-`ep` `Int64` wraparound bypassing the `< 2^60` overflow guard.
   - `P13b_1`: **Engine 2 Julia accepts impossible `C_13b < 1/2`** (trivial unit-disk lower bound is $\pi/4 \approx 0.7854$!) via flat regex JSON spoofing (`EXIT 0`, `6/6` NCs!).
   - `P98a_1`: **BOTH Engine 1 Python AND Engine 2 Julia accept forged false world record `C_98a > 1.568120`** by tampering unpinned `early`/`tail` transcripts inside the untrusted JSON, AND **`P98a_2`** proves **BOTH Engine 1 & Engine 2 accept a mutated `table_h`** (`EXIT 0`, all NCs!) via self-hashing against the untrusted JSON's own SHA-256 field.
3. **Final Pass-1 Release Gate Decision:**
   - Under the zero-trust soundness policy (same standard as Referee #14), **all `4` packages (`WR #55` – `WR #58`) receive Pass-1 verdict `REJECTED` — HOLD FOR PASS 2 SURGICAL VERIFIER PATCH.**
   - **Zero mathematical re-optimization is needed**: all `4` raw JSON certificates (`c10b_ub_cert.json`, `c13b_ub_cert.json`, `c98a_lb_cert.json`, `c100a_ub_cert.json`) and `C_13b` Engine 1 (`verify_c13b_ub_independent.py`) are already 100% sound and can remain bit-identical once the verifier guards below are patched and re-audited in Pass 2.

| Slot | Constant | Claimed Bound vs. Live `teorth` WR | Raw Cert (Clean-Room E3) | Engine 1 (Python `-O`) | Engine 2 (Julia `1.11.9`) | Custom Hostile Probes Rejected (E1 / E2 / E3) | **Pass-1 Verdict** |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **WR #55** | **`C_10b` UB** | `<= 14048973759/10^10` vs `<= 1.404897927535*` (`[NW2026-10b]`) | **SOUND** (`258.58s`, `iv` `110d`) | **REJECTED** (`K > N_max` silent drop) | **REJECTED** (`K > N_max` + dup deg + `cf_im` len) | `4/5` / `2/5` / **`5/5`** | **`REJECTED`** (Pass 2 patch) |
| **WR #56** | **`C_13b` UB** | `< 844082253048/10^12` vs `< 0.84408315331*` (`[NW2026-13bB]`) | **SOUND** (`12.97s`, `iv` `120d`, `atan2`) | **SOUND_VERIFIED** (`8/8` NC, `5/5` probes) | **REJECTED** (regex spoof `< 0.5` + `1e5` float) | **`5/5`** / `3/5` / **`5/5`** | **`REJECTED`** (Pass 2 E2 patch) |
| **WR #57** | **`C_98a` LB** | `> 1568111390427/10^12` vs `> 1.568111168808537*` (`[Pre2026c]`) | **SOUND** (`413.19s`, pinned SHA + `iv.log`) | **REJECTED** (unpinned transcripts + self-hash) | **REJECTED** (unpinned + self-hash + ignores `cell`) | `3/5` / `2/5` / **`5/5`** | **`REJECTED`** (Pass 2 patch) |
| **WR #58** | **`C_100a` UB** | `<= 546523451501/10^12` vs `<= 0.546537737493*` (`[NW2026-100a]`) | **SOUND** (`141.19s`, exact DP + `iv` `100d`) | **REJECTED** (OOB `k=1` vertex `999` + dup `ep`) | **REJECTED** (dup `ep` `Int64` wrap `<= 1e-12` + OOB `999`) | `4/5` / `3/5` / **`5/5`** | **`REJECTED`** (Pass 2 patch) |

---

## 2. Blocking Soundness Defects Caught (Exact Line Numbers & Live Exploit Receipts)

### Defect Group A — `WR #55` (`C_10b` UB): 1 Critical (E1 + E2) + 2 Major/Moderate (E2)

1. **`[CRITICAL — C10b-D1]` Silent Truncation Dropping Harmonics $Q_b[N_{\max}+1 \dots K]$ When $K > N_{\max}$ (BOTH Engine 1 & Engine 2)**
   - **Exact Locations:**
     - [verify_c10b_ub_independent.py:219](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_independent.py#L219), [L490](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_independent.py#L490), [L633](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_independent.py#L633), [L642](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_independent.py#L642).
     - [verify_c10b_ub_engine2.jl:220](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L220), [L432](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L432), [L536](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L536), [L546](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L546).
   - **Mechanism:** Both verifiers precompute `psi_rat` and `alpha_iv` of length `N_max + 3` (`0 .. N_max + 2`), never enforce `K <= N_max`, compute tail remainders starting strictly at $r = K + 1$, and then accumulate `q_mix` only over `range(min(len(Q_b), N_max + 1))` / `1:min(length(Qb), N_max + 1)`. When $K \in \{N_{\max}+1, N_{\max}+2\}$ (or $K = N_{\max}+1$ for ZeroQuad), harmonics $Q_b[N_{\max}+1]$ and $Q_b[N_{\max}+2]$ are **silently discarded** — included in neither `head_abs` nor `tail_hi`!
   - **Live Exploit Receipt ([P10b_1a_LIVE_EXPLOIT_K_gt_Nmax_silent_drop.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes/P10b_1a_LIVE_EXPLOIT_K_gt_Nmax_silent_drop.json)):** Setting `Du_ZQ1.K = 481` and `Du_RR0.K = 482` (`N_max = 480`) was **ACCEPTED with `EXIT 0` by BOTH Engine 1 (`98.62s`, `PASS=True`, `8/8` NCs) AND Engine 2 (`153.02s`, `PASS=true`, `6/6` NCs)**. Clean-Room Engine 3 rejected it in `0.34s` (`Du_ZQ1: K=481 violates 2 <= K <= N_max=480`).
   - **Required Pass-2 Patch:** Enforce `1 <= K <= N_max` for all RealRho branches and `2 <= K <= N_max` for all ZeroQuad branches in both E1 and E2 (plus `N_max >= 480`, `len(rr_list) >= 1 && len(zq_list) >= 1` in E2), and add a built-in negative control testing `K = N_max + 1`.

2. **`[MODERATE — C10b-D2]` Missing Duplicate Polynomial Degree Check (Engine 2 Julia)**
   - **Exact Location:** [verify_c10b_ub_engine2.jl:225-234](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L225-L234) (and `item[3] > 0` check before `//`, since `a // (-b)` auto-normalizes).
   - **Live Exploit Receipt ([P10b_2_LIVE_EXPLOIT_Julia_dup_poly_degree.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes/P10b_2_LIVE_EXPLOIT_Julia_dup_poly_degree.json)):** Duplicating degree `0` in `Du_RR0.poly_terms` was **ACCEPTED (`EXIT 0`, `74.69s`) by Engine 2 Julia**; rejected by Engine 1 (`15.45s`) and Engine 3 (`82.75s`).

3. **`[MAJOR — C10b-D3]` Unchecked `cf_im`/`cg_im` Array Lengths (Engine 2 Julia)**
   - **Exact Location:** [verify_c10b_ub_engine2.jl:437](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L437) (`req(length(cf_re) == 28 && length(cg_re) == 28, ...)` omits `cf_im` and `cg_im`).
   - **Live Exploit Receipt ([P10b_3_LIVE_EXPLOIT_Julia_cf_im_len29.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes/P10b_3_LIVE_EXPLOIT_Julia_cf_im_len29.json)):** Appending a 29th entry to `Du_ZQ1.cf_im` was **ACCEPTED (`EXIT 0`, `72.44s`) by Engine 2 Julia**; rejected by Engine 1 (`0.16s`) and Engine 3 (`0.27s`).

---

### Defect Group B — `WR #56` (`C_13b` UB): 1 Critical + 1 Major (Engine 2 Julia ONLY)

*(Engine 1 [verify_c13b_ub_independent.py](outputs/wave18_20261216/opencode_hunter_epsilon/c13b_ub/verify_c13b_ub_independent.py) and raw certificate [c13b_ub_cert.json](outputs/wave18_20261216/opencode_hunter_epsilon/c13b_ub/c13b_ub_cert.json) PASSED `100%` of all checks including `5/5` custom hostile probes!)*

1. **`[CRITICAL — C13b-D1]` Regex JSON Parser Spoofing Accepts Impossible `C_13b < 0.5` (Engine 2 Julia)**
   - **Exact Location:** [verify_c13b_ub_engine2.jl:318-366](outputs/wave18_20261216/opencode_hunter_epsilon/c13b_ub/verify_c13b_ub_engine2.jl#L318-L366) (`parse_cert_fields` extracts keys with flat regexes `grab_pair`/`grab_int` across the raw text instead of structural JSON parsing).
   - **Live Exploit Receipt ([P13b_1_LIVE_EXPLOIT_Julia_regex_spoof_0_5.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes/P13b_1_LIVE_EXPLOIT_Julia_regex_spoof_0_5.json)):** A valid RFC-8259 JSON certificate with top-level `"claimed_bound": [500000000000, 1000000000000]` (**claiming impossible `C_13b < 0.5`**, below the unit disk $\pi/4 \approx 0.7854$) preceded by a harmless nested `"decoy_metadata"` object containing the real rational triples was **ACCEPTED with `EXIT 0` (`4.11s`, `PASS=true`, `6/6` NCs!) by Engine 2 Julia**! Engine 1 (`2.27s`) and Engine 3 (`7.38s`) both rejected it cleanly.
   - **Required Pass-2 Patch:** Replace `parse_cert_fields` in `verify_c13b_ub_engine2.jl` with the structural recursive-descent `json_parse_strict` parser already implemented in the other three Julia Engine-2 verifiers.

2. **`[MAJOR — C13b-D2]` Scientific-Notation JSON Float (`1e5`) Bypass (Engine 2 Julia)**
   - **Exact Location:** [verify_c13b_ub_engine2.jl:335](outputs/wave18_20261216/opencode_hunter_epsilon/c13b_ub/verify_c13b_ub_engine2.jl#L335) (scans outside strings only for `'.'`, missing `'e'` and `'E'`).
   - **Live Exploit Receipt ([P13b_2_LIVE_EXPLOIT_Julia_sci_float_1e5.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes/P13b_2_LIVE_EXPLOIT_Julia_sci_float_1e5.json)):** Injecting `"hidden_sci_float": 1e5` was **ACCEPTED with `EXIT 0` (`4.55s`, `PASS=true`, `6/6` NCs) by Engine 2 Julia**; rejected by Engine 1 (`0.11s`) and Engine 3 (`0.16s`). Fixed automatically when `parse_cert_fields` is replaced by `json_parse_strict`.

---

### Defect Group C — `WR #57` (`C_98a` LB): 2 Critical (BOTH E1 & E2) + 1 Major (E2)

1. **`[CRITICAL — C98a-D1]` Unpinned Upstream Angular Transcripts Allow Forging False World Record `C_98a > 1.568120` (BOTH Engine 1 & Engine 2)**
   - **Exact Locations:**
     - [verify_c98a_lb_independent.py:245-248](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_independent.py#L245-L248).
     - [verify_c98a_lb_engine2.jl:294-300](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L294-L300).
   - **Mechanism:** Unlike Prellberg's reference checker (`refs/c98a_pre_check.py:68-73`), both shipped verifiers read the inherited `[Als2026]`/`[Kaw2026-98a]` angular sweep bounds `early` and `tail` directly from the untrusted JSON `cert["inherited_sweep_transcripts"]` without pinning them inside the verifier. An attacker can lower `early`/`tail` and inflate $\lambda$ far past the true exterior bound (`~1.000000733`).
   - **Live Exploit Receipt ([P98a_1_LIVE_EXPLOIT_unpinned_transcript_FALSE_WR.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes/P98a_1_LIVE_EXPLOIT_unpinned_transcript_FALSE_WR.json)):** Halving all `early`/`tail` numerators and setting $\lambda = 1000010000/10^9$ (`1.000010`) with 1-box `P2`/`P1` caused **BOTH Engine 1 (`6.11s`) AND Engine 2 (`16.61s`) to pass `verify_certificate`/`verify_cert` and print `PASS C_98a LB ... exact mass = 2367783356973593773/1509949440000000000 > 39203/25000 (1.568120)`**! Clean-Room Engine 3 rejected it in `0.23s` (`early transcript tampered vs pinned upstream`).

2. **`[CRITICAL — C98a-D2]` Self-Hashing Vulnerability Accepts Mutated `table_h` (BOTH Engine 1 & Engine 2)**
   - **Exact Locations:**
     - [verify_c98a_lb_independent.py:213-214](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_independent.py#L213-L214), [L238](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_independent.py#L238).
     - [verify_c98a_lb_engine2.jl:248-249](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L248-L249), [L280](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L280).
   - **Mechanism:** Both verifiers hash `table_h + table_t` and compare against `cert["inherited_sweep_transcripts"]["kawane_v96_sha256"]` (and `alswek_reconstructed_sha256`) stored in the **same untrusted JSON**. Updating the JSON's own hash fields completely defeats upstream table authentication, even though the inherited `old_sweep` transcripts only apply to the exact pinned Kawane v96 / Alswek123 tables!
   - **Live Exploit Receipt ([P98a_2_LIVE_EXPLOIT_self_hash_table_h.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes/P98a_2_LIVE_EXPLOIT_self_hash_table_h.json)):** Mutating `table_h` cells `(10,10)+1, (11,11)+1, (10,11)-1, (11,10)-1` (changing SHA-256 to `de595fb4b21b...`) and updating the JSON's own hashes caused **BOTH Engine 1 (`EXIT 0`, `181.28s`, `PASS=True`, `8/8` NCs!) AND Engine 2 (`EXIT 0`, `273.45s`, `PASS=true`, `6/6` NCs!) to ACCEPT**! Clean-Room Engine 3 rejected it in `0.22s` against pinned Kawane v96 SHA-256 `f1a6d53554df...`.
   - **Required Pass-2 Patch (`C98a-D1` & `C98a-D2`):** Hardcode/pin the exact upstream SHA-256 constants (`f1a6d53554df77e30b2fc91056174dcd0058b105259b0fb18fa77b19f2109a8c` and `ef71152a939fad489ba86d605464966d45562c4fd32259003a35aa72ca5f962f`) AND exact `early`/`tail` transcript tuples inside BOTH `verify_c98a_lb_independent.py` and `verify_c98a_lb_engine2.jl`, and add built-in NCs for self-hashed `table_h` and tampered `early`/`tail`.

3. **`[MAJOR — C98a-D3]` Unchecked `p2_square.cell` and `p1_rotated_rect.cell` Coordinates (Engine 2 Julia)**
   - **Exact Location:** [verify_c98a_lb_engine2.jl:303-315](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L303-L315) never verifies `p2["cell"] == [91, 91]` or `p1["cell"] == [90, 90]` (unlike E1 `L255, L264`).
   - **Live Exploit Receipt ([P98a_3_LIVE_EXPLOIT_Julia_ignores_p2_cell.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes/P98a_3_LIVE_EXPLOIT_Julia_ignores_p2_cell.json)):** Setting `p2_square.cell = [10, 10]` was **ACCEPTED (`PASS C_98a LB Engine 2 ...`) by Engine 2 Julia**, while Engine 1 (`0.19s`) and Engine 3 (`0.31s`) rejected it.

---

### Defect Group D — `WR #58` (`C_100a` UB): 1 Critical (E2 Julia, latent E1) + 1 Major (BOTH E1 & E2)

1. **`[CRITICAL — C100a-D1]` Duplicate Transfer Pattern `ep` Bypasses `< 2^60` Overflow Guard and Wraps `Int64` DP, Accepting Impossible `C_100a <= 1 / 10^12` (Engine 2 Julia; Latent Sentinel Risk in Engine 1)**
   - **Exact Locations:**
     - [verify_c100a_ub_engine2.jl:536-544](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L536-L544), [L722-L723](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L722-L723), [L1086-L1089](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1086-L1089).
     - [verify_c100a_ub_independent.py:483-484](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_independent.py#L483-L484), [L725](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_independent.py#L725), [L1050-L1052](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_independent.py#L1050-L1052).
   - **Mechanism:** Neither verifier forbids duplicate pattern keys `ep` inside `tr["entries"]`. The overflow guard sums only `max(abs(sgn * iv))` per transfer (`< 2^60`), whereas the DP accumulates `tbl[ep] += sgn * iv` in signed `Int64` (Julia) and compares against `neg_inf = -(1 << 62)` (Python). Repeating `[1, 2^59]` 16 times passes `2^59 < 2^60` while summing to `16 * 2^59 = 2^63`, which silently wraps to **`-2^63`** in signed `Int64` for **both `+1` and `-1`**!
   - **Live Exploit Receipt ([P100a_1_LIVE_EXPLOIT_Julia_dup_ep_Int64_overflow_1e-12.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes/P100a_1_LIVE_EXPLOIT_Julia_dup_ep_Int64_overflow_1e-12.json)):** A 2-probe certificate with 1 transfer containing `16` duplicate copies of `[1, 2^59]` caused **Engine 2 Julia (`14.06s`) to pass `verify_cert` and print `PASS C_100a UB Engine 2 (Julia Int64/BigInt + 256-bit MPFR): bound <= 1/1000000000000 < 546537737493/1000000000000`** (claiming `C_100a <= 10^-12`, $5 \times 10^{11}\times$ below the trivial lower bound `1/2`!)! Engine 1 (`0.14s`) and Engine 3 (`0.23s`, `duplicate pattern ep=1 forbidden`) both rejected it.
   - **Required Pass-2 Patch:** Enforce unique `ep` in `tr["entries"]` (e.g., `seen_ep = Set{Int}()`) AND check `B_decl >= 0`, `length(probes) >= 1` in BOTH E1 and E2; add `P100a_1` as a built-in negative control.

2. **`[MAJOR — C100a-D2]` Missing `0 <= v < n_probe` Bounds Check on `k = 1` Transfer Vertices Accepts Out-of-Range Vertex `999` (BOTH Engine 1 & Engine 2)**
   - **Exact Locations:**
     - [verify_c100a_ub_independent.py:1040-1049](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_independent.py#L1040-L1049).
     - [verify_c100a_ub_engine2.jl:1072-1085](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1072-L1085).
   - **Mechanism:** When transfer arity `k == 1`, the pairwise distance check loop `for a in 1:k, b in (a+1):k` executes `0` iterations, so `dmat` is never indexed and out-of-range vertex indices `v >= n` are never checked. In `verify_probe_exact`, `v = 999 >= nC + nL` is assigned to WingR and bit-shifted `(rm >> (999 - nC - nL)) & 1 == 0` silently without error!
   - **Live Exploit Receipt ([P100a_2_LIVE_EXPLOIT_Py_OOB_vertex_999.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes/P100a_2_LIVE_EXPLOIT_Py_OOB_vertex_999.json)):** Appending a `k = 1` transfer referencing nonexistent vertex `999` on probe 2 (`n = 33`) was **ACCEPTED with `EXIT 0` by BOTH Engine 1 (`44.27s`, `PASS=True`, `8/8` NCs!) AND Engine 2 (`65.64s`, `PASS=true`, `6/6` NCs!)**! Clean-Room Engine 3 rejected it in `0.64s` (`tr 329: bad u tuple`).
   - **Required Pass-2 Patch:** Explicitly require `all(0 <= v < n_probe)` on every vertex in `u_list` and `v_list` inside BOTH E1 and E2.

---

## 3. Non-Blocking Documentation & Epistemic Accuracy Notes (`MATH-INV-01`)

1. **Epistemic Scope Disclosure (`100%` Honest Across All 4 WRs):**
   - `WR #55` (`C_10b` UB), `WR #56` (`C_13b` UB), and `WR #58` (`C_100a` UB) are genuinely **100% unconditional Tier-2 self-contained proofs** relying only on classical peer-reviewed theorems (Haagerup 1987, elementary plane geometry / Pál 1920, Bochner's theorem / Watson §7.32 / Nicholson's bound) with zero external tables or unrefereed conjectures.
   - `WR #57` (`C_98a` LB) honestly discloses `"unconditional": false` and its exact conditional dependency on `[Pre2026a]` Theorem 2 + inherited `[Als2026]`/`[Kaw2026-98a]` sweep transcripts (`early` + `tail`), and bundles the full `table_h`, `table_t`, and `before_changes` matrices directly inside [c98a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/c98a_lb_cert.json) so standalone offline unpacking has zero missing external file dependencies.
2. **Minor Prose Discrepancies in [HUNTER_EPSILON_REPORT.md](outputs/wave18_20261216/opencode_hunter_epsilon/HUNTER_EPSILON_REPORT.md):**
   - [L26](outputs/wave18_20261216/opencode_hunter_epsilon/HUNTER_EPSILON_REPORT.md#L26) refers to `[NW2026-10b]` as a "6-branch mixture", whereas live `teorth/optimizationproblems/constants/10b.md` documents `[NW2026-10b]` as reweighting the **10** Gaussian branches of `[Du2026-10b]`.
   - [L28](outputs/wave18_20261216/opencode_hunter_epsilon/HUNTER_EPSILON_REPORT.md#L28) states "exact convex weights $\sum w_i = 1$", whereas the actual certificate [c10b_ub_cert.json](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/c10b_ub_cert.json) has $\sum w_i = 999999999999994 / 10^{15} = 499999999999997 / 500000000000000 = 1 - 6 \times 10^{-15} < 1$ (100% mathematically valid as a sub-convex combination with weight $6 \times 10^{-15}$ on the zero kernel; update prose to $\sum w_i \le 1$).

---

## 4. Full 7-Point Hostile Audit Verification Receipts

### Point 1: Live Upstream `teorth/optimizationproblems` Leaderboard & Non-Collision
- Queried live GitHub API (`https://api.github.com/repos/teorth/optimizationproblems/pulls?state=open&per_page=100`) and live raw files `constants/{10b,13b,98a,100a}.md`:
  - **`19` open PRs scanned**, **`0` competing open PRs** on `10b`, `13b`, `98a`, or `100a` (PRs `#942`/`#931` are `13a`, disjoint from `13b`).
  - Exact live records confirmed verbatim: `C_10b <= 1.404897927535*` (`[NW2026-10b]`), `C_13b < 0.84408315331*` (`[NW2026-13bB]`), `C_98a > 1849819204062653201/1179648000000000000` (`[Pre2026c]`), `C_100a <= 0.546537737493*` (`[NW2026-100a]`). All 4 claimed exact rationals strictly beat live records, and all rational gains in `manifest.json` match exact `Fraction` arithmetic.
  - Confirmed **`0` collisions** against held `WR #1..#50` ([REVIEWER_INSTRUCTIONS_TEORTH_50_WORLD_RECORDS_v1_4.md](github_public_release/ntua-certified-math-breakthroughs-2026/teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_50_WORLD_RECORDS_v1_4.md)) and `WR #51..#54` ([opencode_hunter_delta/manifest.json](outputs/wave18_20261216/opencode_hunter_delta/manifest.json)).

### Point 2: Cryptographic Integrity & Static Security / Zero-Float / Zero-Assert / IP-Firewall Audit
- Executed [static_security_audit.py](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/static_security_audit.py) ([static_audit_results.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/static_audit_results.json)):
  - **`13/13` deliverable SHA-256 and exact byte sizes match `manifest.json`** both before and after audit.
  - **`0` JSON floats** across `manifest.json` and all `4` certificate JSONs.
  - **`0` `ast.Assert`, `0` float literals, `0` `float()` calls, `0` `int / int` divisions, `0` `eval`/`exec`/`compile`/`pickle`/`shell=True`, `0` non-stdlib imports, `0` hardcoded OS paths** across all `4` Python verifiers.
  - **`0` `@assert`, `0` `Float16`/`Float32`/`Float64` refs, `0` float literals, `0` non-stdlib packages, `0` hardcoded OS paths** across all `4` Julia verifiers.
  - **`0` `JordanSolver`/proprietary-timeseries-engine IP-firewall hits** across all `13` deliverables + `manifest.json`.
  - **Line-by-line `setrounding` audit (`89/89` blocks clean):** Every `setrounding(BigFloat, RoundDown/RoundUp)` block (`37` in `C_10b`, `14` in `C_13b`, `0` in `C_98a`, `38` in `C_100a`) properly preserves outward rounding directions including negative numerators and denominator reciprocals (`0` rounding inversions).

### Point 3: Independent Cross-OS Execution Replays (`12/12` `EXIT 0`, Bit-Identical)
All `4` Windows `python -O`, `4` WSL Linux `python3 -O`, and `4` WSL Linux `julia 1.11.9 --startup-file=no` runs exited `0`, rejected **`32/32` Python + `24/24` Julia built-in negative controls**, matched bit-for-bit across Windows & WSL (`WIN_PY == WSL_PY: True` for all 4 constants), and stayed strictly within WSL RAM `<= 2 GB` (peak `1.23 GB`):

| Constant | Win `python -O` | WSL `python3 -O` (Peak RSS) | WSL `julia 1.11.9` (Peak RSS) | Clean-Room E3 `-O` | Built-in NCs (Py / Jl) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| **`C_10b` UB** | `85.00s` | `76.66s` (`19 MB`) | `74.13s` (`430 MB`) | `258.58s` | `8/8` / `6/6` |
| **`C_13b` UB** | `5.06s` | `3.60s` (`19 MB`) | `4.41s` (`312 MB`) | `12.97s` | `8/8` / `6/6` |
| **`C_98a` LB** | `241.44s` | `276.43s` (`43 MB`) | `539.06s` (`1,020 MB`) | `413.19s` | `8/8` / `6/6` |
| **`C_100a` UB** | `46.75s` | `32.79s` (`278 MB`) | `71.94s` (`1,229 MB`) | `141.19s` | `8/8` / `6/6` |

### Point 4: Zero-Shared-Code Clean-Room Engine-3 Verifiers (`4/4 PASS`, `20/20` Probes Rejected)
1. [verify_ref16_c10b.py](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/verify_ref16_c10b.py) (`18,901` B, SHA-256 `6f8a838bcf8d682123a9c9ff54ed84805bb5c7776692a91ac19d5df557eb16a2`): Independent `mpmath.iv` (`dps=110`) re-derivation of Haagerup's ${}_2F_1(1/2,1/2;2;u)$ & Laguerre-projected ZeroQuad dual mixture across all `14` branches (`1,783` RealRho cosine cover subintervals with exact coverage width `== pi_hi_q`; `[(1038, 988), (1037, 984)]` ZeroQuad radial intervals with exact coverage `== 24`), proving `1/denom <= 1404897375689/10^12 < 14048973759/10^10` (`258.58s`).
2. [verify_ref16_c13b.py](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/verify_ref16_c13b.py) (`22,221` B, SHA-256 `fa80966d77ad68541b2b9fd102d3f48b0329747153c75a4028c17de1c26b74af`): Independent `mpmath.iv` (`dps=120`) verification with `iv.atan2` exact circular-arc areas, 8-subinterval degree-16 Taylor-Model + Dual2 Green's integral for $\Gamma$, and complete `48 × 48` (`2,304`-box, exact cover area `== 1`) midpoint-tangent affine Chord Lemma on $RU \times RU$ (`min_corner_lo = 9.772e-07`), proving exact 20-digit area `[84408225304715546099/10^20, 84408225304715546100/10^20] < 844082253048/10^12` (`12.97s`).
3. [verify_ref16_c98a.py](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/verify_ref16_c98a.py) (`18,834` B, SHA-256 `692b06390a132e9011b0e6c0f85d3a74a8795632dc060ebc1cf8e3f89438e226`): Hardcodes pinned Kawane v96 SHA-256 (`f1a6d5355...`), pinned Alswek123 SHA-256 (`ef71152a9...`), and pinned `early`/`tail` transcripts; independently evaluates all `100` P2 boxes (against `h`) and `192` P1 boxes (against `h + 32753 * 1_{P2}`) via `mpmath.iv.log` (`dps=100`), confirming exact mass `1183884457916490347489/754974720000000000000 > 1568111390427/10^12 > [Pre2026c]` (`413.19s`).
4. [verify_ref16_c100a.py](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/verify_ref16_c100a.py) (`33,748` B, SHA-256 `b5c851fafa75a85696528b2fd1327f40a84e9e1f0aaa457d93a318ad79ddfbac`): Exact `(1/36) Z[sqrt(33), i*sqrt(3)]` norm algebra (`132` unit triangles), hardened `329` E(2) congruence transfers (enforcing `0 <= v < n` and unique `ep`), `5` hypermetrics (`2^m` exhaustive), independent arbitrary-precision Python `int` DP (`None` sentinel, zero bucket-packing shared code) confirming `B_per_probe = [17521499786, 17464438913, 16105951513]`, `clearing = 1037484663064834211813983 > 0`, and `mpmath.iv` (`dps=100`, cross-checked vs `mp.besselj`) spectral floor (`1,578` secant intervals, `max_depth = 8`, `T_nich = 1238`, `T0 = 2200`) proving `C_100a <= 546523451501/10^12` (`141.19s`).

### Point 5: Complete 20-Probe Hostile Tamper Matrix ([hostile_probes_results.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/hostile_probes_results.json))

| # | Constant | Hostile Forged Probe | Engine 1 (Py `-O`) | Engine 2 (Julia) | Clean-Room E3 (`-O`) | Exploit Status |
|---|---|---|---|---|---|---|
| 1 | `C_10b` | `P10b_1a_LIVE_EXPLOIT_K_gt_Nmax_silent_drop` | **ACCEPTED** (`98.6s`, rc=0) | **ACCEPTED** (`153.0s`, rc=0) | REJECTED (`0.34s`) | **LIVE EXPLOIT (E1 + E2)** |
| 2 | `C_10b` | `P10b_2_LIVE_EXPLOIT_Julia_dup_poly_degree` | REJECTED (`15.5s`) | **ACCEPTED** (`74.7s`, rc=0) | REJECTED (`82.8s`) | **LIVE EXPLOIT (E2)** |
| 3 | `C_10b` | `P10b_3_LIVE_EXPLOIT_Julia_cf_im_len29` | REJECTED (`0.16s`) | **ACCEPTED** (`72.4s`, rc=0) | REJECTED (`0.27s`) | **LIVE EXPLOIT (E2)** |
| 4 | `C_10b` | `P10b_4_json_float_Nmax` | REJECTED (`0.11s`) | REJECTED (`6.23s`) | REJECTED (`0.14s`) | Clean reject (3/3) |
| 5 | `C_10b` | `P10b_5_1ulp_overclaim_tight_ub` | REJECTED (`28.3s`) | REJECTED (`25.7s`) | REJECTED (`139.0s`) | Clean reject (3/3) |
| 6 | `C_13b` | `P13b_1_LIVE_EXPLOIT_Julia_regex_spoof_0_5` | REJECTED (`2.27s`) | **ACCEPTED** (`4.11s`, rc=0) | REJECTED (`7.38s`) | **CRITICAL LIVE EXPLOIT (E2: `< 0.5`!)** |
| 7 | `C_13b` | `P13b_2_LIVE_EXPLOIT_Julia_sci_float_1e5` | REJECTED (`0.11s`) | **ACCEPTED** (`4.55s`, rc=0) | REJECTED (`0.16s`) | **LIVE EXPLOIT (E2)** |
| 8 | `C_13b` | `P13b_3_vacuous_Mx_zero` | REJECTED (`0.11s`) | REJECTED (`5.95s`) | REJECTED (`0.17s`) | Clean reject (3/3) |
| 9 | `C_13b` | `P13b_4_odd_taylor_order_23` | REJECTED (`0.11s`) | REJECTED (`6.36s`) | REJECTED (`0.17s`) | Clean reject (3/3) |
| 10 | `C_13b` | `P13b_5_1ulp_enclosure_hi_tamper` | REJECTED (`2.62s`) | REJECTED (`6.14s`) | REJECTED (`7.16s`) | Clean reject (3/3) |
| 11 | `C_98a` | `P98a_1_LIVE_EXPLOIT_unpinned_transcript_FALSE_WR` | **ACCEPTED** (`6.11s`, PASS printed) | **ACCEPTED** (`16.6s`, PASS printed) | REJECTED (`0.23s`) | **CRITICAL LIVE EXPLOIT (E1 + E2: `> 1.568120`!)** |
| 12 | `C_98a` | `P98a_2_LIVE_EXPLOIT_self_hash_table_h` | **ACCEPTED** (`181.3s`, rc=0) | **ACCEPTED** (`273.5s`, rc=0) | REJECTED (`0.22s`) | **CRITICAL LIVE EXPLOIT (E1 + E2)** |
| 13 | `C_98a` | `P98a_3_LIVE_EXPLOIT_Julia_ignores_p2_cell` | REJECTED (`0.19s`) | **ACCEPTED** (`11.6s`, PASS printed) | REJECTED (`0.31s`) | **LIVE EXPLOIT (E2)** |
| 14 | `C_98a` | `P98a_4_v_slices_gap` | REJECTED (`0.19s`) | REJECTED (`8.47s`) | REJECTED (`0.25s`) | Clean reject (3/3) |
| 15 | `C_98a` | `P98a_5_pi_lower_exceeds_pi` | REJECTED (`0.20s`) | REJECTED (`10.4s`) | REJECTED (`0.25s`) | Clean reject (3/3) |
| 16 | `C_100a` | `P100a_1_LIVE_EXPLOIT_Julia_dup_ep_Int64_overflow_1e-12` | REJECTED (`0.14s`) | **ACCEPTED** (`14.1s`, PASS printed) | REJECTED (`0.23s`) | **CRITICAL LIVE EXPLOIT (E2: `<= 1e-12`!)** |
| 17 | `C_100a` | `P100a_2_LIVE_EXPLOIT_Py_OOB_vertex_999` | **ACCEPTED** (`44.3s`, rc=0) | **ACCEPTED** (`65.6s`, rc=0) | REJECTED (`0.64s`) | **LIVE EXPLOIT (E1 + E2)** |
| 18 | `C_100a` | `P100a_3_dropped_bessel_weight` | REJECTED (`0.23s`) | REJECTED (`9.58s`) | REJECTED (`0.30s`) | Clean reject (3/3) |
| 19 | `C_100a` | `P100a_4_invalid_hypermetric_bvec` | REJECTED (`0.34s`) | REJECTED (`10.4s`) | REJECTED (`0.55s`) | Clean reject (3/3) |
| 20 | `C_100a` | `P100a_5_spectral_A_too_high` | REJECTED (`0.45s`) | REJECTED (`12.5s`) | REJECTED (`96.8s`) | Clean reject (3/3) |

---

## 8. Pass-2 Regression Re-Verification & Deep-Hostile Audit (`2026-12-17`)

Hunter Epsilon remediated all 10 Pass-1 verifier defects across 7 modified verifier scripts (`c10b` E1/E2, `c13b` E2, `c98a` E1/E2, `c100a` E1/E2) plus `HUNTER_EPSILON_REPORT.md` and `manifest.json` (`sha256 = fff343281dcea97e25d0ae3c24803f361ab226ec70a96a63c9f85d6a23cf235a`). Referee #16 executed a complete zero-trust Pass-2 audit (strict read-only on Hunter Epsilon's files).

### 8.1 Pass-2 Per-Constant Final Verdicts

| Slot | Constant | Scope (`MATH-INV-01`) | Claimed Exact Rational Bound | Raw Cert (Bit-Identical vs P1 & E3) | Engine 1 (Python `-O`) | Engine 2 (Julia `1.11.9`) | Pass-1 Probes Re-Attack (E1 / E2) | Pass-2 New Probes (E1 / E2 / E3) | **Pass-2 Final Verdict** |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **WR #55** | **`C_10b` UB** | Tier 2 — 100% Unconditional | `<= 14048973759 / 10^10` | **SOUND** (`52135ca009cb5bae`, UNCHANGED) | **SOUND_VERIFIED** (`9/9` NC) | **SOUND_VERIFIED** (`9/9` NC) | `5/5` / `5/5` | `3/3` / `3/3` / `2/3`* | **`SOUND_VERIFIED`** |
| **WR #56** | **`C_13b` UB** | Tier 2 — 100% Unconditional | `< 844082253048 / 10^12` | **SOUND** (`0b99f6fc50fad359`, UNCHANGED) | **SOUND_VERIFIED** (`8/8` NC, UNCHANGED) | **SOUND_VERIFIED** (`8/8` NC) | `5/5` / `5/5` | `2/3`** / `3/3` / `2/3`** | **`SOUND_VERIFIED`** |
| **WR #57** | **`C_98a` LB** | Tier 2 — Conditional (`[Pre2026a]` Thm 2 + pinned Kawane/Alswek123) | `> 1568111390427 / 10^12` | **SOUND** (`196fa1679552ce5c`, UNCHANGED) | **SOUND_VERIFIED** (`10/10` NC) | **SOUND_VERIFIED** (`9/9` NC) | `5/5` / `5/5` | `3/3` / `3/3` / `3/3` | **`SOUND_VERIFIED`** |
| **WR #58** | **`C_100a` UB** | Tier 2 — 100% Unconditional | `<= 546523451501 / 10^12` | **SOUND** (`0ad08c3cb9140754`, UNCHANGED) | **SOUND_VERIFIED** (`10/10` NC) | **REJECTED (`C100a-D3`)** (`8/8` NC) | `5/5` / `5/5` | **`4/4`** / `2/4` / **`4/4`** | **`REJECTED`** (10-line E2 Julia Pass-3 patch) |

*\*Note on `P10b_P2_2_Nmax_479`: `N_max = 479, K = 479` is still mathematically valid (exact Haagerup bound with geometric tail from $r=480$); E3 accepted the valid mathematical proof while E1 and E2 enforced their stricter `N_max >= 480` schema floor.*
*\*\*Note on `P13b_P2_2_dup_key_0_5_then_valid`: `P13b_P2_2` places `"claimed_bound": [500000000000, 10^12]` FIRST and valid `[844082253048, 10^12]` SECOND. Patched E2 Julia `json_parse_strict` strictly REJECTED both `P13b_P2_1` and `P13b_P2_2` (`duplicate JSON key forbidden: claimed_bound`). Unchanged E1 Python (marked `SOUND_VERIFIED` in Pass 1) and frozen E3 use stdlib `json.loads` (last-key-wins) without `object_pairs_hook`, so they verified and printed ONLY the true second bound `< 105510281631/125000000000` (and REJECTED `P13b_P2_1` where `0.5` was second). Because E1 can NEVER certify a false bound and E2 strictly rejects duplicate keys in both orderings, this is logged as a non-blocking parser-parity note rather than a soundness defect.*

### 8.2 Cryptographic, Static, Security, and Rounding Verification (Pass 2)

Executed via [static_security_audit_pass2.py](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/static_security_audit_pass2.py) ([static_audit_results_pass2.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/static_audit_results_pass2.json)):
- **Manifest & Read-Only Integrity:** `manifest.json` SHA-256 = `fff343281dcea97e25d0ae3c24803f361ab226ec70a96a63c9f85d6a23cf235a` (`0` JSON floats); **`13/13` deliverables match `manifest.json` bytes & SHA-256** both before and after Pass-2 audit.
- **Bit-Identical Preservation of Pass-1 Proofs:** All `4` raw JSON certificates (`c10b_ub_cert.json`, `c13b_ub_cert.json`, `c98a_lb_cert.json`, `c100a_ub_cert.json`) AND `c13b_ub/verify_c13b_ub_independent.py` are **100% bit-identical (`same_as_pass1 = True`)** to Pass 1.
- **Zero-Float / Zero-Assert / Security / IP-Firewall Scan:** `0` JSON floats across `manifest.json` + all 4 certs; `0` `ast.Assert`, `0` float literals, `0` `float()` refs, `0` `int / int` divisions, `0` `eval`/`exec`/`pickle`/`shell=True`, `0` non-stdlib imports, `0` hardcoded OS paths across all 4 E1 Python scripts; `0` `@assert`, `0` `Float16`/`32`/`64`, `0` float literals, `0` non-stdlib packages, `0` hardcoded OS paths across all 4 E2 Julia scripts; `0` `JordanSolver`/proprietary-timeseries-engine hits.
- **Julia Directed-Rounding Audit:** Exact `89` `setrounding(BigFloat, RoundUp/RoundDown)` blocks (`37` `c10b`, `14` `c13b`, `0` `c98a`, `38` `c100a`) unchanged from Pass 1 -> **`0` outward-rounding direction inversions**.

### 8.3 Pass-2 Cross-OS Execution Replays (`12/12` `EXIT 0`, `71/71` NCs Rejected)

Logs archived under [replay_logs_pass2/](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/replay_logs_pass2/):

| Constant | Windows `python -O` | WSL `python3 -O` (Max RSS) | `WIN_PY == WSL_PY` | WSL `julia 1.11.9` (Max RSS) | Certified Bound Agreement |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `C_10b` UB | `EXIT 0`, `52.12s`, `9/9` NCs | `EXIT 0`, `47.10s`, `18.8 MB`, `9/9` NCs | **Bit-Identical** | `EXIT 0`, `51.57s`, `434 MB`, `9/9` NCs | `1/denom <= 1404897375689/10^12 < 14048973759/10^10` |
| `C_13b` UB | `EXIT 0`, `3.53s`, `8/8` NCs | `EXIT 0`, `3.42s`, `19.1 MB`, `8/8` NCs | **Bit-Identical** | `EXIT 0`, `4.39s`, `316 MB`, `8/8` NCs | `area in [84408225304715546099/10^20, 84408225304715546100/10^20]` |
| `C_98a` LB | `EXIT 0`, `154.52s`, `10/10` NCs | `EXIT 0`, `140.22s`, `43.9 MB`, `10/10` NCs | **Bit-Identical** | `EXIT 0`, `229.60s`, `968 MB`, `9/9` NCs | `mass = 1183884457916490347489/754974720000000000000` |
| `C_100a` UB | `EXIT 0`, `44.41s`, `10/10` NCs | `EXIT 0`, `34.13s`, `319 MB`, `10/10` NCs | **Bit-Identical** | `EXIT 0`, `65.82s`, `1,398 MB`, `8/8` NCs | `clearing = 1037484663064834211813983 > 0`, `1,578` secants |

- **Total Built-In Negative Controls Rejected:** `37/37` Python + `34/34` Julia = **`71/71`**. Peak WSL RSS = `1,398,116 KB` (`1.40 GB <= 2 GB`).

### 8.4 Line-by-Line Closure Verification of All 10 Pass-1 Defects (`10/10` CLOSED)

1. **`C10b-D1` (CLOSED):** E1 [L219](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_independent.py#L219), [L490](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_independent.py#L490), [L614](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_independent.py#L614), [L627](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_independent.py#L627), [L641](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_independent.py#L641), [L651](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_independent.py#L651) & E2 [L225](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L225), [L447](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L447), [L534](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L534), [L546](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L546), [L566](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L566), [L577](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L577) strictly enforce `10 <= K <= N_max` (RealRho), `300 <= K <= N_max` (ZeroQuad), and `len(Q_b) <= N_max + 1`. `P10b_1a` rejected by BOTH E1 (`0.11s`) & E2 (`7.02s`).
2. **`C10b-D2` (CLOSED):** E2 [L234-241](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L234-L241), [L537-539](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L537-L539) enforce unique non-negative degrees and `den > 0`. Both `P10b_2` and `P10b_P2_3` rejected by E1 & E2.
3. **`C10b-D3` (CLOSED):** E2 [L452](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L452), [L521](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L521), [L528](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L528), [L547](outputs/wave18_20261216/opencode_hunter_epsilon/c10b_ub/verify_c10b_ub_engine2.jl#L547) enforce `length == 28` on all 4 radial arrays, `N_max >= 480`, and non-empty branches. `P10b_3`, `P10b_P2_1` (`cg_im` len 29), and `P10b_P2_2` (`N_max = 479`) all rejected by E1 & E2.
4. **`C13b-D1` (CLOSED):** E2 [L318-452](outputs/wave18_20261216/opencode_hunter_epsilon/c13b_ub/verify_c13b_ub_engine2.jl#L318-L452) replaces flat regex scraping with recursive-descent `json_parse_strict` rejecting duplicate keys at every nesting level and reading strictly top-level keys. `P13b_1`, `P13b_P2_1`, and `P13b_P2_2` all rejected by E2.
5. **`C13b-D2` (CLOSED):** E2 [L397-399](outputs/wave18_20261216/opencode_hunter_epsilon/c13b_ub/verify_c13b_ub_engine2.jl#L397-L399) rejects `.`, `e`, `E` and non-integers. Both `P13b_2` (`1e5`) and `P13b_P2_3` (`1E-5`) rejected by E1 & E2.
6. **`C98a-D1` (CLOSED):** E1 [L31-45](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_independent.py#L31-L45), [L266-270](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_independent.py#L266-L270) & E2 [L20-34](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L20-L34), [L316-332](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L316-L332) hardcode exact upstream `PINNED_EARLY` and `PINNED_TAIL` matching Clean-Room E3 verbatim. `P98a_1` and `P98a_P2_2` rejected by E1 & E2.
7. **`C98a-D2` (CLOSED):** E1 [L29-30](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_independent.py#L29-L30), [L233-234](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_independent.py#L233-L234), [L258-259](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_independent.py#L258-L259) & E2 [L18-19](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L18-L19), [L269-270](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L269-L270), [L301-302](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L301-L302) hardcode exact 64-hex `PINNED_KAWANE_V96_SHA256` and `PINNED_ALSWEK_RECON_SHA256` matching Clean-Room E3 verbatim. `P98a_2` (`table_h`) and `P98a_P2_3` (`table_t`) rejected by E1 & E2.
8. **`C98a-D3` (CLOSED):** E2 [L337-338](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L337-L338), [L345-346](outputs/wave18_20261216/opencode_hunter_epsilon/c98a_lb/verify_c98a_lb_engine2.jl#L345-L346) enforce `p2_square.cell == [91, 91]` and `p1_rotated_rect.cell == [90, 90]`. `P98a_3` and `P98a_P2_1` rejected by E1 & E2.
9. **`C100a-D1` (CLOSED):** E1 [L483](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_independent.py#L483), [L543](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_independent.py#L543), [L611](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_independent.py#L611), [L1063-1064](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_independent.py#L1063-L1064) & E2 [L527](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L527), [L538-547](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L538-L547), [L668-1015](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L668-L1015), [L1075](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1075), [L1108-1110](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1108-L1110) enforce unique `ep`, `Int128` DP + boolean occupancy (`hasL`/`hasR`/`has_global`) in E2, `None` sentinel in E1, and `< 2^60` `BigInt` overflow guard. `P100a_1` and `P100a_P2_1` (huge negative duplicate `ep`) rejected by E1 & E2.
10. **`C100a-D2` (CLOSED):** E1 [L1048](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_independent.py#L1048), [L1053](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_independent.py#L1053) & E2 [L719](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L719), [L1088](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1088), [L1095](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1095) enforce `0 <= vx < n` for all `k >= 1`. `P100a_2` and `P100a_P2_2` rejected by E1 & E2.
- Both Pass-1 prose inaccuracies in [HUNTER_EPSILON_REPORT.md](outputs/wave18_20261216/opencode_hunter_epsilon/HUNTER_EPSILON_REPORT.md#L27-L29) ("10-branch mixture" and exact sub-convex weight sum `499999999999997/500000000000000`) are also corrected. *(Harmless docstring nit: file-header comments in 6 scripts still quote pre-Pass-2 NC counts while actual execution and report/manifest accurately report `37 + 34 = 71`.)*

### 8.5 NEW Pass-2 Blocking Soundness Defect Discovered in `WR #58` (`C_100a` E2 Julia ONLY)

- **`[CRITICAL / MAJOR — C100a-D3]` Unchecked `Int64` Modular Wraparound in Euclidean Distance Geometry (`dist2_q33`, `grid2d_hm`, `tri7_hm`, `sqrt_rat_key_int`) — Engine 2 Julia ONLY**
  - **Exact Locations:**
    - [verify_c100a_ub_engine2.jl:358-372](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L358-L372) (`dist2_q33` & `sqrt_rat_key_int` operate on unchecked `Int64`)
    - [verify_c100a_ub_engine2.jl:504,1056](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L504) (probe `coords` cast to `Int64` with zero magnitude guard)
    - [verify_c100a_ub_engine2.jl:1143-1161](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1143-L1161) (`grid2d_hm` `dx*dx + dy*dy`, `den*den`, and `tri7_hm` `r1*r1`, `r2*r2`, `den*den` computed in unchecked `Int64`)
  - **Mechanism:** Julia's signed `Int64` arithmetic silently wraps modulo $2^{64}$ on overflow:
    1. Because $(d_a + 2^{63})^2 \equiv d_a^2 \pmod{2^{64}}$ and $2(d_a + 2^{63})d_b \equiv 2 d_a d_b \pmod{2^{64}}$ for **all** integers $d_a, d_b$, subtracting $2^{63}$ from any non-negative probe coordinate teleports that vertex $\approx 2.56 \times 10^{17}$ units away (destroying its Euclidean unit equilateral triangles and $E(2)$ congruences) while leaving every `dist2_q33` output bit-identical in `Int64`!
    2. In `grid2d_hm`, $dx^2 + dy^2 \pmod{2^{64}}$ admits **impossible non-Euclidean triangles** violating the triangle inequality: e.g., $p_0 = (0,0)$, $p_1 = (1,0)$, $p_2 = (-499999,\; 1033555020275443112)$ yields $d_{01}^2 = 1$, $d_{02}^2 \equiv 1 \pmod{2^{64}}$, and $d_{12}^2 \equiv 1000000 \pmod{2^{64}}$ (sides $1, 1, 1000$, violating $1 + 1 \ge 1000$ by $500\times$!).
  - **Two Live Pass-2 Exploit Receipts ([hostile_probes_results_pass2.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/hostile_probes_results_pass2.json)):**
    - [P100a_P2_3_NEW_EXPLOIT_Julia_Int64_dist2_teleport.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes_pass2/P100a_P2_3_NEW_EXPLOIT_Julia_Int64_dist2_teleport.json): **ACCEPTED (`EXIT 0`, `84.48s`, `8/8` NCs!) by E2 Julia**; rejected immediately by E1 Python (`0.27s`) and E3 (`0.44s`).
    - [P100a_P2_4_NEW_EXPLOIT_Julia_Int64_grid2d_nonEuclidean.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes_pass2/P100a_P2_4_NEW_EXPLOIT_Julia_Int64_grid2d_nonEuclidean.json): **ACCEPTED (`EXIT 0`, `86.17s`, `8/8` NCs!) by E2 Julia**; rejected immediately by E1 Python (`0.84s`) and E3 (`0.89s`).
  - **Surgical 10-Line Pass-3 Fix (E2 Julia ONLY — `c100a_ub_cert.json` & E1 Python stay `100%` untouched!):**
    - Promote `coords`, `dist2_q33`, `sqrt_rat_key_int`, `grid2d_hm` (`pts`, `den`), `tri7_hm` (`r1`, `r2`, `den`), and `W_map`/`radii_keys` tuples to `BigInt` (zero runtime overhead: only runs once at startup in `< 5 ms`, completely eliminating `Int64` modular wraparound forever!), and add a built-in NC for `P100a_P2_3` or `P100a_P2_4`.

### 8.6 Pass-2 Complete 33-Probe Scorecard (`20` Pass-1 Re-Attack + `13` New Pass-2 Probes)

Executed via [run_hostile_probes_pass2.py](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/run_hostile_probes_pass2.py) ([hostile_probes_results_pass2.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/hostile_probes_results_pass2.json)):
- **All `20` Pass-1 Forged Probes Re-Attacked:** **E1 Python (`-O`) rejected `20/20` (`100%`)**, **E2 Julia (`1.11.9`) rejected `20/20` (`100%`)** (`40/40` blocked!).

| # | Constant | New Pass-2 Hostile Probe | Engine 1 (Py `-O`) | Engine 2 (Julia `1.11.9`) | Clean-Room E3 (`-O`) | Pass-2 Result |
|---|---|---|---|---|---|---|
| 21 | `C_10b` | `P10b_P2_1_cg_im_len29` | REJECTED (`0.12s`) | REJECTED (`6.39s`) | REJECTED (`0.28s`) | Clean reject (`C10b-D3` closed) |
| 22 | `C_10b` | `P10b_P2_2_Nmax_479` | REJECTED (`0.09s`) | REJECTED (`6.56s`) | ACCEPTED* (`118.6s`) | E1/E2 enforce `N_max >= 480` |
| 23 | `C_10b` | `P10b_P2_3_poly_neg_den` | REJECTED (`0.09s`) | REJECTED (`7.33s`) | REJECTED (`31.69s`) | Clean reject (`C10b-D2` closed) |
| 24 | `C_13b` | `P13b_P2_1_dup_key_valid_then_0_5` | REJECTED (`0.09s`) | REJECTED (`5.83s`) | REJECTED (`0.14s`) | Clean reject (`C13b-D1` closed) |
| 25 | `C_13b` | `P13b_P2_2_dup_key_0_5_then_valid` | ACCEPTED** (`3.62s`, true UB) | REJECTED (`6.03s`) | ACCEPTED** (`5.84s`, true UB) | E2 rejects dup key (`C13b-D1` closed) |
| 26 | `C_13b` | `P13b_P2_3_sci_float_1E_minus_5` | REJECTED (`0.08s`) | REJECTED (`6.06s`) | REJECTED (`0.12s`) | Clean reject (`C13b-D2` closed) |
| 27 | `C_98a` | `P98a_P2_1_wrong_p1_cell` | REJECTED (`0.14s`) | REJECTED (`7.27s`) | REJECTED (`0.22s`) | Clean reject (`C98a-D3` closed) |
| 28 | `C_98a` | `P98a_P2_2_tail_transcript_tamper` | REJECTED (`0.16s`) | REJECTED (`7.66s`) | REJECTED (`0.20s`) | Clean reject (`C98a-D1` closed) |
| 29 | `C_98a` | `P98a_P2_3_self_hash_table_t` | REJECTED (`0.17s`) | REJECTED (`7.38s`) | REJECTED (`0.23s`) | Clean reject (`C98a-D2` closed) |
| 30 | `C_100a` | `P100a_P2_1_dup_ep_huge_neg_weight` | REJECTED (`0.33s`) | REJECTED (`12.88s`) | REJECTED (`0.33s`) | Clean reject (`C100a-D1` closed) |
| 31 | `C_100a` | `P100a_P2_2_k2_oob_vertex` | REJECTED (`0.52s`) | REJECTED (`14.56s`) | REJECTED (`0.61s`) | Clean reject (`C100a-D2` closed) |
| 32 | `C_100a` | `P100a_P2_3_NEW_EXPLOIT_Julia_Int64_dist2_teleport` | REJECTED (`0.27s`) | **ACCEPTED** (`84.48s`, rc=0) | REJECTED (`0.44s`) | **NEW LIVE EXPLOIT (`C100a-D3` E2)** |
| 33 | `C_100a` | `P100a_P2_4_NEW_EXPLOIT_Julia_Int64_grid2d_nonEuclidean` | REJECTED (`0.84s`) | **ACCEPTED** (`86.17s`, rc=0) | REJECTED (`0.89s`) | **NEW LIVE EXPLOIT (`C100a-D3` E2)** |

---

## 9. Pass-3 Final Micro-Audit & Closure of `C100a-D3` (`WR #58` -> `4/4 SOUND_VERIFIED`)

Hunter Epsilon applied the surgical Pass-3 `BigInt` geometry patch exclusively to [verify_c100a_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl) and updated [manifest.json](outputs/wave18_20261216/opencode_hunter_epsilon/manifest.json). Referee #16 executed a strict read-only Pass-3 verification.

### 9.1 Immutability, Static Hygiene & `BigInt` Line-by-Line Verification
- **Cryptographic Immutability:** `manifest.json` (`b975124a0f03dbdd054b267b2291b8b5bd23f782e228c47bc2030676346fdad5`, `17,514` B, `0` JSON floats) matches `13/13` deliverables byte-for-byte. All `12` other deliverables (including all `4` raw JSON certificates, bit-identical to Pass 1, and `verify_c100a_ub_independent.py`) are **`100%` bit-identical to Pass 2**. Only `c100a_ub/verify_c100a_ub_engine2.jl` (`f148ec423351cdeafed42db8ff63e1cda482a567a7ea2031e103f781d67cf91e`, `54,693` B) changed.
- **Static & Rounding Scan:** `0` `@assert`, `0` `Float16`/`32`/`64`, `0` float literals, `0` non-stdlib packages, `0` hardcoded OS paths, `0` IP-firewall hits, `38` `setrounding` blocks with `0` outward-rounding direction inversions.
- **`BigInt` Geometry Audit:** Verified full promotion to exact `BigInt` across `dist2_q33` ([L358-361](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L358-L361)), `sqrt_rat_key_int` ([L363-372](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L363-L372)), `radius_to_bi` ([L374-389](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L374-L389)), probe `coords` ([L500-509](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L500-L509), [L1070-1078](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1070-L1078)), `grid2d_hm` & `tri7_hm` ([L1162-1188](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1162-L1188)), `W_map`/`W_decl`/`radii_keys` ([L1064](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1064), [L1196-1208](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1196-L1208)), and secant dyadic numerators ([L1253-1305](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1253-L1305)), with explicit `< 2^60` / `< 2^62` `BigInt` guards before every `Int128`/`Int64` DP/mask conversion ([L521-551](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L521-L551), [L1038-1047](outputs/wave18_20261216/opencode_hunter_epsilon/c100a_ub/verify_c100a_ub_engine2.jl#L1038-L1047)). Zero unchecked `Int64` geometry or arithmetic paths remain.

### 9.2 Pass-3 Live Replay & 12-Probe Re-Attack (`12/12` BLOCKED)
Executed via [run_pass3_audit.py](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/run_pass3_audit.py) ([hostile_probes_results_pass3.json](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/hostile_probes_results_pass3.json), [wsl_jl_c100a_pass3.log](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/replay_logs_pass3/wsl_jl_c100a_pass3.log)):
- **Real `c100a_ub_cert.json` Replay (WSL `julia 1.11.9`):** `EXIT 0`, wall `67.95s` (`59.138s` inner), peak RSS `1,647,968 KB` (`1.65 GB <= 2 GB`), **`10/10` built-in NCs rejected** (including new `NC9_bigint_coord_teleport` and `NC10_bigint_grid2d_nonEuclidean`), bit-identical clearing margin `1037484663064834211813983 > 0`, `1,578` secant intervals, `132` unit triangles.
- **Full 12-Probe Hostile Re-Attack on Patched `verify_c100a_ub_engine2.jl` (`12/12` REJECTED):**
  - `5/5` Pass-1 `C_100a` probes (`P100a_1..5`): **5/5 REJECTED** (`rc=1`, `11.8s–14.8s`).
  - `4/4` Pass-2 `C_100a` probes (`P100a_P2_1..4`, including **`P100a_P2_3_NEW_EXPLOIT_Julia_Int64_dist2_teleport`** and **`P100a_P2_4_NEW_EXPLOIT_Julia_Int64_grid2d_nonEuclidean`**): **4/4 REJECTED** (`rc=1`, `13.6s–14.9s`).
  - `3/3` Brand-New Pass-3 `BigInt` wraparound probes ([forged_probes_pass3/](outputs/wave18_20261216/soundness_referee_16_hunter_epsilon/forged_probes_pass3/)):
    - `P100a_P3_1_dist2_2pow127_teleport` (`-2^127` probe vertex shift): **REJECTED** (`rc=1`, `14.14s`).
    - `P100a_P3_2_tri7_r1_2pow63_wrap` (`tri7_hm` `r1 + 2^63`): **REJECTED** (`rc=1`, `14.84s`).
    - `P100a_P3_3_grid2d_den_2pow63m1_wrap` (`grid2d_hm` `den = 2^63 - 1`): **REJECTED** (`rc=1`, `14.88s`).

### 9.3 Final Authoritative Referee #16 Sign-Off Table (`WR #55` – `WR #58`)

| WR Slot | Constant | Scope (`MATH-INV-01`) | Claimed Exact Rational Bound | Raw Cert (E3) | Engine 1 (Py `-O`) | Engine 2 (Julia `1.11.9`) | Built-In NCs (E1 + E2) | **FINAL VERDICT** |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **WR #55** | **`C_10b` UB** | Tier 2 — 100% Unconditional | `<= 14048973759 / 10^10` | **SOUND** | **SOUND_VERIFIED** | **SOUND_VERIFIED** | `9/9` + `9/9` | **`SOUND_VERIFIED`** |
| **WR #56** | **`C_13b` UB** | Tier 2 — 100% Unconditional | `< 844082253048 / 10^12` | **SOUND** | **SOUND_VERIFIED** | **SOUND_VERIFIED** | `8/8` + `8/8` | **`SOUND_VERIFIED`** |
| **WR #57** | **`C_98a` LB** | Tier 2 — Conditional (`[Pre2026a]` Thm 2 + pinned Kawane/Alswek123) | `> 1568111390427 / 10^12` | **SOUND** | **SOUND_VERIFIED** | **SOUND_VERIFIED** | `10/10` + `9/9` | **`SOUND_VERIFIED`** |
| **WR #58** | **`C_100a` UB** | Tier 2 — 100% Unconditional | `<= 546523451501 / 10^12` | **SOUND** | **SOUND_VERIFIED** | **SOUND_VERIFIED** | `10/10` + `10/10` | **`SOUND_VERIFIED`** |

- **Total Built-In Negative Controls Verified:** **`73/73`** (`37/37` Python + `36/36` Julia).
- **Total Custom Hostile Probes Tested Across Pass 1–3:** **`36` distinct forged certificates** (`20` Pass-1 + `13` Pass-2 + `3` Pass-3); **`11/11` discovered verifier defects (`10` Pass-1 + `1` Pass-2) 100% closed and empirically verified blocked.**
- **Final Release Gate Decision:** **`4 / 4 SOUND_VERIFIED`** — cleared for Priority Release `v1.6` (`58/58` WRs).
