# Wave-18 Independent Hostile Soundness Referee #27 Report — Hunter Kappa (`WR #75` – `WR #78`) — Pass-2 Final

**Target Directory (Strictly Read-Only Audited):** [opencode_hunter_kappa/](outputs/wave18_20261216/opencode_hunter_kappa) (`15/15` Pass-2 files verified bit-identical before & after audit; `6/6` immutable files unchanged from Pass 1)  
**Audit Output Directory:** [referee_27_hunter_kappa/](outputs/wave18_20261216/referee_27_hunter_kappa)  
**Pass-1 Verdict:** `NEEDS_FIX` (`4/4` mathematical bounds confirmed TRUE by Clean-Room E3; `DEF-KAPPA-01..03` & `NOTE-KAPPA-01..02` raised)  
**Pass-2 Final Verdict:** **`4 / 4 SOUND_VERIFIED`** *(ALL 3 defects `DEF-KAPPA-01..03` & `NOTE-KAPPA-01..02` independently verified CLOSED; `4/4` Clean-Room E3 PASS; `4/4` 3-way bit-identical replay matching `manifest.json`; `108/108` external hostile probe runs cleanly rejected with `rc = 1` & `0` stderr including live Pass-1 PoC `s88_13_surgical_4zeta_le_1.json` and new `[BI17]` Lemma 5 boundary exploits!)*

---

## 1. Final Pass-2 Per-WR Verdict Matrix

| WR | Constant | Side | Claimed Exact Record | Live `teorth` Main & Open PRs (`83` PRs) | Clean-Room E3 | Pass-2 3-Way Replay (`manifest.json`) | External Hostile Probes (E1 & E2) | Defects Status | Final Status |
|---|---|---|---|---|---|---|---|---|---|
| **#75** | **$C_{1d}$** | LB | `1000000000093/750000000000` (`4/3 + 1.240e-10`) | Beats main `[Kir2026b]` (`+1/62500000000`, `+14.81%` excess); `0` LB PRs (`PR #1043` UB only) | **PASS** (re-run on Pass-2 cert: identical to Pass-1!) | **3/3 BIT-IDENTICAL** (`6d0eb5a0...`) | `15/15` E1 & `15/15` E2 REJ (`30/30`) | `DEF-KAPPA-01` & `03` **CLOSED** | **`SOUND_VERIFIED`** |
| **#76** | **$C_{31b}$** | UB | `6774429586908987/10^16` (`0.6774429586908987`) | Beats main `[NW2026-31b]` (`-6.100284e-12` vs exact base) & live `PR #1097` (`-3e-16`) | **PASS** (cert `43fb8bcb...` immutable) | **3/3 BIT-IDENTICAL** (`ab1b2e74...`) | `12/12` E1 & `12/12` E2 REJ (`24/24`) | `NOTE-KAPPA-01` **CLOSED** | **`SOUND_VERIFIED`** |
| **#77** | **$C_{1c}$** | LB | `2051890978612577283104798527217125927913/(5e39)` | Beats main `[Sag2026]` (`+4.03422763e-32`); `0` competing PRs | **PASS** (`3/3` files 100% untouched) | **3/3 BIT-IDENTICAL** (`170ef5da...`) | `12/12` E1 & `12/12` E2 REJ (`24/24`, Pass-1, untouched) | None | **`SOUND_VERIFIED`** |
| **#78** | **$C_{88b}$** | UB | `3807235707/10^9` (`3.807235707`) | Beats main `[Sta25]` (`-264293/10^9`) & live `PR #1098` (`-23/10^9`) | **PASS** (cert `94e2d489...` immutable) | **3/3 BIT-IDENTICAL** (`618671c4...`) | `15/15` E1 & `15/15` E2 REJ (`30/30`, incl. `4*zeta<=1` & `eta_bi` bounds!) | `DEF-KAPPA-02` & `NOTE-01/02` **CLOSED** | **`SOUND_VERIFIED`** |

---

## 2. Pass-2 Independent Verification of Defect & Note Closures

### `DEF-KAPPA-01` — **CLOSED** (`WR #75` `C_1d` LB — Outward-Rounding Sign in `Z2_max_hi`)
- **Line-by-Line Code Verification:**
  - [verify_c1d_lb_independent.py](outputs/wave18_20261216/opencode_hunter_kappa/c1d_lb/verify_c1d_lb_independent.py#L903-L904) (`fc4972ed7fc8c4938b6f40ffc882443f00fa3aaa65f063facd21ab35d6149cf8`):
    `two_cx_r_fac = two_cx_r_iv[1] if cos_max_hi >= 0 else two_cx_r_iv[0]`
    `Z2_max_hi = cx2_r2_iv[1] + ceil_div(two_cx_r_fac * cos_max_hi, S)`
  - [verify_c1d_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_kappa/c1d_lb/verify_c1d_lb_engine2.jl#L895-L896) (`6f9ad8b1a3e2c4aef4ced9befebd5e153f8fbdf726b23dd8282dade4037dd464`):
    `two_cx_r_fac = cos_max_hi >= 0 ? two_cx_r_iv[2] : two_cx_r_iv[1]`
    `Z2_max_hi = cx2_r2_iv[2] + ceil_div(two_cx_r_fac * cos_max_hi, S)`
- **Exhaustive Rounding Audit ([pass2_audit_fixes.py](outputs/wave18_20261216/referee_27_hunter_kappa/pass2_audit_fixes.py)):** Audited every `ceil_div` and `floor_div` call site across BOTH `verify_c1d_lb_independent.py` (`49` call sites) and `verify_c1d_lb_engine2.jl` (`52` call sites) — **zero remaining sign-inverted or non-outward interval rounding operations anywhere.**
- **E3 Re-Check on Pass-2 `c1d_lb_cert.json` (`4020448ce083...`):** Re-executed [e3_c1d_lb.py](outputs/wave18_20261216/referee_27_hunter_kappa/e3/e3_c1d_lb.py) (`rc = 0`, `26.1s`): every single numeric metric matched Pass-1 bit-for-bit (`identical_to_pass1 = true`), confirming zero mathematical payload drift.

### `DEF-KAPPA-02` — **CLOSED** (`WR #78` `C_88b` UB — `[Sta25]` Lemma 20 `4*zeta > 1` & `[BI17]` Lemma 5 Domain)
- **Line-by-Line Code Verification:**
  - [verify_c88b_ub_independent.py](outputs/wave18_20261216/opencode_hunter_kappa/c88b_ub/verify_c88b_ub_independent.py#L478-L515) (`a5f028db5e50f7fd2ad5754a981d7f85f59e8f53650d8c751ddbcfe146ea221d`) & [verify_c88b_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_kappa/c88b_ub/verify_c88b_ub_engine2.jl#L716-L762) (`29769acfac84e9b097415ec6425bc1281bd998c21c6c2d6081e4bea6b9697afa`):
    1. Exact `[Sta25]` Lemma 20 $n_3$-primality check: `4 * zeta > one` (`BigInt(4) * zeta > one`).
    2. Exact `[BI17]` Lemma 5 domain check: `0 <= (theta - 1/2 - 7/300) * 120/17 < 2/95`.
    3. Built-in negative control **`NC-19_4zeta_le_1`** (`xi1 = "7/20"`) verified in both E1 (L789-792) and E2 (L1069-1070), producing `NEGATIVE_CONTROLS: 19/19 REJECTED`.
- **Live External Hostile Exploit Replays (`rc = 1`, `0` stderr on BOTH E1 & E2):**
  1. **Exact Pass-1 PoC** ([s88_13_surgical_4zeta_le_1.json](outputs/wave18_20261216/referee_27_hunter_kappa/probes/s88_13_surgical_4zeta_le_1.json), `xi1 = "7/20"` $\implies 4\zeta = 0.9797 < 1$):
     - E1: **`REJECTED` (`rc = 1`, `0` stderr):** `REJECTED: Precondition failed: [Sta25] Lemma 20 requires 4*zeta > 1`
     - E2: **`REJECTED` (`rc = 1`, `0` stderr):** `REJECTED: Precondition failed: [Sta25] Lemma 20 requires 4*zeta > 1`
  2. **New Surgical `[BI17]` Lem 5 Upper Boundary Exploit** ([s88_14_surgical_eta_bi_ge_2_95.json](outputs/wave18_20261216/referee_27_hunter_kappa/probes_pass2/s88_14_surgical_eta_bi_ge_2_95.json), `omega = "1/76"`, `xi1 = "7/20"` — passes ordering & Type I `92/95 < 1`, hits exact boundary $\eta_{\mathrm{BI}} = 2/95$):
     - E1: **`REJECTED` (`rc = 1`, `0` stderr):** `REJECTED: Precondition failed: [BI17] Lemma 5 domain 0 <= eta_bi < 2/95`
     - E2: **`REJECTED` (`rc = 1`, `0` stderr):** `REJECTED: Precondition failed: [BI17] Lemma 5 domain 0 <= eta_bi < 2/95`
  3. **New Surgical `[BI17]` Lem 5 Lower Boundary Exploit** ([s88_15_surgical_eta_bi_neg.json](outputs/wave18_20261216/referee_27_hunter_kappa/probes_pass2/s88_15_surgical_eta_bi_neg.json), `omega = "1/100"` — passes Type I, hits $\eta_{\mathrm{BI}} = -2/85 < 0$):
     - E1: **`REJECTED` (`rc = 1`, `0` stderr):** `REJECTED: Precondition failed: [BI17] Lemma 5 domain 0 <= eta_bi < 2/95`
     - E2: **`REJECTED` (`rc = 1`, `0` stderr):** `REJECTED: Precondition failed: [BI17] Lemma 5 domain 0 <= eta_bi < 2/95`

### `DEF-KAPPA-03` & `NOTE-KAPPA-01..02` — **CLOSED**
- **`DEF-KAPPA-03`:** `[Tom2026]` license cleanly updated to `Apache-2.0 (tejasvi/autocorrelation-lower-bounds@v13) / CC-BY-4.0 (Zenodo doi:10.5281/zenodo.23715661); [Kir2026b] MIT` consistently across [c1d_lb_cert.json](outputs/wave18_20261216/opencode_hunter_kappa/c1d_lb/c1d_lb_cert.json), `C_1d` E1/E2 docstrings, [manifest.json](outputs/wave18_20261216/opencode_hunter_kappa/manifest.json), and [HUNTER_KAPPA_REPORT.md](outputs/wave18_20261216/opencode_hunter_kappa/HUNTER_KAPPA_REPORT.md) (`0` `CC-BY-NC-SA` dependencies; `tomar_upstream_sha256` unchanged at `9f46ece8...`).
- **`NOTE-KAPPA-01`:** Synchronized top docstrings of `C_31b` E1/E2 (`6774429586908987/10^16`) and `C_88b` E1/E2 (`3807235707/1000000000`), and updated `HUNTER_KAPPA_REPORT.md` to reference `Referee #27`.
- **`NOTE-KAPPA-02`:** Updated runtime `[BI17]` Type I citation & error messages in `C_88b` E1/E2 to **`[BI17] Lemma 5`** (`c88b_ub_cert.json` preserved immutable; one harmless comment on `# NC-13` at E1 L759 remains cosmetic-only).

---

## 3. Full Pass-2 Regression, Replay, Probe & Integrity Evidence

### Pass-2 File Integrity & Pass-1 Immutability Check ([pass2_snapshot_hashes.py](outputs/wave18_20261216/referee_27_hunter_kappa/pass2_snapshot_hashes.py))
- **`15/15`** files in `opencode_hunter_kappa/` accounted for (`0` extra, `0` missing).
- **`6/6` immutable files verified 100% bit-identical to Pass-1:** `c1c_lb/` (`3/3`), `c31b_ub/c31b_ub_cert.json` (`43fb8bcb...`), `c88b_ub/c88b_ub_cert.json` (`94e2d489...`), `opencode_kappa_receipts.jsonl` (`c0f07879...`).
- **`13/13`** file entries in [manifest.json](outputs/wave18_20261216/opencode_hunter_kappa/manifest.json) (`0693943ed9083a62de38fe72f87e5367229b2b3ecefbdcef111b25280a4f4bf0`) match disk SHA-256 & byte sizes with **`0` mismatches**.
- **Read-Only Post-Audit Immutability:** **`15/15`** Pass-2 SHA-256 digests verified bit-identical before and after audit ([pass2_baseline_hashes.json](outputs/wave18_20261216/referee_27_hunter_kappa/pass2_baseline_hashes.json) == [pass2_post_audit_hashes.json](outputs/wave18_20261216/referee_27_hunter_kappa/pass2_post_audit_hashes.json)).

### Pass-2 Live Upstream `teorth/optimizationproblems` Re-Check ([pass2_live_upstream.json](outputs/wave18_20261216/referee_27_hunter_kappa/pass2_live_upstream.json))
- **Live `main` Commit:** `965c866653906f1a4bf5373ff30e21528bca0b3c` (`2026-12-17T17:02:30Z` — unchanged).
- **Live Open PRs Audited:** `83` open PRs (newest `#1114` at `2026-12-18T00:14:36Z`, zero new competing PRs on `1d`/`31b`/`1c`/`88b`; only `#1098`, `#1097`, and UB-only `#1043`).
- **`0` Collisions** with all `62` previously held constants (`WR #1`–`#74`). All 4 WRs strictly beat BOTH `main` AND all live open PRs.

### Pass-2 Static AST, Zero-Float, Bounded-Cast & NIST FIPS 180-4 SHA-256
- **Python E1 AST Audit:** **`0` issues** across all 4 files (`0` `ast.Assert`, `0` float literals/calls, `0` `eval`/`exec`/`pickle`, stdlib-only `{copy, fractions, hashlib, pathlib, sys}`).
- **Julia E2 Static Audit:** **`0` issues** across all 4 files (`0` `@assert`, `0` `using`/`import`, `0` floats, all narrowing `Int`/`Int128` casts strictly bounded).
- **JSON Zero-Float Audit:** **`0` issues** across all 4 certs, `manifest.json`, and `opencode_kappa_receipts.jsonl`.
- **NIST FIPS 180-4 SHA-256 (5 vectors incl. `1,000,000` `'a'`s):** **`20/20` PASS** (`5/5` on all 4 E2 Julia scripts).
- **Epistemic & OpenCode Firewall:** `unconditional` `4/4` consistent (`false` on `1d`/`31b`, `true` on `1c`/`88b`), `0` `CC-BY-NC-SA`, `0` American models (`6` OpenCode Go calls, `$0.00` overage).

### Pass-2 Sequential 3-Way Cross-OS Replay & Peak WSL RSS ([pass2_replay_and_nist_results.json](outputs/wave18_20261216/referee_27_hunter_kappa/pass2_replay_and_nist_results.json))

| WR | Subdir | Win Py `-B -O` | WSL Py3 `-B -O` (RSS) | WSL Julia `1.12.7` (RSS) | Built-In NCs | 3-Way Bit-Identical | Matches Pass-2 `manifest.json` SHA-256 |
|---|---|---|---|---|---|---|---|
| #75 | `c1d_lb` | `33.39s` (`rc=0`) | `27.81s` (`86.2 MB`) | `67.66s` (`1,261.7 MB`) | `18/18` | **YES** | **YES** (`6d0eb5a083dcc9d6...`) |
| #76 | `c31b_ub` | `2.40s` (`rc=0`) | `2.63s` (`23.0 MB`) | `4.52s` (`350.8 MB`) | `18/18` | **YES** | **YES** (`ab1b2e74b94be13c...`) |
| #77 | `c1c_lb` | `28.81s` (`rc=0`) | `28.54s` (`22.4 MB`) | `6.19s` (`386.2 MB`) | `18/18` | **YES** | **YES** (`170ef5daf25a9211...`) |
| #78 | `c88b_ub` | `0.11s` (`rc=0`) | `0.40s` (`21.8 MB`) | `4.10s` (`362.7 MB`) | `19/19` | **YES** | **YES** (`618671c4e6978556...`) |

- **Peak WSL RSS:** **`1,292,020 KB` (`1,261.74 MB` $\le$ `2,048 MB` cap — `786.3 MB` headroom)**.

### Pass-2 Independent External Hostile Mutation Probe Suite ([pass2_hostile_probes_results.json](outputs/wave18_20261216/referee_27_hunter_kappa/pass2_hostile_probes_results.json))
- **Updated WRs Re-Tested (`42` distinct invalid probes × `2` engines = `84` sequential fresh CLI runs):**
  - `WR #75` (`C_1d` LB): **`15/15` E1 & `15/15` E2 REJECTED** (`rc = 1`, `0` stderr), including Type-E arc gap (`p1d_13`), tight bathtub failure (`p1d_14` at `+10000`; note convex-flat auxiliary perturbations `+500..+5000` remain valid proof witnesses), and Mode-1 `K=1` dual attainment failure (`p1d_15`).
  - `WR #76` (`C_31b` UB): **`12/12` E1 & `12/12` E2 REJECTED** (`rc = 1`, `0` stderr).
  - `WR #78` (`C_88b` UB): **`15/15` E1 & `15/15` E2 REJECTED** (`rc = 1`, `0` stderr), including live Pass-1 PoC `s88_13_surgical_4zeta_le_1.json` AND new surgical `[BI17]` Lemma 5 boundary exploits `s88_14_surgical_eta_bi_ge_2_95.json` (`eta_bi == 2/95`) and `s88_15_surgical_eta_bi_neg.json` (`eta_bi == -2/85`).
- **Untouched `WR #77` (`C_1c` LB, Pass-1 verified on identical files):** **`12/12` E1 & `12/12` E2 REJECTED** (`rc = 1`, `0` stderr).
- **Combined External Hostile Rejection Total (All 4 WRs):** **`54 / 54` distinct attacks (`108 / 108` runs) — `100%` CLEANLY REJECTED (`rc = 1`, `0` stderr)!**

---

## 4. Clean-Room Engine 3 (E3) Summary (`4/4 PASS` — Zero Shared Code)
- **`WR #75` (`C_1d` LB — [e3_c1d_lb.py](outputs/wave18_20261216/referee_27_hunter_kappa/e3/e3_c1d_lb.py)):** **PASS** (decimal `10^24` scale, Gaussian-integer-proved 4-term Størmer $\pi$, rigorous sign-exact `Z2_max_hi`, 25 Tomar ellipses verified against live `willk30_tomar_header.json`, `124` Type-E / `1,024` sub-arcs, `155,520` active pairs; re-verified identical on Pass-2 cert).
- **`WR #76` (`C_31b` UB — [e3_c31b_ub.py](outputs/wave18_20261216/referee_27_hunter_kappa/e3/e3_c31b_ub.py)):** **PASS** (binary-reduced direct `log(1+u)` 90-term Taylor series, 160-term $\Delta$, `new_ub = 0.677442958690898627 < 6774429586908987/10^16`, 200 fresh xorshift32 Covering Lemma trials, `0` rejections).
- **`WR #77` (`C_1c` LB — [e3_c1c_lb.py](outputs/wave18_20261216/referee_27_hunter_kappa/e3/e3_c1c_lb.py)):** **PASS** (symbolic bivariate pairwise antiderivatives over all `121` piece pairs — ZERO Heaviside jumps, `35/35` exact 1D midpoint matches, Bernstein `h=0, g=1` splits).
- **`WR #78` (`C_88b` UB — [e3_c88b_ub.py](outputs/wave18_20261216/referee_27_hunter_kappa/e3/e3_c88b_ub.py)):** **PASS** (`25/25` Stadlmann `[Sta25]` Lemmas 18–22 checks against live arXiv HTML, Cramer vertex enumeration, Leibniz 4×4 determinants, Kuhn `n=2` exact match + Kuhn `n=4` bracket `[3.807235705929, 3.807235706103] < 3.807235707`).

---

## 5. Final Verdict

**FINAL VERDICT: `4 / 4 SOUND_VERIFIED`**

All 4 World Records (`WR #75` $C_{1d}$ LB, `WR #76` $C_{31b}$ UB, `WR #77` $C_{1c}$ LB, `WR #78` $C_{88b}$ UB) in [opencode_hunter_kappa/](outputs/wave18_20261216/opencode_hunter_kappa) are **cleared for promotion** (`78/78` across `66` distinct `teorth/optimizationproblems` constants).
