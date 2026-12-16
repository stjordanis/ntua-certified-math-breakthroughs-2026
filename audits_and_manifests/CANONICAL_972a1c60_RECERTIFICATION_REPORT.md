# Canonical `JordanSolver` (`972a1c60`) Re-Certification Report: 4 Flagged Math-Repo Conic/SDP Benchmark Claims

> **Date:** `2026-12-15`  
> **Canonical Solver Under Test:** `[REDACTED_LOCAL_PATH]` (read-only), branch `claude/phase0-snapshot`, commit **`972a1c606e6316decdb164ed1794a01386fc661e`** (merge of hardened `claude/conic-fork` `126f24eb` `Q(sqrt2)` exact $LDL^\top$ & `aebffa5b` canonical statuses)  
> **Trigger:** Post-landing re-verification of the 4 math-repo benchmark/showcase items flagged in [msg_01_from_claude.md]([REDACTED_PRIVATE_URI]), [reply_01_from_gemini.md]([REDACTED_PRIVATE_URI]), [msg_02_from_claude.md]([REDACTED_PRIVATE_URI]), and [msg_06_from_claude.md]([REDACTED_PRIVATE_URI])  
> **Epistemic Standard:** `MATH-INV-01` (4-Tier Proof & Witness Classification Standard) & `solver-independent-validation`  
> **Repository Isolation:** `[REDACTED_LOCAL_PATH]` (`src/`, `test/` clean) and `[REDACTED_PRIVATE_PATH]` remained **100% read-only** (zero edits, zero reads of `[REDACTED_PRIVATE_PATH]`, `[REDACTED_PRIVATE_PATH]`, or `[REDACTED_PRIVATE_PATH]`).

---

## 1. Environment, Execution Protocol & Source Integrity Hashes

All executions ran on the main PC inside WSL2 pinned to a single physical core with single-threaded Julia and BLAS, loading **only** the standalone canonical `src/*.jl` conic/SDP files (without loading or precompiling the full `proprietary-solver-core` package):

- **Host CPU:** Intel Core i9-9880H @ 2.30 GHz (pinned via `nice -n 10 taskset -c 11`)
- **Julia Runtime:** `/usr/local/bin/julia` **`1.12.7`** (`--startup-file=no --threads=1`, `BLAS.set_num_threads(1)`)
- **Command Pattern:**
  ```bash
  CRS_CONIC_HSD_NT=1 CRS_CONIC_EXACT_CERT=1 CRS_CHORDAL_V2=1 CRS_CONIC_MIP_OA=1 \
  nice -n 10 taskset -c 11 /usr/bin/time -f 'MAX_RSS_KB=%M WALL_SEC=%e' \
  julia --startup-file=no --threads=1 <script.jl>
  ```
- **Peak RSS & Wall Time per Script:**
  - Item 1 (`recert_01_k5_d8.jl`): `1,239,028 KB` (`1.24 GB`, peak during 70×70 `BigInt` $LDL^\top$), `134.41 s`
  - Item 2 (`recert_02_chordal.jl`): `678,952 KB` (`0.68 GB`), `48.47 s`
  - Item 3a (`recert_03_certify_true.jl`): `863,520 KB` (`0.86 GB`), `151.16 s`
  - Item 3b (`recert_03b_bv_polish_and_q2.jl`): `792,940 KB` (`0.79 GB`), `97.89 s`
  - Item 4 (`recert_04_thelema_pilot1.jl`): `625,576 KB` (`0.63 GB`), `72.68 s`
- **SHA-256 Source Pinning (Verified Bit-Identical Before & After All Runs on `972a1c606e6316decdb164ed1794a01386fc661e`):**

| File (`proprietary-solver-workspace/src/`) | SHA-256 (Pre-Run == Post-Run) |
|---|---|
| `sparse_chol.jl` | `a94292df6e1f1502e17e8c77ad576dd62f9d1a432e059724f1fc1a28bafe14af` |
| `sdp_chordal.jl` | `88cb1f568d70bc5e8eb42285674428e842c1dac5f559e644dc335e09aa7287f4` |
| `chordal_sdp_engine.jl` | `6615888f5bdb5d2403a61be0f9b02875faa3c0b85f449a1c38c90dbd37ed2cb3` |
| `sdp.jl` | `85b659502eac8a3c7a409bafbcec224c7b418c334c7c4b4049871ca0bccf879a` |
| `sdp_exact_certificate.jl` | `61294bc4ff2424405d626d3656b8139ed78ee68e6d541a921e05007a5e2c68b0` |
| `conic_hsd.jl` | `16f9debd4dc65152c90acfaca960508822f39e8400a615c9bd5fed271a77dc4a` |
| `conic_exact_cert.jl` | `1eefea35cb7dc50a67aa4426535a544cbe93cecb09020483c2aece51fca8c6a6` |
| `conic_highprec_polish.jl` | `127e48fd8fa51a5c58087de47110b524f237c07180ba996129573bbdc7016329` |
| `conic_pdlp.jl` | `585e12f1fc78370ce5a5b6d4c1db24c477d3ef9ecbf7816206127f298f210895` |
| `conic_mip_oa.jl` | `650f12fa849367bb99221c0275115d95c2b13e2172f22fe4e510554f9ac7a9d6` |

---

## 2. Executive Summary Table (All 4 Flagged Items)

| # | Flagged Math-Repo Item & Source | Prior Fork Claim (`9aca6e3`) | Canonical `972a1c60` Re-Verified Result | Independent Exact Reference / Enumeration | Verdict & `MATH-INV-01` Tier |
|---|---|---|---|---|---|
| **1** | **Native `BV K(5) d=8` benchmark tag**<br>[bench_mosek_copt_parity.jl](outputs/proprietary-solver-engine/bench/bench_mosek_copt_parity.jl#L1107-L1142), Wave-11/12 Reports, Paper 8/9 | `K(5) <= 45.5883 -> 45` tagged `28/28 STRICT PD` via lossy `round_bits=28` (`EC-3`), no equality/Chebyshev residual check (`EC-7`) | `HSD_NEAR_OPTIMAL` (`pobj=44.588326`, `dobj=44.588832`, `rp=5.01e-6`, `6.46 s`); `certify=true` $\to$ **`:HOLD` (`:TIME_LIMIT` at 30.1 s)**; unrounded `certify_psd_matrix_exact` $\to$ **`28/28 :CERTIFIED_PD`** (`15.02 s`, `min_piv=1.122e-7`) | Full Paper-2 exact `Rational{BigInt}` `proprietary_sdp_exact_verify` + exact $L^1$ shifted-Chebyshev contraction (`den=10^10`, `N_prior=46`): `28/28` PD, $\varepsilon_2 = 2.200\times 10^{-7}$, $\varepsilon_3 = 3.407\times 10^{-5}$ $\implies$ **`N_cert = 45.65578801 < 46 => K(5) <= 45`** | **`REVISED_BOUND` + `ERRATUM_REQUIRED`**<br>Underlying native bound **Tier 2 CONFIRMED** (`45.6558 < 46`); old `round_bits=28` tag & `certify=true` need erratum (`0` wrong claims on `972a1c60`) |
| **2** | **Chordal SDP two-sided intervals (`CRS_CHORDAL_V2=1`)**<br>[ab_sqd_and_chordal.json](outputs/wave12_20261213/jordansolver_v64_sparse_schur/ab_sqd_and_chordal.json), Wave-12 Report, Paper 8/9, DAIDALOS `v2.1`, Proposals `v2.2` | `CERTIFIED_CHORDAL_INTERVAL` in `10–31 ms` on `bw=2` banded SDPs (`n=40, 60, 100`) without factoring an $n\times n$ matrix (`EC-2`/`EC-5`) | `certify_chordal_sdp_exact(certify_primal=true)` downgrades **all 3** to **`:CERTIFIED_CHORDAL_DUAL_LB`** (`:PRIMAL_EQUALITY_NOT_EXACT`, `upper=nothing`, `7.2–61.8 ms`); `solve_sdp_chordal_hsd(certify=true)` certifies true two-sided **`:CERTIFIED_INTERVAL`** (`0.286–2.461 s`); `0` false intervals across `theta(C5)` & all canaries | Closed-form exact rational optima: `5369/64 = 83.890625` (`n=40`), `503/4 = 125.75` (`n=60`), `13389/64 = 209.203125` (`n=100`); all Agler LBs strictly $\le \text{opt}$ (gap `3.8e-8..9.6e-8`); all `solve_sdp_chordal_hsd` intervals bracket exact opt | **`ERRATUM_REQUIRED` / `REVISED_BOUND`**<br>Agler dual LB **Tier 2 CONFIRMED** (`7–62 ms`); `"10–31 ms two-sided Agler interval"` **RETRACTED/NARROWED** |
| **3** | **`certify=true` benchmark tags & high-prec `exact_cert_verified`**<br>[bench_mosek_copt_parity.jl](outputs/proprietary-solver-engine/bench/bench_mosek_copt_parity.jl), [bench_copt9_parity.jl](outputs/proprietary-solver-engine/bench/bench_copt9_parity.jl), Wave-11/12/13 Reports, Paper 8/9 | `100%` `"exact cert = TRUE / PASS"` across all multi-block Suites 1–5 + `All8Cones` (`EC-4`) + 4 High-Prec polish cases | **12/12 multi-block** (`C1a`, `Erdos36`, `C59a`, `Monomial_K5_D14`, `Mixed_Portfolio`) $\to$ **`:HOLD` (`:DUAL_CONE_VIOLATION_NO_ANCHOR`)**; **`All8Cones`** $\to$ **`:HOLD` (`:NONSYMMETRIC_CONE_PRESENT`)**; **Lovász `C7xC7`, `H50`** $\to$ **`:CERTIFIED_DUAL_LB`** (svec) & **`:CERTIFIED_INTERVAL`** (orig matrix); **`Q(sqrt2)` singular dual (`126f24eb`)** $\to$ **`:CERTIFIED_DUAL_LB`** (`0//1`); **4/4 High-Prec polish** $\to$ **`exact_cert_verified = true (:VERIFIED)`** | Exact Lovász values (`11.0069156990`, `15.0`) bracketed; exact `Q(sqrt2)` singular `svec=[1,1,0.5]` certified `0//1` & `svec=[1-1e-12,1,0.5]` held; perturbed `y+1e-3` held; High-Prec certified on unrounded returned points (`rp=1e-16..1e-31`) | **`HOLD_FAIL_CLOSED` + `ERRATUM_REQUIRED`** (multi-block & `All8Cones` tags retracted to Tier 3 numerical); **`CONFIRMED`** (Tier 2 on Lovász, `Q(sqrt2)` singular duals, & 4/4 High-Prec polish) |
| **4** | **THELEMA Pilot 1 `MISDP` (`4` budgets × `{E-Opt, A-Opt}` + `\$500` neg. ctrl)**<br>[pilot1_cro_misdp.jl](outputs/wave16_20261214/thelema_jordansolver_pilot/pilot1_cro_misdp.jl), [THELEMA_JORDANSOLVER_PILOT_REPORT.md](outputs/wave16_20261214/thelema_jordansolver_pilot/THELEMA_JORDANSOLVER_PILOT_REPORT.md) | `8/8 MIP_OPTIMAL` via `:oa_branch_and_cut`, `+5.42%..+15.43%` E-opt gain over greedy; `\$500` `MIP_INFEASIBLE` (lacked exhaustive enumeration) | **`:oa_branch_and_cut`:** **`8/8 MIP_OPTIMAL`** (`0.96–6.90 s`) + `\$500` `MIP_INFEASIBLE`; **`:conic_bb`:** **`8/8 MIP_OPTIMAL`** (`0.062–0.817 s`, `5×–15×` faster!) + `\$500` `MIP_INFEASIBLE`; `16/16` sound (`LB <= true_opt <= UB`) & bit-exact `(x, y)` match (`res.exact_verified=false` under zero-tol rational equality check) | **Complete exhaustive enumeration of all $17^5 = 1,419,857$ coupling-valid states** (100% of $2^{25}$ binaries, `2.395 s`), verified in exact `Rational{BigInt}` (both 4-decimal & binary64, max diff `1.73e-17`): **`8/8` BIT-EXACT GLOBAL OPTIMA MATCH** + `0` feasible states at `\$500` | **`CONFIRMED`**<br>**Tier 2 Certified Exact Global Optimality** over explicit extracted CRO/RDKit model (minor note: zero-tol `res.exact_verified=false`; optimality certified via enumeration + `proprietary_sdp_exact_verify`) |

> [!IMPORTANT]
> **Published World Records & Formal Proofs Remain 100% Unaffected:** As already audited in [reply_01_from_gemini.md]([REDACTED_PRIVATE_URI]), **ZERO** `teorth/optimizationproblems` world records (`34/34` + `C_1a >= 1.403`), **ZERO** Paper 2 Bachoc–Vallentin theorems, **ZERO** MIPLIB 2017 closures, and **ZERO** Lean 4 modules depended on these four fork benchmark tags. Every erratum below applies strictly to solver-capability benchmark tables and showcase prose in Wave-11/12/13 reports, Paper 8, Paper 9 `v1.2`, DAIDALOS `v2.1`, and Proposals `v2.2`.

---

## 3. Detailed Item-by-Item Verification Evidence

### Item 1: Native `BV K(5) d=8` (plus `K(3) d=4` & `K(5) d=6`) on Canonical `972a1c60`

**Source Checked:** [bench_mosek_copt_parity.jl](outputs/proprietary-solver-engine/bench/bench_mosek_copt_parity.jl#L878-L1143) (`build_bv_3pt_model`, `run_suite4`) against Paper 2's exact verification logic in [verify_bv_cleanroom_sdpexact.jl](outputs/wave9_20261212/discrete_sdp_frontier/verify_bv_cleanroom_sdpexact.jl#L501-L674).

| Instance (`dim, d, D_u, eps`) | `solve_conic_hsd` (`972a1c60`) | Primal / Dual Obj (`rp / rd / rg`) | `certify=true` (`CleanRoomConicExact`) | Unrounded `certify_psd_matrix_exact(M_shift)` | Independent Paper-2 Exact Primal Proof (`den = 10^10`) |
|---|---|---|---|---|---|
| **`K(3) d=4`** (`m=52, n=645, 22 blks, max=13`) | `HSD_NEAR_OPTIMAL`, `34` it, `0.145 s` | `12.1375903552` / `12.1375903651` (`1.48e-8 / 3.51e-13 / 8.19e-10`) | **`:CERTIFIED_DUAL_LB`** (`verified=true`, `svec_offdiag=true`, `exact_dual=12.1375903651`, `0.112 s`) | **`22/22 :CERTIFIED_PD`** (`min_piv=1.002e-8`, `0.017 s`) | `22/22` PD, $\varepsilon_2 = 1.841\times 10^{-9}$, $\varepsilon_3 = 7.955\times 10^{-8}$, **`N_cert = 13.13760280 => K(3) <= 13`** |
| **`K(5) d=6`** (`m=117, n=4010, 26 blks, max=34`) | `HSD_NEAR_OPTIMAL`, `40` it, `0.763 s` | `45.2742176879` / `45.2742182038` (`2.27e-8 / 7.44e-14 / 1.14e-8`) | **`:CERTIFIED_DUAL_LB`** (`verified=true`, `svec_offdiag=true`, `exact_dual=45.2742182038`, `4.579 s`) | **`26/26 :CERTIFIED_PD`** (`min_piv=1.011e-8`, `0.744 s`) | `26/26` PD, $\varepsilon_2 = 2.364\times 10^{-9}$, $\varepsilon_3 = 2.681\times 10^{-7}$, **`N_cert = 46.27477282 => K(5) <= 46`** |
| **`K(5) d=8`** (`m=223, n=17289, 28 blks, max=70`) | `HSD_NEAR_OPTIMAL`, `44` it, `6.464 s` | `44.5883259661` / `44.5888318502` (`5.01e-6 / 1.08e-11 / 1.13e-5`) | **`:HOLD`** (`verified=false`, `reason=:TIME_LIMIT`, `exact_dual_obj=nothing`, `30.123 s`) | **`28/28 :CERTIFIED_PD`** (`min_piv=1.122e-7`, `15.017 s`) | `28/28` PD, $\varepsilon_2 = 2.200\times 10^{-7}$, $\varepsilon_3 = 3.407\times 10^{-5}$, **`N_cert = 45.65578801 < 46 => K(5) <= 45`** |

**Critical Mathematical & Epistemic Observations:**
1. **Why the old `bench_mosek_copt_parity.jl:1118` tag was unsound (`EC-3` + `EC-7`):** Calling `certify_psd_matrix_exact(M_shift; round_bits=28)` on `n=70` certified a 28-bit rounded matrix and never bounded equality residuals. Even on `972a1c60`, `certify=true` inside `solve_conic_hsd` checks a **dual lower bound** on the svec SDP (not a primal upper bound on $K(5)$) and honestly fails closed to `:HOLD (:TIME_LIMIT)` at `30.123 s`.
2. **Why the native zero-MOSEK `K(5) <= 45` bound genuinely holds (`REVISED_BOUND`):** On `972a1c60`, hardened unrounded `certify_psd_matrix_exact` (ignoring `round_bits`) certifies all **`28/28`** shifted Float64 blocks (`max_dim = 70`) as `:CERTIFIED_PD` in `15.02 s`. Passing the exact `10`-decimal rationalization of `972a1c60`'s native primal solution through Paper 2's full exact `Rational{BigInt}` `proprietary_sdp_exact_verify` + exact `L*D*L' == M` reconstruction (`7.66 s`) + exact shifted-Chebyshev $L^1$ residual contraction (`4.59 s`, using the certified Delsarte prior $N_{\text{prior}} = 46$) yields:
   $$K(5) \le 1 + \frac{(45.58832607 - 1) + 45 \cdot 44 \cdot (3.407\times 10^{-5})}{1 - 2.200\times 10^{-7}} = 45.65578801 < 46 \implies K(5) \le 45.$$
   Thus `JordanSolver 972a1c60` **does** natively produce a Tier-2 certifiable zero-MOSEK `K(5) <= 45` witness, **provided** the benchmark script replaces line 1118's `exact PD` tag with the full exact Chebyshev contraction step (erratum required on the benchmark tag).

---

### Item 2: Chordal Two-Sided Intervals (`CRS_CHORDAL_V2=1`) & Adversarial Canaries

**Sources Checked:** [ab_sqd_and_chordal.json](outputs/wave12_20261213/jordansolver_v64_sparse_schur/ab_sqd_and_chordal.json), Wave-12 [REPORT.md](outputs/wave12_20261213/jordansolver_v64_sparse_schur/REPORT.md#L84-L92), `test_conic_hsd_nt.jl` Tests 15 & 16(d), and Claude's `EC-2` `theta(C5)` & `Z=0.5I` counterexamples.

For the Wave-12 `bw=2` banded SDPs ($C_{ii} = 2 + \tfrac{i\bmod 4}{8}$, $C_{i,i+1} = \tfrac{1}{4}$, $C_{i,i+2} = -\tfrac{1}{8}$; $X_{ii} = 1$, $X_{i,i+1} = \tfrac{1}{8}$, $X_{i,i+2} = -\tfrac{1}{16}$ for $i \in 1{:}3{:}(n-2)$), the exact closed-form rational optimum is achieved on the rank-deficient PSD boundary $X_{i,i+2} = 1$ for unconstrained pairs:
- $n=40$ ($m=92$): $\frac{5369}{64} = 83.890625$
- $n=60$ ($m=139$): $\frac{503}{4} = 125.75$
- $n=100$ ($m=232$): $\frac{13389}{64} = 209.203125$
- Test 16(d) $n=30$ ($m=59$, no $i+2$ rows): $\frac{967}{16} = 60.4375$

| Case | Exact Opt | `solve_sdp_chordal_hsd(certify=true)` (`proprietary_sdp_exact_verify`) | `certify_chordal_sdp_exact(certify_primal=true)` (Agler Chordal) | Soundness Check |
|---|---:|---|---|---|
| **Banded `n=40`** (`38` cliques, `max=3`) | `83.890625` | **`:CERTIFIED_INTERVAL`** `[83.8906249988, 83.8906250002]` (`0.286 s`) | **`:CERTIFIED_CHORDAL_DUAL_LB`** (`:PRIMAL_EQUALITY_NOT_EXACT`), `lb = 83.890624961592`, `ub = Inf` (`7.2 ms`) | **SOUND** (`opt - lb = 3.84e-8 >= 0`) |
| **Banded `n=60`** (`58` cliques, `max=3`) | `125.75` | **`:CERTIFIED_INTERVAL`** `[125.7499999983, 125.7500000004]` (`0.378 s`) | **`:CERTIFIED_CHORDAL_DUAL_LB`** (`:PRIMAL_EQUALITY_NOT_EXACT`), `lb = 125.749999942395`, `ub = Inf` (`14.6 ms`) | **SOUND** (`opt - lb = 5.76e-8 >= 0`) |
| **Banded `n=100`** (`98` cliques, `max=3`) | `209.203125` | **`:CERTIFIED_INTERVAL`** `[209.2031249971, 209.2031250006]` (`2.461 s`) | **`:CERTIFIED_CHORDAL_DUAL_LB`** (`:PRIMAL_EQUALITY_NOT_EXACT`), `lb = 209.203124904007`, `ub = Inf` (`61.8 ms`) | **SOUND** (`opt - lb = 9.60e-8 >= 0`) |
| **Test 16(d) `n=30`** (dyadic) | `60.4375` | — | **`:CERTIFIED_CHORDAL_DUAL_LB`** (`:PRIMAL_EQUALITY_NOT_EXACT`), `lb = 60.437499971413`, `ub = Inf` | **SOUND** (`lb <= 60.4375`) |
| **Test 15 `n=30`** (non-dyadic) | `62.2226453891` | **`:CERTIFIED_INTERVAL`** | **`:CERTIFIED_CHORDAL_DUAL_LB`** (`:PRIMAL_EQUALITY_NOT_EXACT`), `lb = 62.222644843452`, `ub = Inf` | **SOUND** |
| **Canary: `theta(C5)` honest `X`** *(EC-2)* | `-2.2360679774998` | — | **`:CERTIFIED_CHORDAL_DUAL_LB`** (`:PRIMAL_EQUALITY_NOT_EXACT`), `lb = -2.2360679775566`, `ub = Inf` | **SOUND** (old fork gave inverted interval!) |
| **Canary: `theta(C5)` `X = I`** *(EC-2)* | `-2.2360679774998` | — | **`:CERTIFIED_CHORDAL_DUAL_LB`** (`:PRIMAL_EQUALITY_NOT_EXACT`), `lb = -2.2360679775566`, `ub = nothing` | **SOUND** (old fork gave `ub = -5 < lb`!) |
| **Canary: `n=30` `Z = 0.5*I`** *(EC-2)* | `60.4375` | — | **`:CERTIFIED_CHORDAL_DUAL_LB`** (`:PRIMAL_EQUALITY_NOT_EXACT`), `lb = 60.437499971413`, `ub = nothing` | **SOUND** (old fork gave `ub = 32.8125 < lb`!) |
| **Canary: `SUPPORT_MISMATCH`** | — | — | **`:HOLD`** (`:SUPPORT_MISMATCH`), `lower = nothing` | **SOUND** |
| **Canary: `PRIMAL_INVALID_RIP`** | `60.4375` | — | **`:CERTIFIED_CHORDAL_DUAL_LB`** (`:PRIMAL_INVALID_RIP`), `lb = 60.4374999714`, `ub = nothing` | **SOUND** |
| **Canary: `CLIQUE_DUAL_NOT_PSD`** | — | — | **`:HOLD`** (`:CLIQUE_DUAL_NOT_PSD`), `lower = nothing` | **SOUND** |

**Erratum Required:** All references in Wave-12 [REPORT.md](outputs/wave12_20261213/jordansolver_v64_sparse_schur/REPORT.md), Paper 8, Paper 9, DAIDALOS `v2.1`, and Proposals `v2.2` claiming `"10–31 ms exact two-sided CERTIFIED_CHORDAL_INTERVAL without factoring an n×n rational matrix"` MUST be revised to **`CERTIFIED_CHORDAL_DUAL_LB` (Agler exact dual lower bound only, `7–62 ms`)**, noting that exact two-sided intervals on these `n=40..100` models come from `solve_sdp_chordal_hsd(certify=true)` via full-matrix `proprietary_sdp_exact_verify` (`0.29–2.46 s`).

---

### Item 3: `certify=true` Benchmark Tags, `126f24eb` `Q(sqrt2)` Exact $LDL^\top$, & High-Precision Polish

**Sources Checked:** Every `certify=true` problem in [bench_mosek_copt_parity.jl](outputs/proprietary-solver-engine/bench/bench_mosek_copt_parity.jl) (Suites 1–5) and [bench_copt9_parity.jl](outputs/proprietary-solver-engine/bench/bench_copt9_parity.jl) (`All8Cones` + Suite 2 High-Precision Polish), plus explicit singular off-diagonal PSD dual controls.

#### 3A. `solve_conic_hsd(..., certify=true)` Benchmark Table on Canonical `972a1c60`

| Benchmark | Prior Fork Tag | `972a1c60` HSD Status | Primal / Dual Obj | `cert.status` | `cert.verified` | `cert.reason` (`svec_offdiag`) | `cert.exact_dual_obj` (`cert_t`) |
|---|---|---|---|---|:---:|---|---|
| `C1a_idx38_AutoDecomp` | `VERIFIED` | `HSD_OPTIMAL` (35 it) | `+0.9993984329` / `+0.9993984345` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`0.171 s`) |
| `C1a_idx38_NativeMixed` | `VERIFIED` | `HSD_NEAR_OPTIMAL` (42 it) | `+0.9993984352` / `+0.9993984345` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`0.161 s`) |
| `Erdos36_Outer_m24` | `2/2 PASS` | `HSD_OPTIMAL` (17 it) | `+0.4753183781` / `+0.4753183767` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`0.105 s`) |
| `Erdos36_Inner_m24` | `2/2 PASS` | `HSD_OPTIMAL` (19 it) | `+0.3806922987` / `+0.3806922979` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`0.178 s`) |
| `Erdos36_Outer_m48` | `2/2 PASS` | `HSD_OPTIMAL` (24 it) | `+0.4756250101` / `+0.4756250098` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`1.649 s`) |
| `Erdos36_Inner_m48` | `2/2 PASS` | `HSD_OPTIMAL` (23 it) | `+0.3806162569` / `+0.3806162557` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`1.642 s`) |
| `Erdos36_Inner_m60` | `2/2 PASS` | `HSD_OPTIMAL` (24 it) | `+0.3806119656` / `+0.3806119655` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`3.648 s`) |
| `C59a_N5_SQD` (`mode=6`) | `19/19 PASS` | `HSD_OPTIMAL` (19 it) | `+0.9953254612` / `+0.9953254608` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`2.196 s`) |
| `C59a_N6_SQD` (`mode=6`) | `26/26 PASS` | `HSD_OPTIMAL` (21 it) | `+0.9984767448` / `+0.9984767448` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`3.378 s`) |
| `C59a_N7_SQD` (`mode=6`) | `34/34 PASS` | `HSD_OPTIMAL` (24 it) | `+0.9995117918` / `+0.9995117918` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`4.923 s`) |
| `Monomial_K5_D14` | `PASS` | `HSD_NEAR_OPTIMAL` (18 it) | `+45.3375725303` / `+45.3375725329` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`0.008 s`) |
| `Mixed_Portfolio_QCQP` | `PASS` | `HSD_OPTIMAL` (15 it) | `-0.1081703279` / `-0.1081703279` | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` (`false`) | `nothing` (`0.006 s`) |
| `All8Cones_COPT9` | `cert=true` | `HSD_OPTIMAL` (14 it) | `+3.1539553041` / `+3.1539552874` | **`:HOLD`** | `false` | `:NONSYMMETRIC_CONE_PRESENT` (`false`) | `nothing` (`0.000 s`) |
| **`Lovasz_C7xC7` (`svec`)** | `ExactInt` | `HSD_OPTIMAL` (9 it) | `-11.0069156985` / `-11.0069156991` | **`:CERTIFIED_DUAL_LB`** | **`true`** | `:EXACT_DUAL_LOWER_BOUND` (`true`) | **`-11.0069156991`** (`13.23 s`) |
| **`Lovasz_C7xC7` (`origMat`)** | `ExactInt` | `HSD_OPTIMAL` (9 it) | `-11.0069156985` / `-11.0069156991` | **`:CERTIFIED_INTERVAL`** | **`true`** | `:EXACT_PRIMAL_DUAL` (`false`) | **`[-11.0069156991, -11.0069156983]`** (`1.20 s`) |
| **`Lovasz_H50` (`svec`)** | `ExactInt` | `HSD_OPTIMAL` (8 it) | `-15.0000000071` / `-15.0000000051` | **`:CERTIFIED_DUAL_LB`** | **`true`** | `:EXACT_DUAL_LOWER_BOUND` (`true`) | **`-15.0000000060`** (`13.59 s`) |
| **`Lovasz_H50` (`origMat`)** | `ExactInt` | `HSD_OPTIMAL` (8 it) | `-15.0000000071` / `-15.0000000051` | **`:CERTIFIED_INTERVAL`** | **`true`** | `:EXACT_PRIMAL_DUAL` (`false`) | **`[-15.0000000055, -14.9999999999]`** (`0.58 s`) |

#### 3B. `126f24eb` `Q(sqrt2)` Exact $LDL^\top$ Singular Off-Diagonal PSD Dual & EC-4 Controls

| Control Case | `cert.status` | `cert.verified` | `cert.reason` | `cert.exact_dual_obj` | Verdict |
|---|---|:---:|---|---|---|
| **Exact singular off-diag `svec=[1, 1, 0.5]`, `y=[0]` (NO identity anchor)** — $\det(M_{\sqrt{2}})=0$ exact; indefinite for every rational $r < \sqrt{2}$ | **`:CERTIFIED_DUAL_LB`** | **`true`** | `:EXACT_DUAL_LOWER_BOUND` | **`0//1`** | **PASS** (`126f24eb` $\mathbb{Q}(\sqrt{2})$ exact $LDL^\top$ verified!) |
| **Barely indefinite off-diag `svec=[1-1e-12, 1, 0.5]` (NO anchor)** | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` | `nothing` | **PASS** (honest fail-closed!) |
| **Singular off-diag `2x2` (`S=[1 1; 1 1]`) & `3x3` (`rank 2`) with `tr(X)=1` anchor** | **`:CERTIFIED_DUAL_LB`** | **`true`** | `:EXACT_DUAL_LOWER_BOUND` | `<= 0` (`-1.29e-12` / `-1//2^39`) | **PASS** (sound anchor repair) |
| **Indefinite `y=[+1e-12]` with `tr(X)=1` anchor** | **`:CERTIFIED_DUAL_LB`** | **`true`** | `:EXACT_DUAL_LOWER_BOUND` | `-1.000e-12 <= 0` | **PASS** (anchor shifts `y` downward to feasible valid LB!) |
| **EC-4 Perturbed dual `y[1]+1e-3` on `Monomial_K5_D14`** | **`:HOLD`** | `false` | `:DUAL_CONE_VIOLATION_NO_ANCHOR` | `nothing` | **PASS** (`0` false passes!) |

#### 3C. High-Precision Polish `exact_cert_verified` on Canonical `972a1c60` (Clean-Room Cyclic Jacobi + Exact Returned-Point Verification)

| Benchmark (`bench_copt9_parity.jl` Suite 2) | `972a1c60` Polish Status | Final Residuals (`rp / rd / rg`) | `exact_cert_verified` | `exact_cert_reason` | Time (`polish` / `cert`) |
|---|---|---|:---:|---|---:|
| **`C97a_LP` (`BF192`)** | `HIGHPREC_OPTIMAL` | `5.28e-31 / 1.01e-30 / 4.00e-30` | **`true`** | `:VERIFIED` | `3.423 s` |
| **`Monomial_K5_D14` (`BF192`)** | `HIGHPREC_OPTIMAL` | `7.32e-29 / 1.05e-31 / 2.85e-32` | **`true`** | `:VERIFIED` | `0.592 s` |
| **`Monomial_K5_D18` (`BF256`)** | `HIGHPREC_OPTIMAL` | `1.24e-31 / 7.95e-35 / 5.28e-35` | **`true`** | `:VERIFIED` | `1.699 s` |
| **`BV K(5) d=6` (`DD106`, `K_ub=46.274224572345`)** | `HIGHPREC_NEAR_OPTIMAL` (`10` it) | `1.60e-16 / 5.25e-22 / 1.17e-16` | **`true`** | `:VERIFIED` | `5.117 s` / `21.784 s` |

**Erratum Required for Item 3:** Retract the `"exact cert = TRUE / PASS"` column entries in Wave-11/12/13 benchmark tables (and Paper 8 / Paper 9 `v1.2` / Proposals `v2.2` summaries of those benchmark tables) for the 12 multi-block `bench_mosek_copt_parity.jl` benchmarks and `All8Cones` (`bench_copt9_parity.jl`), updating them to **`:HOLD` (`:DUAL_CONE_VIOLATION_NO_ANCHOR` / `:NONSYMMETRIC_CONE_PRESENT`)**. Retain `Lovasz_C7xC7`, `Lovasz_H50`, and all 4 High-Precision Polish `exact_cert_verified = true` rows as **CONFIRMED**.

---

### Item 4: THELEMA Pilot 1 `MISDP` — Exact Exhaustive Enumeration vs Canonical `972a1c60`

**Sources Checked:** [pilot1_cro_misdp.jl](outputs/wave16_20261214/thelema_jordansolver_pilot/pilot1_cro_misdp.jl), [pilot1_cro_misdp_results.json](outputs/wave16_20261214/thelema_jordansolver_pilot/pilot1_cro_misdp_results.json), [pilot1_candidates.tsv](outputs/wave16_20261214/thelema_jordansolver_pilot/pilot1_candidates.tsv), and [pilot1_packages.tsv](outputs/wave16_20261214/thelema_jordansolver_pilot/pilot1_packages.tsv) (`[REDACTED_PRIVATE_PATH]` strictly untouched).

#### 4A. Complete Exhaustive Enumeration Proof (All $17^5 = 1,419,857$ Coupling-Valid States)

Every binary vector $(x, y) \in \{0,1\}^{20} \times \{0,1\}^5$ satisfying $x_{i,k} \le y_i$ belongs to $\{1,\dots,17\}^5$ (1 state with $y_i=0, x_{i,\cdot}=0$ plus $2^4=16$ states with $y_i=1$). Exhaustively evaluating all $1,419,857$ valid states in `2.395 s` and certifying all candidates within $10^{-3}$ of optimal in exact `Rational{BigInt}` (`proprietary_sdp_exact_verify` bisection for E-optimal, exact rational Gauss–Jordan inversion for A-optimal, checking both exact 4-decimal `F_mats_q` and binary64 `Rat.(F_mats_f)` — max difference `1.73e-17`, zero change to any optimal slate) yields:

| Budget (`\$` USD) | Feasible Slates | Design | Exact Global Optimum (`Rational{BigInt}`) | Exact Optimal Spend | Prior Wave-16 Claim Match? | Canonical `972a1c60` `:oa_branch_and_cut` | Canonical `972a1c60` `:conic_bb` |
|---:|---:|---|---:|---:|:---:|---|---|
| **\$32,500** | `345,871` | **E-Opt** | $\lambda_{\min} = 6.494746401$ | `\$31,825` | **BIT-EXACT MATCH** (`+5.42%` vs greedy) | `MIP_OPTIMAL`, `LB=-6.49474644`, `UB=-6.49474640` (`1,147` nd, `11` cuts, `1.180 s`) | `MIP_OPTIMAL`, `LB=-6.49477395`, `UB=-6.49474640` (`261` nd, `0.400 s`) |
| **\$32,500** | `345,871` | **A-Opt** | $\operatorname{Tr}(\mathcal{I}^{-1}) = 0.514696906131$ | `\$31,272` | **BIT-EXACT MATCH** (`+0.00%`) | `MIP_OPTIMAL`, `LB=+0.51469680`, `UB=+0.51469691` (`341` nd, `27` cuts, `1.680 s`) | `MIP_OPTIMAL`, `LB=+0.51469690`, `UB=+0.51469691` (`35` nd, `0.193 s`) |
| **\$35,000** | `502,307` | **E-Opt** | $\lambda_{\min} = 6.861290816$ | `\$34,105` | **BIT-EXACT MATCH** (`+5.85%` vs greedy) | `MIP_OPTIMAL`, `LB=-6.86129087`, `UB=-6.86129082` (`2,656` nd, `13` cuts, `2.604 s`) | `MIP_OPTIMAL`, `LB=-6.86129087`, `UB=-6.86129082` (`374` nd, `0.498 s`) |
| **\$35,000** | `502,307` | **A-Opt** | $\operatorname{Tr}(\mathcal{I}^{-1}) = 0.481230511032$ | `\$34,105` | **BIT-EXACT MATCH** (`+0.00%`) | `MIP_OPTIMAL`, `LB=+0.48123046`, `UB=+0.48123051` (`211` nd, `27` cuts, `0.962 s`) | `MIP_OPTIMAL`, `LB=+0.48123051`, `UB=+0.48123051` (`11` nd, `0.062 s`) |
| **\$38,000** | `703,479` | **E-Opt** | $\lambda_{\min} = 7.530650577$ | `\$37,390` | **BIT-EXACT MATCH** (`+15.43%` vs greedy) | `MIP_OPTIMAL`, `LB=-7.53065062`, `UB=-7.53065058` (`4,875` nd, `22` cuts, `4.966 s`) | `MIP_OPTIMAL`, `LB=-7.53065060`, `UB=-7.53065058` (`291` nd, `0.427 s`) |
| **\$38,000** | `703,479` | **A-Opt** | $\operatorname{Tr}(\mathcal{I}^{-1}) = 0.458780035417$ | `\$37,390` | **BIT-EXACT MATCH** (`+1.01%`) | `MIP_OPTIMAL`, `LB=+0.45878002`, `UB=+0.45878004` (`1,355` nd, `41` cuts, `6.895 s`) | `MIP_OPTIMAL`, `LB=+0.45878003`, `UB=+0.45878004` (`115` nd, `0.578 s`) |
| **\$41,000** | `906,399` | **E-Opt** | $\lambda_{\min} = 8.158473033$ | `\$39,057` | **BIT-EXACT MATCH** (`+14.07%` vs greedy) | `MIP_OPTIMAL`, `LB=-8.15848804`, `UB=-8.15847303` (`3,087` nd, `17` cuts, `2.954 s`) | `MIP_OPTIMAL`, `LB=-8.15847304`, `UB=-8.15847303` (`197` nd, `0.311 s`) |
| **\$41,000** | `906,399` | **A-Opt** | $\operatorname{Tr}(\mathcal{I}^{-1}) = 0.432077138659$ | `\$40,640` | **BIT-EXACT MATCH** (`+2.27%`) | `MIP_OPTIMAL`, `LB=+0.43207504`, `UB=+0.43207714` (`1,018` nd, `36` cuts, `5.065 s`) | `MIP_OPTIMAL`, `LB=+0.43207714`, `UB=+0.43207714` (`165` nd, `0.817 s`) |
| **\$500** *(Neg. Ctrl)* | `0` | `>= 1` assay | Infeasible | — | **EXACT MATCH** | `MIP_INFEASIBLE` (`0` nd, `0.0012 s`) | `MIP_INFEASIBLE` (`1` nd, `0.0008 s`) |

**Key Findings on Item 4:**
1. **100% Global Optimality Confirmed (`8/8` + Neg. Ctrl):** Every single published THELEMA Pilot 1 `MISDP` optimal slate (`4` E-optimal + `4` A-optimal) is now **independently proven globally optimal** over all $2^{25}$ binary vectors (matching Pilot 2's exhaustive-enumeration verification bar!). At `\$41,000` E-optimal, the only tied optimum has identical $x$ and adds unused synthesis $y_3=1$ at higher cost `\$40,407`; both `:oa_branch_and_cut` and `:conic_bb` return the cheaper `\$39,057` optimum.
2. **Hardened `972a1c60` Soundness & Speed:** Both `:oa_branch_and_cut` (`8/8`) and `:conic_bb` (`8/8`) closed every single instance to `MIP_OPTIMAL` with `0` bound violations (`LB <= true_opt <= UB` on `16/16` solves), and `:conic_bb` was **`5×–15×` faster** than `:oa_branch_and_cut` (`0.062–0.817 s` vs `0.962–6.895 s`).
3. **Internal Flag Note:** Under `972a1c60`'s zero-tolerance `verify_mic_solution_exact`, `res.exact_verified` is `false` on interior-point continuous variables (`~1e-9` equality residual); Tier-2 certification comes from the independent exact `Rational{BigInt}` `proprietary_sdp_exact_verify` + Python `fractions.Fraction` + complete $17^5$ exhaustive enumeration above.

---

## 4. Concise Errata Action List for Outward Papers & Proposals

1. **Item 1 (`K(5) d=8` native benchmark tag — Paper 8, Paper 9 `v1.3`, Wave-11/12 Reports, Proposals):** Replace `"28/28 exact PD (round_bits=28) => K(5) <= 45"` with the unrounded Paper-2 exact Chebyshev-contracted native certificate **`N_cert = 45.65578801 < 46 => K(5) <= 45`** (`28/28` unrounded `proprietary_sdp_exact_verify` strict PD, $\varepsilon_2 = 2.200\times 10^{-7}$, $\varepsilon_3 = 3.407\times 10^{-5}$), and note that `solve_conic_hsd(..., certify=true)` returns `:HOLD (:TIME_LIMIT)` at 30 s.
2. **Item 2 (Chordal intervals — Paper 8, Paper 9 `v1.3`, Wave-12 Report, DAIDALOS `v2.1`, Proposals `v2.2`):** Narrow `"10–31 ms exact two-sided CERTIFIED_CHORDAL_INTERVAL"` to **`7–62 ms exact Agler dual lower bound (CERTIFIED_CHORDAL_DUAL_LB)`**, crediting true two-sided `:CERTIFIED_INTERVAL` on `n=40..100` to `solve_sdp_chordal_hsd(certify=true)` (`0.29–2.46 s`).
3. **Item 3 (`certify=true` benchmark tags — Paper 8, Paper 9 `v1.3`, Wave-11/12/13 Reports, Proposals `v2.2`):** Retract `"exact cert = TRUE / PASS"` on the 12 multi-block benchmark-table rows (`C_1a`, `Erdos36`, `C_59a`, `Monomial_K5_D14`, `Mixed_Portfolio_QCQP`) and `All8Cones` (all honestly `:HOLD` on `972a1c60`). Keep Lovász `C7xC7`, `H50`, and all 4 High-Precision Polish `exact_cert_verified = true` rows (`C97a_LP`, `Monomial_K5_D14/D18`, `BV K(5) d=6`) as confirmed.
4. **Item 4 (THELEMA Pilot 1 `MISDP` — Paper 9 `v1.3`, Wave-16 Pilot Report, Proposals `v2.2`):** **NO retraction needed** — upgrade Pilot 1's verification note from *"unverified `conic_mip_oa`"* to **"`8/8` independently verified bit-exact against exhaustive $17^5 = 1,419,857$ enumeration + `16/16` `MIP_OPTIMAL` on canonical `JordanSolver 972a1c60` (`:oa_branch_and_cut` and `:conic_bb`)"**.
