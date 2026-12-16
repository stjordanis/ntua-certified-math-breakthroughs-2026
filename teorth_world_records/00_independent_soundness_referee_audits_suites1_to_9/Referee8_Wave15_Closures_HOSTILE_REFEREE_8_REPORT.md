# Wave-16 Hostile Zero-Shared-Code Soundness Referee #8 Report

- **Audit Date (UTC):** 2026-12-14
- **Role:** Wave-16 Hostile Soundness Referee #8 (`AGENTS.md` `SEC-INV-01..03`, `MATH-INV-01..04`, `solver-independent-validation`)
- **Exclusive Output Root:** `outputs/wave16_20261214/soundness_referee_wave15_closures/`
- **Machine-Readable Receipt:** [referee8_receipt.json](outputs/wave16_20261214/soundness_referee_wave15_closures/referee8_receipt.json)
- **Strict Isolation Honored:** Zero shared code with `outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/`; zero edits to Memgraph, git commits, `papers/`, `[CONFIDENTIAL_PROPOSALS_EXCLUDED]/`, `outputs/proprietary-solver-engine/`, `outputs/wave15_20261214/`, or `outputs/wave13_20261213/`; zero compiled ELF binaries left on disk; zero `assert` statements across all `19` Python files in this audit tree.

---

## 1. Executive Verdict Summary

| Mission | Audited Target / Claim | Epistemic Tier (`MATH-INV-01`) | Clean-Room Independent Verification Result | Hostile Forged Negative Controls (`-O`) | Final Verdict |
|---|---|---|---|---|---|
| **Mission 1** | MIPLIB 2017 `open-v31` **`xmas10`** (`OPT = -497` Global Closure) | **Tier 2** — Certified Finite Instance Global Optimality | Raw MPS exact `Fraction` primal (`0/9,080` viols, `-497`) + induced simple path + verbatim `R3742` + 192-state truth-table B&B completeness (`0` gaps, `0` overlaps) + clean-room C++20 4-bit `--exact-full-comp` (`10/10` leaves bit-exact, worst `497963355/1000000 < 498`, `364.4s`, `python3`) | **`13 / 13` REJECTED** (`0` accepted under `python3 -O`, incl. live 4-bit DP replay forgery + `H=17` guard) | **`SOUND_VERIFIED`** |
| **Mission 1** | MIPLIB 2017 `open-v31` **`xmas10-2`** (`OPT = -497` Global Closure) | **Tier 2** — Certified Finite Instance Global Optimality | Raw MPS exact `Fraction` primal (`0/8,184` viols, `-497`) + induced simple path + verbatim `R3742` + identical `30x30` grid (`grid_sha256 = f2f8d93a...`) + clean-room C++20 4-bit `--sat-sentinel` (`10/10` leaves bit-exact, `100%` parity with `--exact-full-comp`, `326.3s`, `python3 -O`) | Covered by same raw-MPS/B&B/DP verifier (**`13 / 13` REJECTED** under `-O`) | **`SOUND_VERIFIED`** |
| **Mission 2** | Autoconvolution Constant **`C_{1a} >= 1403/1000 = 1.403`** | **Tier 2** — Certified Computational Theorem (Unconditional) | Exact 14D partition (`113` leaves, `vol = 8192`, `0/6,328` interior overlaps) + `4/4` real density feasibility controls + pure-Python `Fraction` (`std` `92.1s` & `-O` `87.7s`, `113/113` leaves, `10,198` exact rational `LDL^T` + `31,554` SOS Gram blocks, worst `-55727574047481958161 / 64e24 = -8.707433e-7`) + **Engine 2A:** 100-dps `mpmath.iv` `20/20` tightest `< 0` + **Engine 2B:** WolframScript 15.0 exact `Rational` `5/5` tightest bit-exact match | **`11 / 11` REJECTED** (`0` accepted under `python -O`, incl. equal-vol overlap, `1/10000` shrink, `1404/1000` target, negative duals, non-PSD `LDL^T`, `U_int` perturbation, $b_1 < 0$ escape) | **`SOUND_VERIFIED`** |
| **Mission 3** | Zenodo `v1.1` **`python -O` Hardening Pass** (Breaker H `5` + Breaker F `59a`/`16a`/`80a` `5`) | Verifier Hardening Infrastructure | **`10 / 10` scripts hardened** in `hardened_verifiers_v1_1/` (`54 -> 0` AST `assert` statements; all gates raise `RuntimeError`; `verify_21bc` early-break discontinuities removed); **`11 / 11` valid certs `PASS`** under `python -O` | **`11 / 11` external forged certs `REJECTED`** (`rc = 1`, `RuntimeError`, zero bogus receipts written under `python -O`) | **`HARDENED_VERIFIED`** |

---

## 2. Mission 1: Hostile Zero-Shared-Code Audit of `xmas10` & `xmas10-2` (`OPT = -497`) — `SOUND_VERIFIED`

### 2.1 Immutable Input SHA-256 Digest Manifest

| Artifact | Size (bytes) | SHA-256 |
|---|---:|---|
| [xmas10.mps.gz](outputs/wave13_20261213/miplib_open_closer/instances/xmas10.mps.gz) (compressed) | `226,412` | `145390d17984c22c426e82b45f63ede4e311f5f064a1e99c3222b9fee87ef414` |
| `xmas10.mps` (decompressed raw ASCII) | `1,677,997` | `84d3f349b4da1bce21265ebc5cc702d9d8f9e0fceae5ae6343ba3823ab171f00` |
| [xmas10_sol2_497.sol.gz](outputs/wave13_20261213/miplib_open_closer/certificates/xmas10_sol2_497.sol.gz) | `6,039` | `d460fb75d5ac0026ecb3f12ecc3d9583d47276a09f61393b5e5365a25c67d5aa` |
| [xmas10-2.mps.gz](outputs/wave13_20261213/miplib_open_closer/instances/xmas10-2.mps.gz) (compressed) | `190,983` | `6d47c225fcef5745db70fd0f6adbeafc6a0b23f6edbd253be895c16042e5ee45` |
| `xmas10-2.mps` (decompressed raw ASCII) | `1,387,291` | `30908caeca50a99f59d0b0216015ace8fed0771d823e8c6dd9347363e6064e12` |
| [xmas10-2_exact_497.sol.gz](outputs/wave13_20261213/miplib_open_closer/certificates/xmas10-2_exact_497.sol.gz) | `5,404` | `8546e09890047e305cb02bac7d22f1dc995a6d0bd021be9ac9ecc436ff238984` |
| [xmas10_and_xmas10_2_opt497_bb_cert.json](outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/xmas10_and_xmas10_2_opt497_bb_cert.json) | `74,729` | `85bc6c23c363682c0be30e804eaf77fab3b8673fa111d0cb545b15e30367c7fd` |

### 2.2 First-Principles Mathematical Reduction & Exact Primal Verification

Our clean-room pure-Python `fractions.Fraction` parser ([audit_xmas10_step1_mps_primal_bb.py](outputs/wave16_20261214/soundness_referee_wave15_closures/scripts/audit_xmas10_step1_mps_primal_bb.py), zero `assert`s, passed under both `python` and `python -O`) verified directly on BOTH raw `.mps.gz` files:

1. **Exact Model Anatomy (Both Instances):** Standard MPS sections `[NAME, ROWS, COLUMNS, RHS, BOUNDS, ENDATA]`, single `N` row `OBJ = -sum_{k=0}^{899} C_k`, `8,100` columns (`C0..C899` binary grid cells on $30\times 30$ with $k = 30r + c$; `C900..C8099` nonnegative flow variables), single `RHS1`, single `BND1`, zero `RANGES`. Both instances share the **exact identical** $30\times 30$ fixed-cell grid (`grid_sha256 = f2f8d93aaa548316c05ef17e6b8e4529cc3eced3a2a54c420a9dfb36ce49e4a3`: `143` fixed `0`, `49` fixed `1` including endpoints `(0,0)` and `(29,29)`, `708` free, `15` raw-crossable columns on seam `15/16`).
2. **Exact Induced Simple Path Proof:** Both MPS files contain all `898` degree-LB (`sum_{u in N(v)} x_u - 2 x_v >= 0`), `898` degree-UB (`sum_{u in N(v)} x_u + 2 x_v <= 4`), `2` endpoint degree-1 (`R4585`, `R6382`), `841` $2\times 2$-block (`sum <= 3`), `900` flow-capacity rows (forcing all 8 incident flows to `0` when `x_v = 0`), an exact `3,480`-edge 1-to-1 bijection pairing every non-zero-fixed outgoing flow with its orthogonal neighbor's incoming flow (`1,920` zero-fixed flows), and `898` flow-balance rows enforcing $\sum f_{\text{in}}(v) - \sum f_{\text{out}}(v) \ge 1$ whenever $x_v = 1$ for every $v \in \{1,\dots,898\}$ (big-$M$ form in `xmas10`, exact equality in `xmas10-2`). By the Handshaking Lemma, any feasible active subgraph $G[x]$ consists of one induced simple path from `(0,0)` to `(29,29)` plus zero or more 2-regular cycles $C \subseteq \{1,\dots,898\}$; summing flow balance over any such cycle $C$ yields $0 = \sum_{v \in C}(f_{\text{in}} - f_{\text{out}}) \ge |C| \ge 4$, a contradiction. Thus **every feasible integer solution of either raw MPS is a single chordless simple path from `(0,0)` to `(29,29)`**.
3. **Verbatim `R3742` Check:** Confirmed verbatim in **BOTH** raw MPS files: `E R3742: C314 + C429 + C492 == 2`, i.e., $x(10,14) + x(14,9) + x(16,12) = 2$.
4. **Exact Primal Verification (`std` and `-O`):**
   - `xmas10_sol2_497.sol.gz` vs `xmas10.mps.gz`: `EXACT_OBJ = -497`, `0` integrality violations, `0` bound violations, **`0 / 9,080` row violations** (`max_violation = 0`), directly confirmed as a single connected 497-cell induced simple path from `(0,0)` to `(29,29)`.
   - `xmas10-2_exact_497.sol.gz` vs `xmas10-2.mps.gz`: `EXACT_OBJ = -497`, `0` integrality violations, `0` bound violations, **`0 / 8,184` row violations** (`max_violation = 0`), directly confirmed as a single connected 497-cell induced simple path from `(0,0)` to `(29,29)`.

### 2.3 Exhaustive B&B Partition Completeness Proof

Over all `9` branching variables `[(10,14), (14,9), (15,5), (15,6), (15,7), (16,8), (16,12), (16,17), (16,20)]`:
- Every leaf's `branch_fixes` matches its exact root-to-leaf tree path (`0` hidden or illegal extra fixings; `0` contradictions with raw MPS fixed cells).
- Exhaustive Boolean truth-table enumeration over all $3 \times 2^6 = 192$ assignments satisfying raw MPS equality `R3742` confirmed **`0` uncovered states** and **`0` overlapping states** (`10` pairwise-disjoint leaves summing to `16+8+4+4+8+8+8+8+64+64 = 192`).

### 2.4 Clean-Room C++20 Overflow-Proof 4-Bit Broken-Profile DP Replay (`10/10` Leaves, Both Instances)

We wrote a 100% independent C++20 verifier from scratch ([cleanroom_xmas10_dp_referee8.cpp](outputs/wave16_20261214/soundness_referee_wave15_closures/scripts/cleanroom_xmas10_dp_referee8.cpp), SHA-256 `2b3807b7bc57100e...`, compiled `-std=c++20 -O3 -march=native -Wall -Wextra -Werror` with zero warnings to temporary `/tmp/referee8_xmas10_dp`, deleted after audit) driven by [verify_xmas10_cleanroom_referee8.py](outputs/wave16_20261214/soundness_referee_wave15_closures/scripts/verify_xmas10_cleanroom_referee8.py):
- **Overflow-Proof Encoding:** `uint64_t comp` packs 16 slots at **4 bits/slot** (`1..15` distinct component IDs, strictly above the theoretical $H=16$ broken-profile ceiling $\lceil 16/2\rceil + 1 = 9$, with hard `exit(99)` abort on any ID overflow and hard `exit(97)` on $H > 16$); `uint32_t deg` packs 2-bit in-strip degrees; `__int128` checked addition prevents score overflow.
- **9-Component Overflow Self-Test:** Built-in `--selftest-9comp` constructed an explicit valid $H=16$ induced forest achieving `9` simultaneous unsaturated components on the broken profile and passed bit-exact (`SELFTEST_9COMP_PASS expected=286 full_val=286 max_nc=9 states_nc_ge_9=1 sat_val=286`).
- **Seam Lagrangian Soundness:** Independently verified every multiplier nonnegativity condition (`al, be, g0..g4 >= 0`), raw-wall-only exit banning (strictly conservative), and exact integer derivation of `const_term_scaled` and strip weights for: `mu` (`bot_exit_0 - top_exit_1 = 0`), `al` (`bot_block_0 + x_bot <= 1`), `be` (`x_top + top_block_1 <= 1`), `g0` ($2\times 2 \le 3$), and `g1..g4` (the four RHS-2 seam exit-$2\times 2$ cuts). Notice our clean-room DP relaxes even `R3720..R3743` (except `R3742` via branching), making the certified upper bound even more conservative — yet it reproduces **every single strip value bit-for-bit**:

| # | Leaf Name | Recomputed `const` | Strip 0 `[0..15]` | Strip 1 `[16..29]` | Exact Total (`× 10⁻⁶`) | Parity (`xmas10` full-comp `std` vs `xmas10-2` sat-sentinel `-O`) | Margin `< 498` |
|---:|---|---:|---:|---:|---:|---|---:|
| 0 | `R3742_011_r16c8=0_r15c5=0` | `3,308,194` | `287,358,579` | `207,224,742` | `497,891,515` | Bit-exact match | `-0.108485` |
| 1 | `R3742_011_r16c8=0_r15c5=1_r16c20=0` | `22,949,113` | `268,353,708` | `206,473,252` | `497,776,073` | Bit-exact match | `-0.223927` |
| 2 | `R3742_011_r16c8=0_r15c5=1_r16c20=1` | `42,302,360` | `268,364,857` | `187,163,435` | `497,830,652` | Bit-exact match | `-0.169348` |
| 3 | `R3742_011_r16c8=1_r15c5=0_r16c17=0` | `21,621,283` | `288,548,464` | `187,650,033` | `497,819,780` | Bit-exact match | `-0.180220` |
| 4 | `R3742_011_r16c8=1_r15c5=0_r16c17=1_r15c6=0` | `42,895,220` | `287,081,881` | `167,531,566` | `497,508,667` | Bit-exact match | `-0.491333` |
| 5 | `R3742_011_r16c8=1_r15c5=0_r16c17=1_r15c6=1` | `62,508,699` | `267,939,701` | `167,496,973` | `497,945,373` | Bit-exact match | `-0.054627` |
| 6 | **`R3742_011_r16c8=1_r15c5=1_r15c7=0`** | `42,894,039` | `267,501,924` | `187,567,392` | **`497,963,355`** | **Bit-exact match** | **`-0.036645`** |
| 7 | `R3742_011_r16c8=1_r15c5=1_r15c7=1` | `63,215,519` | `247,422,698` | `187,092,622` | `497,730,839` | Bit-exact match | `-0.269161` |
| 8 | `R3742_101` | `2,942,878` | `286,432,388` | `207,513,762` | `496,889,028` | Bit-exact match | `-1.110972` |
| 9 | `R3742_110` | `2,922,566` | `268,926,558` | `226,103,536` | `497,952,660` | Bit-exact match | `-0.047340` |

- **Total Independent Replay Runtime:** `364.417s` on `xmas10.mps.gz` (`python3`, `--exact-full-comp`, 5 workers) and `326.309s` on `xmas10-2.mps.gz` (`python3 -O`, `--sat-sentinel`, 4 workers).
- **Integer Optimality Closure:** $\max_{\text{leaves}} \text{UB} = \frac{497{,}963{,}355}{1{,}000{,}000} < 498 \implies \max \sum x_k \le 497 \implies \min (-\sum x_k) \ge -497$, matching exact `0`-violation primals at `-497` on **BOTH** `xmas10` and `xmas10-2`.

### 2.5 Mission 1 Hostile Forged Negative Controls (`13 / 13` Rejected under `python3 -O`)

Executed via [canary_xmas10_referee8.py](outputs/wave16_20261214/soundness_referee_wave15_closures/scripts/canary_xmas10_referee8.py) (log: [xmas10_referee8_canaries_opt.json](outputs/wave16_20261214/soundness_referee_wave15_closures/logs/xmas10_referee8_canaries_opt.json)):

| # | Forged Attack | Mode | Outcome | Rejection Reason |
|---:|---|---|---|---|
| 1 | `NC1_drop_one_leaf_R3742_110` | `python3 -O` | **REJECTED (`rc=1`)** | `r3742_split must have 3 children, got 2` |
| 2 | `NC2_flip_branch_polarity` | `python3 -O` | **REJECTED (`rc=1`)** | `Leaf branch_fixes != tree path` |
| 3 | `NC3_weaken_R3742_sense_E_to_L` | `python3 -O` | **REJECTED (`rc=1`)** | `R3742 mismatch: L ...` |
| 4 | `NC4_illegal_extra_branch_fix` | `python3 -O` | **REJECTED (`rc=1`)** | `Leaf R3742_101 branch_fixes ... != tree path` |
| 5 | `NC5_negative_dual_al` | `python3 -O` | **REJECTED (`rc=1`)** | `al[0][6] = -1 < 0 violates inequality dual nonnegativity!` |
| 6 | `NC6_negative_dual_g3` | `python3 -O` | **REJECTED (`rc=1`)** | `g3[0][5] = -5 < 0 violates inequality dual nonnegativity!` |
| 7 | `NC7_forged_const_term_scaled` | `python3 -O` | **REJECTED (`rc=1`)** | `const_term_scaled mismatch: cert=42844039 vs recomputed=42894039` |
| 8 | `NC8_mutate_primal_variable` | `python3 -O` | **REJECTED (`rc=1`)** | `Row violations: 3 (max=39)` |
| 9 | `NC9_primal_non_binary_0_5` | `python3 -O` | **REJECTED (`rc=1`)** | `Integrality violations: 1` |
| 10 | `NC10_corrupt_mps_obj_coeff` | `python3 -O` | **REJECTED (`rc=1`)** | `OBJ is not exactly -sum(C0..C899)` |
| 11 | `NC11_swap_R3742_variable_sign` | `python3 -O` | **REJECTED (`rc=1`)** | `R3742 mismatch: E {'C314': 1, 'C429': 1, 'C492': -1} = 2` |
| 12 | `NC12_live_4bit_dp_perturbed_mu_breaks_498` | `python3 -O` | **REJECTED (`rc=1`)** | Live 4-bit DP replay: `498463353 >= 498000000!` |
| 13 | `NC13_dp_binary_H17_overflow_guard` | C++20 binary | **REJECTED (`rc=97`)** | `FATAL_INVALID_H: 17` |

---

## 3. Mission 2: Hostile Zero-Shared-Code Audit of $C_{1a} \ge 1403/1000 = 1.403$ — `SOUND_VERIFIED`

### 3.1 Immutable Certificate Hash & First-Principles Mathematical Reduction

- **Certificate:** [c1a_1403_super_certs.json.gz](outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/c1a_1403_super_certs.json.gz) (`22,672,273 B`, SHA-256 `d6596417fab1ef41bfa248bb35dda54b3b66dde22f9d71585ce17a9ed22ffd32`).
- **Canonical Reduction (`corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/1a.md`):**
  1. For any nonnegative $f \colon \mathbb{R} \to [0,\infty)$ with $0 < \int_{-1/4}^{1/4} f < \infty$, restricting to $\tilde{f} = f \mathbf{1}_{[-1/4, 1/4]}$ preserves $\int_{-1/4}^{1/4} f$ while monotonically non-increasing $(\tilde{f} * \tilde{f})(t) \le (f * f)(t)$ for all $t \in [-1/2, 1/2]$. Normalizing $\int_{-1/4}^{1/4} \tilde{f} = 1$ and reflecting $x \mapsto -x$ if necessary gives $\operatorname{supp}(\tilde{f}) \subseteq [-1/4, 1/4]$, $\operatorname{supp}(g) \subseteq [-1/2, 1/2]$ ($g = \tilde{f} * \tilde{f}$, zero periodic wrap-around on $\mathbb{T} = [-1/2, 1/2)$), and $b_1 = \int \sin(2\pi x)\tilde{f}(x)\,dx \ge 0$.
  2. Consequently, all Fourier moments $(a_1,\dots,a_6, b_1,\dots,b_8)$ of any density with $\|g\|_\infty \le \Omega = 1403/1000$ lie inside the canonical symmetry-reduced 14D hypercube $\mathcal{H}_0 = [-1, 1]^6 \times [0, 1] \times [-1, 1]^7$ of volume $2^{13} = 8192$, with $\hat{f}(k) = a_k - i b_k$, $\hat{g}(k) = \hat{f}(k)^2 = A_k - i B_k$ ($A_k = a_k^2 - b_k^2$, $B_k = 2a_k b_k$, $R_k = a_k^2 + b_k^2 = |\hat{g}(k)|$).
  3. **Audited SDP Relaxation Soundness:** Independently proved from scratch every block family across all 4 configs (`slab40`, `muzw44`, `super56`, `super60_a6`): Fejér–Riesz Toeplitz blocks $T_f \succeq 0$, $T_\nu \succeq 0$ ($\cos(2\pi x) \ge 0$ on $[-1/4, 1/4]$), $T_g \succeq 0$, $\Omega I - T_g \succeq 0$, covariance blocks $C_{ab} - W \succeq 0$, $C_g - W_{zw} \succeq 0$, complementary-density covariance $\frac{1}{2}\Omega(\Omega-1)I - (\Omega-1)C_g - W_{zw} \succeq 0$ (via probability density $\frac{\Omega - g}{\Omega - 1}$), unweighted & combined inner-$W_{zw}$/outer-Schur weighted Parseval LMIs, Putinar/McCormick RLT box lifts, and exact $6\times 6$ cubic consistency blocks `Cubic_M6_k` ($a_k R_k = a_k A_k + b_k B_k$, $b_k R_k = a_k B_k - b_k A_k$).
  4. **Positive Real-Density Feasibility Controls (`4 / 4` PASS):** Evaluated our clean-room SDP builder directly on the true exact moments of real densities (`uniform f = 2` on `[-1/4, 1/4]` at $\Omega = 2.001$ on `super60_a6`; asymmetric 2-step density $f = 1\cdot\mathbf{1}_{[-1/4,0)} + 3\cdot\mathbf{1}_{[0,1/4]}$ with $b_1 = 1/\pi > 0$ at $\Omega = 2.251$ across `super60_a6`, `super56`, `slab40`): all variable bounds (`min_bnd = 0`), all linear cuts (`min_cut >= 0`), and all PSD blocks (`min_eig >= -1.78e-15`) passed cleanly.

### 3.2 Clean-Room Pure-Python `Fraction` + Second-Engine Verification Matrix

| Engine / Mode | Scope | Partition Completeness | Exact Dual / PSD Verification | Worst Leaf / Slack | Runtime |
|---|---|---|---|---|---|
| **Engine 1 (`python` std)** [verify_c1a_cleanroom_referee8.py](outputs/wave16_20261214/soundness_referee_wave15_closures/scripts/verify_c1a_cleanroom_referee8.py) | All `113/113` leaves, `0` floats, `0` asserts | `113` leaves, `vol = 8192`, `0 / 6,328` interior overlaps | `113/113` PASS; `10,198` exact rational pivoted `LDL^T` (`L D L^T == P S P^T`) + `31,554` exact integer Gram SOS blocks | Leaf `82` (`super56`): `-55727574047481958161 / 64000000000000000000000000` (`-8.707433e-07`) | `92.076s` |
| **Engine 1 (`python -O`)** [verify_c1a_cleanroom_referee8.py](outputs/wave16_20261214/soundness_referee_wave15_closures/scripts/verify_c1a_cleanroom_referee8.py) | All `113/113` leaves, `0` floats, `0` asserts | `113` leaves, `vol = 8192`, `0 / 6,328` interior overlaps | `113/113` PASS (bitwise identical to `std`) | Leaf `82`: `-55727574047481958161 / 64000000000000000000000000` | `87.713s` |
| **Engine 2A (`mpmath.iv` 100-dps)** [verify_c1a_engine2_mpmath_iv100.py](outputs/wave16_20261214/soundness_referee_wave15_closures/scripts/verify_c1a_engine2_mpmath_iv100.py) | **`20 / 20` tightest leaves** (zero `Fraction` in dual eval) | Inherits exact cover | `20/20` strictly `iv_hi < 0` at 100-dps outward-rounded interval arithmetic | Leaf `82` `hi = -8.70743344491905577e-07`; Leaf `110` (`super60_a6`) `hi = -1.11220884253261920e-06` | `84s` (5 workers) |
| **Engine 2B (WolframScript 15.0 exact `Rational`)** [verify_c1a_engine2_mpmath_iv100.py](outputs/wave16_20261214/soundness_referee_wave15_closures/scripts/verify_c1a_engine2_mpmath_iv100.py) | **`5 / 5` tightest leaves** (`82, 110, 81, 104, 111`) | Inherits exact cover | `5/5` bit-for-bit exact `Rational` match vs Python + `640` exact `PositiveSemidefiniteMatrixQ` checks | Leaf `82`: `-55727574047481958161 / 64e24`; Leaf `110`: `-56945092737670104007 / 512e23` | `64.8s` |

### 3.3 Mission 2 Hostile Forged Negative Controls (`11 / 11` Rejected under `python -O`)

Executed via [canary_c1a_referee8.py](outputs/wave16_20261214/soundness_referee_wave15_closures/scripts/canary_c1a_referee8.py) (log: [c1a_1403_referee8_canaries.json](outputs/wave16_20261214/soundness_referee_wave15_closures/logs/c1a_1403_referee8_canaries.json)):

| # | Forged Attack | Mode | Outcome | Rejection Reason |
|---:|---|---|---|---|
| 1 | `NC1_drop_one_leaf` | `python -O` | **REJECTED (`rc=1`)** | `Expected 113 leaves, got 112` |
| 2 | `NC2_shrink_box_1e4` | `python -O` | **REJECTED (`rc=1`)** | `14D partition volume 5119744/625 != 8192!` |
| 3 | `NC3_duplicate_equal_vol_leaf_45_over_46` | `python -O` | **REJECTED (`rc=1`)** | `14D partition has 1 overlapping leaf pairs!` (despite exact `vol == 8192`) |
| 4 | `NC4a_raise_target_1404_cli` | `python -O` | **REJECTED (`rc=1`)** | `Expected target 1403/1000, got 351/250` |
| 5 | `NC4b_raise_target_1404_math` | `python -O` | **REJECTED (`rc=1`)** | Direct Farkas at `1404/1000` on Leaf `82`: `+7114116075394164314103 / 64e20 >= 0` |
| 6 | `NC5_negative_lam_l` | `python -O` | **REJECTED (`rc=1`)** | `Leaf 0 lam_l_nz[1]=-2 violates >= 0!` |
| 7 | `NC6_negative_lam_u` | `python -O` | **REJECTED (`rc=1`)** | `Leaf 0 lam_u_nz[0]=-9982 violates >= 0!` |
| 8 | `NC7_negative_mu` | `python -O` | **REJECTED (`rc=1`)** | `Leaf 0 mu_nz[0]=-18 violates >= 0!` |
| 9 | `NC8_break_psd_ldlt` | `python -O` | **REJECTED (`rc=1`)** | `Non-PSD matrix rejected by exact rational LDLT` |
| 10 | `NC9_perturb_U_int_leaf82` | `python -O` | **REJECTED (`rc=1`)** | Leaf `82` `+10^7` perturbation -> Farkas `+635513302457653960103 / 64e20 >= 0` |
| 11 | `NC10_b1_negative_domain_escape` | `python -O` | **REJECTED (`rc=1`)** | `Leaf 0 b_1 out of [0,1]: [-1/100,1]` |

---

## 4. Mission 3: Python `-O` Hardening Pass for Zenodo `v1.1` Verifiers — `HARDENED_VERIFIED`

All **10** Wave-15/Wave-13 Python verifier scripts containing `assert` gates (`5` Breaker H + `5` Breaker F for `59a`, `16a`, `80a`; **54** total `assert` statements) were cleanly hardened into `outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/` with **ZERO `assert`s** (verified by AST scan), explicit `_require(...)` raising `RuntimeError`, CLI `--cert`/`--out` flags (safe read-only defaults), and removal of early-break integrand discontinuities in `verify_21bc_engine1_flint_v1_1.py`. Every hardened verifier was live-tested under **`.venv/Scripts/python.exe -O`** via [test_hardened_v1_1_under_opt.py](outputs/wave16_20261214/soundness_referee_wave15_closures/scripts/test_hardened_v1_1_under_opt.py) (receipt: [mission3_hardened_v1_1_opt_matrix.json](outputs/wave16_20261214/soundness_referee_wave15_closures/logs/mission3_hardened_v1_1_opt_matrix.json)):

| # | Hardened `v1.1` Script | Asserts Removed | SHA-256 (prefix) | Valid Cert (`python -O`) | External Forged Cert (`python -O`) |
|---:|---|---:|---|---|---|
| 1a | [verify_21bc_engine1_flint_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_21bc_engine1_flint_v1_1.py) (`C_{21b}`) | `21 -> 0` | `985de052...` | **PASS** (`36.53s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `0.33s`, `y0=0` forged) |
| 1b | [verify_21bc_engine1_flint_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_21bc_engine1_flint_v1_1.py) (`C_{21c}`) | *(same file)* | `985de052...` | **PASS** (`112.57s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `0.28s`, `y0=0` forged) |
| 2 | [verify_24a_engine1_flint_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_24a_engine1_flint_v1_1.py) (`C_{24a}`) | `5 -> 0` | `0517eda2...` | **PASS** (`12.04s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `5.61s`, `C=6.8383`) |
| 3 | [verify_55a_engine1_flint_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_55a_engine1_flint_v1_1.py) (`C_{55a}`) | `9 -> 0` | `240c85d6...` | **PASS** (`28.61s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `2.89s`, `gamma - 2e-49`) |
| 4 | [verify_55a_engine2_mpmath_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_55a_engine2_mpmath_v1_1.py) (`C_{55a}`) | `5 -> 0` | `fc777ce2...` | **PASS** (`119.13s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `29.35s`, `gamma - 2e-49`) |
| 5 | [verify_6a_engine1_flint_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_6a_engine1_flint_v1_1.py) (`C_{6a}`) | `3 -> 0` | `908691fd...` | **PASS** (`1.29s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `0.24s`, `c_lb + 2e-50`) |
| 6 | [verify_59a_engine1_flint_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_59a_engine1_flint_v1_1.py) (`C_{59a}`) | `2 -> 0` | `249a6188...` | **PASS** (`0.46s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `0.34s`, `r_ub - 2e-64`) |
| 7 | [verify_59a_engine2_exact_int_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_59a_engine2_exact_int_v1_1.py) (`C_{59a}`) | `2 -> 0` | `06c43f00...` | **PASS** (`0.98s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `0.40s`, `r_ub - 2e-64`) |
| 8 | [verify_16a_engine1_flint_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_16a_engine1_flint_v1_1.py) (`C_{16a}`) | `3 -> 0` | `813452cd...` | **PASS** (`8.14s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `0.27s`, `LB + 2e-52`) |
| 9 | [verify_16a_engine2_mpmath_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_16a_engine2_mpmath_v1_1.py) (`C_{16a}`) | `2 -> 0` | `ed6f4ad5...` | **PASS** (`49.09s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `0.55s`, `LB + 2e-52`) |
| 10 | [verify_80a_engine1_flint_v1_1.py](outputs/wave16_20261214/soundness_referee_wave15_closures/hardened_verifiers_v1_1/verify_80a_engine1_flint_v1_1.py) (`C_{80a}`) | `2 -> 0` | `3a1faaee...` | **PASS** (`29.27s`, `4/4` internal NCs) | **REJECTED** (`rc=1`, `5.58s`, `q_bracket + 1e-53`) |

---

## 5. Hygiene, Security & Cleanup Receipt

- **AST Audit:** All `19` `.py` files under `outputs/wave16_20261214/soundness_referee_wave15_closures/` audited via `ast.parse`: **`0` `assert` statements**, **`0` `SEC-INV-01..03` / `PLAN-INV-02` violations** (`0` `eval`/`exec`/`compile`/`pickle`/`shell=True`/`neo4j`).
- **Binary Hygiene:** Temporary compiled binary `/tmp/referee8_xmas10_dp` deleted; **`0` ELF binaries** exist anywhere under `outputs/wave16_20261214/soundness_referee_wave15_closures/`.
- **Process & Isolation Cleanup:** Verified `0` running background tasks, `0` WSL orphan processes, and `0` modifications outside `outputs/wave16_20261214/soundness_referee_wave15_closures/`.
