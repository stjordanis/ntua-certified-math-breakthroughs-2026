# Wave-15 Closure Report: MIPLIB `xmas10` & `xmas10-2` Global Optimality (`OPT = -497`) and $C_{1a} \ge 1.403$ World Record

**Author:** Stylianos Iordanis (National Technical University of Athens, NTUA)  
**Date:** 2026-12-14  
**Machine-Readable Receipt:** [wave15_closer_receipt.json](outputs/wave15_20261214/xmas10_and_c1a_closer/wave15_closer_receipt.json)

> [!IMPORTANT]
> **Executive Summary:** Both Wave-15 surgical targets achieved **100% zero-float / zero-trust certified closure**:
> 1. **MIPLIB 2017 `open-v31` instances `xmas10` and `xmas10-2` CLOSED to exact global optimality `OPT = -497`** via a 10-leaf exact rational Branch-and-Bound dual certificate ([xmas10_and_xmas10_2_opt497_bb_cert.json](outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/xmas10_and_xmas10_2_opt497_bb_cert.json), `worst_leaf = 497,963,355 / 1,000,000 < 498`) solved and independently re-verified bit-exact from raw `.mps.gz` files using overflow-proof **4-bit component-packed $H=16$ broken-profile DP** (zero legacy 3-bit code).
> 2. **Autoconvolution constant $C_{1a}$ (Erdős #528 / `teorth 1a`) pushed from `1.402` to `561/400 = 1.4025` and then to a new all-time certified world record $C_{1a} \ge 1403/1000 = 1.403$** ([c1a_1403_super_certs.json.gz](outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/c1a_1403_super_certs.json.gz)), unsplit across all `113` 14D leaves (`exact_vol = 8192`, `0` overlaps), quadruple-verified across **4 independent engines** (Python `fractions.Fraction`, `mpmath.iv` 80-dps, Julia 1.12.7 `CleanRoomSDPExact` `Rational{BigInt}`, WolframScript 15.0 60-dps).
> 3. **Adversarial Forgery Resistance:** **`0 / 46` forged runs accepted** across all three suites (`0/20` on `xmas10`, `0/14` on $C_{1a} \ge 1.403$, `0/12` on $C_{1a} \ge 1.4025$) under both `python3` and `python3 -O` (with `0` `assert` statements in all verifiers).

---

## 1. Attack 1: MIPLIB 2017 `open-v31` `xmas10` & `xmas10-2` Global Optimality Closure (`OPT = -497`)

**Epistemic Classification (`MATH-INV-01`):** **Tier 2 — Certified Finite Instance Global Optimality** (exact rational primal witness feasibility + exact integer/rational 10-leaf B&B Lagrangian dual proof verified directly from immutable raw `.mps.gz` files under overflow-proof 4-bit broken-profile DP).

### 1.1 Historical Progression vs. Wave-15 Closure

| Benchmark / Stage | `xmas10` Dual UB (`max_cells`) | `xmas10-2` Dual UB (`max_cells`) | Primal LB | Gap / Status |
|---|---|---|---|---|
| **COPT 10h baseline** (`miplib2017 open-v31`) | `539.0` (`LB = -539`) | Open (`UB = -497`) | `497` (`-497`) | `8.45%` open |
| **Wave-13 Root 2-Half DP** (4-bit re-verified by Soundness Referee) | `498,318,329 / 10^6` (`498.318329`) | `498,219,278 / 10^6` (`498.219278`) | `497` (`-497`) | `0.2193` above `< 498` |
| **Wave-15 10-Leaf Exact 4-Bit Seam B&B** | **`497,963,355 / 10^6` (`497.963355`)** | **`497,963,355 / 10^6` (`497.963355`)** | **`497` (`-497`)** | **CLOSED: `floor(497.963355) = 497` -> `OPT = -497`** |

### 1.2 Overflow-Proof 4-Bit Broken-Profile DP Hardening

Following the Soundness Referee (`045a0010`) alert proving that legacy 3-bit component packing (`0..7`) overflows at 9 simultaneous components on height $H=16$ broken profiles:
- All legacy 3-bit binaries and source files were purged from this workspace.
- Solving used [xmas10_half16_oracle_4bit.cpp](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/xmas10_half16_oracle_4bit.cpp) (`16 * 4 = 64` bit packing, explicit abort on component count $\ge 15$, raw-wall-only exit banning).
- Independent zero-trust verification replayed every leaf directly against the Soundness Referee's hardened textbook 4-bit verifier [xmas10_half16_replay_hardened_v1_1.cpp](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/xmas10_half16_replay_hardened_v1_1.cpp) (`sha256=bc1bfd5e2648310e4154eec4a41f64b3848bc35b23dadf476ecc46fa2fc78356`) via [verify_xmas10_bb_w15.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/verify_xmas10_bb_w15.py) (`0` `assert`s).

### 1.3 Complete 10-Leaf Exact B&B Proof Tree (`scale = 1,000,000`)

The tree roots on raw MPS equality `R3742` (`x(10,14) + x(14,9) + x(16,12) == 2`, proven verbatim present in both `xmas10.mps.gz` and `xmas10-2.mps.gz`), partitioning all feasible solutions into 3 disjoint subtrees (`101`, `110`, `011`), with two-sided seam branching inside `R3742_011`:

| # | Leaf ID | Depth | Top Strip (`[0..15]`) | Bot Strip (`[16..29]`) | Exact Total (`× 10⁻⁶`) | Float UB | Margin `< 498` |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | `R3742_011_r16c8=0_r15c5=0` | 3 | `287,358,579` | `207,224,742` | `497,891,515` | `497.891515` | `-0.108485` |
| 2 | `R3742_011_r16c8=0_r15c5=1_r16c20=0` | 4 | `268,353,708` | `206,473,252` | `497,776,073` | `497.776073` | `-0.223927` |
| 3 | `R3742_011_r16c8=0_r15c5=1_r16c20=1` | 4 | `268,364,857` | `187,163,435` | `497,830,652` | `497.830652` | `-0.169348` |
| 4 | `R3742_011_r16c8=1_r15c5=0_r16c17=0` | 4 | `288,548,464` | `187,650,033` | `497,819,780` | `497.819780` | `-0.180220` |
| 5 | `R3742_011_r16c8=1_r15c5=0_r16c17=1_r15c6=0` | 5 | `287,081,881` | `167,531,566` | `497,508,667` | `497.508667` | `-0.491333` |
| 6 | `R3742_011_r16c8=1_r15c5=0_r16c17=1_r15c6=1` | 5 | `267,939,701` | `167,496,973` | `497,945,373` | `497.945373` | `-0.054627` |
| 7 | **`R3742_011_r16c8=1_r15c5=1_r15c7=0`** | 4 | `267,501,924` | `187,567,392` | **`497,963,355`** | **`497.963355`** | **`-0.036645`** *(worst)* |
| 8 | `R3742_011_r16c8=1_r15c5=1_r15c7=1` | 4 | `247,422,698` | `187,092,622` | `497,730,839` | `497.730839` | `-0.269161` |
| 9 | `R3742_101` | 1 | `286,432,388` | `207,513,762` | `496,889,028` | `496.889028` | `-1.110972` |
| 10 | `R3742_110` | 1 | `268,926,558` | `226,103,536` | `497,952,660` | `497.952660` | `-0.047340` |

### 1.4 Verification & Canary Matrix (Attack 1)

| Check | Target | Host / Mode | Outcome | Timing / Log |
|---|---|---|---|---|
| **Primal Exact Fraction** (`mps_verify_exact.py`) | `xmas10.mps.gz` + `xmas10_sol2_497.sol.gz` | WSL `python3` | `EXACT_FEASIBLE_ZERO_VIOLATION`, `OBJ = -497` (`0` viols) | Instant |
| **Primal Exact Fraction** (`mps_verify_exact.py`) | `xmas10-2.mps.gz` + `xmas10-2_exact_497.sol.gz` | WSL `python3 -O` | `EXACT_FEASIBLE_ZERO_VIOLATION`, `OBJ = -497` (`0` viols) | Instant |
| **Dual 4-Bit Zero-Trust Replay** (`verify_xmas10_bb_w15.py`) | `xmas10.mps.gz` (`10/10` leaves) | WSL `python3` std (5 workers) | **PASS** (`497963355/1000000` -> `OPT >= -497`) | `3326.89s` ([log](outputs/wave15_20261214/xmas10_and_c1a_closer/logs/xmas10_wsl_std_4bit_verified.log)) |
| **Dual 4-Bit Zero-Trust Replay** (`verify_xmas10_bb_w15.py`) | `xmas10-2.mps.gz` (`10/10` leaves) | `secondary-workstation` `python3 -O` (4 workers) | **PASS** (`497963355/1000000` -> `OPT >= -497`) | `3122.75s` ([log](outputs/wave15_20261214/xmas10_and_c1a_closer/logs/xmas10_2_workstation2_opt_4bit_verified.log)) |
| **Adversarial Forgery Canaries** ([canary_xmas10_bb_w15.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/canary_xmas10_bb_w15.py)) | 10 mutations × `{std, -O}` incl. live 4-bit DP replay forgery | WSL `python3` & `python3 -O` | **`0 / 20` forged runs accepted** | `2572s` ([log](outputs/wave15_20261214/xmas10_and_c1a_closer/logs/xmas10_bb_canary_20runs.log)) |

---

## 2. Attack 2: $C_{1a}$ Autoconvolution Lower-Bound World Records (`1.402` → `1.4025` → `1.403`)

**Epistemic Classification (`MATH-INV-01`):** **Tier 2 — Certified Computational Theorem** (unconditional exact rational 14D hypercube partition of volume `8192` with `0` pairwise overlaps + exact rational Farkas negativity + exact rational SOS/LDL^T + outward-rounded 80-dps interval cross-check).

### 2.1 Breakthrough Design & Unsplit 113-Leaf Closure

Building on Swarm Beta's observation that higher $a$-moment lifting (`R_lift_a = 6`) strengthens the 14D `SuperMuzwSDP` relaxation, [solve_c1a_upgrade_w15.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/solve_c1a_upgrade_w15.py) applied a clean cascade (`super56` → `super60_a6` with `N_f=N_g=60, M_uzw=30, d_wpars=10, L_outer=44, R_lift_a=6, use_full_u_block=False`) across the exact Wave-9 113-leaf partition:
- **`C_{1a} >= 561/400 = 1.4025`:** Closed **unsplit** (`113` leaves = `82` Wave-9 reused + `27` `super56` + `4` `super60_a6`) in `261.52s` ([c1a_14025_super_certs.json.gz](outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/c1a_14025_super_certs.json.gz)).
- **`C_{1a} >= 1403/1000 = 1.403` (NEW ALL-TIME SOTA):** Closed **unsplit** (`113` leaves = `77` Wave-9 reused + `28` `super56` + `8` `super60_a6`, `0` `use_full_u_block`, `0` splits) in `571.23s` ([c1a_1403_super_certs.json.gz](outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/c1a_1403_super_certs.json.gz)). Because `use_full_u_block=False` sufficed for every leaf (including Leaf `104` at `-1.112e-06`), the certificate remains **100% schema-compatible with unmodified Wave-9 `exact_fraction_sdp.py`** while [exact_fraction_sdp_w15.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/exact_fraction_sdp_w15.py) also provides parity-tested `use_full_u_block=True` support (`2.22e-16` parity) for future `1.404+` pushes.

### 2.2 Quadruple-Engine Independent Zero-Float Verification Matrix

| Milestone | Verifier Engine | Precision / Method | Result | Worst Margin / Pivot | Timing / Receipt |
|---|---|---|---|---|---|
| **`1.4025` (`561/400`)** | Python [verify_c1a_w15_zero_float.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/verify_c1a_w15_zero_float.py) (`python3 -O`, `secondary-workstation`) | Exact `fractions.Fraction`, `0` asserts | **PASS** (`113/113`, `vol=8192`, `0` overlaps) | `-1.035729e-06` (leaf `107`) | `117.87s` ([json](outputs/wave15_20261214/xmas10_and_c1a_closer/logs/c1a_14025_workstation2_opt_verified.json)) |
| **`1.4025` (`561/400`)** | Julia 1.12.7 [verify_c1a_w15_jordansolver.jl](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/verify_c1a_w15_jordansolver.jl) | `CleanRoomSDPExact` `Rational{BigInt}` LDL^T | **PASS** (`113/113`, `226` blocks, `31,306` SOS) | `min_piv = 1.001e-9` | `17.573s` ([json](outputs/wave15_20261214/xmas10_and_c1a_closer/logs/c1a_14025_jordansolver_verified.json)) |
| **`1.4025` (`561/400`)** | WolframScript 15.0 [verify_c1a_w15_wolfram15.wl](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/verify_c1a_w15_wolfram15.wl) | 60-dps Cholesky + exact 14D cover | **PASS** (`113/113`, `226` blocks) | Strict PD | `12.0s` ([json](outputs/wave15_20261214/xmas10_and_c1a_closer/logs/c1a_14025_wolfram15_verified.json)) |
| **`1.4025` (`561/400`)** | Canaries [canary_c1a_w15.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/canary_c1a_w15.py) (`secondary-workstation`) | 6 mutations × `{std, -O}` + 2 clean | **`0 / 12` forged accepted** (`2/2` clean) | — | — |
| **`1.403` (`1403/1000`)** | Python [verify_c1a_w15_zero_float.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/verify_c1a_w15_zero_float.py) (`python3` std + `-O`, WSL) | Exact `fractions.Fraction` + `AE_1319` controls | **PASS** (`113/113`, `vol=8192`, `0` overlaps, `4/4` `AE_1319`) | `-55727574047481958161 / 64e24` (`-8.707433e-07`, leaf `82`) | `234.33s` ([json](outputs/wave15_20261214/xmas10_and_c1a_closer/logs/c1a_1403_py_std_verified.json)) |
| **`1.403` (`1403/1000`)** | Python `mpmath.iv` [verify_c1a_w15_mpmath_iv.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/verify_c1a_w15_mpmath_iv.py) | 80-dps outward-rounded interval arithmetic | **PASS** (`10/10` tightest leaves strictly `sup < 0`) | `iv_hi = -8.707433e-07` | `166.13s` ([json](outputs/wave15_20261214/xmas10_and_c1a_closer/logs/c1a_1403_mpmath_iv80_verified.json)) |
| **`1.403` (`1403/1000`)** | Julia 1.12.7 [verify_c1a_w15_jordansolver.jl](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/verify_c1a_w15_jordansolver.jl) | `CleanRoomSDPExact` `Rational{BigInt}` LDL^T | **PASS** (`113/113`, `226` blocks, `31,554` SOS) | `min_piv = 1.001e-9` | `10.919s` ([json](outputs/wave15_20261214/xmas10_and_c1a_closer/logs/c1a_1403_jordansolver_verified.json)) |
| **`1.403` (`1403/1000`)** | WolframScript 15.0 [verify_c1a_w15_wolfram15.wl](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/verify_c1a_w15_wolfram15.wl) | 60-dps Cholesky + exact 14D cover | **PASS** (`113/113`, `226` blocks) | Strict PD | `12.39s` ([json](outputs/wave15_20261214/xmas10_and_c1a_closer/logs/c1a_1403_wolfram15_verified.json)) |
| **`1.403` (`1403/1000`)** | Canaries [canary_c1a_1403_w15.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/canary_c1a_1403_w15.py) (WSL) | 7 mutations × `{std, -O}` + 2 full 113-leaf clean | **`0 / 14` forged accepted** (`2/2` clean) | — | — |

---

## 3. Cryptographic SHA-256 Artifact Inventory & Hygiene Audit

| Artifact | Size (bytes) | SHA-256 |
|---|---:|---|
| [xmas10_and_xmas10_2_opt497_bb_cert.json](outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/xmas10_and_xmas10_2_opt497_bb_cert.json) | `74,729` | `85bc6c23c363682c0be30e804eaf77fab3b8673fa111d0cb545b15e30367c7fd` |
| [c1a_14025_super_certs.json.gz](outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/c1a_14025_super_certs.json.gz) | `22,109,283` | `0e9e99a6a43e0325f026fb152f8bfb3df585ffbca04950eba25ef841cc286753` |
| [c1a_1403_super_certs.json.gz](outputs/wave15_20261214/xmas10_and_c1a_closer/certificates/c1a_1403_super_certs.json.gz) | `22,672,273` | `d6596417fab1ef41bfa248bb35dda54b3b66dde22f9d71585ce17a9ed22ffd32` |
| [xmas10_half16_replay_hardened_v1_1.cpp](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/xmas10_half16_replay_hardened_v1_1.cpp) | `8,157` | `bc1bfd5e2648310e4154eec4a41f64b3848bc35b23dadf476ecc46fa2fc78356` |
| [xmas10_half16_oracle_4bit.cpp](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/xmas10_half16_oracle_4bit.cpp) | `27,849` | `0eeec59873f74f1982a5d21487d12f345d36935276ffe431bf03d33951b44af8` |
| [verify_xmas10_bb_w15.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/verify_xmas10_bb_w15.py) | `31,656` | `abc67f1da3b4f4b362ce2210cacca900fa6d49376f8578a488e53b922bb75e65` |
| [verify_c1a_w15_zero_float.py](outputs/wave15_20261214/xmas10_and_c1a_closer/scripts/verify_c1a_w15_zero_float.py) | `14,979` | `4b078f0215ba3bd8a82dcac08cc912398253dc2fea83377dd6a3fb1fe292cba1` |
| [xmas10.mps.gz](outputs/wave13_20261213/miplib_open_closer/instances/xmas10.mps.gz) | `226,412` | `145390d17984c22c426e82b45f63ede4e311f5f064a1e99c3222b9fee87ef414` |
| [xmas10-2.mps.gz](outputs/wave13_20261213/miplib_open_closer/instances/xmas10-2.mps.gz) | `190,983` | `6d47c225fcef5745db70fd0f6adbeafc6a0b23f6edbd253be895c16042e5ee45` |

### Hygiene, Security & Cleanup Receipt
- **Security Invariants (`SEC-INV-01..03`, `PLAN-INV-02`):** AST audit of all `14` Python scripts confirmed **`0` security violations** (`0` `eval`/`exec`/`compile`/`pickle`/`shell=True`/`neo4j`).
- **Write Confinement & Repo Integrity:** All outputs confined strictly to `outputs/wave15_20261214/xmas10_and_c1a_closer/`; `git status --short formal_math src corpora scripts` is completely clean; **`0` Memgraph mutations**; **`0` edits to canonical external repos**.
- **Process & Remote Cleanup:** **`0` background tasks**, **`0` WSL Wave-15 orphan processes** (`pgrep` exit code `1`), **`0` `secondary-workstation` user processes**, and temporary directories `[REDACTED_LOCAL_HOME]` and `[REDACTED_LOCAL_HOME]` removed cleanly; `local-8core-workstation` was not touched.
