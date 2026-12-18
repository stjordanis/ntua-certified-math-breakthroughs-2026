# Wave-18 OpenCode Chinese/Free Pure-Math Hunter Mu Report (`WR #83` – `WR #86`, Pass 3)

**Deliverables Root:** [wave18_hunter_mu_wrs83_86](manifest.json)  
**Target Benchmark:** `teorth/optimizationproblems` (advancing verified portfolio from `82/82` across `70` distinct constants to **`86/86` across `74` distinct constants**, zero collisions)  
**Pass-3 Remediation Scope:** Closes the final **Referee #33 Pass-2 finding (`R33-B3` / `PoC-3`)** on top of all 5 Pass-2 closures (`R33-B1`, `R33-B2`, `R33-S1`, `R33-N1`, `R33-N2`), touching **only 4 files** (`verify_c102a_ub_engine2.jl`, `verify_c102a_ub_independent.py`, `manifest.json`, `HUNTER_MU_REPORT.md`) while keeping all **`11/11` other files** (`c9a_lb/*`, `c22c_ub/*`, `c18a_ub/*`, `c102a_ub_cert.json`, `opencode_mu_receipts.jsonl`) **100% untouched (`0` bytes modified)** and all 4 exact WR rational bounds unchanged.  
**Live Upstream Audits:** Pre-work (`2026-12-18T03:00:00Z`) and Pre-finalization (`2026-12-18T06:57:53Z`) at `main` commit `965c866653906f1a4bf5373ff30e21528bca0b3c` (`2026-12-17T17:02:30Z`), scanning all `97` live open PRs.  
**Provenance & Firewall:** 100% pure public open math; zero `CC-BY-NC-SA` inputs; OpenCode Go Chinese/Free models only (`$0.00` overage, `0` American models, `0` Codex CLI, `0` browser actions); every file in the 15-file bundle is `<= 15.791 MiB` raw uncompressed (`<= 40 MiB` GitHub-ready cap).

---

## 1. Certified World Records Summary (`WR #83` – `WR #86`)

| WR | Constant | Problem | Dir | `unconditional` | Claimed Exact Rational Bound | Decimal | Live `main` SOTA | Best Live Open PR | Strict Margin vs Best Open PR |
| :- | :- | :- | :-: | :-: | :- | :- | :- | :- | :- |
| **WR #83** | **`C_9a`** | Shannon capacity $\Theta(C_7)$ | LB | **`true`** | `3258849408999999/1000000000000000` | `3.258849408999999` | `3.258840854198368...` (`AH2026C7b`) | PR `#1101` (`3.258849407268566138`) & PR `#1088` (`3.258849407268554`) | `+865716431/500000000000000000` (`+1.731e-9`) |
| **WR #84** | **`C_22c`** | Trefoil ropelength $\operatorname{Rop}(3_1)$ | UB | **`true`** | `32742935101/1000000000` | `32.7429351010` | `32.7429351547` (`[V2026e]`) | PR `#1087` (`32.742935118198`, upd. `04:51Z`) & PR `#1107` (`32.7429351186`) | `-8599/500000000000` (`-1.7198e-8` vs `#1087`; `-1.76e-8` vs `#1107`) |
| **WR #85** | **`C_18a`** | Marton / PFR covering exponent over $\mathbb{F}_2^n$ | UB | **`false`** (MIT `[U2026]`+`[Iqb2026h]`) | `99717541/20000000` (exact `4.985877048146...`) | `4.985877050000` | `4.986800651` (`[Iqb2026h]`) | PR `#1062` (`4.985886114361`) & PR `#1100` (`4.985891926`) | `-9064361/1000000000000` (`-9.064e-6` vs `#1062`; `-9.236e-4` vs `main`) |
| **WR #86** | **`C_102a`** | Congruent regular tetrahedron packing density $\phi_{\mathrm{cong}}(T)$ | UB | **`false`** (MIT `[Xia2026]`) | `99999999841/100000000000` (`1 - 159/10^11`) | `0.999999998410000` | `0.99999999915790828` (`[Xia2026]`) | PR `#1057` (`0.99999999875575905`) | `-6915181/20000000000000000` (`1.28x` PR `#1057` void, `1.89x` `main` void) |

---

## 2. Referee #33 Pass-2 & Pass-3 Surgical Remediation Summary

- **`R33-B1` (`WR #86` `C_102a` Corollary `b/(1+b)` — CLOSED, verified Pass 2):** Updated `c102a_ub_cert.json` `upstream_bridge.bridged_theorems[0]` verbatim to MIT `[Xia2026]` Proposition `prop:thmA`: $\phi_{\mathrm{cong}}(T) \le \frac{1}{1+b} = 1 - \frac{b}{1+b}$ ($b = C_{\mathrm{global}} \cdot \delta_\infty(0,5)$), updated `PINNED_BRIDGE_SHA256` to `7f2d48a4b9d378280c3bc1738a23ad8b43b5736e570743c374ee9a55e48eb6ef` in both E1 and E2, enforced exact rational `check_corollary_void` (`b_rat / (1 + b_rat) >= claimed_void`, pure `BigInt` `num // (num + den)` in Julia), and added `NC-21_poc1_corollary_b_over_1_plus_b`. Live forged-JSON CLI replay of Referee #33 `PoC-1` (`claimed_void_lb = 159793703057/10^20`): **E1 `rc=1`, `0 B` stderr, `REJECTED: certified b/(1+b) < claimed_void_lb`**; **E2 `rc=1`, `0 B` stderr, `REJECTED: certified b/(1+b) < claimed_void_lb`**.
- **`R33-B2` (`WR #86` `C_102a` Julia E2 `Int64` Wraparound — CLOSED, verified Pass 2):** Enforced `1 <= M <= 64` and `mw_targets in [-10, 10]` in `parse_dual_weights` in both E1 and E2; promoted all `obj_hi`, `delta_lo`, `sum_lo`, `Fc_A`, `gd_lo/hi`, `gs_lo/hi`, `s1_lo`, `val`, `tot`, `sumV_hi`, `max_conv_psi`, and Psi sums in `verify_c102a_ub_engine2.jl` to `Int128` + `check_i64`; added `NC-22_poc2_mw_targets_wraparound` and `NC-23_excess_dual_radii_M`. Live forged-JSON CLI replay of Referee #33 `PoC-2` (`8/10^8`, `d_05=1/500`, `mw_targets=4x["250/1"]`): **E1 `rc=1`, `0 B` stderr, `REJECTED: c4_05.mw[0] out of [-10,10]`**; **E2 `rc=1`, `0 B` stderr, `REJECTED: c4_05.mw out of [-10,10]`**.
- **`R33-B3` (`WR #86` `C_102a` Julia E2 Theorem A `Int64 << k` Shift Wraparound — CLOSED in Pass 3):** Replaced `(loss_per_v[1] << 2, loss_per_v[2] << 2)` (L1112), `(sq[1] << 1, sq[2] << 1)` (L1079), `(iv_d[1] << 1, iv_d[2] << 1)` (L1111), and **every** remaining non-SHA256/non-UTF8 `Int64` left-shift and scalar multiply across `verify_c102a_ub_engine2.jl` with `Int128`-backed `shl_i64`/`mulc_i64`/`add_i64`/`sub_i64` + `check_i64` (verified `0` raw unchecked `Int64 << k` shifts remain); added matching `shl_i64` in E1 and built-in `NC-24_poc3_theorem_a_shift_wrap` (`24/24` built-in NCs) in BOTH E1 & E2. Live forged-JSON CLI replay of Referee #33 Pass-2 `PoC-3` (`d=3/10`, `rv=152409397/1250000000`, `chord_n_bins=64`, `claimed_void_lb=7/10000000`): **E1 `rc=1`, `0 B` stderr, `REJECTED: fixed-point overflow`**; **E2 `rc=1`, `0 B` stderr, `REJECTED: fixed-point overflow`**.
- **`R33-S1` (`WR #85` `C_18a` `161.8 MiB` Size Blocker — CLOSED, verified Pass 2):** Applied Exact Tight-Peeling + Convex-Combination Uniform-Slack Rounding (peeling pure-integer `{\pm 1}` tight rows solved via FLINT RREF, rounding remaining weights to `10^12..10^20`, and cancelling all negative residual entropy/KL coordinates analytically via allowed `pos`/`klpos`/`drop`/`x`/`s` unit rows). Plain uncompressed base-10 `c18a_ub_cert.json` dropped **`10.25x`** from `169,690,221` B (`161.829 MiB`, max `931`-digit denominators) down to **`16,557,859` B (`15.791 MiB` <= `35 MiB`**, max `38`-digit `klbranch` / `45`-digit `klstep` denominators), keeping `claimed_ub = 99717541/20000000` (`exact 4.985877048146...`), `kl_curve`, `kl_trial`, all `551` `kl_cap`s, and **both `WR #85` verifiers 100% untouched (`0` bytes modified)**!
- **`R33-N1` (`WR #84` `C_22c` E2 `row1/row2` — CLOSED, verified Pass 2):** Wrapped `row1`/`row2` (`verify_c22c_ub_engine2.jl` L1270–1271) in `Int128` + `check_i64`; `c22c_ub_cert.json` and `verify_c22c_ub_independent.py` untouched; 3-way stdout SHA-256 bit-identical (`93edafb2...`).
- **`R33-N2` (`WR #83` `C_9a` Metadata & Referee Label — CLOSED, verified Pass 2):** Left all `3/3` files in `c9a_lb/` and `opencode_mu_receipts.jsonl` untouched; corrected `live_main_sota_ref` to `"AH2026C7b"` (`3.258840854198368...`) in `manifest.json` and this report; updated target referee reference to **Independent Hostile Soundness Referee #33 (Pass 3)**.

---

## 3. Three-Way Bit-Identical Verification & Memory Discipline

Every WR was independently verified across three executions — **Engine 1 Windows (`python -B -O`)**, **Engine 1 WSL (`python3 -B -O`)**, and **Engine 2 WSL Pure-Base Julia `1.12.7` (`--startup-file=no`, 0 `using`/`import`, sequential under `flock -w 1800 <wsl_build_lock>`)** — producing **100% bit-identical LF-normalized stdout** and **`0` bytes stderr**:

| WR | Constant | 3-Way Bit-Identical Stdout SHA-256 | Bytes | WSL Julia Peak RSS | Built-in NCs (E1+E2) | External Hostile CLI Probes (E1+E2) |
| :- | :- | :- | -: | -: | :-: | :-: |
| **WR #83** | `C_9a` LB | `f5a1919e66c31ce58338b082c16dc80afeb45db478e9f922a9d9ad5a4876da5d` | `729` | `772,224 KB` (`754.1 MiB`) | `40/40` (`20x2`) | `24/24` (`12x2`) |
| **WR #84** | `C_22c` UB | `93edafb2851453d6fb9b0c9f572eabdb225f8f49f65c57943c9e12502489454b` | `767` | `448,040 KB` (`437.5 MiB`) | `40/40` (`20x2`) | `24/24` (`12x2`) |
| **WR #85** | `C_18a` UB | `1329acc44ce5dfe6278ef68f6ba1c370892c10b4026797bd1fab41e51f3c744f` | `837` | `1,015,264 KB` (`991.5 MiB`) | `44/44` (`22x2`) | `24/24` (`12x2`) |
| **WR #86** | `C_102a` UB | `37e96827d4a1f2adc0f3714527ba16775d456a7efa125c98b0d04ad7be22267d` | `814` | `405,724 KB` (`396.2 MiB`) | `48/48` (`24x2`) | `32/32` (`16x2`, incl. `PoC-1`, `PoC-2`, `M=65`, `PoC-3`) |
| **Total** | **4 New Constants** | **4/4 Bit-Identical 3-Way Matches** | — | **Max `1,015,264 KB` (`991.5 MiB` <= `2,048 MiB`)** | **`172/172` REJECTED** | **`104/104` REJECTED (`rc=1`, `0 B` stderr)** |

**Total Adversarial Rejections:** **`276 / 276`** (`0` failures).  
**Static AST & Lexical Audit (`12/12` files + `manifest.json` + `opencode_mu_receipts.jsonl`):** `0` float literals, `0` `ast.Assert`/`@assert`, `0` Julia `using`/`import`, `0` third-party Python dependencies, `0` unsafe calls (`eval`/`exec`/`compile`/`pickle`), NIST FIPS 180-4 SHA-256 self-tests active in all 8 verifiers, canonical `sota_reference` SHA-256 pinned in all 8 verifiers, canonical `upstream_bridge` SHA-256 pinned in all 4 conditional (`WR #85`, `WR #86`) verifiers.

---

## 4. Spotless 15-File Deliverables Table (Ready for Independent Hostile Soundness Referee #33 Pass 3)

| # | File | Bytes | SHA-256 |
| -: | :- | -: | :- |
| 1 | [c9a_lb_cert.json](c9a_lb/c9a_lb_cert.json) | `431,716` | `092bc77aa4d055994a730dd6389446ebeda7344616c49dcdbf5b57c2daedf35b` |
| 2 | [verify_c9a_lb_independent.py](c9a_lb/verify_c9a_lb_independent.py) | `60,712` | `66c5c7ce076dbd610f165d4ddff06e22a773b31cbf60f05df3ec253096677f00` |
| 3 | [verify_c9a_lb_engine2.jl](c9a_lb/verify_c9a_lb_engine2.jl) | `79,472` | `6d5b6c61c28e1848a6f6d2dd06122b9d71c3f1175f7a0de55b8441eb2894fff3` |
| 4 | [c22c_ub_cert.json](c22c_ub/c22c_ub_cert.json) | `81,730` | `de9f784aed40f915e00be0cb32f7dba09096197c1e4275f9efedb5d28b849aeb` |
| 5 | [verify_c22c_ub_independent.py](c22c_ub/verify_c22c_ub_independent.py) | `55,511` | `1fff9e951e5fb33d817cea4ee7704059eb511949123b46f71a12088cd91b7f1e` |
| 6 | [verify_c22c_ub_engine2.jl](c22c_ub/verify_c22c_ub_engine2.jl) | `63,546` | `6b61fc5411ad7ac53879dcdc7a3eae5828b681a03bd6d89ddadf3e0910ed588e` |
| 7 | [c18a_ub_cert.json](c18a_ub/c18a_ub_cert.json) | `16,557,859` | `4fd0d467ef3fc5738d100698b6b385c362d4fb73456e5cb73bc959f005a76626` |
| 8 | [verify_c18a_ub_independent.py](c18a_ub/verify_c18a_ub_independent.py) | `73,019` | `3aca20ad1a01cf1fcc3e936bc24a2aa7896cdfe13edcd332340345149af34f92` |
| 9 | [verify_c18a_ub_engine2.jl](c18a_ub/verify_c18a_ub_engine2.jl) | `90,774` | `2c6fc52c8d29837ecfc543927956e6488725feb01dddbcc690fc3217a1974ec4` |
| 10 | [c102a_ub_cert.json](c102a_ub/c102a_ub_cert.json) | `11,224` | `3077602c5f7bcb681a17ad07b2951db88937eb8067473f5847fa40d9e59ecb0d` |
| 11 | [verify_c102a_ub_independent.py](c102a_ub/verify_c102a_ub_independent.py) | `77,091` | `9b08cc0d7993047b755e48c28b67d5856346dbf5f550ddb580a6242402d95178` |
| 12 | [verify_c102a_ub_engine2.jl](c102a_ub/verify_c102a_ub_engine2.jl) | `87,671` | `aa74abece4c5f7a59c687b029acffafab7f487b0a27da45bda381f4c6e213180` |
| 13 | [manifest.json](manifest.json) | `15,546` | `16e6eae6161f83b1e924f152d163bf2686593884c6f6e3d3fd6d261ba3ae6bcc` |
| 14 | [opencode_mu_receipts.jsonl](opencode_mu_receipts.jsonl) | `1,631` | `ac5951886f20a8fa7a43962f203c3128a94ac77c3e7513685ea6ed0a14b0a896` |
| 15 | [HUNTER_MU_REPORT.md](HUNTER_MU_REPORT.md) | _(self)_ | _(computed in final audit)_ |
