# Wave-18 OpenCode Chinese/Free Pure-Math Hunter Iota (`WR #71` – `WR #74`) — Pass 2

**Portfolio Advancement:** `70/70` across `58` constants → **`74/74` across `62` brand-new uncontested constants** on [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems).  
**Pass-2 Remediation:** Closes **all 6 Referee #24 findings** (`DEF-IOTA-01`, `DEF-IOTA-02`, `DEF-IOTA-03`, `DEF-IOTA-04`, `DEF-IOTA-05`, `DEF-IOTA-06`) while keeping `C_7b`, `C_102c`, and `C_33a` raw certificate JSONs **100% bit-for-bit immutable**.  
**Live Upstream Audit Commit:** `965c866653906f1a4bf5373ff30e21528bca0b3c` (`2026-12-17 09:02:30 -0800`); `WR #73` (`C_33a`) beats both live `main` AND open PR #1075 (`3495250/9781023`) by `+5.297e-9`; `0` competing PRs on `7b`, `102c`, `84a`.  
**Provenance & Firewall:** `100%` clean MIT / Apache-2.0 (`0` `CC-BY-NC-SA`), `100%` OpenCode Go Chinese/Free ideation (`3/3` PASS at `\$0.00` overage, `0` American models, `0` Codex CLI calls, `0` browser actions).

---

## 1. Executive Summary of New World Records (`WR #71` – `WR #74`)

| WR | Constant | Side | Live `teorth` SOTA | **New Certified Record** | Exact Improvement | License / Scope | Tier (`MATH-INV-01`) |
|---|---|---|---|---|---|---|---|
| **#71** | **$C_{7b}$** ($\mu(\Gamma(1/4))$) | UB | `676,192,086,804,691,384,797` (`[Du2026-7b]`) | **`391,008,035,231,152,448,001`** (`3.910080e20`) | **`-285,184,051,573,538,936,796` (`-42.18%`)** | MIT (`[Bas2026]`) — **Unconditional** | Tier 2 (Exact outward-interval witness) |
| **#72** | **$C_{102c}$** (3D Dodecahedron $\Delta_{\text{dod}}$) | UB | `974381684617/1000000000000` (`[NW2026-102c]`) | **`974381575659/1000000000000`** (`0.974381575659`) | **`-108958/10^{12}` (`-1.08958 × 10^{-7}`)** | MIT (`[Xia2026b]`) — **Unconditional** | Tier 2 (Exact rational SOS-SDP + `LDL^T`) |
| **#73** | **$C_{33a}$** (Binary Ihara $A(2)$) | LB | `16382/45843` (`[SDP2026-33a]`) | **`1073741822/3004733081`** (`0.357350151595...`) | **`+9021810552/137745978632283` (`+6.5432 × 10^{-8}`)** | Apache-2.0 (`[SDP2026-33a]`) — **Unconditional** | Tier 2 (Exact rational PBW period-29 witness) |
| **#74** | **$C_{84a}$** (Erdős Planar Unit Distances) | LB | `1048048/1000000` (`[SDP2026-84a-2]*`) | **`262012009/250000000`** (`1.048048036`) | **`+9/250000000` (`+3.6 × 10^{-8}`)** | Apache-2.0 (`[SDP2026-84a-2]*`) — **Conditional on ERH-port (`*`)** | Tier 2 (Exact outward-interval profile + complex tube witness) |

> [!NOTE]
> **Epistemic Classification (`MATH-INV-01` & `DEF-IOTA-03`):** `WR #71` (`C_7b`), `WR #72` (`C_102c`), and `WR #73` (`C_33a`) are **100% unconditional** Tier 2 witnesses. `WR #74` (`C_84a`) explicitly sets `"unconditional": false` across `manifest.json`, `c84a_lb_cert.json`, E1, and E2, matching live SOTA `[SDP2026-84a-2]*`: its upstream Lean 4 proof (`spiderduckpig/planar-unit-distances-1048048 @ 8c5d8175`) imports the unrefereed `openai/math` Extended Riemann Hypothesis port (`dedekindZeta_criticalLine @ 0a7d702b`), for which `teorth/optimizationproblems` retains the `*` marker.

---

## 2. Mathematical Mechanisms & Pass-2 Remediation (`DEF-IOTA-01` – `DEF-IOTA-06`)

### WR #71 — $C_{7b}$ Upper Bound ($\mu(\Gamma(1/4)) \le 391,008,035,231,152,448,001$)
- **Mechanism:** 3 contiguous pure-integer uniform clipped-disk regimes covering all $1 \le d \le D = 39,550,000,000$ (`[1, 4e6]`, `[4e6+1, 6.25e8]`, `[6.25e8+1, 3.955e10]`) with exact $R_{\text{cut}} = 8$ $\mathbb{Z}^2$ lattice prefix sums (196 points freshly enumerated & SHA-256 pinned `8c36347a...`) + monotone Voronoi `cover = 9/10` integral remainders + verbatim Basu `concrete_conversion` ($K = 2,468,834,250$, $U = 2,468,858,939$, $m = 29,706,800,304$).
- **Pass-2 Hardening (`DEF-IOTA-04`):** Added explicit `m >= 10^9` and `D + 1 <= 2^40` checks in BOTH E1 and E2 (`c7b_ub_cert.json` 100% immutable).

### WR #72 — $C_{102c}$ Upper Bound ($\Delta_{\text{dod}} \le 974381575659 / 10^{12}$)
- **Mechanism:** Exact Markov–Lukács `[u_min, +inf)` radial SOS-SDP on `W_0` (`u_min = 12299049/4000000`, `Q0` 6×6 + `Q1` 5×5, den $10^{22}$), `0` angular leak terms, `39/39` exact rational $LDL^T$ strict positive pivots, MIT `[Xia2026b]` base pin `0bd678c9...`.
- **Pass-2 Hardening (`DEF-IOTA-05`):** Replaced all unguarded `Int(parse_exact_int(...))` casts in `verify_c102c_ub_engine2.jl` with explicit `parse_bounded_int(..., 0, 64, ...)` rejecting out-of-range inputs via `CertRejectError` (`c102c_ub_cert.json` 100% immutable).

### WR #73 — $C_{33a}$ Lower Bound ($A(2) \ge 1073741822 / 3004733081$)
- **Mechanism:** Period-29 purely periodic cut `[9, 3, 1, 7, 4, 5]` ($W = 23$, $a = 1609367004$, $b = 2^{29}-1 = 536870911$, $j_0 = 11$, $t = 43139/100000$), `191*b <= 64*a`, `max p = 9 <= 9`, 47 classified rows, 35 exact `TypePeriod` shift identities, exact sign test `-6.93162e-10 < 0`, 22-PBW pin `12463250...`.
- **Pass-2 Hardening (`DEF-IOTA-05`, `DEF-IOTA-06`):** Guarded all `Int(...)` casts in `check_row_list` in `verify_c33a_lb_engine2.jl`, and fixed stale docstring/NC08 literal `1609367945` → `1609367004` in E1 and E2 (`c33a_lb_cert.json` 100% immutable).

### WR #74 — $C_{84a}$ Lower Bound ($\text{exp} \ge 262012009 / 250000000 = 1.048048036$)
- **Mechanism:** Optimized degree-3 ($4\times 4$) symmetric coordinatewise-monotone Bernstein pair profile ($s = 5751/5000$, $1/a = 10763$, `C_DEN = 100000`) + marked norm-729 2×2 shell (`edge = 1529/2000000`, `corner = 61/200000000`) + verbatim `DirectDebit` (`q_max = 49,000,000`, `M_cut = 123,950`, `c0 = 2/5`, `rel_slack = 10^{-8}`), base tower pin `fef706fe...`.
- **Pass-2 Remediation (Option A — `DEF-IOTA-01`, `DEF-IOTA-02`, `DEF-IOTA-03`):**
  - Parameterized explicit `fourier_tube` block (`w_tube = 29/200`, `omega = 1/6`, `fourier_tube_loss = 1/3`, `compact_delta = 1/2000`) in `c84a_lb_cert.json` and removed hardcoded `188` completely from E1 and E2.
  - Certified in exact rational & 128-bit fixed-point outward interval arithmetic (`FIv`) in BOTH E1 and E2:
    1. `StudentComplexRoots` quadratic discriminant: $\omega^2(1-w^2) - \omega w^2 - w^2 = 1279/480000 > 0$.
    2. `RelativeTube.relative_certificate`: $\max_{i,j} \text{relativeBound}(i,j)/C_{i,j} = 0.3164997741\ldots \le 1/3 < 3/5$.
    3. `WitnessFourierConstants.fourierTubeConstant_le_four`: $(1 - w^2)^{-2sp}(1 + \text{loss})^p \le 1.900786298 \le 4$.
    4. Dynamic `studentFourierSigma`: $2\pi (29/200)\sqrt{10763} \ge 94.518003773 \ge 94$, `compactRate` $\ge 119.747979762 \ge 94$, and dynamic `fourier_gap` $\ge +0.027911293 > 0$.
  - Upgraded built-in adversarial NCs from `17` → **`22`** (`NC18..NC22` explicitly exercising `X04`, `X01c`, `X02d`, negative discriminant, and `fourierTubeConstant > 4`).

---

## 3. Pass-2 Static Audit, 3-Way Cross-OS Replay & 94-Run Hostile Suite

- **Static AST + Regex + Strict-JSON Audit:** **`TOTAL_STATIC_ISSUES = 0`** across all 12 core files + zero-float `manifest.json`.
- **3-Way Sequential Cross-OS Replay (`Win Py -B -O` == `WSL Py3 -B -O` == `WSL Julia 1.12.7 --startup-file=no`):**

| WR | Subdir | 3-Way Bit-Identical | Win Py | WSL Py (RSS) | WSL Julia (RSS) | Built-In NCs | 3-Way Stdout SHA-256 (prefix) |
|---|---|---|---|---|---|---|---|
| #71 | `c7b_ub` | **YES (`100%`)** | `0.78s` | `1.03s` (`22.5 MB`) | `4.88s` (`447.2 MB`) | `17/17` × 2 | `3fd90265b74604dd` |
| #72 | `c102c_ub` | **YES (`100%`)** | `1.23s` | `1.44s` (`23.6 MB`) | `9.23s` (`526.8 MB`) | `17/17` × 2 | `30aea4f1f41f9fd7` |
| #73 | `c33a_lb` | **YES (`100%`)** | `0.11s` | `0.44s` (`21.3 MB`) | `3.87s` (`416.0 MB`) | `17/17` × 2 | `119aa233adb432d5` |
| #74 | `c84a_lb` | **YES (`100%`)** | `2.34s` | `2.41s` (`22.9 MB`) | `5.60s` (`438.4 MB`) | `22/22` × 2 | `48c4e83729d20b29` |

- **Peak WSL RSS:** **`526.8 MB`** (`539,408 KB <= 2,048 MB` cap).
- **External Hostile Forged-JSON Attack Suite (`47` probes × `2` engines = `94` fresh CLI runs):**
  - **Engine 1 (`Win python -B -O`):** **`47/47`** cleanly rejected (`rc = 1`, `REJECTED:`, `0` tracebacks).
  - **Engine 2 (`WSL julia --startup-file=no`):** **`47/47`** cleanly rejected (`rc = 1`, `REJECTED:`, `0` tracebacks).
  - Includes Referee #24's raw unmodified exploit files (`X01c`, `X02d`, `X04`) AND upgraded `fourier_tube`-populated exploits (`H37`–`H44`), confirming direct rejection by the exact complex-tube / dynamic-Fourier / `DEF-IOTA-03` / `DEF-IOTA-04` checks.
  - **Combined Adversarial Rejections:** **`240/240`** (`146` built-in + `94` external hostile).

---

## 4. Exact Pass-2 SHA-256 Digest Table (15 Files — Ready for Referee #24 Pass 2)

| File | Bytes | SHA-256 | Pass-2 Status |
|---|---:|---|---|
| [c7b_ub_cert.json](c7b_ub/c7b_ub_cert.json) | 3,650 | `8c173f0ff4eae83732a09ea958f8fefd1481a2be90d29e041dd4ba34f299f2ab` | **IMMUTABLE** |
| [verify_c7b_ub_independent.py](c7b_ub/verify_c7b_ub_independent.py) | 35,103 | `1b4ea7b1342e09f3cbefc20f52658678bac3141d0a89ea45b7ffc72412be0f79` | Hardened (`DEF-IOTA-04`) |
| [verify_c7b_ub_engine2.jl](c7b_ub/verify_c7b_ub_engine2.jl) | 45,818 | `1c1d43925286ecafbbcdb83d68e42651096dc53ed954e6094d4f72e7d1ec600d` | Hardened (`DEF-IOTA-04`) |
| [c102c_ub_cert.json](c102c_ub/c102c_ub_cert.json) | 13,474 | `3cefe3e65d715987c012365141467813c2f754712146c3a118ef33aefbce28c6` | **IMMUTABLE** |
| [verify_c102c_ub_independent.py](c102c_ub/verify_c102c_ub_independent.py) | 30,182 | `7d42a99c119ba8b0a3733d1c461d6aa6af771db508a99e2857a10a030dc6f696` | Unchanged |
| [verify_c102c_ub_engine2.jl](c102c_ub/verify_c102c_ub_engine2.jl) | 42,649 | `0153bee9c53f714cf08cafa790e7bba555d2d3049305cbf406517cd4c3955091` | Hardened (`DEF-IOTA-05`) |
| [c33a_lb_cert.json](c33a_lb/c33a_lb_cert.json) | 6,823 | `5bcc03a165d01b9e65bb11d11224fd02c4b14b9d4bfa7ad9a682b7882d673389` | **IMMUTABLE** |
| [verify_c33a_lb_independent.py](c33a_lb/verify_c33a_lb_independent.py) | 20,056 | `33f56d84f5a1b557bb543ab97c2cff3838b81be8f6fdb58012f0e6cd24ec2023` | Hardened (`DEF-IOTA-06`) |
| [verify_c33a_lb_engine2.jl](c33a_lb/verify_c33a_lb_engine2.jl) | 30,391 | `8dd8a142242ba984b6e368c741ef5fc7136e427273b3254c7d67cbb29aacb693` | Hardened (`DEF-IOTA-05/06`) |
| [c84a_lb_cert.json](c84a_lb/c84a_lb_cert.json) | 2,210 | `68c91550275de85053a7c35d8a7987f8014498dab0c044adcfd703b0ac015890` | **Option A (`DEF-IOTA-01..03`)** |
| [verify_c84a_lb_independent.py](c84a_lb/verify_c84a_lb_independent.py) | 42,637 | `1c213d0821489b1eab1d5203b6dc450ea97994ace75fb641cc6790081df1d9a2` | **Option A + 22 NCs** |
| [verify_c84a_lb_engine2.jl](c84a_lb/verify_c84a_lb_engine2.jl) | 53,095 | `08cdc8de58c6a69560ea8f58cfbaffb491187846246f70a0b5b866daa011266b` | **Option A + 22 NCs** |
| [manifest.json](hunter_iota_manifest.json) | 13,637 | `a6b7b5272e7f7bd26b7b5e29ede5ab52be78649957d7773e4d16d542291567dc` | Updated (zero-float, `uncond: false` for 84a) |
| [opencode_iota_receipts.jsonl](opencode_iota_receipts.jsonl) | 746 | `bde55ea850849dc39986d6f7738a772ca010aef66d5603eeede67988246860fb` | **IMMUTABLE** |
