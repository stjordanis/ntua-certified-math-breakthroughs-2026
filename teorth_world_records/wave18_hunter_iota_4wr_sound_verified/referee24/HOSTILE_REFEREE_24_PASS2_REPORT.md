# Hostile Soundness Referee #24 — Pass 2 Final Audit Report (`WR #71` – `WR #74`)

> **FINAL VERDICT:** **`4 / 4 SOUND_VERIFIED`**
> - **`WR #71` (`C_7b` UB $\mu(\Gamma(1/4)) \le 391,008,035,231,152,448,001$):** **`SOUND_VERIFIED`** (Unconditional, Tier 2, cert bit-identical to Pass 1)
> - **`WR #72` (`C_102c` UB 3D Dodecahedron Packing $\le 974381575659/10^{12}$):** **`SOUND_VERIFIED`** (Unconditional, Tier 2, cert bit-identical to Pass 1)
> - **`WR #73` (`C_33a` LB Binary Ihara $A(2) \ge 1073741822/3004733081$):** **`SOUND_VERIFIED`** (Unconditional, Tier 2, cert bit-identical to Pass 1; strictly beats live `main` AND open PR #1075)
> - **`WR #74` (`C_84a` LB Erdős Planar Unit Distances Exponent $\ge 262012009/250000000 = 1.048048036$):** **`SOUND_VERIFIED`** (Conditional on unrefereed ERH-port `*`, matching `[SDP2026-84a-2]*`; Option-A complex Fourier tube & dynamic rate fully certified)
> - **All `6 / 6` Pass-1 Referee #24 Findings (`DEF-IOTA-01` – `DEF-IOTA-06`):** **`CLOSED_VERIFIED`** (`0` remaining blocking, moderate, or minor defects!)

- **Target Root (100% Read-Only Verified Pre- & Post-Audit):** [manifest.json](outputs/wave18_20261216/opencode_hunter_iota/manifest.json) (SHA-256 `a6b7b5272e7f7bd26b7b5e29ede5ab52be78649957d7773e4d16d542291567dc`)
- **Pass-2 Machine-Readable Receipt:** [referee24_pass2_receipt.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/referee24_pass2_receipt.json)
- **Pass-1 Baseline Report (for Audit Trail):** [HOSTILE_REFEREE_24_REPORT.md](outputs/wave18_20261216/soundness_referee_24_hunter_iota/HOSTILE_REFEREE_24_REPORT.md)

---

## 1. Independent Verification of `DEF-IOTA-01` – `DEF-IOTA-06` Closures

| Defect ID | Severity | Pass-2 Status | Verified Fix & Exact Code / Evidence |
|---|---|---|---|
| **`DEF-IOTA-01`** | BLOCKING | **`CLOSED_VERIFIED`** | Hardcoded literal `188` completely eliminated from [verify_c84a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/verify_c84a_lb_independent.py#L665-L676) and [verify_c84a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/verify_c84a_lb_engine2.jl#L909-L919). Both engines dynamically certify $\sigma_{\text{Student}} = 2\pi w_{\text{tube}}\sqrt{a^{-1}} \ge 94.518003773$, $\sigma_{\text{compact}} = \sqrt{4\ln(2)\pi^2 / (2\delta_{\text{comp}} p)} \ge 119.747979762$, $\min(\sigma_{\text{Student}}, \sigma_{\text{compact}}) \ge 94$, and dynamic `fourier_gap` $\ge +0.027911293 > 0$. |
| **`DEF-IOTA-02`** | BLOCKING | **`CLOSED_VERIFIED`** | Added `fourier_tube` (`w_tube=29/200`, `omega=1/6`, `fourier_tube_loss=1/3`, `compact_delta=1/2000`) to [c84a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/c84a_lb_cert.json#L61-L66). Both E1 (L616–663) & E2 (L857–907) verify `StudentComplexRoots` constant term (`34113/240000 > 0`) & discriminant (`1279/480000 > 0`), `RelativeTube.relative_certificate` ($\max_{i,j}\text{relativeBound}/C_{i,j} = 0.3164997742 \le 1/3 < 3/5$), and `fourierTubeConstant` $\le 1.900786298 \le 4$. |
| **`DEF-IOTA-03`** | MODERATE | **`CLOSED_VERIFIED`** | `"unconditional": false` enforced consistently across [manifest.json](outputs/wave18_20261216/opencode_hunter_iota/manifest.json#L254), [c84a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/c84a_lb_cert.json#L12), E1 (L558–561), E2 (L795–798), and [HUNTER_IOTA_REPORT.md](outputs/wave18_20261216/opencode_hunter_iota/HUNTER_IOTA_REPORT.md#L17-L20), accurately matching `[SDP2026-84a-2]*`. |
| **`DEF-IOTA-04`** | MINOR | **`CLOSED_VERIFIED`** | Explicit `m >= 10^9` and `D + 1 <= 2^40` (`GammaConversionEndpoint.concrete_conversion`) checks added in [verify_c7b_ub_independent.py](outputs/wave18_20261216/opencode_hunter_iota/c7b_ub/verify_c7b_ub_independent.py#L856-L857) & [verify_c7b_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c7b_ub/verify_c7b_ub_engine2.jl#L1105-L1106). |
| **`DEF-IOTA-05`** | MINOR | **`CLOSED_VERIFIED`** | All Julia E2 `Int(...)` narrowing casts range-guarded via `parse_bounded_int` in [verify_c102c_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c102c_ub/verify_c102c_ub_engine2.jl#L897-L922) and explicit bounds in [verify_c33a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c33a_lb/verify_c33a_lb_engine2.jl#L629-L640). Zero `InexactError` triggers on 200-bit probes `P2_22`, `P2_25`, `P2_26`. |
| **`DEF-IOTA-06`** | MINOR | **`CLOSED_VERIFIED`** | Stale literal `1609367945` replaced with exact `1609367004` in [verify_c33a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_iota/c33a_lb/verify_c33a_lb_independent.py#L15) (L15, L398) & [verify_c33a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c33a_lb/verify_c33a_lb_engine2.jl#L696). |

---

## 2. Pass-2 Verification Evidence (All Gates `100% PASS`)

1. **Hash, Immutability & Live Upstream Audit ([pass2_gate1_2_results.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/pass2_gate1_2_results.json), [pass2_post_rehash.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/pass2_post_rehash.json)):**
   - Pass-2 `manifest.json` SHA-256 `a6b7b5272e7f7bd26b7b5e29ede5ab52be78649957d7773e4d16d542291567dc` matches verbatim; **13/13** indexed files + **15/15** total files bit-identical pre- and post-audit.
   - **5/5 immutable Pass-1 artifacts 100% bit-identical:** `c7b_ub_cert.json` (`8c173f0f...`), `c102c_ub_cert.json` (`3cefe3e6...`), `verify_c102c_ub_independent.py` (`7d42a99c...`), `c33a_lb_cert.json` (`5bcc03a1...`), `opencode_iota_receipts.jsonl` (`bde55ea8...`).
   - **Live `teorth/optimizationproblems`:** `main` unchanged at `965c866653906f1a4bf5373ff30e21528bca0b3c`; **52 open PRs checked**; PR #1075 (`3495250/9781023` on `33a`) remains strictly beaten by `WR #73` (`1073741822/3004733081`, `+5.297e-9`); `0` competing PRs on `7b`, `102c`, `84a`.
2. **Static Code, Julia FIPS 180-4 SHA-256 & Upstream Pins:**
   - `TOTAL_STATIC_ISSUES = 0` across all 5 JSONs (`manifest.json` + 4 certs), 4 Python E1, and 4 Julia E2 (`0` floats, `0` `BigFloat`, `0` `setrounding`, `0` `assert`/`@assert`, `0` Julia `using`/`import`, `0` bare `.isdigit()`, `0` hardcoded `188`, `0` unguarded `Int(...)` casts).
   - **52/52** NIST FIPS 180-4 SHA-256 vectors pass across all 4 Pass-2 Julia `Sha256Ctx`; **4/4** canonical upstream pins match authentic upstream sources.
3. **Strictly Sequential 3-Way Cross-OS Replay ([pass2_gate3_results.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/pass2_gate3_results.json)):**
   - **`12 / 12` `rc = 0`**, **`4 / 4` 3-way bit-identical stdout SHA-256** matching Pass-2 `manifest.json`, **`146 / 146` built-in NCs rejected** (`17+17+17+22` × 2), peak WSL RSS **`532,560 KB` (`520.08 MB`) $\le 2,048\text{ MB}$**.
   - Timings & WSL RSS: `c7b_ub` (`739ms` / `948ms` `23.3MB` / `4.24s` `483.9MB`), `c102c_ub` (`1.21s` / `1.35s` `24.3MB` / `8.29s` `532.6MB`), `c33a_lb` (`112ms` / `372ms` `21.7MB` / `3.67s` `426.7MB`), `c84a_lb` (`2.29s` / `2.41s` `23.3MB` / `5.88s` `452.0MB`).
4. **Clean-Room Zero-Shared-Code E3 (`4 / 4 SOUND_VERIFIED`) & 26 Pass-2 Hostile Exploit Probes ([pass2_gate4_5_results.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/pass2_gate4_5_results.json)):**
   - **Clean-Room E3 Pass-2 (`C_84a` Option A, 80-digit outward `Decimal`):** `tube_disc = 1279/480000`, `max_rel_loss = 0.3164997742 <= 1/3 < 3/5`, `fourierTubeConstant_hi = 1.900786298 <= 4`, `studentFourierSigma_lo = 94.518003774 >= 94`, `compactRate_lo = 119.747979763 >= 94`, `fourier_gap_lo = +0.027911293 > 0`, `O_lo = 491.778290977`, `M_hi(N=24) = 63.121066916`, `margin_lo(N=24) = 2.6690e-8 > 1e-8` → **`SOUND_VERIFIED`** (combined with immutable Pass-1 E3 `SOUND_VERIFIED` on `C_7b`, `C_102c`, `C_33a` → **`4 / 4 SOUND_VERIFIED`**).
   - **Pass-2 Hostile Exploit Suite (`26` probes × `2` engines = `52` sequential CLI runs):** **`52 / 52` clean `rc = 1` `REJECTED:`** (`0` false accepts, `0` tracebacks, `0` hangs, `0` `InexactError`s), covering verbatim Pass-1 exploits (`X04`, `X01c`, `X02d`), upgraded `fourier_tube`-populated exploits (`w_tube=1/7`, `a_inv=10650`, `a_inv=10600` at `w_tube=29/200`, `max_rel_loss=0.3406`, `loss=3/5`, negative discriminant, zero constant term, `ftc > 4`, `compact_delta=1/1000` bottleneck, `unconditional=true`/missing), `C_7b` `m < 10^9` & `D >= 2^40`, and 200-bit `C_102c`/`C_33a` range-guard probes.
   - **Cumulative Adversarial Record (Pass 1 + Pass 2):** **`71` custom hostile probes (`142/142` runs) + `146/146` built-in NCs = `288 / 288` (`100%`) clean rejections**.
