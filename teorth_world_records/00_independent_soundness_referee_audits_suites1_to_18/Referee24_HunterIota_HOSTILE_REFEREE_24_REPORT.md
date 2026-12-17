# Hostile Soundness Referee #24 Audit Report — Wave-18 Hunter Iota (`WR #71`–`#74`)

> **Verdict:** **`NEEDS_FIX`** (**`3 / 4 SOUND_VERIFIED`**, **`1 / 4 NEEDS_FIX`**)
> - **`WR #71` (`C_7b` UB $\mu(\Gamma(1/4))$):** `SOUND_VERIFIED` (Unconditional, Tier 2)
> - **`WR #72` (`C_102c` UB 3D Dodecahedron Packing):** `SOUND_VERIFIED` (Unconditional, Tier 2)
> - **`WR #73` (`C_33a` LB Binary Ihara $A(2)$):** `SOUND_VERIFIED` (Unconditional, Tier 2; beats BOTH live `main` AND open PR #1075)
> - **`WR #74` (`C_84a` LB Erdős Planar Unit Distances Exponent):** **`NEEDS_FIX`** (**2 BLOCKING soundness defects `DEF-IOTA-01`, `DEF-IOTA-02` + 1 MODERATE epistemic defect `DEF-IOTA-03`**)

- **Audit Target (100% Read-Only Verified Pre & Post):** [opencode_hunter_iota/manifest.json](outputs/wave18_20261216/opencode_hunter_iota/manifest.json) (SHA-256 `57b2a65e46b903913a32e29b397800a00a0f31426e9a04788177cb07d8070fc6`)
- **Machine-Readable Receipt:** [referee24_receipt.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/referee24_receipt.json)
- **Clean-Room E3 Verifier & Gate Scripts:** [gate1_hash_provenance.py](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate1_hash_provenance.py), [gate2_static_sha_pins.py](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate2_static_sha_pins.py), [gate3_replay_3way.py](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate3_replay_3way.py), [gate4_cleanroom_e3.py](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate4_cleanroom_e3.py), [gate5_hostile_probes.py](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate5_hostile_probes.py), [gate6_post_rehash.py](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate6_post_rehash.py)

---

## 1. Executive Summary & Per-WR Verdict Matrix

| WR | Constant | Side | Claimed Exact Bound | Live SOTA (`teorth/main`) | Open PR Status | Scope (MATH-INV-01) | E3 Clean-Room | Verdict |
|---|---|---|---|---|---|---|---|---|
| **WR #71** | `C_7b` | UB | `391008035231152448001` | `676192086804691384797` (`[Du2026-7b]`) | `0` competing PRs | Unconditional (Tier 2) | **PASS** (80-dig `DIv`) | **`SOUND_VERIFIED`** |
| **WR #72** | `C_102c` | UB | `974381575659/10^12` | `974381684617/10^12` (`[NW2026-102c]`) | `0` competing PRs | Unconditional (Tier 2) | **PASS** (39/39 Bareiss + 3D Gauss) | **`SOUND_VERIFIED`** |
| **WR #73** | `C_33a` | LB | `1073741822/3004733081` (`≈ 0.357350151596`) | `16382/45843` (`[SDP2026-33a]`) | PR #1075 (`3495250/9781023`, **strictly beaten by `+5.297e-9`**) | Unconditional (Tier 2) | **PASS** (47 rows + 35 shifts) | **`SOUND_VERIFIED`** |
| **WR #74** | `C_84a` | LB | `262012009/250000000` (`= 1.048048036`) | `1048048/1000000` (`[SDP2026-84a-2]*`) | `0` competing PRs | Conditional on unrefereed ERH port (`*`) | **FAIL** (`DEF-IOTA-01`, `DEF-IOTA-02`) | **`NEEDS_FIX`** |

---

## 2. Defect Triage (`DEF-IOTA-01` – `DEF-IOTA-06`)

### BLOCKING DEFECTS (`WR #74 / C_84a`)

#### `DEF-IOTA-01` [BLOCKING — Mathematical Soundness Failure & Hardcoded Stale Constant `188`]
- **Locations:**
  - [c84a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/c84a_lb_cert.json#L29) (`"a_inv": 10763`)
  - [verify_c84a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/verify_c84a_lb_independent.py#L828-L830) (hardcoded literal `188` on L829)
  - [verify_c84a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/verify_c84a_lb_engine2.jl#L1081-L1083) (hardcoded literal `188` on L1082)
- **Root Cause:** In upstream `[SDP2026-84a-2]` (`StudentFourierDirection.lean` L24 & L71; `WitnessFourierConstants.lean` L43–52; `SIntegerWitnessPeriodSeparation.lean` L67–74; `MarginDirect.lean` L172–178), the Student Fourier decay rate is
  $$\sigma_{\text{Student}} = \frac{2\pi w_{\text{tube}}}{\sqrt{a}} = 2\pi w_{\text{tube}} \sqrt{a^{-1}},$$
  with verbatim tube width $w_{\text{tube}} = 1/7$. Upstream proved $94 \le \sigma_{\text{Student}}$ (and therefore `2 * 94 = 188` in `fourier_gap`) **only because upstream used $a^{-1} = 11025$** ($\sqrt{11025} = 105 \implies \sigma_{\text{Student}} = 30\pi \approx 94.2478 \ge 94$).
- **Quantitative Soundness Failure:** Hunter Iota lowered `a_inv` from `11025` to **`10763`**. Under the verbatim upstream tube width $w_{\text{tube}} = 1/7$:
  - $\sigma_{\text{Student}} = \frac{2\pi}{7}\sqrt{10763} \in [93.1211859842,\; 93.1211859843] < 94$.
  - $\text{LHS} = \ln 2 + 2\ln 5 + \frac{407}{1000} \in [4.3190230054,\; 4.3190230055]$.
  - $\text{RHS}_{\text{true}} = 2\sigma_{\text{Student}}\exp(\text{period}/2 - \ell) \in [4.2826938904,\; 4.2826938905]$.
  - **Strict deficit:** $\text{RHS}_{\text{true}} - \text{LHS} = -0.0363291150 < 0$ (**`fourier_gap` FAILS**).
  - Keeping verbatim $w_{\text{tube}} = 1/7$ requires $a^{-1} \ge 10947$ for exact `fourier_gap` positivity (and $a^{-1} \ge 10968$ for rate $\ge 94$).
- **Live Exploit Proof (Gate 5):** Because both E1 L829 and E2 L1082 hardcode literal `188` independently of `a_inv`, BOTH engines return `rc = 0` (`VERIFIED: C_84a_LB PASS`) on the submitted witness (`X04`) AND on a crafted exploit witness with `a_inv = 10650` (`X01c`, $\sigma_{\text{Student}} = 92.631$, `fourier_gap = -0.05886 < 0`).

#### `DEF-IOTA-02` [BLOCKING — Missing Complex Tube Precondition Verification]
- **Locations:** [c84a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/c84a_lb_cert.json), [verify_c84a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/verify_c84a_lb_independent.py), [verify_c84a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/verify_c84a_lb_engine2.jl)
- **Root Cause:** Modifying `bernstein_int`, `s`, or `p` changes the complex-strip analyticity and majorant bounds of `[SDP2026-84a-2]`. Neither the certificate nor E1/E2 specifies or verifies:
  1. `w_tube` and `omega`, and the `StudentComplexRoots.lean` L68–74 quadratic condition $\omega^2(1 - w^2) - \omega w^2 - w^2 \ge 0$;
  2. `RelativeTube.lean` L44–50 `relative_certificate`: $\text{relativeBound}(i,j) \le \text{loss}\cdot C_{i,j}$ for all $i,j \in \{0,1,2,3\}$ with $\text{loss} < 3/5$;
  3. `WitnessFourierConstants.lean` L56–81 `fourierTubeConstant_le_four`: $(1 - w^2)^{-2sp}(1 + \text{loss})^p \le 4$;
  4. `compactProfile_fourier_envelope_rate` (`compactDelta = 1/2000` supports rate up to $\approx 119.7$).
- **Live Exploit Proof (Gate 5):** Probe `X02d` ([X02d_84a_DEF02_relloss0341_live_exploit.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/tmp_probes/X02d_84a_DEF02_relloss0341_live_exploit.json)) perturbs `bernstein_int` so `max(relativeBound/C) = 0.340586 > 1/3` (violating upstream `fourierTubeLoss = 1/3`), yet BOTH E1 and E2 return `rc = 0` (`VERIFIED: C_84a_LB PASS`).

### MODERATE & MINOR DEFECTS

- **`DEF-IOTA-03` [MODERATE — Epistemic Scope Contradiction on `WR #74 / C_84a`]:** [manifest.json](outputs/wave18_20261216/opencode_hunter_iota/manifest.json#L247) sets `"unconditional": true`, contradicting [c84a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/c84a_lb_cert.json#L12) and [verify_c84a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c84a_lb/verify_c84a_lb_engine2.jl#L14-L15) (`Dedekind zeta critical-line hypothesis`). Verified against upstream `third-party/openai-math/README.md` & `CriticalLine.lean`: `[SDP2026-84a-2]` is formally axiom-free only because it imports 1,016 modules of `openai/math` (`ExtendedRiemannHypothesis/Main.lean @ 0a7d702b`), an unrefereed Lean 4 proof of ERH (`dedekindZeta_criticalLine`), which is why `teorth/optimizationproblems` retains the `*` marker. Set `"unconditional": false` and state the ERH-port dependency consistently.
- **`DEF-IOTA-04` [MINOR / Non-Blocking — `WR #71 / C_7b`]:** [verify_c7b_ub_independent.py](outputs/wave18_20261216/opencode_hunter_iota/c7b_ub/verify_c7b_ub_independent.py#L855-L860) and [verify_c7b_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c7b_ub/verify_c7b_ub_engine2.jl#L1104-L1109) omit explicit checks of `GammaConversionEndpoint.concrete_conversion`'s `hm : m >= 10^9` and `hd : D + 1 <= 2^40`. Actual witness passes both (`m = 29,706,800,304`, `D = 39,550,000,000`), and probe `X03` (`D > 2^40`) was still cleanly rejected via contraction.
- **`DEF-IOTA-05` [MINOR / Non-Blocking — `WR #72` & `WR #73`]:** Unguarded `Int(parse_exact_int(...))` narrowing casts in [verify_c102c_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c102c_ub/verify_c102c_ub_engine2.jl#L902) (L902, L911, L916) and [verify_c33a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c33a_lb/verify_c33a_lb_engine2.jl#L629) (L629, L633, L634). Probes `P13` & `P14` (`10^40`) confirmed top-level `catch` cleanly converts `InexactError` to `rc = 1` `REJECTED:` with zero tracebacks.
- **`DEF-IOTA-06` [MINOR / Cosmetic — `WR #73 / C_33a`]:** Stale docstring/NC08 literal `1609367945` vs actual witness `a = 1609367004` in [verify_c33a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_iota/c33a_lb/verify_c33a_lb_independent.py#L15) (L15, L398) and [verify_c33a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_iota/c33a_lb/verify_c33a_lb_engine2.jl#L690).

### Verified Minimal Remediation for `WR #74 (C_84a)`
Our clean-room E3 verifier explicitly certified **two clean remediation paths** (both require replacing hardcoded `188` with certified `2 * min(studentFourierSigma, compactRate)` and adding explicit tube checks + NCs in both E1 and E2, plus fixing `DEF-IOTA-03`):
1. **Option A (Keep exact `a_inv = 10763`, `C_int`, and record `262012009/250000000`):** Explicitly parameterize and certify complex tube width **`w_tube = 29/200`** (`0.145`) with the same **`omega = 1/6`**:
   - `StudentComplexRoots` quadratic bound: $\omega^2(1-w^2) - \omega w^2 - w^2 = +0.0026645 > 0$ (**PASS**).
   - `RelativeTube.relative_certificate`: $\max_{i,j} \text{relativeBound}(i,j)/C_{i,j} = 0.3164997742 < 1/3 < 3/5$ (**PASS**).
   - `fourierTubeConstant`: $(1 - (29/200)^2)^{-2sp}(1 + \text{loss})^p \le 1.8552538468 \le 4$ (**PASS**).
   - `studentFourierSigma`: $2\pi(29/200)\sqrt{10763} = 94.5180037739 \ge 94 \implies$ `fourier_gap` $= +0.0279112934 > 0$ (**PASS**).
2. **Option B (Keep verbatim upstream `w_tube = 1/7, omega = 1/6`):** Raise `a_inv >= 10947` (or `>= 10968` for rate $\ge 94$) and re-optimize/verify `margin_lo > 1e-8`.

---

## 3. Seven-Gate Verification Summary

### Gate 1 — Hash, Provenance, Collisions & Live Upstream/PR Audit (`PASS`, subject to `DEF-IOTA-03`)
- **Pre-/Post-Audit Integrity:** `manifest.json` SHA-256 `57b2a65e46b903913a32e29b397800a00a0f31426e9a04788177cb07d8070fc6` verified pre- and post-audit; **13/13** indexed files + **2** top-level files (`15/15` total) 100% bit-identical pre- vs post-audit ([gate6_post_rehash.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate6_post_rehash.json)).
- **Provenance & Receipts:** All 4 upstream repos verified live at exact pinned commits (`MIT` for `7b`, `102c`; `Apache-2.0` for `33a`, `84a`); `0` `CC-BY-NC-SA` provenance; `0` IP-firewall hits; `0` prior collisions across `WR #1..WR #70`; 3 OpenCode Go calls (`glm-5.3-flash`, `beam-contributor`, `kimi-k3.1-pro`), `0` American models, `$0.00` overage.
- **Live `teorth/optimizationproblems` (`main @ 965c8666`, 49 open PRs checked):** All 4 `main` SOTAs match. One competing open PR exists on `33a` ([PR #1075](https://github.com/teorth/optimizationproblems/pull/1075) by `d3lefts`, `3495250/9781023 ≈ 0.357350146299`), which Hunter Iota's `WR #73` (`1073741822/3004733081 ≈ 0.357350151596`) **strictly beats by `+22239808/4198480482017409 ≈ +5.297e-9`**. Zero competing PRs on `7b`, `102c`, `84a`.

### Gate 2 — Static Code, Julia FIPS 180-4 SHA-256 & Upstream Pin Recomputation (`PASS`)
- **Static AST/Tokenizer Audit ([gate2_results.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate2_results.json)):** `0` JSON floats/NaN/Inf/duplicate keys; `0` Python floats, `ast.Assert`, non-stdlib imports, `math` imports, `eval`/`exec`/`pickle`, or bare `.isdigit()` (all guarded with `.isascii()`); `0` Julia `using`/`import`, `@assert`, float tokens/literals, or negative numeric sentinels; every `/` operator verified exact `Fraction`/`Rational{BigInt}` division.
- **Pure-Base Julia `Sha256Ctx` NIST FIPS 180-4 Audit:** All 4 embedded Julia SHA-256 implementations passed **13/13** vectors (`empty`, `abc`, 448-bit, 896-bit, 55/56/63/64/65-byte boundaries, 256-byte binary, 1,000,000 `'a'`s, chunked 1M `'a'`s, string API) = **52/52** exact matches against Python `hashlib.sha256`.
- **Independent Upstream Pin Recomputation (4/4 Exact Matches):**
  - `C_7b`: fresh $\mathbb{Z}^2$ $R_{\text{cut}}=8$ (196 pts) → `8c36347abd269b90d5de710e108cf8ce18d0736b8b7f40155297b353ecd2f3d4`
  - `C_102c`: authentic upstream `dod_s28_s5_cert.json @ 8ee13e80` (file SHA-256 `56965820...`) → `0bd678c9e6095f94f9459fee61d067922a3f10a6770d34c5fbbd6eb15a2f2522`
  - `C_33a`: authentic upstream `UnitDistance/Ihara/Eight/Signatures/Data.lean` (22 probes) → `1246325021e78e53b2ec3e9b140604414e2ee03efa017a6f5a96e83a4a8dd9f3`
  - `C_84a`: authentic upstream `MarginDirect.lean` + `DirectMarked.lean` → `fef706fe378649d8c6db294f041d302315564ac13dd3353da3fb95d80a1b83a5`

### Gate 3 — Strictly Sequential 3-Way Cross-OS Replay (`PASS`)
Full log in [gate3_results.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate3_results.json): **12/12 `rc = 0`**, **4/4 3-way LF-normalized stdout SHA-256 bit-identical** and matching `manifest.json`, **136/136 built-in NCs rejected**, peak WSL RSS **`531,492 KB` (`519.04 MB`) $\le 2,048\text{ MB}$** (`25.3%` of cap).

| WR | Win `python -B -O` | WSL `python3 -B -O` (RSS) | WSL `julia 1.12.7` (RSS) | 3-Way SHA Match | Built-in NCs |
|---|---|---|---|---|---|
| `c7b_ub` | `679 ms` | `901 ms` (`23,064 KB`) | `4,632 ms` (`487,680 KB`) | **TRUE** | `17/17 × 2` |
| `c102c_ub` | `1,135 ms` | `1,364 ms` (`24,496 KB`) | `8,464 ms` (`531,492 KB`) | **TRUE** | `17/17 × 2` |
| `c33a_lb` | `107 ms` | `368 ms` (`21,916 KB`) | `3,458 ms` (`412,360 KB`) | **TRUE** | `17/17 × 2` |
| `c84a_lb` | `2,032 ms` | `2,140 ms` (`23,644 KB`) | `4,951 ms` (`451,372 KB`) | **TRUE** | `17/17 × 2` |

### Gate 4 — Zero-Shared-Code Clean-Room E3 Mathematical Verification (`3 / 4 PASS`, `1 / 4 FAIL`)
Built from scratch in [gate4_cleanroom_e3.py](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate4_cleanroom_e3.py) using 80-digit outward-rounded `Decimal` (`ROUND_FLOOR`/`ROUND_CEILING`), exact `Fraction`, Bareiss Sylvester leading principal minors, and direct 3D Gaussian-moment radial contraction ([gate4_e3_results.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate4_e3_results.json)):
- **`C_7b` UB (`SOUND_VERIFIED`):** All 3 contiguous regimes `[1, 4e6]`, `[4e6+1, 6.25e8]`, `[6.25e8+1, 3.955e10]` pass contraction (`58.762`, `19.889`, `1.782` > 0) and separation (`421.736`, `1248.105`, `0.639` > 0); all `concrete_conversion` hypotheses verified including `m >= 10^9` and `D + 1 <= 2^40`.
- **`C_102c` UB (`SOUND_VERIFIED`):** `39/39` exact Bareiss Sylvester leading principal minors strictly `> 0` (`W0_new` 9/9, `W1` 13/13, `W5` 6/6, `Q0` 6/6, `Q1` 5/5); independent 3D Gaussian-moment radial kernel $\mathbb{E}_{X \sim \mathcal{N}(0, I_3/2)}[\|X+v\|^{2a}\|X-v\|^{2b}]$ confirms exact degree-10 identity $p_\delta(u) + S(u) \equiv 0$ in $\mathbb{Q}[u]$ with `0` angular leak terms; exact density $\le 0.974381575659$.
- **`C_33a` LB (`SOUND_VERIFIED`):** Exact reconstruction of `[9,3,1,7,4,5]` (`P=29, W=23, b=2^29-1, a=1609367004`), `191*b <= 64*a`, `47/47` `High.label` rows, `35/35` `TypePeriod` shifts, `max p = 9 <= 9`, exact `1 - 3t + 7R = -6.9316e-10 < 0` $\implies A(2) \ge 1073741822/3004733081$.
- **`C_84a` LB (`FAILED_SOUNDNESS`):** Analytic margin (`O_lo = 491.778290977`, `M_hi(N=24) = 63.121066916`, `margin_lo = 2.669e-8 > 1e-8`) reproduces cleanly, **but verbatim upstream `fourier_gap` FAILS (`-0.0363291150 < 0`, `DEF-IOTA-01`) and complex tube preconditions are completely omitted (`DEF-IOTA-02`)**.

### Gate 5 — Hostile Custom Forgery & Live Exploit Probes (`90/90` Standard Rejected; `3` Live Exploits Confirm `DEF-IOTA-01/02`)
Full results in [gate5_probes_results.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate5_probes_results.json), [gate5b_surgical_results.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate5b_surgical_results.json), and [gate5c_live_exploits.json](outputs/wave18_20261216/soundness_referee_24_hunter_iota/gate5c_live_exploits.json):
- **Group A (45 standard hostile probes × 2 engines = 90 sequential runs):** **`90/90` clean `rc = 1` `REJECTED:`** (`0` false accepts, `0` tracebacks, `0` hangs) covering duplicate keys, JSON floats/sci-notation/`NaN`/`Infinity`, Unicode digits (`\u0661`, `\u00b2`), lone UTF-16 surrogates, invalid UTF-8, trailing garbage, bool-as-int, 200-bit `Int64` overflow (`P13`, `P14`), `>512`-bit int, leading `+`, negative/zero denominators, all 4 pin tampers, all 4 live-SOTA equality checks, and 18 deep math tampers across all 4 WRs.
- **Group B (Live Soundness Exploit Probes):**
  - `X04` (submitted `c84a_lb_cert.json`, `a_inv=10763`): `E1 rc=0 PASS`, `E2 rc=0 PASS` — live proof of **`DEF-IOTA-01`**.
  - `X01c` (`a_inv=10650`, `fourier_gap=-0.05886`): `E1 rc=0 PASS`, `E2 rc=0 PASS` — live proof of **`DEF-IOTA-01`**.
  - `X02d` (`max_rel_loss=0.340586 > 1/3`): `E1 rc=0 PASS`, `E2 rc=0 PASS` — live proof of **`DEF-IOTA-02`**.
