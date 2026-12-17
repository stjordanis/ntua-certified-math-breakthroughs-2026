# Independent Hostile Soundness Referee #20 — Pass-1 Adversarial Audit Report (`WR #63` – `WR #66`, Hunter Eta)

**Audit Date (UTC):** `2026-12-17`  
**Audit Cycle:** **Pass-1 Hostile Soundness Audit (`2 / 4 SOUND_VERIFIED`, `2 / 4 REJECTED` on verifier defects; `4 / 4` Raw Certificates Mathematically Sound)**  
**Audited Package (STRICT READ-ONLY):** [`opencode_hunter_eta/`](outputs/wave18_20261216/opencode_hunter_eta/)  
**Manifest SHA-256 (`0` JSON floats, `0` duplicate keys, `13/13` exact matches):** `1ac9268bd04c85628de8df1a2fb7be2d1cfac0919e808c7cfb445803da8b1791` (`6,343 B`)  
**Referee Deliverable Root:** [`soundness_referee_20_hunter_eta/`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/)  
**Machine-Readable Receipt (`0` JSON floats, `0` dup keys):** [`referee20_receipt.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/referee20_receipt.json)

---

## 1. Executive Verdict Summary (`2 SOUND_VERIFIED`, `2 REJECTED`)

> **PASS-1 RULING:**
> - **ALL FOUR RAW MATHEMATICAL CERTIFICATES** (`c68a_lb_cert.json`, `c22a_ub_cert.json`, `c89a_ub_cert.json`, `c81a_ub_cert.json`) ARE **100% MATHEMATICALLY SOUND** AND **INDEPENDENTLY CERTIFIED `4 / 4 PASS`** BY OUR ZERO-SHARED-CODE **CLEAN-ROOM ENGINE-3** VERIFIERS!
> - **`WR #63` (`C_68a` LB)** and **`WR #65` (`C_89a` UB)** pass **EVERY** mathematical, directed-rounding, static/security, overflow, cross-OS replay, Peak RSS, and hostile-probe gate (`16/16` clean `CertRejectError` each) and are stamped **`SOUND_VERIFIED`**!
> - **`WR #66` (`C_81a` UB)** is stamped **`REJECTED`** due to **TWO CRITICAL LIVE `EXIT 0` MATHEMATICAL SOUNDNESS EXPLOITS** (`DEF-ETA-C81A-1` missing `q_shift_lo >= 0` under-bounding `J2` & `J3` by `+1.429 × 10⁻⁵`; `DEF-ETA-C81A-2` missing `shift_G_lo >= 0` under-bounding `pole_ub` by `+2.459 × 10⁻⁶`) PLUS a **LIVE SOTA GATE BYPASS** (`DEF-ETA-C81A-3`) reproduced with **`EXIT 0` (`PASS` + `12/12` NCs)** on **BOTH** Python E1 AND Julia E2!
> - **`WR #64` (`C_22a` UB)** is stamped **`REJECTED`** due to an **UNCAUGHT RUNTIME CRASH** (`DEF-ETA-C22A-1`: `Nu_fejer = 857`, a valid odd Fejér-1 node count `>= D_u + 1 = 856`, passes validation and triggers uncaught `IndexError` in Python E1 line `873` AND uncaught `BoundsError` in Julia E2 line `1130`), plus advisory hardening of `bern_separate` to strictly enforce `B > 0` on `U = 0`.
> - Both rejected WRs require **ZERO changes to their raw certificate JSONs** and need only minimal 2–4 line surgical patches in their E1 & E2 verifiers before Pass-2 re-audit.

| WR # | Constant | Dir | Certified Exact Bound | Live `teorth` SOTA Beaten (`0` PR Collisions) | Clean-Room E3 (Zero Shared Code) | E1 (`Win` & `WSL -B -O`) | E2 (`WSL Julia 1.12.7`) | Hostile Probes (`E1` / `E2`) | Pass-1 Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **#63** | `C_68a` | **LB** | `>= 5275503 / 10^7` (`0.5275503`) | `0.527550005*` (`[Tir2026-68a]`) | **PASS** (`mpmath.iv` 80 dps, `86.22s`) | **PASS** (bit-identical, `14/14` NCs) | **PASS** (`1,742.5 MB`, `14/14` NCs) | **`8/8`** / **`8/8`** clean | **`SOUND_VERIFIED`** |
| **#64** | `C_22a` | **UB** | `<= 8568889 / 10^6` (`8.5688888344`) | `8.568893*` (`[Gu2026]`) | **PASS** (SymPy + CC `860×370`, `74.96s`) | **PASS** (bit-identical, `12/12` NCs) | **PASS** (`1,440.0 MB`, `12/12` NCs) | **`7/8`** (`1 IndexError`) / **`7/8`** (`1 BoundsError`) | **`REJECTED`** (Verifier Crash) |
| **#65** | `C_89a` | **UB** | `<= 30138829 / 10^9` (`0.0301388289534792`) | `0.0301388301229196*` (`[Du2026-89a]`) | **PASS** (`7680²` trace + 16-prime CRT DFT, `137.17s`) | **PASS** (bit-identical, `13/13` NCs) | **PASS** (`1,111.4 MB`, `13/13` NCs) | **`8/8`** / **`8/8`** clean | **`SOUND_VERIFIED`** |
| **#66** | `C_81a` | **UB** | `<= 1038049 / 500000` (`2.07609677056389`) | `2.076299*` (`[Tir2026-81a]`) | **PASS** (`mpmath.iv` 60 dps + strict guards, `1.16s`) | **PASS** (bit-identical, `12/12` NCs) | **PASS** (`519.7 MB`, `12/12` NCs) | **`6/9`** (**`3 EXIT 0`**) / **`6/9`** (**`3 EXIT 0`**) | **`REJECTED`** (Live `EXIT 0` Soundness Exploits) |

---

## 2. Gate 1: Cryptographic Immutability, Manifest, Live Collision & Static Security Audit

1. **Pre- vs. Post-Audit Immutability (`276 / 276` Files 100% Unchanged):**
   - Pre-audit snapshot: [`pre_audit_hashes.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/pre_audit_hashes.json) (`276` files under `opencode_hunter_eta/`).
   - Post-audit snapshot: [`post_audit_hashes.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/post_audit_hashes.json) (`276` files).
   - Diff: **`added = 0, deleted = 0, modified = 0`** (`100%` read-only compliance; Python always run with `-B` and `PYTHONDONTWRITEBYTECODE=1`).
2. **Manifest & Zero-Float JSON Audit:**
   - [`manifest.json`](outputs/wave18_20261216/opencode_hunter_eta/manifest.json) (`6,343 B`, SHA-256 `1ac9268bd04c85628de8df1a2fb7be2d1cfac0919e808c7cfb445803da8b1791`): **`13 / 13` exact SHA-256 & byte-length matches**.
   - Strictly **`0` JSON floats**, **`0` non-finite constants**, and **`0` duplicate keys** across `manifest.json` and all 4 certificate JSONs.
3. **Live `teorth/optimizationproblems` Collision & SOTA Verification (Direct GitHub API Query):**
   - Live open PRs (`8` open PRs: `#1016 (3c)`, `#1010 (31a)`, `#942 (13a)`, `#941`, `#931 (13a)`, `#803 (85a)`, `#771 (70a)`, `#688 (20b/70/20a/25)`): **`0` collisions** with `68a, 22a, 89a, 81a`.
   - Held `WR #1..#62` across all sibling manifests (`opencode_hunter_alpha..zeta`, `teorth_breaker_j`, `lean4_miner_k`, `miplib_closer_c`): **`0` collisions**.
   - Live `main/constants/{68a,22a,89a,81a}.md` verified directly: every claimed live SOTA matches exact upstream (`[Tir2026-68a] = 105510001/200000000`, `[Gu2026] = 8.568893*`, `[Du2026-89a] = 0.0301388301229196*`, `[Tir2026-81a] = 2.076299*`; note `[NW2026-81a]` is a lower bound `1.841801696727904*`, not an upper bound).
4. **Static, Security & Zero-`BigFloat` Audit (ALL 8 Verifiers via [`audit_gate1.py`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/audit_gate1.py)):**
   - **Python E1 (`4/4` files):** `0` `ast.Assert`, `0` float literals, `0` `float()` calls, `0` float `/` divisions (all `/` operators verified to act strictly on `Fraction` or `Path`), `0` non-stdlib imports, `0` `eval`/`exec`/`compile`/`pickle`/`shell=True`, `0` hardcoded OS paths, `0` IP-firewall hits; every `json.loads` enforces `parse_float`, `parse_constant`, `object_pairs_hook`.
   - **Julia E2 (`4/4` files):** `0` `@assert`, `0` `Float16`/`Float32`/`Float64`/`float()`, `0` float literals outside `#=...=#` comments, **`0` `BigFloat`, `0` `setrounding`**, `0` `using`/`import`, `0` `eval`/`include`/`run`, `0` float `/` divisions (all `/` operators in `c68a` act strictly on `Rational{BigInt}`), `0` hardcoded OS paths, `0` IP-firewall hits; all `Int(...)` casts range-checked against `Int64` bounds first (`0` uncaught `InexactError`s across all `2^100` probes!).

---

## 3. Blocking Defects Found (Pass-1 Rejections & Exact Surgical Fixes)

### DEF-ETA-C81A-1 (CRITICAL — Live `EXIT 0` Mathematical Under-Bound Wedge on `WR #66` `C_81a` UB)
- **Affected Files & Exact Lines:**
  - [`verify_c81a_ub_independent.py`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_independent.py#L776-L836) (lines `776–778, 813, 831`)
  - [`verify_c81a_ub_engine2.jl`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_engine2.jl#L899-L953) (lines `899–901, 933, 948`)
- **Mathematical Root Cause:**
  In Eq. (17), $Q(x, y) = \frac{1}{2} + (x - q_{\text{shift}}) y = \frac{1}{2} - \frac{q_{\text{shift}}}{u} + \frac{x}{u}$. Both E1 and E2 compute `q_shift_lo` and check `1/2 - q_shift_lo / U > 0` and `1/2 - q_shift_lo / (U + h) > 0`, **but NEVER check `q_shift_lo >= 0`**. When `q_shift_lo < 0`, $-q_{\text{shift}}/u = +|q_{\text{shift}}|/u > 0$:
  1. `J2_poly` (E1 L831, E2 L948) uses `1/2 + x/U`, **dropping $+|q_{\text{shift}}|/u$ completely** and strictly under-bounding `J2`;
  2. `Gr_p` in `J3` (E1 L813, E2 L933) uses `1/2 - q_shift_lo/(U + h) + x/U = 1/2 + |q_shift_lo|/(U + h) + x/U`, which goes the **wrong direction** since $u \le U + h \implies |q_{\text{shift}}|/u \ge |q_{\text{shift}}|/(U + h)$, strictly under-bounding `J3`!
- **Live Reproducer (`EXIT 0` on BOTH E1 and E2):**
  [`probe_c81a_07_LIVE_EXPLOIT_neg_qshift_wedge.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/forged_probes/probe_c81a_07_LIVE_EXPLOIT_neg_qshift_wedge.json) (`w0_psi = "10000000000"`, `claimed_upper_bound = "2076675/1000000"`):
  - Yields `q_shift_lo = -6.69376 < 0`.
  - Buggy E1/E2 bound: `2.076668366069508`; True sound bound: `2.076682652932818` (**unsound under-bound gap `+1.4287 × 10⁻⁵`**).
  - Forged claim `2.076675` lies strictly inside the unsound wedge yet **BOTH E1 (`25.7s`) AND E2 (`13.5s`) RETURN `EXIT 0` (`PASS` + `12/12` NCs)!**

### DEF-ETA-C81A-2 (CRITICAL — Live `EXIT 0` Mathematical Under-Bound Wedge on `WR #66` `C_81a` UB)
- **Affected Files & Exact Lines:**
  - [`verify_c81a_ub_independent.py`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_independent.py#L674-L688) (lines `674–688`)
  - [`verify_c81a_ub_engine2.jl`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_engine2.jl#L829-L842) (lines `829–842`)
- **Mathematical Root Cause:**
  In `pole_ub` (Eq. 11), the $\epsilon E_v$ cross-term is $\epsilon \int_V^\infty E_v \frac{u - s_G}{u^3}\, dv \le \epsilon I_2 - \epsilon s_G \int_V^\infty E_v u^{-3}\, dv$. Dropping the $-s_G$ term to write `eps * I2` is valid **ONLY if `shift_G_lo >= 0`**. Both E1 and E2 check `U > 2 * shift_G_lo` and `ramp_save_lo > 0`, **but NEVER check `shift_G_lo >= 0`**.
- **Live Reproducer (`EXIT 0` on BOTH E1 and E2):**
  [`probe_c81a_08_LIVE_EXPLOIT_neg_shiftG_wedge.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/forged_probes/probe_c81a_08_LIVE_EXPLOIT_neg_shiftG_wedge.json) (`c_shift = "-2"`, `a = "3/5"`, `claimed_upper_bound = "21056995/10000000"`):
  - Yields `shift_G_lo = -1.36200 < 0`.
  - Buggy E1/E2 bound: `2.105698293506395`; True sound bound: `2.105700752630428` (**unsound under-bound gap `+2.4591 × 10⁻⁶`**).
  - Forged claim `2.1056995` lies strictly inside the unsound wedge yet **BOTH E1 (`27.7s`) AND E2 (`8.5s`) RETURN `EXIT 0` (`PASS` + `12/12` NCs)!**

### DEF-ETA-C81A-3 (HIGH — Live SOTA Gate Bypass on `WR #66` `C_81a` UB)
- **Affected Files & Exact Lines:**
  - [`verify_c81a_ub_independent.py`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_independent.py#L560-L561) & [`verify_c81a_ub_engine2.jl`](outputs/wave18_20261216/opencode_hunter_eta/c81a_ub/verify_c81a_ub_engine2.jl#L720-L721)
- **Live Reproducer (`EXIT 0` on BOTH E1 and E2):**
  [`probe_c81a_09_LIVE_EXPLOIT_worse_than_sota.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/forged_probes/probe_c81a_09_LIVE_EXPLOIT_worse_than_sota.json) (`claimed_upper_bound = "2076300/1000000"` > `[Tir2026-81a]` `2076299/1000000`) returns **`EXIT 0`** on BOTH E1 and E2.
- **Minimal Surgical Fix for `WR #66` (E1 & E2; ZERO changes to `c81a_ub_cert.json`):**
  1. Enforce `require(claimed_ub < Fraction(2076299, 1000000), ...)` in E1 & `req(claimed_ub < big(2076299) // big(1000000), ...)` in E2.
  2. Enforce `require(shift_G_lo >= 0, ...)` (E1 L675) & `req(shift_G_lo >= 0, ...)` (E2 L830).
  3. Enforce `require(q_shift_lo >= 0, ...)` (E1 L777) & `req(q_shift_lo >= 0, ...)` (E2 L900).
  4. Add 3 built-in negative controls covering `w0_psi = "10000000000"`, `c_shift = "-2", a = "3/5"`, and `claimed_upper_bound = "2076300/1000000"` (plus align E2 `parse_exact_rat` to reject raw `BigInt` and cap bit-length at 512 bits).

### DEF-ETA-C22A-1 (BLOCKING — Uncaught `IndexError` / `BoundsError` on Valid Odd `Nu_fejer` in `WR #64` `C_22a` UB)
- **Affected Files & Exact Lines:**
  - [`verify_c22a_ub_independent.py`](outputs/wave18_20261216/opencode_hunter_eta/c22a_ub/verify_c22a_ub_independent.py#L841-L875) (lines `583, 693, 794, 842, 873`)
  - [`verify_c22a_ub_engine2.jl`](outputs/wave18_20261216/opencode_hunter_eta/c22a_ub/verify_c22a_ub_engine2.jl#L1098-L1134) (lines `813, 1052, 1099, 1130`)
- **Root Cause:**
  Both verifiers validate `Nu` in `[4, 4096]` and `Nu >= D_u + 1` without checking `Nu % 2 == 0`, then build `Tu_half` and fill `M_uP` using `half_Nu = Nu // 2`, leaving the center index `half_Nu` uninitialized (`None` / `#undef`) and indexing `Tu_half[Nu - 1 - i]` out of bounds when `Nu` is odd.
- **Live Reproducer:**
  [`probe_c22a_05_odd_Nu857_crash.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/forged_probes/probe_c22a_05_odd_Nu857_crash.json) (`Nu_fejer = 857 >= 856`):
  - **Python E1:** uncaught `IndexError: list index out of range` at line `873` (`src = Tu_half[Nu - 1 - i]`).
  - **Julia E2:** uncaught `BoundsError` at line `1130` (`Tu_half[k, src_i]`).
- **Minimal Surgical Fix for `WR #64` (E1 & E2; ZERO changes to `c22a_ub_cert.json`):**
  1. Immediately after parsing `Nu`, enforce `if Nu % 2 != 0: raise CertRejectError("Nu_fejer must be even")` (or handle the center node `i = half_Nu` explicitly in `Tu_half`, `M_uP`, and loop 7) and add a built-in negative control for odd `Nu_fejer = 857`.
  2. Tighten `bern_separate(B, U)` (E1 L371, E2 L579) from `mn1 > 0 or mx1 < 0` to `mn1 > 0` to directly match `[Gu2026]` §4.1 Item 2 (`B > 0` on `U = 0`; our Clean-Room E3 confirmed this passes with the identical `11` leaves!), and wrap `main()` in clean `CertRejectError` handling (`exit(1)`).

---

## 4. Deep Mathematical Audit & Clean-Room Engine-3 Independent Verification (`4 / 4 PASS` on Raw Certificates)

All 4 Clean-Room Engine-3 scripts share **ZERO code** with Hunter Eta and use independent mathematical backends and algorithms:

1. **`WR #63` (`C_68a` LB) — [`cleanroom_e3_c68a.py`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/cleanroom_e3_c68a.py)** (`mpmath.iv` 80 dps / ~266-bit + exact `Fraction`, `86.22s`): **PASS**
   - Independently verified all 12 `Dyadic(m, e)` outward-rounding primitives (`0` rounding inversions), `dy_neg_ln_iv` odd-series tail, `phi_dy_enclosure` Weierstrass tail, Lemma 6.1 `g_R` monotonicity (`r + 1/r` decreasing on `[R, 1]`), Stage 1 exact degrees `0..1599` (`minA_margin = 1.703e-11`, `minB_margin = 1.561e-11`), gap-free `5,154` `blocks_A` (`[1600, 3571391]`) and `5,264` `blocks_B` (`[1600, 3163234]`) exact Rolle/chord $C^2$ bounds (`h²/8 * max(0, g'')` — exact positive-part sign verified!), Stage 4 exact `Fraction` Tail A (`w_R*(k_A+1) - R = 4.0e-8 > 0`), Stage 5 exact 4-line inductive Tail B (`k >= 3,163,235`), plus `200` random interior spot-checks (`PASS`).
2. **`WR #64` (`C_22a` UB) — [`cleanroom_e3_c22a.py`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/cleanroom_e3_c22a.py)** (SymPy DMP `QQ[u,w]` + exact Bernstein + **Clenshaw–Curtis `860 × 370`** in 384-bit outward-rounded integer intervals, `74.96s`): **PASS**
   - Independently verified exact polynomial divisibility `(1-u) | K` via SymPy `sp.div`, `deg_E = (126, 18)`, `deg_W = 33`, all 6 exact Bernstein checks including **strict `B > 0` on `U = 0`** (`leaves = (2, 1, 10, 74, 11, 1)`), and exact polynomial integration via a **completely different quadrature rule & node count** (Clenshaw–Curtis `860 × 370`, evaluating `E(u, w)` directly from SymPy's quotient polynomial with ZERO `K/(1-u)` division and ZERO manual perturbation formulas): `I = 0.0187527560674026258...` (enclosure width `~ 2⁻²⁵⁹`), `V_tilde = 0.1042000819641465932...`, certifying **`C_22a <= 8.5688888343379 < 8568889/10^6 < [Gu2026] 8568893/10^6`**.
   - **Honest scope check:** `[Gu2026]` smooth closed-braid realization & Shumakovitch slice-Bennequin dependency is accurately disclosed in `HUNTER_ETA_REPORT.md` and `c22a_ub_cert.json`.
   - **Fejér-1 zero-truncation-error check:** Confirmed from first principles that because Gu's $\sqrt{E} \ge \frac{1}{2}(3 E P^2 - E^2 P^6)$ renders the integrand an exact polynomial of degree `(855, 734)` in `(u, s)`, `Nu = 856 >= 855 + 1` and `2*Ns = 736 >= 734 + 2` integrate it with **ZERO analytic truncation error** (no Trefethen Bernstein-ellipse factor needed), and all `SHIFT=192` perturbation bounds (`err_I < 2⁻⁸⁹`) were verified algebraically sound line-by-line!
3. **`WR #65` (`C_89a` UB) — [`cleanroom_e3_c89a.py`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/cleanroom_e3_c89a.py)** (Stage A uncompressed `7,680 × 7,680` matrix trace + Stage B `16`-prime CRT $\mathbb{F}_p$-Character DFT over $\mathbb{Z}_5 \times \mathbb{Z}_2^3$, `137.17s`): **PASS**
   - Stage A explicitly materialized the full `7,680 × 7,680` Red and Blue integer matrices (`R_full`, `B_full = D - R_full`), verified exact symmetry, zero diagonal blocks, `[0, D]` bounds, positive weights, and verified `12/12` per-root traces (`tr((diag(v) @ M)^3) mod 700001`) + shift `g = 17` invariance directly on the uncompressed `7,680 × 7,680` matrix.
   - Stage B independently recomputed the **exact 69/71-digit reduced rational** via `15`-prime CRT (`292`-bit modulus > `252`-bit denominator) + $\mathbb{F}_p$ Abelian Character DFT + blind `16`th check prime (`p = 700781`), achieving **100% bit-exact agreement** with `claimed_c4_exact = 0.0301388289534792... < 30138829/10^9 < [Du2026-89a] 301388301229195/10^16`.
   - **MIT provenance check:** Built strictly from MIT-licensed `SK2026` base (`0` CC-BY-NC-SA leakage), `100%` unconditional.
4. **`WR #66` (`C_81a` UB) — [`cleanroom_e3_c81a.py`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/cleanroom_e3_c81a.py)** (`mpmath.iv` 60 dps / ~200-bit + strict soundness guards, `1.16s`): **PASS**
   - Independently verified all 5 elementary sharpenings (`|E(x)| <= min(5x^2, x^{2/5}/8)`, subtracted small-`k` `c_err`, exact mod-210 `±53/35` discrepancy, exact Jensen ramp bound, exact shift-6 concave digamma tangent) and pinned Chaffin/`[PT2018]` constants (`V = 43.399`, `h = 0.35`, `B_rem = 184158884967281558953693/10^23`, `C in (1.320323, 1.320324)`).
   - Confirmed that on the actual raw certificate `c81a_ub_cert.json`, BOTH missing guards hold safely (`shift_G_lo = +2.04964 >= 0`, `q_shift_lo = +3.27344 >= 0`), certifying **`B_2 <= 2.076096770563895 < 1038049/500000 = 2.076098 < [Tir2026-81a] 2.076299`**.

---

## 5. Sequential Cross-OS Replay & Resource Hygiene Matrix

Executed sequentially via [`run_replays_and_probes.py`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/run_replays_and_probes.py) ([`replays_results.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/replays_results.json)):

| WR # | Constant | Win `python -B -O` | WSL `python3 -B -O` | WSL `julia 1.12.7` Wall | WSL `julia` Peak RSS (`<= 2,048 MB`) | 3-Way Bit-Identical | Built-in NCs (`E1` / `E2`) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **#63** | `C_68a` LB | `EXIT 0` (`44.94s`) | `EXIT 0` (`44.45s`) | `EXIT 0` (`74.74s`) | **`1,742.5 MB`** (`1,784,284 KB`) | **YES** | `14/14` / `14/14` |
| **#64** | `C_22a` UB | `EXIT 0` (`41.31s`) | `EXIT 0` (`32.12s`) | `EXIT 0` (`74.34s`) | **`1,440.0 MB`** (`1,474,600 KB`) | **YES** | `12/12` / `12/12` |
| **#65** | `C_89a` UB | `EXIT 0` (`28.37s`) | `EXIT 0` (`22.74s`) | `EXIT 0` (`20.40s`) | **`1,111.4 MB`** (`1,138,116 KB`) | **YES** | `13/13` / `13/13` |
| **#66** | `C_81a` UB | `EXIT 0` (`23.82s`) | `EXIT 0` (`20.92s`) | `EXIT 0` (`8.38s`) | **`519.7 MB`** (`532,180 KB`) | **YES** | `12/12` / `12/12` |

All `51 + 51 = 102` built-in negative controls passed, and maximum sequential Julia Peak RSS was `1,742.5 MB` (strictly below the `2,048 MB` cap).

---

## 6. Complete 33-Probe Hostile Attack Matrix (`66` Total E1 + E2 Runs)

Generated via [`generate_hostile_probes.py`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/generate_hostile_probes.py) and logged in [`probes_e1_results.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/probes_e1_results.json) & [`probes_e2_results.json`](outputs/wave18_20261216/soundness_referee_20_hunter_eta/probes_e2_results.json):

| WR # | Probe File | Attack Vector | Python E1 Result | Julia E2 Result |
| :--- | :--- | :--- | :--- | :--- |
| **#63** | `probe_c68a_01_nested_dup_key.json` | Nested dup key `'c'` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#63** | `probe_c68a_02_sci_float_upper.json` | Uppercase sci float `9E1` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#63** | `probe_c68a_03_nan_constant.json` | JSON `NaN` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#63** | `probe_c68a_04_int100_overflow.json` | `2^100` int (`InexactError` hunt) | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#63** | `probe_c68a_05_blocksA_gap_1deg.json` | 1-deg gap in `blocks_A[2500]` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#63** | `probe_c68a_06_blocksB_rolle_overwide.json` | Overwide `blocks_B` Rolle attack | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#63** | `probe_c68a_07_tailB_forged_r1_eq_R.json` | Tail B `r1 == R` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#63** | `probe_c68a_08_c_eq_sota.json` | `c == [Tir2026-68a]` SOTA | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#64** | `probe_c22a_01_nested_dup_key.json` | Nested dup key `'d'` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#64** | `probe_c22a_02_sci_float_upper.json` | Uppercase sci float `1E9` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#64** | `probe_c22a_03_nan_constant.json` | JSON `NaN` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#64** | `probe_c22a_04_int100_overflow.json` | `2^100` int in `Z` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#64** | **`probe_c22a_05_odd_Nu857_crash.json`** | **Valid odd `Nu_fejer = 857`** | **`UNCAUGHT_IndexError` (`rc=1`)** | **`UNCAUGHT_BoundsError` (`rc=1`)** |
| **#64** | `probe_c22a_06_insufficient_Ns367.json` | `Ns_fejer = 367` (`2*Ns < D_s+2`) | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#64** | `probe_c22a_07_bernstein_E_tamper.json` | Tampered `g_int[0]` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#64** | `probe_c22a_08_forged_tight_ub.json` | Forged tight UB `8.5688888` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#65** | `probe_c89a_01_nested_dup_key.json` | Nested dup key | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#65** | `probe_c89a_02_sci_float_upper.json` | Sci float `1.048576E6` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#65** | `probe_c89a_03_nan_constant.json` | JSON `NaN` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#65** | `probe_c89a_04_int100_overflow.json` | `2^100` int in `coarse_weights[0]` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#65** | `probe_c89a_05_1ulp_graphon_tamper.json` | 1-ULP tamper `frac_edges[500][20]` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#65** | `probe_c89a_06_asymmetric_Cc.json` | Asymmetric `coarse_matrix` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#65** | `probe_c89a_07_weight_1ulp_tamper.json` | 1-ULP weight tamper | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#65** | `probe_c89a_08_D_2p31_int128_cap.json` | `D = 2^31` (`> 2^30` cap) | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#66** | `probe_c81a_01_nested_dup_key.json` | Nested dup key `'t'` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#66** | `probe_c81a_02_sci_float_upper.json` | Uppercase sci float `1E19` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#66** | `probe_c81a_03_nan_constant.json` | JSON `NaN` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#66** | `probe_c81a_04_int100_overflow.json` | `2^100` int in `P0_euler_head` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#66** | `probe_c81a_05_forged_chaffin_Brem.json` | Tampered pinned `B_rem_upper` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#66** | `probe_c81a_06_forged_CE_quad_4.json` | Forged `C_E_quad = 4 < 5` | `CLEAN_CertRejectError` (`rc=1`) | `CLEAN_CertRejectError` (`rc=1`) |
| **#66** | **`probe_c81a_07_LIVE_EXPLOIT_neg_qshift_wedge.json`** | **Unsound `q_shift=-6.69<0` wedge (`2.076675`)** | **`ACCEPTED_EXIT_0` (`rc=0`)** | **`ACCEPTED_EXIT_0` (`rc=0`)** |
| **#66** | **`probe_c81a_08_LIVE_EXPLOIT_neg_shiftG_wedge.json`** | **Unsound `shift_G=-1.36<0` wedge (`2.1056995`)** | **`ACCEPTED_EXIT_0` (`rc=0`)** | **`ACCEPTED_EXIT_0` (`rc=0`)** |
| **#66** | **`probe_c81a_09_LIVE_EXPLOIT_worse_than_sota.json`** | **Claim `2.076300 >` SOTA `2.076299`** | **`ACCEPTED_EXIT_0` (`rc=0`)** | **`ACCEPTED_EXIT_0` (`rc=0`)** |
