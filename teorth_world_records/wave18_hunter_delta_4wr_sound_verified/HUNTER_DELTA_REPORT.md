# Wave-18 Pure-Math Hunter Delta — Final Certification & Pass-2 Remediation Report (`WR #51` – `WR #54`)

- **Date (UTC):** 2026-12-17 (Pass-2 Referee #14 Remediation Complete)
- **Live `teorth/optimizationproblems` Audit:** Verified 2026-12-17 (`0` competing open PRs across all four target constants; `0` collisions with held `WR-1`–`WR-50`).
- **IP & Cost Policy Compliance:** 100% pure public open mathematics ONLY (`0` proprietary/solver files referenced). OpenCode Go direct HTTPS used **strictly Free/Chinese models (`0` American models, `\$0.00` billed cost)**; Codex Desktop CLI (`gpt-6-luna`, `--sandbox read-only`) used `2` deep-ideation runs (`57% -> 63%`; final shared quota `65%`, `35%` remaining, well below the `90%` cap).
- **Status:** **4/4 BRAND-NEW WORLD RECORDS DUAL-ENGINE CERTIFIED + ALL REFEREE #14 PASS-1 DEFECTS & POLISH ITEMS CLOSED (`8/8` LIVE FORGED EXPLOITS REJECTED, ALL 5 RAW CERTIFICATE/BASIS JSONS IMMUTABLE & BIT-IDENTICAL — READY FOR HOSTILE REFEREE #14 PASS 2 -> v1.5 PUBLIC RELEASE).**

---

## 1. Executive Summary of World Records (`WR #51` – `WR #54`)

| Slot | Constant | Field | Prior Live `teorth` WR | **New Certified WR (Exact Rational)** | Margin Over Live WR | Engine 1 (Pure Python `std` / `-O` / WSL `-O`) | Engine 2 (Pure-Stdlib Julia `--startup-file=no`) | Static Audit |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **WR #51** | **`C_96a` UB** | Extremal Graph Theory (Flag Algebras) | `< 0.33841*` `[NW2026-96a]` | **`< 33839/100000 = 0.338390`** (root `0.338389976883`) | **`-0.000020`** (`-0.000110` vs `[Xia2026b]`) | **PASS** (`127.9s`/`130.9s`/`65.3s`, 3-way bit-identical, `10/10` NC) + **Engine 3 Xiang PASS** (`61.8s`) | **PASS** (`42.0s`, `1.32 GB` RSS, canonical basis + `3/3` graphons + `7/7` e2e NC) | **PASS** (`0` floats/asserts) |
| **WR #52** | **`C_17a` UB** | Ramsey Theory | `< 3.424434455*` `[NW2026-17a]` | **`< 3421997331/10^9 = 3.421997331 < 3.422`** | **`-0.002437124`** (breaks `3.422`!) | **PASS** (`507.7s`/`465.7s`/`337.3s`, 3-way bit-identical, `10/10` NC) | **PASS** (`172.5s`, `2.99 GB` RSS, 512-bit MPFR, `5/5` NC) | **PASS** (`0` floats/asserts) |
| **WR #53** | **`C_57b` LB** | Complex Analysis (Landau's Constant) | `>= 261/500 = 0.5220*` `[NW2026-57b]` | **`>= 209/400 = 0.5225`** (`R = 209/200`) | **`+0.0005`** (`+0.0015` vs `[Kaw2026-57b]`) | **PASS** (`585.6s`/`500.5s`, bit-identical, `10/10` NC) | **PASS** (`73.7s`, `626 MB` RSS, fixed MPFR directed rounding, `10/10` NC) | **PASS** (`0` floats/asserts) |
| **WR #54** | **`C_47a` LB** | Harmonic Analysis (2D Maximal Operator) | `> 1.7072190420678*` `[NW2026-47a]` | **`> 17074484668471/10^13 = 1.7074484668471`** | **`+0.0002294247793`** (`5.3x` `[NW2026-47a]`'s gain, `130` fewer atoms!) | **PASS** (`12.8s`/`11.8s`, bit-identical, X==Y sweep, `11/11` NC) | **PASS** (`4.6s`, `672 MB` RSS, exact `summary` keys, `5/5` NC) | **PASS** (`0` floats/asserts) |

---

## 2. Detailed Mathematical Results & Honest Tier-2 Disclosures

### WR #51 — `C_96a` UB: Caccetta–Häggkvist Directed Triangle Constant (`C_96a < 33839/100000`)
- **Verbatim Constant Definition (`constants/96a.md`):**
  $$C_{96} := \sup\left\{ \frac{\delta^+(D)}{|V(D)|} : D \text{ is a finite simple oriented graph containing no directed } 3\text{-cycle } C_3 \right\}.$$
- **Breakthrough Mechanism:** Full-`B` primal-dual interior-point optimization (`opt_c96a_fullB.py`) jointly tuning all 43 exact integer Cholesky PSD blocks, 1,429 out-regularity multipliers, 242 AM–GM feedback arc set cones, and linear `F_6` induction multipliers (`lin_f5_nz == []`).
- **Exact Certified Witnesses:**
  - Exact affine root: $c_{\text{root}} = \frac{2491571271111778070519}{7363017350750646920000} \approx 0.338389976883 < \frac{33839}{100000} = 0.338390$ (attained on graph row `H_28`).
  - Across all `6,583` unlabelled 6-vertex graphs: `0/6,583` `F` violations (`max F = -0.00275758`), `0/6,583` `F'` violations (`max F' = -0.02082067`), exact global affine monotonicity ($F'' \equiv 0$) for all $c \ge 33839/100000$.
  - `43/43` PSD blocks certified strictly positive definite via exact rational $LDL^T$ / Sylvester checks; `242/242` CKLS AM–GM cones satisfy $4 p w \ge \mu^2$ with unique indices and valid premise $1077/1250 \le \beta \le 1$; `3/3` adversarial out-regular graphons (`iter-C4`, `G8^wt`, `iter-G5`) pass sign checks in BOTH Engine 1 and Engine 2.
- **Triple-Engine Verification:**
  - Engine 1 (`c96a_ub/verify_c96a_ub_independent.py`): `CERTIFIED_PASS`, 3-way Windows `python` / Windows `python -O` / WSL `python3 -O` bit-identical (`10/10` negative controls rejected including `NC9_unsound_beta_below_ckls`).
  - Engine 2 (`c96a_ub/verify_c96a_ub_engine2.jl`): `ENGINE2_JULIA_PASS` (`42.0s`, independent canonical basis re-enumeration across all `6,583` graphs & rooted bases, exact schema whitelisting, duplicate-index guards, `3/3` adversarial graphons, `7/7` end-to-end negative controls rejected).
  - Bonus Engine 3 (`refs/c96a/xia_verify_f6_exact.py`, Xiang's unmodified upstream verifier): `Q.E.D. 100% VERIFIED WITH ZERO TOLERANCE` (`61.8s`).
- **Honest Tier-2 Disclosure:** All finite algebraic/PSD/cone/graph inequalities are 100% exact rational zero-float machine-verified. The bound on $C_{96a}$ is conditional on the published feedback arc set bound $\beta(G) \le \frac{1077}{1250}\gamma(G)$ of `[CKLS2015]` and the unrefereed $\mathcal{F}_6$ flag-algebra reduction of `[Xia2026b]` (identical upstream dependencies as `[Xia2026b]` and `[NW2026-96a]`).

---

### WR #52 — `C_17a` UB: Diagonal Ramsey Exponential Growth Constant (`C_17a < 3421997331/10^9 < 3.422`)
- **Verbatim Constant Definition (`constants/17a.md`):**
  $C_{17}$ is the limit (if it exists) of $R(k)^{1/k}$ as $k \to \infty$ (our theorem bounds $\limsup_{k \to \infty} R(k)^{1/k}$).
- **Exact Certified Witnesses:**
  - Exact rational exponent: $c^* = \frac{1230224395290983}{10^{15}}$ (`30` contiguous anti-cycle intervals, `961` diagonal rows / `302,933` exact weight steps, `865,237` cached `L(t)` arguments audited).
  - 60-digit dual-engine enclosure of $\exp(c^*)$ (exact 60-digit floor & ceiling verified in both Engine 1 and Engine 2):
    $$\exp(c^*) \in [3.421997330228439338287292287190465745371327428967527358358208,\; 3.421997330228439338287292287190465745371327428967527358358209] < \frac{3421997331}{10^9} < 3.422.$$
- **Dual-Engine Verification:**
  - Engine 1 (`c17a_ub/verify_c17a_ub_independent.py`): `CERTIFIED_PASS`, 3-way Windows `python` / Windows `python -O` / WSL `python3 -O` bit-identical (`10/10` negative controls rejected, binary $2^{300}$ + decimal $10^{90}$ transcendental cross-check).
  - Engine 2 (`c17a_ub/verify_c17a_ub_engine2.jl`): `ENGINE2_JULIA_PASS` (`172.5s`, `2.99 GB` peak RSS, arbitrary-bit opposite-direction rational-to-MPFR 512-bit conversion across all `865,237` cached `L(t)` arguments, `[Gu2026]` calibration PASS, `5/5` negative controls rejected).
- **Honest Tier-2 Disclosure:** All rational recursions, anti-cycle interval dominance checks, and transcendental enclosures are 100% zero-float dual-certified. The bound on $\limsup R(k)^{1/k}$ is conditional on `[CFW2026]` (Section 2) and Propositions 3.2, 3.5 & Lemma 3.6 of `[Gu2026]` (identical upstream dependency as `[Gu2026]` and `[NW2026-17a]`).

---

### WR #53 — `C_57b` LB: Landau's Constant (`C_57b >= 209/400 = 0.5225`)
- **Verbatim Constant Definition (`constants/57b.md`):**
  For holomorphic $f : \mathbb{D} \to \mathbb{C}$ normalized by $f'(0) = 1$, $L_f$ is the radius of the largest disk contained in $f(\mathbb{D})$, and $L := \inf_{f \in \mathcal{F}} L_f$.
- **Exact Certified Witnesses:**
  - Degree-6 radial-energy Lemma 1 at exact ceiling `M_K = 35`, `r = 93/100`, `K = 8649/1400000`, `T0 = 761899947/500000000`, `T1 = 192151839/125000000`, `T2 = 2319562439/1000000000`, rescaled inradius **`R = 209/200 = 1.0450`** ($L \ge 209/400 = 0.5225$).
  - `6` contiguous slabs spanning $h \in [0, 1391/1000]$, `4,142` total tree nodes, **`2,074` certified leaves** (`23` 2-point + `2,051` 4-point + `0` pruned).
- **Dual-Engine Verification:**
  - Engine 1 (`c57b_lb/verify_c57b_lb_independent.py`): `CERTIFIED_PASS` (pure-integer 64/128-bit Størmer/atanh/Taylor + symbolic Degree-6 Lagrange inversion, `python` & `python -O` bit-identical, `10/10` negative controls rejected).
  - Engine 2 (`c57b_lb/verify_c57b_lb_engine2.jl`): `ENGINE2_JULIA_PASS` (`73.7s`, `626 MB` peak RSS, strictly outward-directed 256-bit GNU MPFR rounding with precomputed `RoundDown`/`RoundUp` denominator squares, arbitrary-bit `bf_dn`/`bf_up`, `K >= 4 && f >= 1`, exact-key schema + `prune` guard, `10/10` negative controls rejected).
- **Honest Tier-2 Disclosure:** All Lemma 1 inequalities, $|l_n|$ bounds, disjoint-arc integrations, and all `4,142` branch-and-bound nodes are 100% zero-float dual-certified. The bound on $L$ is conditional on the hyperbolic-density reduction, Degree-6 radial-energy Lemma 1 ($1 \le M_K \le 35$), and decoupled two-sector $S^1$ disjoint-arc theorem of `[Gu2026]` and `[Kaw2026-57b]` (`C57bLandauCore.lean`, identical analytic framework as `[NW2026-57b]`).

---

### WR #54 — `C_47a` LB: Centered 2D Square Hardy–Littlewood Maximal Constant (`C_47a > 17074484668471/10^13`)
- **Verbatim Constant Definition (`constants/47a.md`):**
  $c_2$ is the smallest constant such that $|\{x \in \mathbb{R}^2 : M_2 f(x) > \alpha\}| \le (c_2/\alpha)\|f\|_{L^1(\mathbb{R}^2)}$ for all $f \in L^1(\mathbb{R}^2)$ and $\alpha > 0$, where $M_2$ is centered over axis-aligned closed squares $Q(x, r)$.
- **Exact Certified Witnesses:**
  - `4,552` distinct strictly positive rational atoms (`130` fewer than `[NW2026-47a]`) and `27,740` witness rectangles.
  - Exact periodic ratio $q = \frac{361123945259488611767830639093}{211499176854400000000000000000} \approx 1.707448466847193020$.
  - Finite $N \times N$ tiling (`N = 10^16, h = 2, eps = 10^-30`) gives exact finite smeared $L^1(\mathbb{R}^2)$ ratio $((N - 2h)^2 / N^2) q = \frac{2257024657871802017929215196888552284792064023611767830639093}{1321869855340000000000000000000000000000000000000000000000000} \approx 1.707448466847191654 > \frac{17074484668471}{10^{13}}$.
- **Dual-Engine Verification:**
  - Engine 1 (`c47a_lb/verify_c47a_lb_independent.py`): `CERTIFIED_PASS` (`12.8s`/`11.8s`, `python` & `python -O` bit-identical, X-sweep == Y-sweep exact integer area, `11/11` negative controls rejected).
  - Engine 2 (`c47a_lb/verify_c47a_lb_engine2.jl`): `ENGINE2_JULIA_PASS` (`4.6s`, `672 MB` peak RSS, exact `summary` key set + `fixed_measure_area_ceiling` + `claim_decimal_13`, `5/5` negative controls rejected).
- **Honest Tier-2 Disclosure:** 100% unconditional finite explicit $L^1(\mathbb{R}^2)$ lower bound (elementary finite smeared tiling lemma `[Ald2011]`/`[Lin2026]`/`[Tom2026]` Lemma 6.2, formalized in Lean 4 by `[Kawane47a2026]`).

---

## 3. Pass-2 Static AST Audit & Cryptographic Integrity Table

Verified via `scratch/hostile_self_audit.py` (`ALL_STATIC_AUDITS_PASS: true`) & `scratch/verify_manifest_integrity.py` (`ALL_FILES_AND_SHA256_MATCH: true`, `IP_FIREWALL_CLEAN: true`, `0` JSON floats across all 6 JSON files including `manifest.json`). **All 5 raw certificate/basis JSON files are 100% UNCHANGED from Pass 1.**

| WR Slot | Relative Path | Bytes | SHA-256 | Pass-2 Audit Status |
| :--- | :--- | ---: | :--- | :--- |
| WR #51 | [c96a_ub/c96a_ub_cert.json](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/c96a_ub_cert.json) | 587,753 | `f4a96d091763a8f6bd1ca721ff8308f3cb3fc910cce5b61d2f984a6dcb5faa87` | UNCHANGED (`0` JSON floats) |
| WR #51 | [c96a_ub/f6_basis_graphs.json](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/f6_basis_graphs.json) | 618,013 | `307cdb46cce615566bfb38e0e026ddcf47b480527767f33fe61edb1c06401515` | UNCHANGED (`0` JSON floats) |
| WR #51 | [c96a_ub/verify_c96a_ub_independent.py](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_independent.py) | 53,048 | `cbda6105dfb509acc6246b46d2f9fc8bc79a25aef73a527da831ee46d6dbb9fe` | Pass-2 AST PASS (`10/10` NC) |
| WR #51 | [c96a_ub/verify_c96a_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_delta/c96a_ub/verify_c96a_ub_engine2.jl) | 55,720 | `1a1d4a3e4d1c8a15a3a64f92eec26560d738269faa53a50af9defaeae783a4d8` | Pass-2 Static PASS (`7/7` e2e NC) |
| WR #52 | [c17a_ub/c17a_ub_cert.json](outputs/wave18_20261216/opencode_hunter_delta/c17a_ub/c17a_ub_cert.json) | 4,564 | `d2c2b0e77976048ba9789839973baf4b53b1f07291fd3f1d50b2aa28ce845729` | UNCHANGED (`0` JSON floats) |
| WR #52 | [c17a_ub/verify_c17a_ub_independent.py](outputs/wave18_20261216/opencode_hunter_delta/c17a_ub/verify_c17a_ub_independent.py) | 32,880 | `8619d1325c10861af31d8c2dbf8b49a862cc318f14483f3a3560646109b2f3b7` | Pass-2 AST PASS (`10/10` NC) |
| WR #52 | [c17a_ub/verify_c17a_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_delta/c17a_ub/verify_c17a_ub_engine2.jl) | 23,978 | `38993e1f33813901a015d171fb0c9cb4e1722dc4a2235a8e16b9cb2998d975a7` | Pass-2 Static PASS (`5/5` NC) |
| WR #53 | [c57b_lb/c57b_lb_cert.json](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/c57b_lb_cert.json) | 325,932 | `c2e36a017d0dbd3a9430103921ccc318cd242d02b72d251703b39d35a1d931b2` | UNCHANGED (`0` JSON floats) |
| WR #53 | [c57b_lb/verify_c57b_lb_independent.py](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_independent.py) | 44,739 | `701cfe34ed37705fcda27a559ea461d589a7d4eba9a7b2f206b5df78ab914691` | UNCHANGED AST PASS (`10/10` NC) |
| WR #53 | [c57b_lb/verify_c57b_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_delta/c57b_lb/verify_c57b_lb_engine2.jl) | 55,337 | `c0bb79034fd0c9125591767c85d15690cc4a3f4fc41392751c9fc4a6e34c235d` | Pass-2 Static PASS (`10/10` NC) |
| WR #54 | [c47a_lb/c47a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_delta/c47a_lb/c47a_lb_cert.json) | 8,895,533 | `7a4373dc9164f50a7a0455b0558edf4eb23dd528aad82631576aa493a77b107a` | UNCHANGED (`0` JSON floats) |
| WR #54 | [c47a_lb/verify_c47a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_delta/c47a_lb/verify_c47a_lb_independent.py) | 23,644 | `8b06906d589d8c58de56309521f49e79177df6e27a86d74ee1345ad66d3af1e0` | UNCHANGED AST PASS (`11/11` NC) |
| WR #54 | [c47a_lb/verify_c47a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_delta/c47a_lb/verify_c47a_lb_engine2.jl) | 20,306 | `c1f1affb92324397cbbe88d1f610b7fdebf9d727b5f685600cbbcc564590e6ad` | Pass-2 Static PASS (`5/5` NC) |

---

## 4. Pass-2 Referee #14 Live Forged Exploit Re-Test Receipt (`8/8 REJECTED`)

Executed via `scratch/run_ref14_4_exploits.py` (`scratch/pass2_exploit_probe_results.json`):

| Referee #14 Forged Exploit | Engine 1 (`python -O`) | Engine 2 (`julia --startup-file=no`) |
| :--- | :--- | :--- |
| `P96a_1_unsound_beta_1076_1250` | **REJECTED** (`rc=1`, `37.67s`) | **REJECTED** (`rc=1`, `17.16s`: `unsound beta below CKLS 1077/1250 or above 1`) |
| `P96a_2_dup_ckls_g2_overwrite` | **REJECTED** (`rc=1`, `45.36s`) | **REJECTED** (`rc=1`, `27.97s`: `duplicate ckls_g2 index`) |
| `P57b_1_vacuous_4pt_K0` | **REJECTED** (`rc=1`, `2.44s`) | **REJECTED** (`rc=1`, `10.20s`: `4pt requires K >= 4 and f >= 1`) |
| `P57b_1b_vacuous_4pt_f0` | **REJECTED** (`rc=1`, `1.67s`) | **REJECTED** (`rc=1`, `9.02s`: `4pt requires K >= 4 and f >= 1`) |

---

## 5. OpenCode Chinese/Free, Codex (`gpt-6-luna`), & Compute Transparency Receipt

- **OpenCode Go Direct HTTPS (`POST https://opencode.ai/inference/go/openai/v1/chat/completions`):**
  - **American Models Used:** **`0`** (100% compliant with Owner Directive 2026-12-17).
  - **Billed Cost:** **`\$0.00`** (`\$0.254030` Go allowance equivalent across `9,163` prompt tokens & `39,687` completion tokens; complete ideation responses from `kimi-k3.1-pro`, `deepseek-v4-pro`, `glm-5.3`).
- **ChatGPT / Codex Desktop CLI (`gpt-6-luna`, `--sandbox read-only`):**
  - **Calls:** `2` pure-math ideation runs (`57% -> 63%`; final shared quota `65%`, `35%` remaining; `0` additional calls during Pass-2 patching).
- **Compute Hygiene & Transparent WSL Peak RSS (`/usr/bin/time -v`):**
  - Executed strictly on local Windows PC + WSL Ubuntu-20.04 (`0` remote machines touched; Julia jobs run sequentially in WSL).
  - Measured WSL Engine 2 Julia peak RSS: **`C_17a` `2,988,044 KB` (`2.99 GB`; `3.10 GB` in Referee #14)**, `C_96a` `1,353,600 KB` (`1.32 GB`), `C_47a` `687,836 KB` (`672 MB`), `C_57b` `640,908 KB` (`626 MB`).
  - Measured WSL Engine 1 `python3 -O` peak RSS: `C_96a` `71,100 KB` (`69 MB`), `C_17a` `373,564 KB` (`365 MB`).
