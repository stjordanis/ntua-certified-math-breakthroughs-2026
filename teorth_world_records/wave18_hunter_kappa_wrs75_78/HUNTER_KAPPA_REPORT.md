# Wave-18 OpenCode Chinese/Free Pure-Math Hunter Kappa (`WR #75` – `WR #78`) — Pass-2 Final

**Portfolio Advancement:** `74/74` across `62` constants → **`78/78` across `66` distinct constants** on [`teorth/optimizationproblems`](https://github.com/teorth/optimizationproblems).  
**Pass-2 Soundness Remediation (Referee #27):** All Referee #22, #24, and **#27 (`DEF-KAPPA-01..03` & `NOTE-KAPPA-01..02`)** findings closed cleanly (`WR #77` `c1c_lb/` kept **100% untouched**; `c31b_ub_cert.json` & `c88b_ub_cert.json` kept **100% immutable**; all 4 underlying mathematical bounds unchanged). Zero floats anywhere (including `manifest.json` and `opencode_kappa_receipts.jsonl`), zero `ast.Assert`/`@assert`, zero Julia `using`/`import`, zero external Python dependencies, strict RFC-8259 JSON parsers, `s.isascii() and s.isdigit()` guards, `parse_bounded_int`/`to_bounded_i128` guarding every Julia narrowing cast, NIST-verified pure-Base SHA-256 pinning, and **`228/228` combined adversarial rejections** (`146` built-in + `82` external forged-JSON runs including Referee #27's live `s88_13_surgical_4zeta_le_1.json` PoC exploit).  
**Pre-Finalization Live Upstream Re-Audit:** `main` commit `965c866653906f1a4bf5373ff30e21528bca0b3c`, `79` live open PRs audited. `0` collisions with the `62` previously held constants (`WR #1`–`WR #74`). `WR #75` (`1d` LB) and `WR #77` (`1c` LB) have **`0` competing PRs**; `WR #76` (`31b` UB) and `WR #78` (`88b` UB) **strictly beat BOTH `main` AND live open PRs `#1097` and `#1098`**!  
**Provenance & Firewall:** `100%` clean `Apache-2.0` / `CC-BY-4.0` / `MIT` / peer-reviewed published / original (`0` `CC-BY-NC-SA`), `100%` OpenCode Go Chinese/Free ideation & adversarial peer review at `\$0.00` overage (`0` American models, `0` Codex CLI calls, `0` browser actions).

---

## 1. Executive Summary of New World Records (`WR #75` – `WR #78`)

| WR | Constant | Side | Live `teorth` SOTA (and Open PR) | **New Certified Record** | Exact Improvement | License / Scope | Tier (`MATH-INV-01`) |
|---|---|---|---|---|---|---|---|
| **#75** | **$C_{1d}$** (Signed 3rd Autoconvolution) | LB | `1000000000081/750000000000` (`4/3 + 1.080e-10`, `[Kir2026b]`; `0` LB PRs) | **`1000000000093/750000000000`** (`4/3 + 1.240e-10`) | **`+1/62500000000` (`+1.60e-11`, `+14.81%` excess over `4/3`)** | `Apache-2.0` (`[Tom2026]` v13 GitHub) / `CC-BY-4.0` (Zenodo `doi:10.5281/zenodo.23715661`); `[Kir2026b]` `MIT` — **Conditional (`unconditional: false`)** | Tier 2 (Zero-float outward-interval transfer witness) |
| **#76** | **$C_{31b}$** (4-Letter Chvátal–Sankoff) | UB | `0.677442958697` (`[NW2026-31b]`); PR `#1097`: `677442958690899/10^15` | **`6774429586908987/10000000000000000`** (`0.6774429586908987`) | **`-6.100284e-12` vs exact `[NW2026-31b]` base (`-3e-16` vs PR `#1097`)** | `MIT` (`[NW2026-31b]`/`[Son2026h]`) — **Conditional (`unconditional: false`)** | Tier 2 (Exact `atanh` KL redistribution + covering audit) |
| **#77** | **$C_{1c}$** (Barnard–Steinerberger) | LB | `0.4103781957225154566209597054433848433062...` (`[Sag2026]`; `0` PRs) | **`0.4103781957225154566209597054434251855826`** | **`+100855691 / (2.5 × 10^39)` (`+4.03422763e-32`)** | **100% Original** — **Unconditional (`unconditional: true`)** | Tier 2 (Exact rational Heaviside + Bernstein witness) |
| **#78** | **$C_{88b}$** (Bounded Gaps Between Many Primes) | UB | `3.8075` (`[Sta25]`); PR `#1098`: `380723573/10^8` | **`3807235707/1000000000`** (`3.807235707`) | **`-264293/10^9` (`-0.000264293` vs `[Sta25]`; `-2.3e-8` vs PR `#1098`)** | **100% Peer-Reviewed Published** (`[Pol14b]`, `[BW14]`, `[BI17]`, `[Sta25]`) — **Unconditional (`unconditional: true`)** | Tier 2 (Exact rational Harman sieve + Kuhn 16-simplex witness) |

> [!NOTE]
> **Epistemic & Conditional Scope Consistency (`MATH-INV-01`):** `WR #77` (`C_1c` LB) and `WR #78` (`C_88b` UB) are **100% unconditional** (`"unconditional": true` consistently across `manifest.json`, cert JSONs, E1, and E2). `WR #75` (`C_1d` LB, conditional on `[Tom2026]` Prop 6.12 2,048-part certificate under `Apache-2.0` on `tejasvi/autocorrelation-lower-bounds@v13` / `CC-BY-4.0` on Zenodo `doi:10.5281/zenodo.23715661`; `[Kir2026b]` `MIT`) and `WR #76` (`C_31b` UB, conditional on `[NW2026-31b]` 626M-state `MIT` witness) explicitly enforce `"unconditional": false` across `manifest.json`, cert JSONs, E1, and E2 (and reject `"unconditional": true` in built-in `NC-09` and external hostile probe `09`). Zero `CC-BY-NC-SA` provenance anywhere.

---

## 2. Pass-2 Surgical Remediation of Referee #27 Findings (`DEF-KAPPA-01..03`, `NOTE-KAPPA-01..02`)

Independent Hostile Soundness Referee #27 Pass 1 verified **all `4/4` underlying mathematical World Records TRUE via clean-room Engine 3 (`4/4` E3 PASS)** and stamped `WR #76` (`C_31b`) and `WR #77` (`C_1c`) `SOUND_VERIFIED`, while raising 3 surgical verifier/provenance defects and 2 minor hygiene notes. Every item is closed and machine-verified in Pass 2:

1. **`DEF-KAPPA-01` CLOSED (`WR #75` `C_1d` LB — Outward-Rounding Sign in `Z2_max_hi`):**
   - Full line-by-line audit of every `ceil_div`, `floor_div`, and interval product across [verify_c1d_lb_independent.py](c1d_lb/verify_c1d_lb_independent.py) and [verify_c1d_lb_engine2.jl](c1d_lb/verify_c1d_lb_engine2.jl) confirmed `Z2_max_hi` was the sole sign-inverted endpoint.
   - Fixed in BOTH E1 (`two_cx_r_fac = two_cx_r_iv[1] if cos_max_hi >= 0 else two_cx_r_iv[0]`) and E2 (`two_cx_r_fac = cos_max_hi >= 0 ? two_cx_r_iv[2] : two_cx_r_iv[1]`), ensuring 100% sign-exact outward rounding everywhere.
2. **`DEF-KAPPA-02` CLOSED (`WR #78` `C_88b` UB — Live PoC Exploit `4*zeta > 1` + `[BI17]` Lemma 5 Domain):**
   - Enforced exact `[Sta25]` Lemma 20 $n_3$-primality precondition **`4 * zeta > 1`** AND `[BI17]` Lemma 5 domain check **`0 <= (theta - 1/2 - 7/300) * 120/17 < 2/95`** in BOTH [verify_c88b_ub_independent.py](c88b_ub/verify_c88b_ub_independent.py) and [verify_c88b_ub_engine2.jl](c88b_ub/verify_c88b_ub_engine2.jl), with [c88b_ub_cert.json](c88b_ub/c88b_ub_cert.json) kept **100% immutable**.
   - Added built-in **`NC-19_4zeta_le_1`** (injecting Referee #27's exact `xi1 = "7/20"` exploit where `4*zeta = 0.9797... < 1`) in BOTH E1 and E2 (`19/19 REJECTED`).
   - **Live Rejection Receipt against Referee #27's Exact PoC File** (`s88_13_surgical_4zeta_le_1.json` — see [Referee #27 report](referee_27_receipts/REFEREE_27_HUNTER_KAPPA_REPORT.md), read-only):
     - **Engine 1 (`python -B -O verify_c88b_ub_independent.py`):** `rc = 1`, stdout `REJECTED: Precondition failed: [Sta25] Lemma 20 requires 4*zeta > 1`, `0` stderr.
     - **Engine 2 (`wsl julia --startup-file=no verify_c88b_ub_engine2.jl`):** `rc = 1`, stdout `REJECTED: Precondition failed: [Sta25] Lemma 20 requires 4*zeta > 1`, `0` stderr.
3. **`DEF-KAPPA-03` CLOSED (`WR #75` `C_1d` LB — Upstream License Attribution):**
   - Corrected `[Tom2026]` license metadata from `MIT` to **`Apache-2.0` (`tejasvi/autocorrelation-lower-bounds@v13`) / `CC-BY-4.0` (Zenodo `doi:10.5281/zenodo.23715661`)** (while keeping `[Kir2026b]` as `MIT`, still `0` `CC-BY-NC-SA`) consistently across [c1d_lb_cert.json](c1d_lb/c1d_lb_cert.json), E1, E2, [manifest.json](manifest.json), and this report (`tomar_upstream_sha256` unchanged at `9f46ece8e416624e22b89214557aeb4631dd6add24a8731322ac329ba1105ca7`).
4. **`NOTE-KAPPA-01` & `NOTE-KAPPA-02` CLOSED:**
   - Synchronized top header docstrings in `C_31b` and `C_88b` E1/E2 to exact finalized bounds (`6774429586908987/10^16` and `3807235707/10^9`), updated the `[BI17]` citation label from Lemma 1 to **Lemma 5**, and corrected the Referee number (`#27`) in Section 5 below.
   - `WR #77` (`c1c_lb/`) remained **100% untouched** (`0` bytes changed across all 3 files).

---

## 3. Mathematical Breakthroughs & Adversarial Peer-Review Catch

### WR #75 — $C_{1d}$ Lower Bound ($C_{1d} \ge 1000000000093 / 750000000000 = 4/3 + 1.240 \times 10^{-10}$)
- **Constant-Sign Quartic Chebyshev Lemma (`10240 -> 5120`, exact $2\times$ saving):** Because the optimal dual residual $r(t) = 1 - p(t) \ge 0$ on each cell $[a, b]$ has even-multiplicity interior contacts and endpoint contacts only at $\{a, b\}$, the monic nodal quartic $P(t) = \prod_{j=1}^4 (t - s_j)$ has constant sign $\sigma = (-1)^{k_b} \in \{\pm 1\}$ across $[a, b]$. Shifting to $Q(t) = P(t) - \sigma u / 2$ preserves monicity ($Q[x_0,\dots,x_4] = 1$) while halving the sup-norm on $\{|P| \le u\}$ to $u/2$, yielding sublevel length $s \le (64 u)^{1/4}$ and $\int_{\mathrm{cell}} |P|\,d\omega \ge m^5 / 5120$.
- **Clean 1-Band Symmetric Interior Trimming (`[-239/500, 239/500]`):** On bottleneck pairs (`524` of `155,520`), restricting positive quadrature to $[-a_{\mathrm{trim}}, a_{\mathrm{trim}}]$ ($a_{\mathrm{trim}} = 239/500$) guarantees inner mass $\omega([-a_{\mathrm{trim}}, a_{\mathrm{trim}}]) > \frac{1}{4} - 2(1 - 2 a_{\mathrm{trim}}) = 81/500$ while shrinking the uncentered order-5 interlacing exponential factor from $e^{\pi |\Im p'|}$ to $e^{2\pi a_{\mathrm{trim}} |\Im p'|}$. *(Adversarial peer review by `opencode-go/beam-contributor` caught an inverted weighted-Jensen exponent in an earlier 2-band draft, motivating this simpler, 5-line, 100% bulletproof 1-band trimmed proof!)*
- **124 Type-E Excluded Primary Arcs + 155,520 Active Pairs:** Exact Machin-computed $\pi$ and sign-exact binary fixed-point outward-rounded interval arithmetic (`S = 2^64`) certify `124` Type-E excluded arcs (`j = 66..189`, `1,024` sub-arcs, checking both $\Re(v S) - |v| E_S > 0$ and piecewise-linear bathtub $< 0$) and all `180 × 864 = 155,520` active pairs against `1,792` older boxes across all `25` Tomar auxiliary ellipses via exact 2-level hierarchical tile bounding (`tomar_upstream_sha256 = 9f46ece8...`).

### WR #76 — $C_{31b}$ Upper Bound ($C_{31b} \le 6774429586908987 / 10^{16}$)
- **Mechanism:** Four-letter zero-gap-modification run-shortening KL redistribution (`h = 7, b = 13, a = 3, k = 15`) applied to `[NW2026-31b]`'s certified `S**^{red}_{7,7}` witness (`z = 1617/10000`, $\lambda = 2762742772/10^{10}$, `s2r_7_7_z1617_witness.u32` SHA-256 `b301b499...`, pinned `UPSTREAM_PIN_SHA256 = 8e7b1789...`).
- **Verification:** Exact 65-term `atanh` rational log enclosures, 120-term positive series + exact geometric tail, exact `t = 0..15` slice-mass identities, direct $Z(0) < 0$ check, and deterministic zero-float Covering Lemma replay on $S^{**}_{3,3}$ (`op1=26 op2=35 kdiv1=20 rejections=0`) and $S^{**}_{7,7}$ (`op1=25 op2=35 kdiv1=17 rejections=0`), certifying $C_{31b} \le 0.677442958690898627\ldots < 6774429586908987/10^{16}$ (strictly beating BOTH `[NW2026-31b]` `main` AND live open `PR #1097` `677442958690899/10^{15}`).

### WR #77 — $C_{1c}$ Lower Bound ($C_{1c} \ge 0.4103781957225154566209597054434251855826$)
- **Mechanism:** 100% original, 100% unconditional 72-bit dyadic 1-spike (`s = 2^{-140}`) degree-24 piecewise-polynomial test function in local shifted coordinates $v = x - a_i$ over single power-of-2 denominator $2^{155}$ (eliminating odd denominators in distributional derivative jumps).
- **Verification:** Exact Heaviside distributional derivative-jump autocorrelation across all `73` lag breakpoints (with exact end-of-support zero self-check) + exact de Casteljau Bernstein nonnegativity for $h \ge 0$ (`0` splits) and $g(t) \ge T_{\mathrm{cert}}$ across all `35` lag cells covering `[0, 1]` (`1` split), strictly beating `[Sag2026]` (pinned `SOTA_PIN_SHA256 = 364bbb26...`) by `+4.03422763e-32`.

### WR #78 — $C_{88b}$ Upper Bound ($C_{88b} \le 3807235707 / 10^9 = 3.807235707$)
- **Mechanism:** 100% unconditional, peer-reviewed-only (`[Pol14b]`, `[BW14]`, `[BI17]` Lemma 5, `[Sta25]` Lemma 20, pinned `THEOREMS_PIN_SHA256 = 6b4fe8af...`) critical-limit Harman sieve ($\omega = 1/79 - 10^{-12}$, $\delta = 10^{-14}$, $\xi_1 = 107/316$, $\xi_2 = 32/79 - 10^{-11}$, $\xi_3 = 32/79$, $\theta = 1/2 + 2\omega = 0.525316455694\ldots$, with exact `4*zeta > 1` and `0 <= eta_bi < 2/95` preconditions dynamically enforced).
- **Exact Kuhn 16-Subsimplex Hermite–Hadamard Bound:** Dynamically enumerates all $5! = 120$ permutations (`rho5 = 4`, `rho6 = 20`, `total = 24`), proves $E_{\mathrm{sorted}}(\xi_2) = \operatorname{conv}(v_0,\dots,v_4)$ by exact anti-diagonal facet duality and barycentric reconstruction, verifies $\operatorname{Vol}_4 = |\det|/24 = \frac{125}{3456}\eta^4$, and evaluates the exact Kuhn $n = 2$ (`16` equal-volume sub-simplices) Hermite–Hadamard convexity upper bound for strictly convex $f(b) = \exp(-\sum_{i=1}^5 \log b_i)$ on $\mathbb{R}_{>0}^5$, certifying $c_1 \in [1.783413\times 10^{-6}, 1.783668\times 10^{-6}]$ and $C_{88b} \le 3.807235706524\ldots < 3807235707/10^9$ (strictly beating BOTH `[Sta25]` `3.8075` AND live open `PR #1098` `3.80723573`).

---

## 4. Pass-2 Static Audit, Sequential 3-Way Cross-OS Replay & 228/228 Adversarial Suite

- **Static AST + Regex + Strict-JSON Audit:** **`TOTAL_STATIC_ISSUES = 0`** across all 12 cert/verifier files, `manifest.json`, and `opencode_kappa_receipts.jsonl`.
- **Sequential 3-Way Cross-OS Replay (`Win Py -B -O` == `WSL Py3 -B -O` == `WSL Julia 1.12.7 --startup-file=no`):**

| WR | Subdir | 3-Way Bit-Identical | Win Py | WSL Py3 (RSS) | WSL Julia (RSS) | Built-In NCs | 3-Way Stdout SHA-256 |
|---|---|---|---|---|---|---|---|
| #75 | `c1d_lb` | **YES (`100%`)** | `32.27s` | `31.09s` (`86.3 MB`) | `68.97s` (`1,143.8 MB`) | `18/18` × 2 | `6d0eb5a083dcc9d6738c30945bd40279af842183c92917c514b07f5b8bb8130f` |
| #76 | `c31b_ub` | **YES (`100%`)** | `2.42s` | `2.83s` (`22.9 MB`) | `4.52s` (`351.7 MB`) | `18/18` × 2 | `ab1b2e74b94be13c5c68e6a492688dcd27a0eca9e8b0402b5bd30afe23c42533` |
| #77 | `c1c_lb` | **YES (`100%`)** | `31.13s` | `32.42s` (`22.2 MB`) | `7.31s` (`381.8 MB`) | `18/18` × 2 | `170ef5daf25a921140f279faf409a68c62d2afd86db89d9ca0728ac02f13b6b0` |
| #78 | `c88b_ub` | **YES (`100%`)** | `0.20s` | `0.53s` (`21.8 MB`) | `4.66s` (`362.9 MB`) | `19/19` × 2 | `618671c4e697855623ec3269f127079edc980b6efb4657fe69fa98ebc3cec8f0` |

- **Peak WSL RSS:** **`1,143.8 MB`** (`1,171,264 KB <= 2,097,152 KB` cap — `904 MB` headroom).
- **External Hostile Forged-JSON Probe Suite (`41` probes × `2` engines = `82` fresh sequential CLI runs, including live Referee #27 PoC `s88_13_surgical_4zeta_le_1.json`):**
  - **Engine 1 (`Win python -B -O`):** **`41/41`** cleanly rejected (`rc = 1`, `REJECTED:`, `0` stderr).
  - **Engine 2 (`WSL julia --startup-file=no`):** **`41/41`** cleanly rejected (`rc = 1`, `REJECTED:`, `0` stderr).
  - **Combined Adversarial Rejections:** **`228/228`** (`146` built-in + `82` external hostile).
- **OpenCode Go Chinese/Free Receipts (`\$0.00` overage):** `6` logged calls (`2` PASS on `opencode-go/beam-contributor` — ideation + adversarial peer review; `4` backend timeouts on `glm-5.3-flash` / `kimi-k3.1-pro`; `0` American models, `0` Codex CLI, `0` browser actions).

---

## 5. Exact Pass-2 SHA-256 Digest Table (15 Files — Ready for Independent Hostile Soundness Referee #27 Pass-2 Promotion)

| File | Bytes | Pass-2 Status | SHA-256 |
|---|---:|---|---|
| [c1d_lb_cert.json](c1d_lb/c1d_lb_cert.json) | 597,954 | Updated (`DEF-KAPPA-03`) | `4020448ce0839ebe228c0f051319e499581b6acf33e2a22f8a4062f88d61a56a` |
| [verify_c1d_lb_independent.py](c1d_lb/verify_c1d_lb_independent.py) | 56,478 | Updated (`DEF-KAPPA-01/03`) | `fc4972ed7fc8c4938b6f40ffc882443f00fa3aaa65f063facd21ab35d6149cf8` |
| [verify_c1d_lb_engine2.jl](c1d_lb/verify_c1d_lb_engine2.jl) | 65,641 | Updated (`DEF-KAPPA-01/03`) | `6f9ad8b1a3e2c4aef4ced9befebd5e153f8fbdf726b23dd8282dade4037dd464` |
| [c31b_ub_cert.json](c31b_ub/c31b_ub_cert.json) | 2,484 | **IMMUTABLE** | `43fb8bcbd1b6160628238be7b6fcfb0e0e6cee81c95486a0bd13c419789fc00b` |
| [verify_c31b_ub_independent.py](c31b_ub/verify_c31b_ub_independent.py) | 33,953 | Updated (`NOTE-KAPPA-01`) | `01aed53df3073e31976d7120618acb765cc34390218017172e4a6d8d8f15ae58` |
| [verify_c31b_ub_engine2.jl](c31b_ub/verify_c31b_ub_engine2.jl) | 37,246 | Updated (`NOTE-KAPPA-01`) | `d31f142aaf0bd137b0694e5851c46e7c71f84c024cbb403391e339b12fc5e0db` |
| [c1c_lb_cert.json](c1c_lb/c1c_lb_cert.json) | 15,337 | **100% UNTOUCHED** | `0584ede80a5e52126e6f31778f14c9373f3ecdc44647c6ace5500f9a611de45b` |
| [verify_c1c_lb_independent.py](c1c_lb/verify_c1c_lb_independent.py) | 27,417 | **100% UNTOUCHED** | `d641be439e784a5b23fc42e75a9826b9f2c8ad4e25e23ef664c1987717b4858e` |
| [verify_c1c_lb_engine2.jl](c1c_lb/verify_c1c_lb_engine2.jl) | 31,935 | **100% UNTOUCHED** | `27043fb0f2db8c4bc487c8ad7f65695227a23a5a0e43d891069a02eab0d80ff5` |
| [c88b_ub_cert.json](c88b_ub/c88b_ub_cert.json) | 5,081 | **IMMUTABLE** | `94e2d489993a13932d59d678d29c77792e335c1849407cf5f83504524d325ffd` |
| [verify_c88b_ub_independent.py](c88b_ub/verify_c88b_ub_independent.py) | 33,845 | Updated (`DEF-KAPPA-02`, `NOTE-KAPPA-01/02`) | `a5f028db5e50f7fd2ad5754a981d7f85f59e8f53650d8c751ddbcfe146ea221d` |
| [verify_c88b_ub_engine2.jl](c88b_ub/verify_c88b_ub_engine2.jl) | 38,554 | Updated (`DEF-KAPPA-02`, `NOTE-KAPPA-01/02`) | `29769acfac84e9b097415ec6425bc1281bd998c21c6c2d6081e4bea6b9697afa` |
| [manifest.json](manifest.json) | 14,734 | Updated (Pass-2) | `0693943ed9083a62de38fe72f87e5367229b2b3ecefbdcef111b25280a4f4bf0` |
| [opencode_kappa_receipts.jsonl](opencode_kappa_receipts.jsonl) | 1,510 | **IMMUTABLE** | `c0f07879355ecad389548e7fbad6b81fd18b00165895f1cba43f2f07ea088424` |
| [HUNTER_KAPPA_REPORT.md](HUNTER_KAPPA_REPORT.md) | — | Updated (Pass-2 final report) | Verified in Pass-2 delivery summary |
