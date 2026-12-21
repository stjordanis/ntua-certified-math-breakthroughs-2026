# Independent Adversarial Mathematical Soundness Referee Audit — Wave-10A Breaker A (All 8 Records)

> **Auditor Role:** Independent Adversarial Mathematical Soundness Referee (zero shared code with Subagent 18)  
> **Audit Date (UTC):** 2026-12-12  
> **Target Under Audit:** [outputs/wave10_20261212/colab_gpu_breaker_a/](outputs/wave10_20261212/colab_gpu_breaker_a/REPORT.md) (read-only)  
> **Ground-Truth Specifications Checked Verbatim:** `corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/{70a,89c,16a,80a,3a}.md` and continuous $L^1/L^2/L^\infty$ definition of `AE-3` ($C_2$)  
> **Epistemic Standard:** `MATH-INV-01..04`, `SEC-INV-01..03`, `AUD-INV-01..03`, `solver-independent-validation`  
> **Machine-Readable Audit Receipt:** [audit_receipt.json](outputs/wave10_20261212/breaker_a_soundness_audit/audit_receipt.json)

---

## Executive Verdict: **8 / 8 `SOUND_VERIFIED`** (0 `CRITICAL_DEFECT_FOUND`, 4 Non-Fatal Technical / Formatting Findings Logged)

Every single one of the **8 claimed records** in [REPORT.md](outputs/wave10_20261212/colab_gpu_breaker_a/REPORT.md) and [world_records_receipt.json](outputs/wave10_20261212/colab_gpu_breaker_a/world_records_receipt.json) was independently re-derived from the verbatim problem definitions and re-certified with **zero shared code** by six standalone clean-room scripts in [scripts/](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/). All **25/25 witness files** matched their manifest SHA-256 digests and byte lengths with zero mismatches and zero unlisted files.

All 8 headline numerical bounds in `REPORT.md` and `world_records_receipt.json` are **mathematically sound and rigorously certified** at **Tier 2** (`MATH-INV-01`). At the same time, the hostile audit identified **four non-fatal defects / strengthenings** (documented transparently below), the most notable being a **1-ULP round-to-nearest formatting error inside `c16a_exact_cert.json`'s `"ub_certified"` field** (`...503` vs true worst endpoint `...503246547...`, properly rounded up to `...504` in `REPORT.md` and `world_records_receipt.json`), and Subagent 18's reliance on non-interval `mp.erfc` with heuristic inflation for `C_80a` (which our clean-room audit completely eliminated using pure-`mpmath.iv` Mills-ratio asymptotics + backward Taylor integration, obtaining 500× tighter enclosures).

| # | Record | Side | Headline Claim (`REPORT.md` / `world_records_receipt.json`) | Clean-Room Independent Verification Result | Formal Verdict | `MATH-INV-01` Tier |
| :- | :--- | :--- | :--- | :--- | :--- | :--- |
| **1** | **`C_70a`** Reverse Brunn–Minkowski | **LB** | $\ge 1.201943368470314467194241139381297080431$ ($n = 10^{40}$) | 100-dps `mpmath.iv` + Robbins: `>= 1.2019433684703144671942411393812970804311469...` (margin `+1.47e-40`; beats `[Pin2026]` finite by `+2.716e-11`, `9.04e-39` below $e^{1/(2e)}$) | **`SOUND_VERIFIED`** | Tier 2 |
| **2** | **`C_89c`** $K_6$ Ramsey Multiplicity | **UB** | $\le 0.740687762935215575117774 \cdot 2^{-14}$ ($p^* = 7575/17468$) | Literal 2048×2048 matrix valid graphon; $8^5$ brute-force $u$-avg exact; zero-mod `int64` pass on $\{0, 1/2, 1\}$; full 32-`x0` 20-prime disjoint-CRT bit-for-bit match on `49/113`, `7575/17468`, and 10 poly points | **`SOUND_VERIFIED`** | Tier 2 |
| **3** | **`C_16a`** BGW Constant on $\mathbb{T}^2$ | **LB** | $\ge 2.1562255281542129561227786454810810172761976288953056451$ | 100-dps `mpmath.iv` (Akiyama–Tanigawa Hurwitz-zeta + brute-force lattice sanity check): `>= ...56451401991` (margin `+4.02e-56`) | **`SOUND_VERIFIED`** | Tier 2 |
| **4** | **`C_16a`** BGW Constant on $\mathbb{T}^2$ | **UB** | $\le 2.1562255281542129561227786454810810172761976288953056504$ | 599/599 intervals zero-gap on $[1, 2^{17}]$, worst endpoint `...56503246547` (margin `+7.53e-56` under `...504`); $K_0=6400$ Abel tail $\le 2.144912128543517053 < 2.15$ | **`SOUND_VERIFIED`** *(see Defect D1 on JSON `...503`)* | Tier 2 |
| **5** | **`C_80a`** Ising Perceptron Capacity | **LB** | $> 833078599739579233689086 / 10^{24}$ (via `[Shm2026]` Thm 1.1) | Pure-`mpmath.iv` 80-dps (ZERO `mp.erfc`!), direct `qh_box`, 160/80/40/20 grid: $f \in [+9.70782900, +9.70782909] \times 10^{-25} > 0$; $F'(q) \in [-0.303, -0.207] < 0$ on full `[Shm2026]` box | **`SOUND_VERIFIED`** *(via `[Shm2026]` Thm 1.1)* | Tier 2 |
| **6** | **`C_80a`** Ising Perceptron Capacity | **UB** | $< 833078599739579233689087 / 10^{24}$ (via `[Shm2026]` Thm 1.1) | Pure-`mpmath.iv` 80-dps (ZERO `mp.erfc`!): $f \in [-1.15995120, -1.15995111] \times 10^{-25} < 0$; `[Fen2026]` calibration exact match | **`SOUND_VERIFIED`** *(via `[Shm2026]` Thm 1.1)* | Tier 2 |
| **7** | **`C_3a`** GHR Sum–Difference Constant | **LB** | $\ge 1.214181425095973803711645348691511$ ($B=20000, N=10^{35}$) | Pure-Python semigroup + 100-dps `mpmath.iv` + Robbins + proven Bertrand cyclic-compression $(4, 16)$ constants: `>= ...915112056` (margin `+2.06e-34`; beats `[Pin2026b]` finite AND $B=13104$ limit!) | **`SOUND_VERIFIED`** | Tier 2 |
| **8** | **`AE-3` ($C_2$)** Second Autocorrelation | **LB** | $\ge 0.9617963905372459371614706037407239158903$ ($n=4{,}640{,}000$) | Exact continuous piecewise-linear integral confirmed (NOT discrete proxy `+7.46e-8` higher!); clean-room 4-prime 28–30-bit `int64` NTT + direct $O(N)$ check matches `S, M_max, N_num, D_den`, reduced rational bit-for-bit on BOTH `4.64M` & `580k` | **`SOUND_VERIFIED`** | Tier 2 |

---

## Cryptographic Integrity Audit (All 25 Witness Files)

- **Script:** [audit_sha256_and_c70a.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_sha256_and_c70a.py)
- **Result:** All **25 / 25** files listed in `world_records_receipt.json`'s `witness_sha256_manifest` exist on disk, match exact byte sizes, match SHA-256 digests bit-for-bit, and there are **0 unlisted files** in `colab_gpu_breaker_a/witnesses/`.

---

## Detailed Per-Constant Adversarial Audit

### 1. `C_70a` LB — Reverse Brunn–Minkowski Constant (`SOUND_VERIFIED`)
- **Verbatim Spec Checked:** [constants/70a.md](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/70a.md) (lines 17–21, 54–59).
- **Clean-Room Script:** [audit_sha256_and_c70a.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_sha256_and_c70a.py) (100-dps `mpmath.iv`).
- **Mathematical Soundness Checks:**
  1. **Admissibility of $n = 10^{40}$:** `70a.md` quantifies over *every* $n \ge 1$ and every pair of centrally symmetric convex bodies $B_1, B_2 \subset \mathbb{R}^n$. Translating $[0, a]^n$ to $[-a/2, a/2]^n$ yields a centrally symmetric cube with identical Minkowski-sum volume against $r B_2^n$, so $n = 10^{40}$ is a valid finite witness.
  2. **Patankar–Szász–Steiner Criterion:** Re-derived from first principles: for any linear $u$ with $|\det u| = 1$, $u(B_1)$ is a zonotope whose $j$-th intrinsic volume is $V_j(u(B_1)) = \sum_{|I|=j} \sqrt{\det G_{I,I}}$ (Gram matrix $\det G = a^{2n}$). By AM–GM and Szász's principal-minor inequality $\bigl(\prod_{|I|=j} \det G_{I,I}\bigr)^{1/\binom{n-1}{j-1}} \ge \det G$ with $\frac{\binom{n-1}{j-1}}{\binom{n}{j}} = \frac{j}{n}$, we obtain $V_j(u(B_1)) \ge \binom{n}{j} a^j$. Retaining the single $j = k_{\mathrm{cube}}$ Steiner term with $n = 2M$, $k_{\mathrm{ball}} = 2L$ cancels $\pi$ identically via $\kappa_{2L} / \kappa_{2M}^{L/M} = (M!)^{L/M} / L!$.
  3. **Robbins (1955) Factorial Bounds:** Verified $\frac{1}{2}\ln(2\pi m) + m\ln m - m + \frac{1}{12m+1} < \ln(m!) < \dots + \frac{1}{12m}$ directly on $m = 1 \dots 20$ and applied in 100-dps outward-rounded `mpmath.iv`.
  4. **Clean-Room 100-dps Numbers:**
     - `[Pin2026]` calibration ($n = 10^{12}$): `[1.201943368443150566994802779735524137828..., 1.201943368443150566994802779735524138178...]`.
     - Breaker A witness ($n = 10^{40}$, $k_{\mathrm{cube}} = 6321205588285576784044762298385391325542$, $\alpha = k_{\mathrm{cube}} / k_{\mathrm{ball}}$): `[1.201943368470314467194241139381297080431146937..., 1.201943368470314467194241139381297080431146937...]`.
     - Strictly exceeds claimed LB `1.201943368470314467194241139381297080431` by `+1.469e-40`, exceeds `[Pin2026]` finite by `+2.71639001994e-11`, and sits `9.0402168e-39` below $\exp(1/(2e)) = 1.201943368470314467194241139381297080440187...$.
- **Non-Fatal Findings & Caveats:**
  - **Minor typo in `c70a_exact_cert.json` line 9:** `analytic_ceiling_exp_inv_2e` ends in `...4398...` rather than true `...440187...` (informational field only; does not affect the certified LB).
  - **Weakness in `verify_c70a_wl.wls`:** Computes `base` in Mathematica significance arithmetic before wrapping `Interval[{Min[lo], Max[hi]}]` rather than strict outward interval arithmetic (our 100-dps `mpmath.iv` independently certifies the bound with true outward rounding).
  - **Scholarly note:** While $n = 10^{40}$ strictly beats `[Pin2026]`'s un-asterisked main-table value (`1.20194336`), its finite $n = 10^{12}$ certificate (`1.201943368443150567`), and its 12-digit prose truncation (`1.20194336847`), it lies strictly inside the single-term cube–ball limit family bounded above by $\exp(1/(2e))$ already proved in `[Pin2026]`'s unreplayed prose.

---

### 2. `C_89c` UB — Ramsey Multiplicity Constant of $K_6$ (`SOUND_VERIFIED`)
- **Verbatim Spec Checked:** [constants/89c.md](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/89c.md) (lines 5–11, 26).
- **Clean-Room Script:** [audit_c89c.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c89c.py).
- **Mathematical Soundness Checks:**
  1. **Graphon Admissibility (Literal $2048 \times 2048$ Matrix):** Built $W(p^*)$ verbatim from `89c.md` line 26 for $(u, v, w, a) \in \mathbb{F}_2^3 \times \mathbb{F}_2^4 \times \mathbb{F}_2^3 \times \mathbb{F}_2$ at $p^* = 7575/17468 \in (0, 1)$. Verified $|Q_4^{-1}(0)| = 6$, $|Q_4^{-1}(1)| = 10$, $F_4 = \{1,3,6,14\} \subset Q_4^{-1}(1)$ all crossing $v_0 \oplus v_2 = 1$, $\psi_4(v, dv) = \psi_4(v \oplus dv, dv)$, full $2048 \times 2048$ symmetry $W = W^T$, all entries in $\{0, 7575/17468, 1\} \subset [0, 1]$, and uniform row counts `(992 zeros, 32 p*'s, 1024 ones)`.
  2. **Normalization & Bipartite-Cut Degree Theorem:** Verified normalization $t_{\mathrm{mono}}(K_6, 1/2) = 2 \cdot (1/2)^{15} = 2^{-14}$ matches `89c.md`. Proved structurally why $\deg f_{\mathrm{Par}}(p) \le 9$: all $p$-weighted edges have $dv \in F_4$, which lies inside the bipartition cut $v_0 \oplus v_2 = 1$; a bipartite subgraph of $K_6$ has at most $3 \times 3 = 9$ edges ($K_{3,3}$).
  3. **Direct Brute-Force $u$-Averaging Identity:** Re-derived the character expansion $W_{ij} = \frac{1}{2} + \frac{2Q_4(dv)-1}{2}(-1)^{\langle du, dw \rangle}$ ($dw \neq 0$) and verified exact `Fraction` equality against brute-force summation over all $8^5 = 32{,}768$ tuples $(0, u_1, \dots, u_5)$ on 12 random $(w, v, a)$ configurations.
  4. **Zero-Shared-Code Exact Contraction:** Built the 27 Q-groups from scratch via 31-bit linear-dependence signatures over all $8^5$ $w$-tuples (no RREF code shared). Passed:
     - **ZERO-MODULO exact `int64`** contraction (all 32 `x0` values) at $p \in \{0, 1/2, 1\}$,
     - **FULL 32-`x0` (no vertex-transitivity assumption) 20-prime disjoint-CRT** (`p < 10^8` strictly disjoint from Breaker A's `134217xxx` primes, with proven overflow-free bound $32 P^2 < 3.2 \times 10^{17} \ll 2^{63}-1$) reproducing BOTH `[Par2026]` ($p = 49/113$: `291642684592835492281149 / 6451130939727446197512699904`) AND Breaker A ($p^* = 7575/17468$: `940835550105526570361692840248298749950051483 / 20811265453938913247998046385366851096361929015296`) bit-for-bit,
     - **10 distinct exact rational evaluations** uniquely determining the exact degree-9 polynomial $f_{\mathrm{Par}}(p)$ over $2^{38}$, with exact improvement `-3.412418095722e-11 * 2^-14` over un-asterisked main-table `[Par2026]`.
  5. Also verified zero `int64` overflow in Subagent 18's `certify_c89c_fast.py` ($32 \times (1.342 \times 10^8)^2 = 5.76 \times 10^{17} < 2^{63}-1$).

---

### 3 & 4. `C_16a` LB & UB — Brezis–Gallouet–Wainger Constant on $\mathbb{T}^2$ (`SOUND_VERIFIED`, with Non-Fatal Defect D1)
- **Verbatim Spec Checked:** [constants/16a.md](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/16a.md) (lines 5–26, 36–37, 47–48).
- **Clean-Room Scripts:** [audit_c16a.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c16a.py) and [audit_c16a_tail.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c16a_tail.py) (100-dps `mpmath.iv`).
- **Mathematical Soundness Checks:**
  1. **Variational Definition & Convexity:** Verified $L = \max_{\delta \ge 1}[4\pi \Theta(\delta) - g(\delta)]$ with $g(\delta) = \ln\delta + \ln(1+\ln\delta)$, $g''(\delta) = -\delta^{-2} - (2+\ln\delta)\delta^{-2}(1+\ln\delta)^{-2} < 0$ for all $\delta \ge 1$, so $\Phi_\mu(\delta) = \frac{1+\mu\delta}{\pi} G(\mu) - g(\delta)$ is strictly convex on $[1, \infty)$ and its maximum on any $[a, b]$ is attained at $\{a, b\}$.
  2. **Row Sums, Hurwitz-Zeta, and Uniform Midpoint-Jensen Proof:** Cross-checked row sums for $G(\mu), S_2(\mu)$ against brute-force lattice summation at $\mu = 1, R = 80$. Independently computed $B_{2r}$ via Akiyama–Tanigawa. Proved $f_a''(x) = \frac{2[(x^2+a^2)^{5/2} - x^5] + a^2 x^3}{x^3(x^2+a^2)^{5/2}} > 0$ for all $x, a > 0$, validating the closed-form midpoint-Jensen bound $\sum_{m=M}^\infty f_a(m) \le \ln\bigl(\frac{u+\sqrt{u^2+a^2}}{2u}\bigr)$ ($u = M - 1/2$).
  3. **LB Witness $\mu^*$ & Calibration:** Reproduced `[Pat2026d]` (`2.156225528154212956122778645...`) and certified Breaker A's exact rational $\mu^*$ (`122110470513647523753797676359038390935857322 / 10^45`) as $L(\delta^*) \in [2.1562255281542129561227786454810810172761976288953056451401991, \dots]$, strictly exceeding the claimed LB `...56451` by `+4.020e-56`.
  4. **599-Interval Zero-Gap Tiling:** Verified exact rational continuity $b_i = a_{i+1}$ across all 599 intervals covering $[1, 131072]$ with **0 gaps**. Maximum endpoint upper bound occurs at interval `idx = 276`: `2.1562255281542129561227786454810810172761976288953056503246547`. This is strictly below the `REPORT.md` & `world_records_receipt.json` UB `...56504` by `+7.535e-56`.
  5. **$K_0 = 6400$ Gauss-Circle Abel-Summation Tail ($\delta \ge 2^{17}$):** Re-derived every sign and constant of Riemann–Stieltjes integration by parts with $U(t) = \pi(\sqrt{t} + 1/\sqrt{2})^2 - 1$, verified $N_{\mathrm{ex}} = 20080 < U(6400) = 20462.1944$, verified strict positivity $C_{\mathrm{tail}} = 0.8582555474 > 0$ (required for monotonicity of $C_{\mathrm{tail}}/\ln\delta$), and verified $\ln D_0 = 11.7835 > e$ (required for decreasing monotonicity of $\frac{\ln\ln\delta}{\ln\delta}$). Certified $L(\delta) \le 2.144912128543517053 < 2.15$ for **ALL** $\delta \ge 2^{17}$.
- **Non-Fatal Defect D1 (1-ULP JSON Round-to-Nearest Formatting Error):**
  - `certify_c16a_exact.py` line 407 wrote `"ub_certified": mp.nstr(core_ub, 56)` (round-to-nearest), serializing `...56503` into `c16a_exact_cert.json` — which is $2.465 \times 10^{-56}$ *below* the actual worst endpoint `...56503246547`. Similarly `"tail_ub"` truncated `...517053` to `...517`. Because `verify_c16a_wl.wls` (line 140), `REPORT.md`, and `world_records_receipt.json` properly rounded **up** to `...56504` (and `< 2.15`), the reported headline UB is **100% SOUND**, but `c16a_exact_cert.json`'s `"ub_certified"` string must not be quoted raw.
  - Also noted minor conservatism cleanup: `certify_c16a_exact.py` line 134 wrote `2*pi/M^3 + 5*pi^2/M^2` (where the $O(e^{-2\pi M})$ excess over `2*pi/M^3` is strictly absorbed by the $+\pi^2/M^2$ slack in `5*pi^2/M^2`); our clean-room audit used `3*pi/M^3 + 5*pi^2/M^2`.

---

### 5 & 6. `C_80a` LB & UB — Ising Perceptron Capacity Threshold (`SOUND_VERIFIED`, via `[Shm2026]` Thm 1.1)
- **Verbatim Spec Checked:** [constants/80a.md](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/80a.md) (lines 5–38).
- **Clean-Room Scripts:** [audit_c80a.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c80a.py) (80-dps pure-`mpmath.iv`, ZERO `mp.erfc`) and [audit_c80a_uniqueness_and_cal.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c80a_uniqueness_and_cal.py).
- **Mathematical Soundness Checks:**
  1. **Exact Krauth–Mézard Equations & Stein Derivatives:** Independently derived $\partial_{\hat{q}} f = \frac{1}{2}(q - G_1(\hat{q}))$, $\partial_q f = \frac{1}{2}(\hat{q} - \alpha G_2(q))$, and envelope derivative $\frac{df}{d\alpha} = \mathbb{E}[\ln H(c Z)] < 0$.
  2. **All 4 Birnbaum / Mills-Ratio Tail Bounds ($|z| \ge 15$):** Proved $H(u) > \frac{u}{u^2+1}\phi(u)$ for all $u > 0$, verified every constant and sign in `g1_tail`, `t1_tail`, `g2_tail`, `t2_tail` (including explicitly proving $\ln\sqrt{2\pi} + \ln(cz + 1/(cz)) < 2z + 2$ for all $z \ge 15$ when $c \in (1, 2)$). Confirmed even order $P = 22$ guarantees $t^{22} \ge 0$ for valid Taylor Lagrange integration.
  3. **Strict Uniqueness & Monotonicity Proved Across Full `[Shm2026]` Box:** On the entire rectangle $\alpha \in [0.833078599, 0.833078600], q \in [0.563948, 0.563950]$, proved in pure `mpmath.iv`:
     - $G_2'(q) \in [13.201, 13.859] > 0$,
     - $G_1'(\hat{q}) \in [0.06336, 0.06869] > 0$,
     - $F'(q) = \alpha G_1'(\hat{q}) G_2'(q) - 1 \in [-0.30321, -0.20697] < 0$,
     - $f'(\alpha) = T_2 \in [-1.08677802, -1.08677802] < 0$.
     This rigorously guarantees a unique fixed point $q(\alpha)$ and unique root $\alpha_\star$ on `[Shm2026]`'s entire box.
  4. **Zero-`mp.erfc` Pure-`mpmath.iv` Endpoint Certification (160/80/40/20 Disjoint Grid, Direct `qh_box = a_iv * G2(q_box)`):**
     - `[Fen2026]` LB (`8330785997395/10^13`): $f \in [+8.610943173110e-14, +8.610943173115e-14] > +8.57 \times 10^{-14}$ (PASS).
     - `[Fen2026]` UB (`8330785997396/10^13`): $f \in [-2.256837025373e-14, -2.256837025368e-14] < -2.22 \times 10^{-14}$ (PASS).
     - Breaker A LB (`833078599739579233689086/10^24`): $F(q_L) > 2.5649 \times 10^{-23} > 0 > -2.5648 \times 10^{-23} > F(q_R)$, $f \in [+9.70782899736 \times 10^{-25}, +9.70782909075 \times 10^{-25}] > 0$ (width $9.34 \times 10^{-33}$, 500× tighter and strictly inside Breaker A's interval!).
     - Breaker A UB (`833078599739579233689087/10^24`): $F(q_L) > 2.5648 \times 10^{-23} > 0 > -2.5649 \times 10^{-23} > F(q_R)$, $f \in [-1.15995120112 \times 10^{-25}, -1.15995110773 \times 10^{-25}] < 0$ (strictly inside Breaker A's interval!).
- **Non-Fatal Technical Finding D2 & Epistemic Caveat:**
  - **D2 (Strengthened proof):** Subagent 18's `certify_c80a_fast.py` enclosed $H(u)$ via non-interval `mp.erfc` with a heuristic $1 \pm 10^{-76}$ inflation (and `verify_c80a_wl.wls` used $1 \pm 10^{-72}$) and constructed `qh_box = [qh_L.a, qh_R.b]` implicitly assuming $G_2' > 0$. Our clean-room audit replaced `mp.erfc` with a 100% pure-`mpmath.iv` proven alternating Mills-ratio series at $u = 20$ + strictly positive backward Taylor integration (zero cancellation) and computed `qh_box = a_iv * G2(q_box)` directly, confirming both endpoints rigorously.
  - **Epistemic bridge caveat (already disclosed in `REPORT.md` & `80a.md`):** The transfer from the certified 24-digit Krauth–Mézard root $\alpha_\star$ to the Ising perceptron capacity $C_{80} = \alpha_\star$ rests on `[Shm2026]` Theorem 1.1 (same conditional bridge as `[Fen2026]`).

---

### 7. `C_3a` LB — Gyarmati–Hennecart–Ruzsa Sum–Difference Constant (`SOUND_VERIFIED`)
- **Verbatim Spec Checked:** [constants/3a.md](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/3a.md) (lines 5–9, 40–41, 46–47).
- **Clean-Room Script:** [audit_c3a.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c3a.py) (pure Python semigroup + 100-dps `mpmath.iv`).
- **Mathematical Soundness Checks:**
  1. **Direct First-Principles Alphabet Construction:** Rebuilt $\langle 4, 5 \rangle$ directly via $4u + 5v$, verified Frobenius set $\{1,2,3,6,7,11\}$, and built $M, M+M, M-M, \kappa_{\mathrm{sum}}, \kappa_{\mathrm{diff}}$ in pure Python without NumPy. Confirmed exact counts:
     - `[Pin2026b]` ($B = 13104$): $|M| = 9762$, $|M+M| = 22866$, $|M-M| = 26209$, $n_0 = 367754137957285538018148$, $L = 169333710531632437801745855912$.
     - Breaker A ($B = 20000, w = (2215, 2216), N = 10^{35}$): $|M| = 16658$, $|M+M| = 36658$, $|M-M| = 40001$, exact symmetry $\kappa_{\mathrm{diff}}(-d) = \kappa_{\mathrm{diff}}(d)$, unambiguous exact integer floors yielding $n_0 = 3677541796545723895824971994031354$ and $L = 1693337043709947537161207186612635174816$.
  2. **Rigorous Proof of Finite Two-Temperature Cyclic Compression Constants:** Independently proved:
     - Symmetric type class $T \subseteq U_L - U_L$ in $\mathbb{Z}^N$ via exact pairing of $+r$ and $-r$ witnesses (giving both $u, v$ exact cost $L$).
     - Chernoff generating-function upper bound $|U_L + U_L| \le y^{-2L} Z_{\mathrm{sum}}(y)^N$.
     - Ruzsa random linear projection $\varphi_c: \mathbb{Z}^N \to \mathbb{Z}/p\mathbb{Z}$ for a Bertrand prime $p \in (|T|+2B, 2(|T|+2B)]$ + dilation $V = 2A_c$ gives $0 \in V \subset \mathbb{Z}_{\ge 0}$, $|V-V| < 2\max(V)+1$ (automatic since all elements are even), $|V - V| > |T|/2$ (by second-moment/Cauchy–Schwarz on collision pairs), $|V + V| \le 2|U_L + U_L|$, and $2\max(V) + 1 \le 4p - 3 < 8(|T| + 2B) < 9|T| < 16|T|$.
     - Therefore $C_{3a} \ge 1 + \frac{\ln|T| - \ln 4 - \ln S_{\mathrm{ub}}}{\ln|T| + \ln 16}$ holds unconditionally (and naive interval evaluation is strictly conservative).
  3. **Clean-Room 100-dps Numbers:**
     - Certified lower bound: `1.21418142509597380371164534869151120564226...` (strictly exceeds `world_records_receipt.json`'s `...91511` by `+2.056e-34` and `REPORT.md`'s `...915`!).
     - Strictly beats `[Pin2026b]`'s finite $N = 10^{25}$ seed (`1.21418142509597371019318991270...`) by **`+9.3518455436e-17`**, AND **even strictly beats `[Pin2026b]`'s $N \to \infty$ asymptotic limit at $B = 13104$** (`1.21418142509597371019898034837...`) by **`+9.3512665000e-17`**!

---

### 8. `AE-3` ($C_2$ at $n = 4{,}640{,}000$ & $580{,}000$ Bins) — Second Autocorrelation Constant (`SOUND_VERIFIED`)
- **Exact Continuous Definition Checked:** $C_2 = \sup_{f \ge 0,\, f \not\equiv 0} \frac{\|f * f\|_2^2}{\|f * f\|_1 \, \|f * f\|_\infty}$.
- **Clean-Room Script:** [audit_c2_ae3.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c2_ae3.py).
- **Critical Formula Check (Piecewise-Linear Continuous Integral vs Discrete Proxy):**
  - For $f = \sum_{i=0}^{n-1} a_i \mathbf{1}_{[i, i+1)}$ ($a_i \ge 0$), $g = f * f$ is continuous and piecewise linear on $[0, 2n]$ with $g(0) = g(2n) = 0$ and $g(r+1) = c_r = \sum_{i+j=r} a_i a_j$ ($0 \le r \le 2n-2$).
  - Integrating $( (1-s)u + sv )^2$ over $[0,1]$ yields $\frac{u^2 + uv + v^2}{3}$. Summing over $[0, 2n]$ with $g(0)=g(2n)=0$ yields:
    $$\|f * f\|_{L^2(\mathbb{R})}^2 = \frac{1}{3}\left(2\sum_{r=0}^{2n-2} c_r^2 + \sum_{r=0}^{2n-3} c_r c_{r+1}\right), \quad \|f * f\|_{L^1} = S^2, \quad \|f * f\|_{L^\infty} = \max_r c_r = M_{\max}.$$
  - Verified directly against exact `Fraction` piecewise integration on multiple test vectors, and confirmed that `verify_c2_ntt_crt.c`, `verify_c2_gmp_kronecker.c`, and `verify_c2_wl.wls` ALL implement the **exact continuous piecewise-linear formula** $(2\sum c_r^2 + \sum c_r c_{r+1}) / (3 S^2 M_{\max})$ — **NOT** the inflated discrete proxy $\sum c_r^2 / (S^2 M_{\max})$ (which would falsely inflate $C_2$ by `+7.460e-8` on `4.64M` and `+4.775e-6` on `580k`!).
- **Independent Zero-Float Clean-Room Recomputation:**
  - Verified SHA-256 of `c2_4.64M_int.bin.gz` (`64384de2...`) and `c2_580k_int.bin.gz` (`92e96d67...`).
  - Decompressed and checked exact lengths (`4,640,000` and `580,000`), nonnegativity (`min = 0, max = 1,000,000,000`), and exact height sums $S$.
  - Ran clean-room **4-prime 28–30-bit NumPy `int64` exact NTT** (`p = 167772161, 469762049, 754974721, 1107296257`, completely disjoint from Breaker A's 62-bit primes; $p^2 < 2^{61} < 2^{63}-1$ zero overflow; unconditional CRT headroom $a_{\max} S = 5.4582 \times 10^{22} \ll P_0 P_1 P_2 = 5.9502 \times 10^{25}$!).
  - **0 / 9,279,999** 4th-prime check failures; exact conservation $\sum c_r = S^2$; exact direct $O(N)$ Python big-int recomputation at `argmax = 8,556,895` (`M_max = 604908059940366824352`) and 8 random lags passed 100%.
  - **Bit-for-bit exact match** on `S`, `M_max`, `N_num`, `D_den`, `num_reduced`, `den_reduced`, and `C2_floor_40digits` (`0.9617963905372459371614706037407239158903` for `4.64M`; `0.9617963888312636512920124229459086068404` for `580k`).

---

## Non-Fatal Code Hygiene Finding (D3 & D4)
- **D3 (`AUD-INV-03` Path Portability):** Several of Subagent 18's archived scripts (`certify_c89c_fast.py`, `certify_c16a_exact.py`, `certify_c80a_fast.py`, `certify_c80a_final.py`, `certify_c3a_exact.py`, `verify_c16a_wl.wls`, `verify_c80a_wl.wls`, `verify_c3a_wl.wls`) hardcode Subagent 18's scratch path (`[REDACTED_LOCAL_PATH]`) instead of `Path(__file__).resolve().parent`. Does not affect mathematical validity of any certificate, but should be parameterized before any public release.
- **D4 (`verify_c70a_wl.wls` Interval Wrapping):** Minor weakness in the secondary WL15 check for `C_70a` (significance arithmetic wrapped in `Interval` post-hoc); fully superseded by both Python 80-dps `mpmath.iv` and our clean-room 100-dps `mpmath.iv` outward-rounded interval verification.

---

## Clean-Room Referee Verification Scripts Created
1. [audit_sha256_and_c70a.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_sha256_and_c70a.py) — 25/25 SHA-256 manifest check + 100-dps `C_70a` audit.
2. [audit_c89c.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c89c.py) — Literal 2048×2048 graphon check + $8^5$ brute-force $u$-avg + zero-mod `int64` + full 32-`x0` 20-prime disjoint-CRT `C_89c` audit.
3. [audit_c16a.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c16a.py) — 100-dps `C_16a` LB + all 599 zero-gap intervals UB audit.
4. [audit_c16a_tail.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c16a_tail.py) — 100-dps `C_16a` $K_0 = 6400$ Gauss-circle Abel-summation tail audit.
5. [audit_c80a.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c80a.py) — 80-dps pure-`mpmath.iv` (ZERO `mp.erfc`) `C_80a` 24-digit LB & UB audit.
6. [audit_c80a_uniqueness_and_cal.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c80a_uniqueness_and_cal.py) — Strict uniqueness $F'(q) < 0$ across full `[Shm2026]` box + `[Fen2026]` calibration.
7. [audit_c3a.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c3a.py) — Pure-Python semigroup + 100-dps `mpmath.iv` `C_3a` audit.
8. [audit_c2_ae3.py](outputs/wave10_20261212/breaker_a_soundness_audit/scripts/audit_c2_ae3.py) — Continuous piecewise-linear $C_2$ derivation check + 4-prime 28–30-bit `int64` NTT + direct $O(N)$ audit on `580k` & `4.64M`.
