# Wave-18 OpenCode Pure-Math Hunter Alpha — Final Report (World Records `#45–#49`)

**Date (UTC):** 2026-12-16  
**Workspace Root:** `outputs/wave18_20261216/opencode_hunter_alpha/`  
**Live GitHub Audit:** 40 open PRs on `teorth/optimizationproblems` scanned on 2026-12-16 — **0 competing open PRs** touching `constants/20c.md`, `constants/75a.md`, `constants/53a.md`, or `constants/12a.md` (PR #688 touches only `20a/20b/25a/70a`).  
**Collision Audit:** **0 collisions** with our existing 44 held WRs (`teorth_breaker_j/manifest.json`) and **0 collisions** with sibling `edbaf570` (`C_71a`, `C_57b`).  
**IP & Security Compliance:** 100% pure open mathematics; `0` secrets logged; `0` JSON floats across all 5 certificates; `0` `ast.Assert`, `0` float literals/calls, `0` `eval`/`exec`/`compile`/`pickle`/`shell=True`, `0` hardcoded drive paths across all 5 Python and 5 Julia Engine 2 verifiers.

---

## Executive Summary of 5 Brand-New Dual-Certified World Records (`#45–#49`)

| WR ID | Constant | Side | Prior Live `teorth` Record | **New Certified Bound** | Margin / Gain | Epistemic Tier (`MATH-INV-01`) | Dual Verification (`Python`, `Python -O`, `Julia`) |
| :---: | :---: | :---: | :--- | :--- | :--- | :--- | :--- |
| **WR #45** | `C_20c` | UB | `< 5.8989*` (KLS14) / `< 7.9365*` (`[BK2026]`) / `< 2.5195` (univ.), `[Iqb2026r]` | **`< 5.8981`** (`5.89802624`) / **`< 7.9354`** (`7.93536245`) / **`< 2.5188`** (`2.5187990878`) | Eliminates **78.2%** of remaining gap to infinite-dim LP limit (`>= 2.8129080678`) | **Tier 2** (Universal transfer & `[BK2026]` unconditional; `5.8981` cond. on `KLS14`) | PASS / PASS / PASS (`10/10` Py, `6/6` Jl) |
| **WR #46** | `C_75a` | UB | `3/2 - 4.90 * 10^-18*` (exact `4.90037401e-18`), `[Gu2026]` | **`3/2 - 5.073 * 10^-18`** (exact `5.07338792e-18`; zero-mix `5.06329816e-18`) | **+3.53%** saving (+3.32% zero-mix); **first bound breaking `3/2 - 5e-18`** | **Tier 2** (Cond. on KKO `K1/K2` + Song `arXiv:2609.34600v1`, same as `[Gu2026]`) | PASS / PASS / PASS (`10/10` Py, `6/6` Jl) |
| **WR #47** | `C_53a` | UB | `62/19 ≈ 3.263158*` (`A(7)=32`, `n=77`), `[Eri53a2026]` | **`463/142 ≈ 3.260563`** (`eta(C_7^3) <= 95`, `A(7)=31`, bottleneck `n=143`) | **-7/2698 (`-0.002595`)** unconditional global drop over ALL `n >= 2` | **Tier 2** (**100% Unconditional**, zero unrefereed conjectures) | PASS / PASS / PASS (`10/10` Py, `6/6` Jl) |
| **WR #48** | `C_12a` | LB | `> 0.66575*` (replay `0.6657529784`), `[Gu2026]` | **`> 0.665767`** (`0.665767505785`, 12/12 digits exact across Py & Jl) | **+1.453e-5** (**+11.56%** larger 4-pt closed-group surplus) | **Tier 2** (Cond. on `[KC2026]` `B_5` & `[Gu2026]` §1–2, 3.1) | PASS / PASS / PASS (`10/10` Py, `6/6` Jl) |
| **WR #49** | `C_12a` | UB | `< 0.83422*` (replay `0.8342199225`), `[Gu2026]` | **`< 0.8342192`** (`0.834219182548`, 12/12 digits exact across Py & Jl) | **-7.400e-7** (**+20.12%** larger strip-rejoining saving) | **Tier 2** (Cond. on `[Du2026-12a]` `g_*` & `[Gu2026]` §6.2–6.3) | PASS / PASS / PASS (`10/10` Py, `6/6` Jl) |

---

## Detailed Mathematical & Verification Breakdown

### 1. WR #45 — `C_20c` UB (KLS Constant via $K=8$ Spectral-Weighted Buser Transfer)
- **Files:**
  - Certificate: [c20c_ub_cert.json](outputs/wave18_20261216/opencode_hunter_alpha/c20c_ub/c20c_ub_cert.json) (`15,872 B`, `0` floats, SHA-256 `4f393e06cd73a2dd463efd8d87714763a5bc4bc811745b613ee99ef48bb079af`)
  - Python Engine 1: [verify_c20c_ub_independent.py](outputs/wave18_20261216/opencode_hunter_alpha/c20c_ub/verify_c20c_ub_independent.py) (degree-7/8 Taylor bounds, SHA-256 `8fcf65071ff52b0dcf66c5d8b8e373596ceffeccd096d36ed358384af5578039`)
  - Julia Engine 2: [verify_c20c_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_alpha/c20c_ub/verify_c20c_ub_engine2.jl) (independent degree-9/10 Taylor bounds in `BigInt`/`Rational{BigInt}`, SHA-256 `56b67936309703b4d5fe17c4d75df9fa738c21311f236d983942101277802d42`)
- **Mathematical Method:** Optimizes an 8-atom discrete nonnegative spectral weight measure ($K=8$ vs `[Iqb2026r]`'s $K=5$) inside Proposition 4.1's heat-semigroup Cheeger–Buser transfer, certifying $I(w) \le 281301274614922 / 10^{14} = 2.813012746149$ across 354 exact rational intervals on $[1, 12500]$ plus analytic infinite tail $u \ge 12500$. An exact infinite-dimensional LP dual certifies $\inf_{w \ge 0} I(w) \ge 2.8129080678$, proving this $K=8$ certificate closes 78.2% of the theoretical remaining gap of Proposition 4.1.
- **Disclosed Dependencies:** Universal log-concave / $\mathrm{RCD}(0,\infty)$ transfer $\psi_\mu^2 / C_P(\mu) \le 2.5187990878 < 2.5188$ is unconditional; $C_{20c} < 7.9354$ uses `[BK2026]` ($C_P \le 25$); $C_{20c} < 5.8981$ is conditional on `KLS14` ($C_P \le 13810833/10^6$, unrefereed Lean 4, identical to `[Iqb2026r]`).

### 2. WR #46 — `C_75a` UB (Metric TSP Subtour-LP Integrality Gap — Breaking $3/2 - 5 \times 10^{-18}$)
- **Files:**
  - Certificate: [c75a_ub_cert.json](outputs/wave18_20261216/opencode_hunter_alpha/c75a_ub/c75a_ub_cert.json) (`43,757 B`, `0` floats, SHA-256 `77b335e19eb9f5bf5bffe6760c470d3ee4d86a80bcd4879a0769080be6baf36c`)
  - Python Engine 1: [verify_c75a_ub_independent.py](outputs/wave18_20261216/opencode_hunter_alpha/c75a_ub/verify_c75a_ub_independent.py) (SHA-256 `44c9fdea758b1a24d3ec1d8a947469e8497cfb015580e5938cda47ead46655e3`)
  - Julia Engine 2: [verify_c75a_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_alpha/c75a_ub/verify_c75a_ub_engine2.jl) (SHA-256 `e3ec986ecd494a24fd35805c3c6966ebe8f51b73d0dd40f8faa3ad1553f23010`)
- **Mathematical Method:** Four exact improvements over `[Gu2026]` (`3/2 - 4.90 * 10^-18`, exact `4.90037401e-18`): (1) exact $t$-dependent $c_B^{(j)}(t) \approx 5.0044$ replacing crude `5.1`; (2) unified sharpened non-bad degree-node child bound $g(\delta v)/x(\delta v) \ge a(1 - \sigma/2)$ valid for all $n \ge 3$ (certified via $\sigma \ge \chi(1+d) + \chi\sigma$); (3) optimal reservation $(z_{\mathrm{res}}, u_{\mathrm{cut}})$ per Song Definition 4.2 row satisfying all §4 max-flow inequalities in exact rational arithmetic; (4) piecewise switching across 12 Song rows over 52 exact $t$-intervals on $[0, 1.99\times 10^{-9}]$ plus hierarchy-invariant Type D / Type P 2-row convex mixing (`saving >= 5.07338792e-18`), alongside a zero-mixing pure single-row corollary (`saving >= 5.06329816e-18`).
- **Disclosed Dependencies:** KKO `K1/K2` (published) and Song `arXiv:2609.34600v1` Definition 4.2 & §4 (unrefereed preprint, cross-checked against `refs/song_2609_34600v1.tex`, identical dependency to `[Gu2026]`).

### 3. WR #47 — `C_53a` UB (Unconditional Davenport Constant for $C_n^3$: $62/19 \to 463/142$)
- **Files:**
  - Certificate: [c53a_ub_cert.json](outputs/wave18_20261216/opencode_hunter_alpha/c53a_ub/c53a_ub_cert.json) (`1,240,232 B`, `0` floats, SHA-256 `e5a243de98a170fe880c757d6ae8ad94c9b7843de014a31fe78ef962db98dfbb`)
  - Python Engine 1: [verify_c53a_ub_independent.py](outputs/wave18_20261216/opencode_hunter_alpha/c53a_ub/verify_c53a_ub_independent.py) (SHA-256 `3cbaa7c54365972d9bdab71e70e1a225a9d4e8a5c2b34a7a56193edb36dda48a`)
  - Julia Engine 2: [verify_c53a_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_alpha/c53a_ub/verify_c53a_ub_engine2.jl) (SHA-256 `5d567c92efd6c4579d10381095f02d37030647a47ea393aa9d7939c7eec8aa65`)
- **Mathematical Method:** **100% Unconditional proof** of $\eta(C_7^3) \le 95$: (1) Exhaustive classification of all non-planar degree-$\le 2$ quadrics $Z(Q)$ ($Q(0)=1$) over $\mathbb{F}_7^3$ certifying $|R_{\mathrm{MF}}| \le 36$ across all 2,065 shifted origins of 7 families (27 $\mathrm{GL}_3(\mathbb{F}_7)$ orbits certified $< 37$ by exact rational dual LP / 3-leaf B&B on verified zero-sum tuples of length $\in \{2,3,4,7\}$) and all 41 base origins (287 total) of the rank-2 elliptic cylinder $x^2 - 3y^2 = 1$ (certified $\le 24 \le 36$ via exact Cauchy–Davenport / restricted sumset table); (2) Lemma F0 (exhaustive over all 20 triples in $\mathbb{F}_7^\times$); (3) Complete Reserve-and-Absorb analysis at $p=7, N=95$ across $k \in \{0,1,2,3,4\}$ giving $A(7) = 31$ ($c(7) = 19$), dropping $n = 77$ from $62/19$ to $13/4 = 3.25$ and the global unconditional maximum over ALL $n \ge 2$ to **$463/142 \approx 3.260563$** (bottleneck $n = 143 = 11 \cdot 13$).
- **Disclosed Dependencies:** None beyond classical peer-reviewed zero-sum theorems and `[Eri53a2026]`'s Lean-checked multiplicative framework.

### 4. WR #48 — `C_12a` LB (Beardwood–Halton–Hammersley TSP Constant $\beta_2 > 0.665767$)
- **Files:**
  - Certificate: [c12a_lb_cert.json](outputs/wave18_20261216/opencode_hunter_alpha/c12a_lb/c12a_lb_cert.json) (`2,666 B`, `0` floats, SHA-256 `64c6c94d451a25014a61a24a063c970011787e1e41eef2ee341c94c1df10ab5b`)
  - Python Engine 1 (Binary $2^{80}$, Machin $\pi$): [verify_c12a_lb_independent.py](outputs/wave18_20261216/opencode_hunter_alpha/c12a_lb/verify_c12a_lb_independent.py) (SHA-256 `1b504dc1212febbc69fda66643de33159f047ea52baf20b8271bc066b9d5b840`)
  - Julia Engine 2 (Decimal $10^{36}$, Størmer $\pi$): [verify_c12a_lb_engine2.jl](outputs/wave18_20261216/opencode_hunter_alpha/c12a_lb/verify_c12a_lb_engine2.jl) (SHA-256 `4c5b1b47aa69559fc5bacb5574501f93975a38be699913c722d0d6e7c7ad7c6a`)
- **Mathematical Method:** Zero-wrapping radial stratification of 4-point closed Poisson groups on $(r_3, r_4)$ (`nr2 = 24`) for Class 2 and $(t_1, t_2, r_4)$ (`nsub = 14, nr3 = 14`) for Class 3 using exact positive hypergeometric series $M(r) = \sum_{k \ge 0} c_k^2 r^{2k}$, exact subharmonic monotonicity of $N(r_3, r_4)$, strengthened Class-2 hull perimeter $\mathbb{E}[P] \ge 1 + M(r_3) + M(r_4) + \max(M(r_3), M(r_4))$, explicit Class-3 circular-segment excess perimeter lower bound, exact per-stratum 3-disk/4-disk closed-region area upper bounds $C_0^+$, continuous threshold shift $M_{\text{req}}(r) = \max((\kappa m_{\max} - a/r)/\lambda, n_{\max})$ with $C \subset U_0$ containment floor $M_{\text{floor}}$, and convexity-certified midpoint $v$-integration via outward-rounded incomplete gamma $I_{5/2}, I_{7/2}$ lookup tables. Both completely independent zero-float engines agree to **12/12 decimal digits**: `0.665767505785 > 0.665767` (+11.56% larger added surplus than `[Gu2026]`).
- **Disclosed Dependencies:** `[KC2026]` $B_5 \ge 66562728386664149/10^{17}$ (verified over Gu's full conservative $(\kappa, a)$ uncertainty box) and `[Gu2026]` §§1–2, 3.1 (identical to `[Gu2026]`).

### 5. WR #49 — `C_12a` UB (Beardwood–Halton–Hammersley TSP Constant $\beta_2 < 0.8342192$)
- **Files:**
  - Certificate: [c12a_ub_cert.json](outputs/wave18_20261216/opencode_hunter_alpha/c12a_ub/c12a_ub_cert.json) (`2,092 B`, `0` floats, SHA-256 `022fdbc47f087a1907c174a1b179fe092d76caf8b74acd4ef0621d663c4564a5`)
  - Python Engine 1 (Binary $2^{80}$): [verify_c12a_ub_independent.py](outputs/wave18_20261216/opencode_hunter_alpha/c12a_ub/verify_c12a_ub_independent.py) (SHA-256 `c584e712d0df73a2fc339e1cfc0e1cb60faab88f9636f891964724ebbf3ca7b2`)
  - Julia Engine 2 (Decimal $10^{36}$): [verify_c12a_ub_engine2.jl](outputs/wave18_20261216/opencode_hunter_alpha/c12a_ub/verify_c12a_ub_engine2.jl) (SHA-256 `f2253e6fb5fcda8fb200eacb15314a0c229c477608de704d1841460fa36ca6bb`)
- **Mathematical Method:** Four exact analytic strengthenings of `[Gu2026]`'s alternating 3-strip re-joining argument: (1) clipped convex parameter domain $\mathcal{D} = [4/5, 11/5] \times [-7/5, 7/5] \cap \{F_{a,b}(\pm W) \le 6\}$ (intersection of two disks with a rectangle, preserving convexity while capping horizon at $R_{\text{cap}} = 6$, cooldown $L = 20$, $L_{\text{gap}} = 7$); (2) exact monotone corner integration of $C_+(a,b)$ and $C_-(a,b)$ on $\mathcal{D}$ giving $p \ge 0.004204062777$; (3) exact disk-intersection lower envelope $m_{\mathcal{D}}(z) \ge \max((|z|+W)^2/(4 R_{\text{cap}}), h_{\min}((|z|-B)_+))$ for $K_0 \le 0.363499377756$, plus exact $a_{\text{lo}}(b)$ and $e^{-V_t(b; a_{\text{lo}}(b))}$ kept inside the $b$-integral for $p_t$; (4) exact short-overlap independence proving overlaps with $x - y \le L_{\text{gap}}$ depend exclusively on Poisson points in $[j - L_{\text{gap}} - R_{\text{cap}}, \infty)$, disjoint from the strip-selection history $(-\infty, j - L_{\text{gap}} - R_{\text{cap}}]$, halving the short-overlap factor from `2` to `1` while long overlaps ($L_{\text{gap}} < x - y < L$) carry the exact empty-gap factor $e^{-2 W (L_{\text{gap}} - t)_+}$. Both independent zero-float engines agree to **12/12 decimal digits**: saving $\ge 4.417451 \times 10^{-6}$ (+20.12% over `[Gu2026]`), certifying **`beta_2 <= 0.834219182548 < 0.8342192`**.
- **Disclosed Dependencies:** `[Du2026-12a]` declared rational bound $g_* = 2085559/2500000 = 0.8342236$ ($W = 49/20$) and `[Gu2026]` §§6.2–6.3 (identical to `[Gu2026]`).

---

## Investigated & Pivoted Targets (Honest Accounting)
- **`C_8a`:** Global epigraph LP + generalized eigenproblem established that Varlamov `[V2026]` (`4.81406`) is already within `1.1e-6` of the exact global optimum of his `verify_band.py` framework (`kappa = 0.5000016` vs theoretical lower bound `1/2`); pivoted cleanly.
- **`C_90a`:** Strong Wave-19 candidate (0 competing open PRs; `[Iqb2026j]` at $K=13200$ retains `1.43e-4` margin; references cached under `refs/c90a_*`), deferred because pure-Python single-core verification takes ~28 minutes and target `#45–#48` is already exceeded with 5 fast dual-certified WRs `#45–#49`.
