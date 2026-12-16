# Wave-18 Independent Hostile Soundness Referee #12 — Final Audit Report (`WR-45` through `WR-49`)

**Date (UTC):** 2026-12-16  
**Referee Identity:** Wave-18 Independent Hostile Soundness Referee #12 (100% clean-room; ZERO shared code with `5804d0a3` or OpenCode Hunter Alpha)  
**Audit Target (Read-Only):** `outputs/wave18_20261216/opencode_hunter_alpha/` (`HUNTER_ALPHA_REPORT.md`, `manifest.json`, and all 5 WR directories `c20c_ub/`, `c75a_ub/`, `c53a_ub/`, `c12a_lb/`, `c12a_ub/`)  
**Referee Artifacts Directory:** `outputs/wave18_20261216/soundness_referee_12_hunter_alpha/`

---

## Executive Verdict Summary

| WR ID | Constant | Side | Live `teorth` Record (2026-12-16) | Competing Open PRs | Hunter Alpha Claim | Referee #12 Independent Engine 3 Result | Final Verdict |
| :---: | :---: | :---: | :--- | :---: | :--- | :--- | :---: |
| **WR-45** | `C_20c` | UB | `< 5.8989*` (`KLS14`), `< 7.9365*` (`[BK2026]`), univ. `< 2.5195` (`[Iqb2026r]`) | `0` / 40 | `I(w) <= 281301274614922/10^14`; `< 2.5188` / `< 7.9354` / `< 5.8981` | Grid-free 128-bit dyadic + Størmer $\pi$ (`350` leaves): `I in [2.81301274614914, .15]`, `< 2.518799087768`, `< 7.935362448823`, `< 5.898026242881` | **`SOUND_VERIFIED`** |
| **WR-46** | `C_75a` | UB | `3/2 - 4.90e-18*` (`4.90037401e-18`, `[Gu2026]`) | `0` / 40 | `<= 3/2 - 5.073e-18` (2-row mix) / `>= 5.063e-18` (zero-mix) | Exact `Fraction` + Song `.tex` cross-check + exact $n=3$ Subcases 3.1/3.2: mix `5.0733879222e-18`, single `5.0632981645e-18` | **`SOUND_VERIFIED`** *(see Audit Note 1)* |
| **WR-47** | `C_53a` | UB | `62/19 ≈ 3.263158*` (`n=77`, `[Eri53a2026]`) | `0` / 40 | `463/142 ≈ 3.260563` (100% unconditional, $\eta(C_7^3)\le 95$, $A(7)=31$) | Exhaustive `1,764+1,512` quadric forms (`0` missed orbits) + `2,065` dual origins (`27` orbits, `30` leaves) + `41` cyl origins ($\le 24$) + $2 \le n \le 10000$ sweep: `463/142` (`n=143`) | **`SOUND_VERIFIED`** |
| **WR-48** | `C_12a` | LB | `> 0.66575*` (`0.6657529784`, `[Gu2026]`) | `0` / 40 | `> 665767/1000000` (`0.665767505785`) | Independent 100-bit dyadic + Størmer $\pi$: Class 2 `0.000160477493`, Class 3 `0.000119966343`, Total `0.665767505785` (12/12 digits exact) | **`SOUND_VERIFIED`** |
| **WR-49** | `C_12a` | UB | `< 0.83422*` (`0.8342199225`, `[Gu2026]`) | `0` / 40 | `< 8342192/10000000` (`0.834219182548`) | Independent 100-bit dyadic (strict `a_max_dn` fix): `p_lo=0.004204062777`, `K0_hi=0.363499377756`, `saving=0.000004417451`, Total `0.834219182548` (12/12 digits exact) | **`SOUND_VERIFIED`** *(see Audit Note 2)* |

**Overall Release Gate Decision:** **ALL 5 WORLD RECORDS (`WR-45`–`WR-49`) ARE `SOUND_VERIFIED` AND CLEARED FOR `v1.4` PUBLIC GITHUB PUSH.**

---

## 1. Live GitHub Verification (`teorth/optimizationproblems`)

Queried live on `2026-12-16` UTC directly from `https://raw.githubusercontent.com/teorth/optimizationproblems/main/constants/{20c,75a,53a,12a}.md` and `https://api.github.com/repos/teorth/optimizationproblems/pulls?state=open&per_page=100`:

- **Total open PRs scanned (every single PR's changed file list inspected):** `40` open PRs.
- **Competing open PRs touching `constants/20c.md`, `constants/75a.md`, `constants/53a.md`, or `constants/12a.md`:** **`0`** (PR `#688` touches only `constants/{20a,20b,25a,70a}.md`).
- **Strict beat confirmed over live `main` records:**
  - `20c.md`: `< 5.8981` vs `< 5.8989*` (`KLS14`), `< 7.9354` vs `< 7.9365*` (`[BK2026]`), `< 2.5188` vs `< 2.5195` (universal `[Iqb2026r]`).
  - `75a.md`: `3/2 - 5.073e-18` (and zero-mix `3/2 - 5.063e-18`) vs `3/2 - 4.90e-18*` (`392029921791/80000000157600000077618000000 ≈ 4.90037401e-18`, `[Gu2026]`).
  - `53a.md`: `463/142 ≈ 3.260563` vs `62/19 ≈ 3.263158*` (`[Eri53a2026]`).
  - `12a.md` LB: `> 0.665767` (`0.665767505785`) vs `> 0.66575*` (replay `0.6657529784`, `[Gu2026]`).
  - `12a.md` UB: `< 0.8342192` (`0.834219182548`) vs `< 0.83422*` (replay `0.8342199225`, `[Gu2026]`).

---

## 2. Static, AST, Security, JSON-Float, Hash & Metadata Audit

Independently audited by [audit_static_ast_hashes.py](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/audit_static_ast_hashes.py) (full output in [static_ast_hash_audit.json](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/static_ast_hash_audit.json)):

- **SHA-256 & Byte-Size Verification (`15/15` deliverables):** `0` hash mismatches, `0` size mismatches against `manifest.json`. Hunter Alpha's directory remained strictly read-only throughout the audit.
- **JSON Zero-Float Audit (`5/5` certificates via `parse_float=reject_float`):** `0` JSON floats across all 5 certificates.
- **Python AST Security & Purity Audit (`5/5` Python verifiers):** `0` `ast.Assert`, `0` float literals, `0` `float()`/`eval`/`exec`/`compile`/`__import__` calls, `0` `pickle` imports, `0` `shell=True`, `0` hardcoded drive paths. (All `loads` attribute hits are strictly `json.loads`, and all `/` operators operate strictly on `fractions.Fraction` or `pathlib.Path`.)
- **Julia Engine 2 Static Audit (`5/5` Julia verifiers):** `0` `@assert`, `0` `Float64`/`Float32`/`BigFloat`/`float` tokens, `0` float literals, `0` `eval`/`Meta.parse`, `0` hardcoded drive paths. Verified directly in Julia 1.12.7 that `Rational{BigInt} / Int` and `Rational{BigInt} / Rational{BigInt}` both return `Rational{BigInt}` (zero silent float promotion).
- **Manifest Metadata Audit:** Zero copy-paste errors across constant IDs, directions, prior bounds, or upstream dependency disclosures. *(Minor stylistic note: WR-47's human-readable `"name"` writes `D(C_n^3) / (n-1)` informally, while all math, certificates, and verifiers strictly certify the exact `constants/53a.md` definition `(D(C_n^3) - 1) / (n - 1)`.)*

---

## 3. Hostile Mathematical & Independent Engine 3 Verification

### WR-45 — `C_20c` UB (`SOUND_VERIFIED`)
- **Independent Verifier:** [verify_ref12_c20c.py](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/verify_ref12_c20c.py) (`2^{128}` binary dyadic outward interval arithmetic, Størmer $\pi = 24\arctan(1/8) + 8\arctan(1/57) + 4\arctan(1/239)$, degree-15/16 alternating Taylor for $e^{-y}$ after halving to $y \le 2^{-10}$).
- **Mathematical Audit:** Re-derived Proposition 4.1 from scratch: $L = \Delta - \nabla V \cdot \nabla$ gives Bakry–Ledoux $|\nabla H_s f| \le (4\pi s)^{-1/2}$, energy derivative $-E'(s) \le (4\pi s)^{-1/2}\int|\nabla f|\,d\nu$, integral $\int_0^{a C_P} (4\pi s)^{-1/2} ds = \sqrt{a C_P/\pi}$, and $\min(p,1-p) \le 2p(1-p) \implies \psi_\mu^2 \le \frac{I(w)^2}{\pi} C_P(\mu)$ whenever $w_0 > 0, a > 0, c_k > 0, s_k > 0$ and $\Phi_w(u) \ge 1$ for all $u \ge 1$. Verified concavity secant bound $\Phi_w''(t) \le \sum_{s_k R > 2} c_k s_k (s_k R - 2) e^{-s_k L}$.
- **Grid-Free Independent Result:** Completely ignoring Hunter Alpha's `grid` and square-root witnesses, adaptive bisection certifies $\Phi_w(u) \ge 1$ on $[1, 12500]$ in `350` leaves (`min_leaf_phi_lo = 1.000000078219 > 1`, `tail_phi_lo = 1.000005197773 > 1`) AND independently certifies all `354` intervals of `cert['grid']` and all `9` square-root witnesses:
  - `I(w) in [2.81301274614914, 2.81301274614915] <= 281301274614922/10^14`
  - Universal transfer: `C_buser in [2.518799087767, 2.518799087768] < 2.5188` (unconditional given Bakry–Ledoux / Prop. 4.1)
  - `[BK2026]` ($C_P \le 25$): `C_20c in [7.935362448822, 7.935362448823] < 7.9354`
  - Conditional `KLS14` ($C_P \le 13810833/10^6$): `C_20c in [5.898026242880, 5.898026242881] < 5.8981` (conditional dependency explicitly disclosed).

### WR-46 — `C_75a` UB (`SOUND_VERIFIED` — with Non-Fatal Audit Note 1)
- **Independent Verifier:** [verify_ref12_c75a.py](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/verify_ref12_c75a.py).
- **Song `arXiv:2609.34600v1` Cross-Check:** Verified all 12 used rows verbatim against `refs/song_2609_34600v1.tex` Definition 4.2 (3 tables) AND confirmed in the TeX source that Song's §4 bounds (`0.92 <= gamma*f`, `s*q_bad <= gamma*f`, matching Lemma 4.39, payment Lemmas 4.45/4.47/4.48/4.52) hold for all 34 rows in Definition 4.2.
- **Audit Note 1 (Subtle Non-Fatal Verifier Hardening Finding on `n = 3` Non-Bad Child Bound):**
  In `verify_c75a_ub_independent.py` line 103 (and `verify_c75a_ub_engine2.jl` line 195), Hunter Alpha checks `chi*(1+d) + chi*sigma <= sigma` to justify `K_nonbad = a*(1 - sigma/2)` for all $n \ge 3$. Hostile case analysis at $n = 3$ shows that when a sibling $u_1$ has $U_{u_1} < \sigma$ (Subcase 3.2), $\ell_{u_1} \le 1 = \gamma + \chi$ causes a loss of $p \chi m_{e_1 u_1} \le p \chi \sigma$ (NOT $a \chi \sigma$). If one crudely replaced the horizontal rate $c_{\text{horiz}} = p(1 - \gamma(1 + \alpha))$ by $a$, the naive bound $(a(2 - \chi(1+d)) - p\chi\sigma)/2$ actually **fails** against $a(1 - \sigma/2)$ on all 12 rows! **HOWEVER**, retaining the exact horizontal payment rate $c_{\text{horiz}} = p(1 - \gamma(1 + \alpha)) > a$, the exact worst-case lower bounds for BOTH $n = 3$ subcases are:
  - Subcase 3.1 ($U_v < \sigma$): $g(\delta v)/x_v \ge c_{\text{horiz}} - \frac{1}{2}(c_{\text{horiz}} + p\chi - a)\sigma$
  - Subcase 3.2 (one sibling $U_{u_1} < \sigma$): $g(\delta v)/x_v \ge c_{\text{horiz}} - \frac{1}{2}\big[(c_{\text{horiz}} - a(1-\chi))(1+d) + p\chi\sigma\big]$
  Referee #12's hostile verifier [verify_ref12_c75a.py](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/verify_ref12_c75a.py) explicitly checks **both exact Subcase 3.1 and Subcase 3.2 inequalities** in exact `Fraction` arithmetic and proves both strictly exceed `K_nonbad = a*(1 - sigma/2)` (with positive margin $\ge +5.0 \times 10^{-6} a$) for **all 12 used Song rows across all 52 intervals**! Thus the theorem and certificate are 100% sound (future verifier revisions should replace line 103 with the exact Subcase 3.1/3.2 inequalities).
- **2-Row Hierarchy-Invariant Mixing Audit:** Independently verified 100% sound. At fixed $(x, t)$, the K2 hierarchy $\mathcal{H}(x, t)$, the bottom edge set $B$, and the cut partition of $\mathcal{A} \setminus \{R\}$ into Type D (degree-node children) and Type P (polygon children + component intervals) depend strictly on $(x, t)$ and are invariant across all Song rows. Hence $w^{(\lambda)} = \lambda w^{(1)} + (1-\lambda) w^{(2)}$ satisfies $w^{(\lambda)} \le x$, $g^{(\lambda)} = \lambda g^{(1)} + (1-\lambda) g^{(2)} \ge 0$, Eq. (4) with $c_B^{(\lambda)} = \lambda c_B^{(1)} + (1-\lambda) c_B^{(2)}$, and $g^{(\lambda)}(\delta S)/x(\delta S) \ge \min(\lambda K_D^{(1)} + (1-\lambda) K_D^{(2)},\; \lambda K_P^{(1)} + (1-\lambda) K_P^{(2)})$ on all $S \in \mathcal{A}\setminus\{R\}$.
- **Independent Exact Rational Result:** 2-row mixture saving `5.0733879222e-18 > 5.073e-18`; zero-mixing single-row corollary `5.0632981645e-18 > 5.063e-18`; strictly beats `[Gu2026]` (`4.9003740127e-18`).

### WR-47 — `C_53a` UB — 100% Unconditional (`SOUND_VERIFIED`)
- **Independent Verifier:** [verify_ref12_c53a.py](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/verify_ref12_c53a.py).
- **Exhaustive Quadric Classification Audit:** Explicitly enumerated ALL `1,764` rank-2 and ALL `1,512` rank-3 completed-square quadrics over $\mathbb{F}_7^3$ (after $\mathrm{GL}_3(\mathbb{F}_7)$ diagonalization and square-completion in char $7 \ne 2$, using norm surjectivity $\mathbb{F}_{49}^\times \to \mathbb{F}_7^\times$ for rank-2 elliptic cylinders and determinant-scaling isometry to $xy + z^2 + \gamma = 0$ for rank 3). Confirmed **`0` missed non-planar quadric orbits** — all 8 families (`7` dual-LP + `1` elliptic cylinder) are 100% exhaustive.
- **Dual-LP / B&B & Elliptic Cylinder Audit:** Independently verified all `2,065` non-cylinder origins (`det(M) != 0 mod 7`, exact bijection `M(Z0 - O) == Z_rep`, `27` $\mathrm{GL}_3(\mathbb{F}_7)$ orbits, `30` exact rational dual LP leaves proving $|R_{\mathrm{MF}}| < 37 \implies \le 36$) and all `41` base origins (`287` total) of $x^2 - 3y^2 = 1$ via independent restricted-sumset table + Cauchy–Davenport B&B proving $|R_{\mathrm{MF}}| \le 24 \le 36$.
- **Lemma F0 & Reserve-and-Absorb ($p = 7, r = 0, N = 95$) Audit:**
  - Verified Lemma F0 over all $\binom{6}{3} = 20$ distinct triples in $\mathbb{F}_7^\times$.
  - Verified uniqueness of length-6 zero-sum-free sequences in $C_7$ ($g^6$ only), which proves that at $k = 4$, two distinct bad planes are in fact impossible (even stronger than Hunter Alpha's conservative 2-bad-plane budget $18 + 36 = 54 < 55$).
  - Audited every subcase of Reserve-and-Absorb across $k \in \{0, 1, 2, 3, 4\}$: Subcase 1 ($\le 89 \le 95$), Subcase 2 ($\le 86 + k + j \le 95$ for all $1 \le j \le 9 - k$, tight at $j = 9 - k$), Subcase 3 $t = 1$ ($\le 91 + k - p_1 \le 93$, dropping $P_2$ from $D_2$ when $P_2 \not\subset H_0$), and Subcase 3 $t = 2$ ($\le 94 \le 95$, valid because $D_1$ is a full $\Phi_1$-basis of $\{0\} \cup P_1 \cup T_{\mathrm{rem}}$ and hence spans $\Phi_1(b_*)$).
- **Stabilization & Global All-$n$ Audit:** Verified Freeze–Schmid $D_k(C_7^3) \le 7k + 31$ for ALL $k \ge 1$ ($D_8 \le 87$, $D_8 + 7 = 94 \ge 95 - 1 \implies A(7) = 31, c(7) = 19$), all `239` divisors of `720720`, universal $Q \ge 17$ ($3 + 428/1700 \approx 3.251765 < 463/142$), AND a direct brute-force check over **all integers $2 \le n \le 10000$** confirming global unconditional maximum **`463/142`** at $n = 143$ ($n=77 \to 13/4$, $n=1001 \to 1623/500$).

### WR-48 — `C_12a` LB (`SOUND_VERIFIED`)
- **Independent Verifier:** [verify_ref12_c12a_lb.py](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/verify_ref12_c12a_lb.py) (`2^{100}` binary dyadic, Størmer $\pi$, degree-25/26 `exp`, degree-33 `sin/cos`).
- **Mathematical Audit:** Re-derived every new analytic strengthening from scratch:
  1. Positive hypergeometric series $M(r) = \sum_{k \ge 0} c_k^2 r^{2k}$ and subharmonic monotonicity of $N(r_3, r_4) = r_4 M(r_3/r_4)$ in both arguments.
  2. Class-2 perimeter lower bound $\mathbb{E}[P \mid r_3, r_4] \ge 1 + M(r_3) + M(r_4) + \max(M(r_3), M(r_4))$ via convex-hull inclusion + Jensen for $\max$.
  3. Class-3 circular-segment excess perimeter `E_seg_lb`: verified $d_1 + d_2 - 2 c_k \ge 2\sqrt{s^2 + c_k^2} - 2 c_k = 2 s^2/(\sqrt{s^2 + c_k^2} + c_k) \ge 2(r\cos\phi - h_k)^2 / (\sqrt{r^2 - 2 r h_k + 1} + c_k)$ and exact integral $\int_0^{\arccos(h/r)} (r\cos\phi - h)^2 d\phi = (\frac12 r^2 + h^2)\arccos(h/r) - \frac32 h\sqrt{r^2 - h^2}$ plus exact monotonicity on cells.
  4. 3-disk / 4-disk polar closed-region area envelopes $C_0^+$ (confirmed rotation inflation $+\delta\theta$ and `mul_up(ce, ce)` remain strictly valid even when `ce < 0`).
  5. Continuous threshold shift $M_{\mathrm{req}}(r) = \max((\kappa m_{\max} - a/r)/\lambda, n_{\max})$ with $C \subset U_0$ containment floor $M_{\mathrm{floor}} = m_{\max} - s_{\mathrm{cap}}$ ($s(2m_{\max}+2-s) \le \kappa/\lambda$).
  6. Second derivative of $g(v) = f_\alpha(v^2 + 2bv + c)$: independently derived $g''(v) = \alpha e^{-\alpha u}[\alpha(u-C_0)(2\alpha(v+b)^2 - 1) - 1]$, confirming $\alpha_0(c - C_0)(2\alpha_0 b^2 - 1) \ge 1 \implies g''(v) \ge 0$ for all $v \ge 0, r \ge r_0$, certifying midpoint $v$-integration.
- **Independent 100-bit Result (full conservative box $\kappa \in [0.53999, 0.54001]$, $a \in [0.07999, 0.08001]$):** Class 2 `0.000160477493`, Class 3 `0.000119966343`, added `0.000140221918`, **total `0.665767505785 > 0.665767`** — **12/12 digits identical** across Python $2^{80}$, Julia $10^{36}$, and Referee #12 Python $2^{100}$.

### WR-49 — `C_12a` UB (`SOUND_VERIFIED` — with Non-Fatal Audit Note 2)
- **Independent Verifier:** [verify_ref12_c12a_ub.py](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/verify_ref12_c12a_ub.py) (`2^{100}` binary dyadic, strict `a_max_dn` fix).
- **Mathematical Audit:** Re-derived every strengthening from scratch:
  1. Clipped domain $\mathcal{D} = [4/5, 11/5]\times[-7/5, 7/5] \cap \{F_{a,b}(\pm W) \le 6\}$ is the intersection of a rectangle with two closed disks, hence compact and convex, with exact finite horizon $R_{\mathrm{cap}} = 6$.
  2. Checked $a_{\min} = 4/5 < 1$: although two distinct gaps can fall within the same unit interval $[j, j+1)$ (separated by $\ge 0.8$), initiating at the **leftmost** admissible gap in $[j, j+1)$ guarantees every discarded second-gap position $x \in [j, j+1)$ lies to the right of the initiation $y \in [j, j+1)$ with $0 < x - y < 1 \le L_{\mathrm{gap}} = 7$ and is fully covered by the short-overlap event $E_{\mathrm{short}}(x, S_j)$!
  3. **Short-Overlap Independence (`2 -> 1` Halving Factor):** Independently verified with zero off-by-one or double-counting error:
     - Active strip pair $S_j$ at $[j, j+1)$ depends only on initiation decisions at $j_0 \le j - L_{\mathrm{cool}} = j - 20$, which inspect Poisson points strictly in $\mathcal{H}_j = (-\infty,\; j - L_{\mathrm{cool}} + 1 + R_{\mathrm{cap}}] = (-\infty,\; j - 13]$.
     - $G_j$ inspects $[j - 13, j - 6)$ (width $L_{\mathrm{gap}} = 7$), disjoint from $\mathcal{H}_j$ and from $[j - 6, j + 7)$, and strictly between consecutive initiations ($j_0 + 1 \le j - 19 < j - 13$).
     - For any $x \in [j, j+1)$, short overlap $E_{\mathrm{short}}(x, \text{pair})$ ($0 < x - y \le 7$) depends exclusively on points in $[y - 6, x + 6] \subset [j - 13, \infty)$, disjoint from $\mathcal{H}_j = (-\infty, j - 13]$. Hence $S_j \perp (E_{\mathrm{short}}(x,(1,2)), E_{\mathrm{short}}(x,(2,3)))$, giving exact factor **`1`**!
     - Long overlap ($7 < x - y < 20$) uses union bound factor **`2`** over both pairs plus the exact empty-gap lower bound $\xi - y \ge \max(m_{\mathcal{D}}(z), (7 - t)_+)$ yielding $\min(K_0, 2 W e^{-2 W (7 - t)_+})$.
  4. Disk-intersection $K_0$ bound: proved in one line from Gu's identity $4 R_{\mathrm{cap}} F_{a,b}(z) \ge 4 F_{a,b}(-W) F_{a,b}(z) = (z+W)^2 + (a - (W+b)(z-b)/a)^2 \ge (z+W)^2$.
  5. Exact $p_t$ bound with $a_{\mathrm{lo}}(b)$ inside the $b$-integral: proved $\mathcal{B}_{\mathrm{nec}} = \bigcap_i \pi_b(\mathcal{D} \cap C_i)$ is an interval and $a_{\mathrm{lo}}'(b) \ge 0$ strictly *reduces* $|\partial d / \partial b|$ at left endpoints $b_L > 0$, making FTC upper bound $(\min(t, h_{\min}(W-b; a_{\mathrm{lo}}(b), a_{\max})) - a_{\mathrm{lo}}(b)/2)_+$ 100% rigorous.
- **Audit Note 2 (Tiny Non-Fatal $2^{-80}$ Rounding-Direction Slip in Python Engine 1 `h_min_hi`):**
  In `verify_c12a_ub_independent.py` line 378, `h_min_hi` passes `a_hi = frac_up(11/5)` when $u \in (2.2, 2.45]$, where $h_{\min}(u; a_{\mathrm{lo}}, a_{\max})$ is decreasing in $a_{\max}$ (magnitude $\approx 10^{-25}$ vs headline margin $1.74 \times 10^{-8}$ — 17 orders of magnitude smaller). Both Julia Engine 2 (decimal $10^{36}$, where $11/5 = 2.2$ is exact with zero rounding!) and Referee #12's strictly fixed 100-bit dyadic engine (`verify_ref12_c12a_ub.py`, explicitly using `a_max_dn` in `h_min_hi_strict`) produce **12/12 identical digits**: `p_lo = 0.004204062777`, `p_ub = 0.006800393724`, `K0_hi = 0.363499377756`, `saving_lo = 0.000004417451`, **`beta_ub = 0.834219182548 < 0.8342192`**.

---

## 4. Adversarial Forged Negative Controls & Cross-OS Verification

- **Adversarial Forgery Suite ([run_35_forged_attacks.py](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/run_35_forged_attacks.py)):**
  - `35` distinct forged attacks (`7` per WR across `WR-45`–`WR-49`, targeting witnesses, $\pi$ bounds, tail cutoffs, atom dips, Song parameter tampering, $\lambda > 1$, overlapping intervals, max-flow violations, singular/wrong $\mathrm{GL}_3(\mathbb{F}_7)$ matrices, missing origins, non-zero-sum/duplicate/negative dual tuples, inflated $B_5$, narrow $(\kappa, a)$ box, odd gamma step, deflated $g_*$, wrong $W$, small $L_{\mathrm{cool}}$, $B$ violating $LR \ge 1$, JSON float injection, and overclaimed headlines).
  - Executed against **BOTH** Hunter Alpha's Python verifiers **AND** Referee #12's independent verifiers under **BOTH** Windows `python` **AND** Windows `python -O`:
    - Windows `python`: **`35/35` rejected by Hunter Alpha, `35/35` rejected by Referee #12 (`0` forged accepted)**
    - Windows `python -O`: **`35/35` rejected by Hunter Alpha, `35/35` rejected by Referee #12 (`0` forged accepted)**
    - Total forged attack evaluations: **`140/140` rejected (`0` accepted)**.
- **Cross-OS WSL Linux `python3 -O` ([run_wsl_cross_os.sh](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/run_wsl_cross_os.sh)):**
  - Environment: `Linux 6.18.33.2-microsoft-standard-WSL2 x86_64`, `Python 3.12.3`, strict `ulimit -v 2097152` (`<= 2 GB` RAM cap).
  - Result: **`5/5` Hunter Alpha Python verifiers PASS** (`exit 0`, bit-exact agreement with Windows, `50/50` built-in negative controls rejected).
- **Cross-OS WSL Linux Julia Engine 2 ([run_wsl_julia_check.sh](outputs/wave18_20261216/soundness_referee_12_hunter_alpha/run_wsl_julia_check.sh)):**
  - Environment: `Julia 1.12.7` (`--heap-size-hint=1G`).
  - Result: **`5/5` Hunter Alpha Julia Engine 2 verifiers PASS** (`exit 0`, 12/12 digits exact agreement with Engine 1 & Referee #12 Engine 3, `30/30` built-in negative controls rejected).
