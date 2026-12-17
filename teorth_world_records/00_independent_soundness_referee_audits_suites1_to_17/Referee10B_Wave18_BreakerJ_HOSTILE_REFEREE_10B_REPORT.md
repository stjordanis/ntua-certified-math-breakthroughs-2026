# Wave-18 Independent Hostile Soundness Referee #10B Report — Breaker J (`teorth/optimizationproblems`)

- **Date (UTC):** 2026-12-16
- **Audited Bundle:** [teorth_breaker_j](outputs/wave18_20261216/teorth_breaker_j)
- **Referee Deliverables Root:** [soundness_referee_10b_breaker_j](outputs/wave18_20261216/soundness_referee_10b_breaker_j)
- **Machine-Readable Receipt:** [referee10b_receipt.json](outputs/wave18_20261216/soundness_referee_10b_breaker_j/referee10b_receipt.json)
- **Methodology:** Strictly zero-shared-code independent verification written from scratch in pure Python 3 standard library (`0` `assert` statements, `0` floating-point literals/calls, `0` Breaker J verifier source lines read or imported), cross-checked directly against upstream published/preprint proofs (`[Gup26H]`, `[Abd2026c]`, `[Gu2026]`, `[OAI2026]`, `[Tom2026]`), executed under Windows `python` (`3.12.1`), Windows `python -O`, and WSL Linux `python3 -O` (`3.12.3`, peak RSS `121.8 MB` $\ll 2{,}048\text{ MB}$ cap).

---

## 1. Executive Verdicts (6 / 6 `SOUND_VERIFIED`)

| # | Constant | Side | Live `teorth` Prior Record (`ae29142fee4c`, 2026-12-16) | Claimed New Bound | Independent Referee #10B Enclosure / Result | Forgeries Rejected (`py` / `py -O`) | Epistemic Scope | Final Verdict |
|---|---|---|---|---|---|---|---|---|
| 1 | **`C_103a`** | **LB** | `1/5618*` `[Gup26H]` | **`>= 1/5558`** (`H=185`, 186 pos) | F1–F5 exact over $\mathbb{Z}$ (`c_alt=576`, `3*c_alt=1728`), `3,906,250` ($2 \times 125^3$) exhaustive $\mathbb{F}_{125}$ triples + `1,300` multi-field (`0` mismatches) | **7/7** / **7/7** | Tier 2 Unconditional (finite F1–F5 witness; upstream `[Gir26H]`/`[Roe26H]` lattice transfer external; see Advisory 1–2) | **`SOUND_VERIFIED`** |
| 2 | **`C_97a`** | **UB** | `< 0.85105111965443898551934756*` `[Abd2026c]` | **`< 851051119654438985519329 / 10^24`** (`D=294, c=9/5`) | Exact VCA `147/147` roots for $p$ and $Q$, 4000-bit outward IV: `[0.8510511196544389855193284544888946594794, ...4795]` | **7/7** / **7/7** | Tier 2 100% Unconditional (see Advisory 1) | **`SOUND_VERIFIED`** |
| 3 | **`C_30a`** | **UB** | `< 64657/5000` (`12.9314*`) `[Kaw2026-30a]` | **`< 40384/3125`** (`12.922880`) | Exact zero-div integer supersolution: `4,128,768` directed prefix transitions, `32,768` inner (`899`/`903 ppm`), `16,384` outer (`122 ppm`), `882/882` brute-force shuffle calibrations | **7/7** / **7/7** | Tier 2 100% Unconditional | **`SOUND_VERIFIED`** |
| 4 | **`C_30a`** | **LB** | `>= 21451/2000` (`10.7255*`) `[Kaw2026-30a]` | **`>= 26817/2500`** (`10.726800`) | All `6,918` plane forests (`|L|<=9`), `1,360` moment-LP duals ($j \ge 0 \to \infty$), airtight 4-case tail contraction ($m>135 \to \infty$), 12-exp signed log-series margin `+[7.222227144e-6, 7.222227145e-6]` | **7/7** / **7/7** | Tier 2 100% Unconditional | **`SOUND_VERIFIED`** |
| 5 | **`C_15b`** | **LB** | `> 5831570292279/12500000000000` (`0.46652562338232*`) `[Du2026-15b]` | **`> 233262811691165649905762705511 / 5e29`** | Dual 1024-bit outward IV (reduced Eq. 12.9 & unreduced Lemma 12.1): `[0.46652562338233129981152541102334622, ...34623]`, `3,267` coarse-word checks | **7/7** / **7/7** | Tier 2 Conditional on `[OAI2026]` Lemma 12.1 & Eqs. (12.6)–(12.9) (char 0; honestly disclosed; see Advisory 1) | **`SOUND_VERIFIED`** |
| 6 | **`C_31a`** | **UB** | `< 0.82196291938286845*` `[Gu2026]` | **`< 82196291938169199 / 10^17`** (`J=10, p_min=15`) | Dual-route 512-bit outward IV (series & direct KL): `[0.821962919381691989724895884586, ...4587]`, `J=11` rejected at `m=9`, `200/200` live DP $M_3/M_4$ shortenings | **7/7** / **7/7** | Tier 2 Conditional on `[Tom2026]` $h=13$ cert & `[Gu2026]` Sec 1–5 (honestly disclosed) | **`SOUND_VERIFIED`** |

> [!IMPORTANT]
> All **6/6** mathematical proofs and witness certificates are **`SOUND_VERIFIED`**, beat the live `teorth/optimizationproblems` `main` branch (`ae29142fee4c`, 2026-12-16T09:07:28Z, `0/22` competing open PRs), and pass **42/42** forged-certificate negative controls (`0` forged accepted under both `python3` and `python3 -O`). However, our hostile audit identified **3 non-mathematical metadata misnomers** in `teorth_breaker_j/manifest.json` (see Section 5) that MUST be fixed before public dissemination.

---

## 2. Live `teorth/optimizationproblems` Baseline Audit (2026-12-16)

Fetched live from `github.com/teorth/optimizationproblems` (`main` head commit `ae29142fee4c`, `2026-12-16T09:07:28Z`) and scanned all **22** currently open pull requests (through PR `#956`, `2026-12-16T13:36:35Z`):
- **`constants/103a.md`:** Live best LB is `1/5618*` (`[Gup26H]`, 15 Dec 2026). Open PRs touching `103a`: **0**. Claimed `>= 1/5558` strictly beats live by `+60` denominator units.
- **`constants/97a.md`:** Live best UB is `< 0.85105111965443898551934756*` (`[Abd2026c]`, replayed `[Kaw2026-97a]`). Open PRs touching `97a`: **0**. Claimed `< 0.851051119654438985519329` strictly beats live by `-1.856e-23`.
- **`constants/30a.md`:** Live best UB is `< 64657/5000 = 12.9314*` and live best LB is `21451/2000 = 10.7255*` (`[Kaw2026-30a]`, 15 Dec 2026). Open PRs touching `30a`: **0**. Claimed UB `< 40384/3125 = 12.922880` (`-0.008520`) and LB `>= 26817/2500 = 10.726800` (`+0.001300`) strictly beat live on both sides.
- **`constants/15b.md`:** Live best LB is `> 5831570292279/12500000000000 = 0.46652562338232*` (`[Du2026-15b]`, 34-step exact script value `0.466525623382326634951817...`). Open PRs touching `15b`: **0**. Claimed `> 0.466525623382331299811525411022` strictly beats both the claimed bound (`+1.13e-14`) and the exact 34-step upper endpoint (`+4.66e-15`).
- **`constants/31a.md`:** Live best UB is `< 0.82196291938286845*` (`[Gu2026]`, $J=6$, replayed `[Kaw2026-31a]`). Open PRs touching `31a`: **0**. Claimed `< 0.82196291938169199` strictly beats live by `-1.176e-12`.

---

## 3. Per-WR Adversarial Mathematical Soundness Audit

### WR-1: `C_103a` LB (`>= 1/5558`) — `SOUND_VERIFIED`
- **Independent verifier:** [ref10b_verify_c103a_lb.py](outputs/wave18_20261216/soundness_referee_10b_breaker_j/ref10b_verify_c103a_lb.py)
- **Mathematical verification:**
  - **F1 & exact scalar vanishing:** Verified symbolically in $\mathbb{Z}[x_0, x_1, x_2]$ that Row 1's `(b1, e1) = (4, 4)` term equals $16 x_0^2 x_1^2 x_2^2 = 16 N(x)^2$ and Row 3's `(b3, e3) = (2, 2)` term equals $-4$, both strictly cyclic-Frobenius invariant (hence in $\mathbb{F}_r$ for every prime $r$ and irreducible cubic), forcing $c_1 = c_2 = 0$ identically and dropping row degrees from `(100, 178, 86)` to **`[99, 178, 85]`** $\le H = 185$.
  - **F2 (constant column & rank $\le 1$):** Symbolically verified $R_1(x)(0) = N(x)^2$ (exact unit pivot) and Row 2 has zero ordinary terms at position `0` (shift `6 > 0`), so $R_2(x)(0) = c_0(x) N(x)^2$. Verified exhaustively across `30,752` ($2 \times 124^2$) nonzero pairs in $\mathbb{F}_{125}^\times$ under two distinct irreducible cubics that $\operatorname{rank} \le 1 \iff c_0(x) = c_0(y)$.
  - **F3 (control exclusion):** Confirmed crude bound $99 + 85 = 184 < 185$ and exact sumset exclusion (no $(p_1, p_3)$ sums to $185$).
  - **F4 (unique decoding):** Exhaustively checked all `(coord, b, e)` triples summing to $H = 185$: all `1,521` solutions satisfy $\mu_1 + \mu_3 = s_2$ and $(A, D) = (5, 5)$ across all `9` trace-convolution blocks with identical digit sets.
  - **F5 (determinant identity & unit constant):** Characteristic-0 symbolic alternation over $\mathbb{Z}[x_0..z_2]$ matches `576 * V_0 V_1 V_2` across all `216` monomials, giving $[t^{185}]\det = 3 \cdot 576 \, N(V) = 1728 \, N(V)$ where $1728 = 2^6 \cdot 3^3$ is a unit mod every prime $r \ge 5$. Exhaustively checked $[t^{185}]\det(R(x), R(y), R(z)) \equiv 1728 N(V(x,y,z)) \pmod 5$ over **all `3,906,250` ($2 \times 125^3$) ordered triples** under two distinct irreducible cubics (`t^3 + t^2 + 1`, `t^3 + 2t^2 + 1`), plus deterministic samples over $\mathbb{F}_{343}$ (`600`), $\mathbb{F}_{1331}$ (`400`), and $\mathbb{F}_{2197}$ (`300`): **`0` mismatches**.
  - **Scale arithmetic:** $P = H+1 = 186$, $\alpha_0 = 60H + 15 = 11115$, supremum $2/(\alpha_0 + 1) = 1/5558$, $\gamma = 11115/11117 \in [0,1)$ gives admissible saving $1/5559$.

### WR-2: `C_97a` UB (`< 851051119654438985519329 / 10^24`) — `SOUND_VERIFIED`
- **Independent verifier:** [ref10b_verify_c97a_ub.py](outputs/wave18_20261216/soundness_referee_10b_breaker_j/ref10b_verify_c97a_ub.py)
- **Mathematical verification:**
  - Exact rational differentiation recursion $q_{k+1}(\sigma) = (k + \tfrac{1}{2} - \sigma) q_k(\sigma) + \sigma q_k'(\sigma)$ constructs $Q(\sigma) \in \mathbb{Q}[\sigma]$ ($\deg 294$), cross-checked against exact double-factorial moments $Q(0)$ and $Q'(0)$.
  - Exact rational antiderivative ODEs $R_p(u) + 2u R_p'(u) - 2cu R_p(u) + \alpha_p \equiv p(u)$ (with $\alpha_p = Q(0)$) and $R_Q(\sigma) + 2\sigma R_Q'(\sigma) - 2\sigma R_Q(\sigma) + \alpha_Q \equiv Q(\sigma)$ (with $\alpha_Q = 1$) verified identically at all `295` degrees.
  - **Zero-missing-root proof:** Exact shifted-Taylor polynomials $P(318 + w)$ and $Q(571 + w)$ have all `295` integer coefficients strictly negative (zero roots on $[318, \infty)$ and $[571, \infty)$). Exact integer unit-slab Vincent–Collins–Akritas certifies **exactly `147`** real roots (with multiplicity) of $p$ on $(0, 318)$ and **exactly `147`** real roots of $Q$ on $(548/100, 571)$. Verified $548/100 < \pi^2/(9/5) < \gamma_1^{\text{lo}}$ and $Q(548/100) > 0$, plus certified opposite signs at all `147 + 147` disjoint brackets (pigeonhole $\implies$ exact simple root count and zero missed roots).
  - **4000-bit outward dyadic interval integration** (with outward-IV certified sub-brackets of width $\le 2^{-1850}$ and Lipschitz-rigorous `erfc`):
    - $\|G\|_1 \in [0.781263058513432595899947029618,\; 0.781263058513432595899947029619]$
    - $\int_{|t|>1} (\widehat{G})_+ \in [0.020500549123695164113573223646,\; 0.020500549123695164113573223647]$
    - $\mathcal{C}^+(4) \ge J \in [1.1750175481891619577268615436556544154760,\; \dots 4761]$
    - $C_{97a} = 1/\mathcal{C}^+(4) \le [0.8510511196544389855193284544888946594794,\; \dots 4795] < 851051119654438985519329 / 10^{24}$.

### WR-3: `C_30a` UB (`< 40384/3125 = 12.922880`) — `SOUND_VERIFIED`
- **Independent verifier:** [ref10b_verify_c30a_ub.py](outputs/wave18_20261216/soundness_referee_10b_breaker_j/ref10b_verify_c30a_ub.py)
- **Mathematical verification:**
  - Derived the 3-way Hölder reduction at $p=7$ ($S_n \le D_n^{12/13} T_n^{2/13}$, $t = x^{-6}, q = y^{-6}$) and the normalized $B=6$-step Block-Minkowski recurrence ($V_0(cu') = g(s_{cu'}) V_0(u')$, $N_1(u,b)^7 \le q^{-1} (K^b B(s) V_0(u))^7$) from first principles, calibrating our 2-line shuffle recurrence against brute-force admissible-shuffle enumeration across all `882` word pairs ($|u| \le 5, 1 \le |w| \le 3$, `0` mismatches).
  - Exact rational domino bound $m_0(79/100, 89/100, 52749/125000) \le M = 29611041/5000000$ and exact Hölder inequality $M^{12} K^{14} < (40384/3125)^{13}$ verified.
  - Strict positivity & contraction $G[s] > D_g$, $B_{\text{vec}}[s] > 0$, $U[s] > 0$ verified across all $N = 2^{14} = 16{,}384$ states.
  - **Zero-division exact integer verification** of:
    - All **`4,128,768`** ($126 \times 16{,}384 \times 2$) directed prefix transitions (zero missing transitions!)
    - All **`32,768`** inner 7th-power inequalities (`min_slack_A = 899 ppm`, `min_slack_B = 903 ppm`)
    - All **`16,384`** outer Collatz–Wielandt inequalities (`min_slack_outer = 122 ppm`).

### WR-4: `C_30a` LB (`>= 26817/2500 = 10.726800`) — `SOUND_VERIFIED`
- **Independent verifier:** [ref10b_verify_c30a_lb.py](outputs/wave18_20261216/soundness_referee_10b_breaker_j/ref10b_verify_c30a_lb.py)
- **Mathematical verification:**
  - Exact rational leaf-insertion & Harris inequalities ($\Phi(z) > \mu_1$, $\Phi(z\mu_1) > \theta$, $t_0 = z\theta = q(1-q)$, $r = 1/(1-q) = s_2$, $vq < 1$, $z\theta^2 < v^{-2}(1-v^{-2})$) verified.
  - **Exact enumeration of all `6,918` plane forests** of size $|L| \le 9$ (Catalan counts `[1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862]`): all `69,180` ratios $W_L(s_k)/W_L(v) \le B_{\text{cert}}[|L|][k]$ certified via 256-bit outward Taylor-jet intervals (`0` straddling fallbacks).
  - **All `1,360` 10-point moment-LP duals** ($m=0\dots 135, k=0\dots 9$) verified for all $j \ge 0$ to $\infty$ (pointwise $j = 0\dots 180$ + monotone-decreasing upper envelope bounded by $\lambda_0 > 0$ for all $j > 180$), plus exact inductive closure $\mu_{m_1, k} B_{m_2}[k] \le B_m[k]$ for all $m = 10\dots 135$.
  - **Airtight homogeneous tail contraction for all $m > 135$ to $\infty$:** Verified all `10` homogeneous duals for all $j \ge 0$ to $\infty$, and verified all **4** split cases (A: $m_1 \ge M, m_2 = 0$; B: $m_1 \ge M, m_2 \ge 1$; C: $m_1 < M, m_2 \ge M$; D: $m_1, m_2 < M, m_1 + m_2 + 1 > M$) using the **strictly self-consistent** denominator lower bound $1 + c(1 - K_{\text{env}} w_r)$ where $K_{\text{env}} = \max_k B_M[k]/w_k = 0.0185$.
  - **12-exponential signed log-series contradiction:** Verified all `[Gu2026]` Proposition `prop:density` hypotheses ($h_\rho(p_j) > 0$, $0 < s_0^*(p_j) < 1/3$, $H^*(p_j) < (729/589)^2$, $\operatorname{Disc}(P), \operatorname{Disc}(Q) > 0$) for all 12 $p_j$; verified strict pointwise log inequality for $m = 0 \dots 599$ (`min_gap >= +5.385247e-9`); verified single-point infinite-tail domination at $M_{\text{tail}} = 600$ (`tail_exp_margin >= +4.9168e-4`, `tail_log_margin >= +1.0827e-8`, covering all $m \ge 600$ to $\infty$); and certified the final contradiction margin $\alpha - \sum c_j \ell(\lambda_j) \in [+0.000007222227144,\; +0.000007222227145] > 0$.

### WR-5: `C_15b` LB (`> 233262811691165649905762705511 / 5e29`) — `SOUND_VERIFIED`
- **Independent verifier:** [ref10b_verify_c15b_lb.py](outputs/wave18_20261216/soundness_referee_10b_breaker_j/ref10b_verify_c15b_lb.py)
- **Mathematical verification:**
  - Verified all 95 steps lie in $2 \le |k_t| \le 6$ with exact product $b = \prod |k_t| = 370064301985047250503374330658816000$, plus `3,267` exhaustive ternary coarse-word checks ($m = 2 \dots 6$, all 3 centers, exact counts `7, 15, 31, 63, 127`).
  - Simultaneous 1024-bit outward dyadic interval execution of **both** the reduced Eq. (12.9) recurrence and the unreduced Lemma 12.1 3-entropy recurrence (strict unambiguous center selection and interval overlap at all 95 steps) yields:
    $$\alpha_{\text{script}} \in [0.46652562338233129981152541102334622,\; 0.46652562338233129981152541102334623]$$
    strictly exceeding both the claimed bound `0.466525623382331299811525411022` and `[Du2026-15b]`'s exact 34-step upper endpoint `0.466525623382326634951818`. Reproduced `[OAI2026]` 7-step (`0.466101554898471...`) and `[Var2026]` 15-step (`0.466525061423431...`).
  - **Conditional disclosure check:** Honest and transparent in both `c15b_lb_cert.json` and `WAVE18_BREAKER_J_SUMMARY.md` (explicitly conditional on `[OAI2026]` Section 12.1, Lemma 12.1 & Eqs. (12.6)–(12.9) over characteristic zero).

### WR-6: `C_31a` UB (`< 82196291938169199 / 10^17`) — `SOUND_VERIFIED`
- **Independent verifier:** [ref10b_verify_c31a_ub.py](outputs/wave18_20261216/soundness_referee_10b_breaker_j/ref10b_verify_c31a_ub.py)
- **Mathematical verification:**
  - Verified line-by-line against `[Gu2026]` `PROOF.md` Sections 1–6 that every hypothesis of the covering lemma, disjointness of Eq. (4) gap pairs ($i \in [4, 13]$, $i+w \in [14+d, 13+d+j]$), poset transitivity, upper-set reduction Eq. (12), and Section 5 monotonicity ($0 < \theta < 1$, $P_0/Q_0 = g_0 < 1$) holds identically at $J = 10$ ($p_{\min} = 15 \ge h = 13$).
  - Verified exact `[Tom2026]` parameters ($h=13$, $z=223/625$, $\lambda = 8116075413730513074/2^{64}$), exact Eq. (9) ($t = 0\dots 25$), single sign change $f_0, f_1, f_2 < 0 < f_3$ and strict monotonicity of $g_{t+1}/g_t$, exact rational enclosures $Z(0) < 0, Z(1) < 0, Z(2) > 0$, and strict positivity of Eq. (12) for all $m = 0 \dots 11$ ($m \ge 12$ trivially $\ge 0$). Also confirmed $J = 11$ genuinely fails Eq. (12) at $m = 9$, confirming $J = 10$ is the maximal valid integer depth.
  - Dual-route 512-bit outward intervals (Route A series + Route B direct KL sum) agree to all 30 digits:
    $$\gamma_2 \le [0.821962919381691989724895884586,\; 0.821962919381691989724895884587] < \frac{82196291938169199}{10^{17}}.$$
  - Reproduced `[Gu2026]` $J=6$ baseline (`0.821962919382868445292547...`) and executed `200/200` live exact DP tests of `[Gu2026]` Section 2 on Lueker's automata $M_3$ and $M_4$ shortened all the way down to $p' = h$.
  - **Conditional disclosure check:** Honest and transparent in `c31a_ub_cert.json`, `WAVE18_BREAKER_J_SUMMARY.md`, and `manifest.json` (conditional on `[Tom2026]` $h=13$ automaton certificate and `[Gu2026]` Sections 1–5).

---

## 4. Forged-Certificate Negative Controls (42/42 Rejected) & AST/SHA-256 Audit

### 4.1 Forged-Certificate Negative Controls (`python` & `python -O`)
Executed via [ref10b_run_all_and_forgeries.py](outputs/wave18_20261216/soundness_referee_10b_breaker_j/ref10b_run_all_and_forgeries.py): **42/42 rejected (`0` accepted)** under Windows `python` (`3.12.1`, 348s) and **42/42 rejected (`0` accepted)** under Windows `python -O` (`3.12.1`, 348s), bit-identical across modes:

| WR | Rejected / Total | Forgeries Tested (All Rejected Under Both `python3` and `python3 -O`) |
|---|---|---|
| `C_103a` LB | **7 / 7** | JSON float (`6.0`); Row 2 shift `6->5` (F3 `99+85>=184`); stride `6->5` (F4 unique decoding); Row 1 scalar-vanish break (F3 `100+85>=185`); Row 1 pivot weight `1->2` (F2a); det const `1728->1730` (F5); overclaimed supremum `1/5557` |
| `C_97a` UB | **7 / 7** | JSON float (`318.0`); overclaimed UB (`...9320/10^24`); perturbed `p[1]`; bad `u_root_brackets[0]`; bad `sigma_root_brackets[0]`; truncated `Y_tail_p=310`; `S0=550/100 > sigma_1` |
| `C_30a` UB | **7 / 7** | JSON float (`7.0`); overclaimed target (`40383/3125`); lowered `K_frac`; lowered `M_frac < m_0`; `U[0]` tamper (outer CW); `G[1]=D_g` (contraction break); `B_vec[0]` tamper (inner 7th-power $j=1$) |
| `C_30a` LB | **7 / 7** | JSON float (`9.0`); overclaimed LB (`26818/2500`); lowered `B_cert[9][2]` (exact forest); negative dual multiplier `lam[1]`; lowered `rho_tail` (Case A); negated `c[11]` (signed tail); inflated `gamma0` |
| `C_15b` LB | **7 / 7** | JSON float (`95.0`); overclaimed target (`+2` ULP); illegal step `|k|=1`; illegal step `|k|=7`; tampered `base_factors_b`; flipped step-0 sign; truncated 60-step script |
| `C_31a` UB | **7 / 7** | JSON float (`10.0`); `J=11` (Eq. 12 failure at `m=9`); `J=13` (`p_min=12 < h=13`); overclaimed tight UB (`...198/10^17`); tampered `[Tom2026]` `lambda`; tampered `[Tom2026]` `z`; inconsistent `k=25` |

### 4.2 AST Security/Soundness & Integrity Audit of Breaker J's Verifiers
- **SHA-256 integrity (`manifest.json` vs disk):** `0` mismatches across all 6 certificate JSONs, all 6 Breaker J Python verifiers, and all 6 Breaker J Julia verifiers.
- **Strict JSON float / duplicate-key check:** `0` float literals or duplicate keys across all 6 certificate JSONs.
- **AST audit of all 6 Breaker J Python verifiers (`SEC-INV-01..03`, `AUD-INV-03`):**
  - `0` `ast.Assert` nodes
  - `0` `float` literals and `0` `float()` calls
  - `0` `eval` / `exec` / `compile` / `pickle.loads` / `__import__` / `shell=True`
  - `0` non-stdlib imports
  - `0` hardcoded `<posix-mount>/` or `<win-drive>:` paths
  - **Total AST Violations across all 6 Breaker J Python verifiers: `0`**
- **Cross-OS WSL Linux `python3 -O` (`3.12.3`) verification:** All 6/6 independent Referee #10B verifiers exited `0` bit-identically with peak RSS **`121.8 MB`** (`C_97a` UB: `19.8 MB`), well under the `2,048 MB` RAM cap.

---

## 5. Non-Blocking Metadata & Epistemic Advisories (Action Required Before Public Release)

1. **Advisory 1 — Fix 3 mislabeled `"name"` fields in `teorth_breaker_j/manifest.json` (non-math metadata bug):**
   - `WR-1` (`C_103a`): `manifest.json` currently says `"3-uniform hypergraph Turan density lower bound (3-wise independent algebraic design)"` $\to$ should be **`"Heilbronn triangle saving exponent lower bound (186-position H=185 double-scalar-vanishing design)"`**.
   - `WR-2` (`C_97a`): `manifest.json` currently says `"Asymptotic minimal spectral / Turan-type analytic constant upper bound (D=294, c=9/5)"` $\to$ should be **`"Reciprocal Fourier extremal constant 1/C^+(4) upper bound (D=294, c=9/5)"`**.
   - `WR-5` (`C_15b`): `manifest.json` currently says `"Deletion channel capacity lower bound at d=1/2 (95-step completion script, 2 <= |k| <= 6)"` $\to$ should be **`"Dual matrix multiplication exponent alpha lower bound over char 0 (95-step completion script, 2 <= |k| <= 6)"`**.
   *(The actual certificates, verifiers, and `WAVE18_BREAKER_J_SUMMARY.md` target the exact right constants; only `manifest.json`'s `"name"` strings were copy-pasted wrongly.)*
2. **Advisory 2 — `C_103a` LB PR Scope Note & Comment Typo:**
   - Although $C_{103a} \ge 1/5558$ is mathematically unconditional via `[Gir26H]`/`[Roe26H]`/`[Pet26I]`, any `teorth/optimizationproblems` PR should match `[Gup26H]` / `[Kaw2026-103a]` by explicitly noting that the finite checker verifies F1–F5 + scale arithmetic while inheriting the upstream lattice-transfer layer (and keeping the `*` marker pending Lean re-instantiation at $H=185$).
   - Minor typo in `design_186pos_H185.json` Row 3 `scalar_vanishing_note`: prose says `Z3 = 4*z^(0+0r+0r^2) = 4` (omitting `top_weight = -1`; true field value is `-4` in $\mathbb{F}_r$, which identically satisfies $c_1 = c_2 = 0$).
