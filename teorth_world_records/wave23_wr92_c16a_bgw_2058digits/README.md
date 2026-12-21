# WR #92 — `C_16a` (Brezis–Gallouet–Wainger Remainder Constant on $\mathbb{T}^2$): 2,058-Digit Unconditional Two-Sided Enclosure

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr) · ORCID `0000-0002-1217-5591`)  
**Release:** Priority Release `v2.15` (December 21, 2026)  
**Epistemic Tier:** **Tier 1 — 100% Unconditional on BOTH Sides** (self-contained 5-pillar global proof over all $\delta \in [1, \infty)$; `0` external assumptions, `0` JSON floats, `0` verifier `assert`s)  
**Live Upstream Status (`2026-12-21`, `teorth/optimizationproblems` `main` `5196f84308a2b310d3465a5ce19979576fbfdc22`):** **LIVE UNCONTESTED WORLD RECORD (`0` open PRs on `16a`)**

---

## 1. Certified World-Record Result & Strict Dominance Over Live `main` (`5196f843`)

For zero-mean functions $u \in H^2(\mathbb{T}^2)$ with frequency ratio $\delta(u) = \|\Delta u\|_{L^2}^2 / \|\nabla u\|_{L^2}^2 \ge 1$, the sharp Brezis–Gallouet–Wainger remainder constant is:

$$C_{16a} = \max_{\delta \ge 1} \Bigl[ 4\pi \Theta(\delta) - \ln(\delta) - \ln\bigl(1 + \ln(\delta)\bigr) \Bigr], \qquad \Theta(\delta) := \sup\bigl\{ |u(0)|^2 : \|\nabla u\|_2^2 = 1,\; \|\Delta u\|_2^2 = \delta \bigr\}.$$

Both independent zero-float Arb engines verify all **5 unconditional global pillars** over $\delta \in [1, \infty)$:
1. **Pillar 1 (Global Large-$\delta$ Tail, $\delta \ge D_{\mathrm{cut}} = 2^{20} = 1{,}048{,}576$, $K_0 = 32$):** Strict convexity of $f_\lambda(t) = 1/t - (t^2 + \lambda)^{-1/2}$ yields the closed-form global upper bound $U_{\mathrm{tail}}(\delta) \le 2.089650840512 < C_{16a}^{\mathrm{lo}}$ for every $\delta \ge 2^{20}$.
2. **Pillar 2 (Exact Rational Macro Cover of $[1, 39/10] \cup [396/100, 2^{20}]$):** `24` left + `59` right (`83` total) contiguous exact rational intervals with witness multipliers $\mu_i$, using exact 1D Poisson row summation + strict midpoint convexity (`macro_M_alg = 128`, `macro_K_exp = 12`) to certify $U_{\mu_i}(\delta) \le 2.156223998844 < C_{16a}^{\mathrm{lo}}$ away from the peak window.
3. **Pillar 3 (Peak Bijection & Unimodality on $\mu \in [120/1000, 125/1000]$, `256` subdivisions):** Certifies $\delta(125/1000) < 39/10 < 396/100 < \delta(120/1000)$, $\delta'(\mu) < 0$ ($D_{\max} \le 19.33753318 < 20$), and $R'(\mu) \ge 0.05635940748 > 0$, proving a unique global maximizer $\mu^\ast$ solving $R(\mu^\ast) = 0$.
4. **Pillar 4 (High-Precision Peak Bracket, `scale_bits = 3480`, `hp_M = 300`, `hp_K_exp = 790`, `hp_J_zeta = 535`):** Evaluates exact 1D Poisson row sums + alternating Hurwitz zeta tails (checking $3\lambda < M^2$) at adjacent dyadic rationals $\mu_\pm = m_\pm \cdot 2^{-3480}$ ($m_+ = m_- + 1$), certifying $R(\mu_-) < 0 < R(\mu_+)$ and quadratic peak gap $(\mu_+ - \mu_-)(-R(\mu_-)) D_{\max,\mathrm{int}} \le 1.777912225 \times 10^{-2096}$.
5. **Pillar 5 (Exact `10^-2060` Endpoints & Live Nesting):** Certifies `lo_num_dec / 10^2060 < Phi(mu_-) <= C_16a <= Phi(mu_-) + peak_gap < hi_num_dec / 10^2060` with `hi_num_dec - lo_num_dec = 3`, yielding **`2,058` shared certified fractional digits (`2,059` total digits)** strictly nested inside BOTH live upstream bounds:

| Metric | Live Upstream `main` (`5196f843`, `2026-12-21`) | **NEW LIVE WR #92 (`v2.15`)** | Improvement |
|---|---:|---:|---:|
| **Lower Bound** | `[Tir2026-16a-v2]` (`120` fractional digits) | **`2,058` shared fractional digits** (`10^-2060` endpoint) | **`+1,938` new certified digits** (`10^1940 / 3 ≈ 3.33 × 10^1939 ×` narrower than `10^-120`) |
| **Upper Bound** | `[Du2026-16a]` (`50` fractional digits) | **`2,058` shared fractional digits** (`10^-2060` endpoint) | **`+2,008` new certified digits** (`≈ 1.45 × 10^2009 ×` narrower than live `[Du2026-16a] - [Tir2026-16a-v2]` gap) |
| **Interval Width** | `≈ 4.355 × 10^-51` (live UB − live LB) | **`3 × 10^-2060`** (`hi - lo = 3` at `10^-2060`) | **100% Unconditional Tier 1 on BOTH sides** |
| **Live Open PRs on `16a`** | `0` | **`0`** | **Uncontested LIVE World Record** |

*(Historical archive continuity: Wave-13 Breaker F previously certified `C_16a` to `52` digits [Referee Suite 6 `SOUND_VERIFIED`]; `WR #92` reclaims the live `C_16a` world record atop `[Tir2026-16a-v2]` and `[Du2026-16a]`.)*

---

## 2. Exact 2,060-Place Certified Endpoints (`2,058` Shared Fractional Digits, Width `3 × 10^-2060`)

### Lower Bound (`lo_num_dec / 10^2060`, strictly `< C_16a`)

```text
2.
1562255281542129561227786454810810172761976288953056451401990725646762423498786216794921134400995939
2546064541257168402028015517853054414822992164340577764910355172432789391669294386471477757693529500
8330222366501175630282411872596697985524853278239008654408699352653633971094849932302361497278410226
1254288488191235157143680243175550024256579541572647563055739209689252783308485638769489877437204750
9774002307330104368656844448499832031703126655398666447400770853621488746950309239428506545288992104
9132352108524621402483651073396638443447556395662711674671094601638530426459829512205736250776246759
6726320811213797197083557031285447152530147096546478206571021351500737886039392070273449513208349144
2381573097055076877553333718030316718791759227501198428791675192331409662733503836074155860200781516
3307293650769332914785781708532180966443858495484866491490228241904127545593243974617877054799237345
0572797271946749346182299027728000116217112881710362839591912964085332820559178798320635252411437137
5192269553091703057653214884237914236761137887944038275237437320287381439549968034350331009737503603
3554495468808167697841575380209481105069664277733122499736203899941089829840246192219850453253099611
3490397845236472649959384885289166538251496760331845129676905868569441038593667175668994622574053002
6305097278085739850272137744060588567715015106593996015274993552327775777584335428676448473805565260
3067577660756275634919457547851079800230954734885305335585352307928087417924770145471579009817567539
1221426920942461927563749159107625049853975304529766942016372447061503101163942338647649268480637235
8967228044498547505170689073433233031081426642281170202410856626470538061933151814430856925234343657
5913362065349163597447511061050688112612668438751600391746097680182008069862169477654906483258815676
1701600813503057813759899244664661261084503140366622386980585256054620205518090895197788791451453637
7347133600083100210121351385992788239582328272924161335028319143420399206193058889396453275905250394
189079413981052646352979799655989951948477903101270926171429
```

### Upper Bound (`hi_num_dec / 10^2060`, strictly `> C_16a`)

```text
2.
1562255281542129561227786454810810172761976288953056451401990725646762423498786216794921134400995939
2546064541257168402028015517853054414822992164340577764910355172432789391669294386471477757693529500
8330222366501175630282411872596697985524853278239008654408699352653633971094849932302361497278410226
1254288488191235157143680243175550024256579541572647563055739209689252783308485638769489877437204750
9774002307330104368656844448499832031703126655398666447400770853621488746950309239428506545288992104
9132352108524621402483651073396638443447556395662711674671094601638530426459829512205736250776246759
6726320811213797197083557031285447152530147096546478206571021351500737886039392070273449513208349144
2381573097055076877553333718030316718791759227501198428791675192331409662733503836074155860200781516
3307293650769332914785781708532180966443858495484866491490228241904127545593243974617877054799237345
0572797271946749346182299027728000116217112881710362839591912964085332820559178798320635252411437137
5192269553091703057653214884237914236761137887944038275237437320287381439549968034350331009737503603
3554495468808167697841575380209481105069664277733122499736203899941089829840246192219850453253099611
3490397845236472649959384885289166538251496760331845129676905868569441038593667175668994622574053002
6305097278085739850272137744060588567715015106593996015274993552327775777584335428676448473805565260
3067577660756275634919457547851079800230954734885305335585352307928087417924770145471579009817567539
1221426920942461927563749159107625049853975304529766942016372447061503101163942338647649268480637235
8967228044498547505170689073433233031081426642281170202410856626470538061933151814430856925234343657
5913362065349163597447511061050688112612668438751600391746097680182008069862169477654906483258815676
1701600813503057813759899244664661261084503140366622386980585256054620205518090895197788791451453637
7347133600083100210121351385992788239582328272924161335028319143420399206193058889396453275905250394
189079413981052646352979799655989951948477903101270926171432
```

- **Shared `2,058`-fractional-digit prefix (`2,059` total digits):** `2.1562255281...09261714`.
- **Divergence at fractional digits `2059..2060`:** lower tail `...29`, upper tail `...32` (exact width `32 - 29 = 3` in units of `10^-2060`).
- **Cross-check at live upstream boundaries:**
  - Fractional digits `1..50`: `15622552815421295612277864548108101727619762889530` (strictly below `[Du2026-16a]` UB ending `...89531`).
  - Fractional digits `1..120`: `...25460645412571684020`, followed by `2801551785...` (strictly above `[Tir2026-16a-v2]` 120-digit LB ending `...1684020`).

---

## 3. Immutable File Inventory & SHA-256 Checksums

| File | Role | Bytes | SHA-256 |
|---|---|---:|---|
| [`cert_c16a.json`](cert_c16a.json) | Zero-float dyadic peak witness, 83-interval exact rational macro cover & 2,060-place endpoints (`0` JSON floats) | `16,139` | `9913a8848f17fdf5713c1e278c6c01757846b58f4b58069a54db7d042820e886` |
| [`generate_cert_c16a.py`](generate_cert_c16a.py) | Staged Newton peak solver & macro-cover certificate generator (`python-flint Arb`) | `22,603` | `26e27a7260b5dcb6d496c1105a4d902dc26d12b203c51fae1d2efd71bfe49aa2` |
| [`verify_c16a_independent.py`](verify_c16a_independent.py) | **Engine 1:** Zero-float, zero-`assert` `python3 -B -O` + `python-flint Arb` verifier (`10/10` NCs) | `26,158` | `a54ad8edd2b6aeac9f93f3888581815fcf8818ba2ad93ed976b87aa82e864a92` |
| [`verify_c16a_engine2.jl`](verify_c16a_engine2.jl) | **Engine 2:** Independent zero-float, zero-`@assert` Julia `Arblib.jl` verifier (`10/10` NCs) | `32,799` | `fe559a7496a2236badf402b55de55633eea055d5ebc7447e9ecf17055d8926dc` |

---

## 4. One-Line Independent Replay Commands & Dual-Engine Verification Receipts

Run directly inside `teorth_world_records/wave23_wr92_c16a_bgw_2058digits/`:

### Engine 1 — Standalone Python (`python-flint` Arb, `python3 -B -O`, Zero Floats, Zero `assert`s)

```bash
python3 -B -O verify_c16a_independent.py cert_c16a.json
```

**Observed In-Repo Replay Receipt (Windows `python-flint 0.9.0`):**
- `[AST SELF-AUDIT] PASS (0 floats, 0 float() calls, 0 asserts)`
- `[CERT LOAD] cert_c16a.json (16,139 bytes, SHA-256=9913a8848f17fdf5713c1e278c6c01757846b58f4b58069a54db7d042820e886)`
- `[ENGINE 1 VERIFY] PASS in 37,927 ms` (`total = 84,028 ms` including all 10 adversarial negative controls)
- `Pillar 1 (tail delta >= D_cut): U_tail_ub <= 2.08965084051 < claimed_lo`
- `Pillar 2 (macro cover 24+59 ivs): worst_left <= 2.15622399884, worst_right <= 2.15622391656`
- `Pillar 3 (monotonicity): D_max <= 19.33753318, min R' >= 0.05635940748 > 0`
- `Pillar 4 (peak bracket): R(mu_-) = -3.414013476e-1050 < 0 < R(mu_+) = 1.432988238e-1049, peak_gap <= 1.777912225e-2096`
- `Pillar 5 (certified enclosure): 2058 shared fractional digits (2059 total), width = 3 * 10^(-2060)`
- `Strict two-sided nesting inside live main ([Tir2026-16a-v2] 120d LB & [Du2026-16a] 50d UB): PASS`
- **Adversarial Negative Controls:** **`10 / 10` REJECTED** (`1_json_float_injected`, `2_wrong_constant_id`, `3_tightened_lo_past_C_lo`, `4_tightened_hi_past_C_hi`, `5_inverted_bounds`, `6_shifted_mu_lo_past_root`, `7_mu_hi_not_above_mu_lo`, `8_macro_gap_introduced`, `9_corrupted_macro_mu_near_peak`, `10_tail_delta_cut_too_small`)

### Engine 2 — Independent Julia (`Arblib.jl` + `SHA`, Zero Shared Code with Engine 1)

```bash
julia --startup-file=no verify_c16a_engine2.jl cert_c16a.json
```

**Observed In-Repo Replay Receipt (Linux / WSL `Julia 1.12.7` + `Arblib.jl`):**
- `[CERT LOAD] cert_c16a.json (16139 bytes, SHA-256=9913a8848f17fdf5713c1e278c6c01757846b58f4b58069a54db7d042820e886)`
- `[ENGINE 2 JULIA ARBLIB VERIFY] PASS in 30,776 ms` (`total = 69,670 ms`, wall `1:11.72`, peak RSS `422,028 KB = 412.14 MiB <= 2,048 MiB`)
- `Pillar 1`: `U_tail_ub <= 2.089650840512... < claimed_lo`
- `Pillar 2 (24+59 ivs)`: `worst_left <= 2.156223998844..., worst_right <= 2.156223916559...`
- `Pillar 3`: `D_max <= 19.337533175945..., min R' >= 0.0563594074847... > 0`
- `Pillar 4`: `R(mu_-) = -3.41401347605...e-1050 < 0 < R(mu_+) = 1.43298823760...e-1049, peak_gap <= 1.77791222458...e-2096`
- `Pillar 5`: `2058 shared fractional digits (2059 total), width = 3 * 10^(-2060)`, strict two-sided nesting PASS
- **Adversarial Negative Controls:** **`10 / 10` REJECTED** (+ raw JSON float literal rejected by strict zero-float parser)
