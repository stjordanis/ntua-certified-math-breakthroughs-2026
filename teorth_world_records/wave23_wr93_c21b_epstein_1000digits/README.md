# WR #93 — `C_21b` (de Bruijn–Newman Constant of Principal Epstein Zeta $Q_{15}(s)$): 1,000-Digit Enclosure

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr) · ORCID `0000-0002-1217-5591`)  
**Release:** Priority Release `v2.15` (December 21, 2026)  
**Epistemic Scope (`MATH-INV-01` Full Disclosure):**
- **Lower Bound (`C_21b > t_lb_num_dec / 10^1000`):** **Tier 1 — 100% UNCONDITIONAL** (`lb_unconditional: true`), proved directly via complex-disc Rouché's theorem strictly inside the open upper half-plane $\{\Im(z) > 0\}$ with **zero** reliance on `[Ray2026e]` or any external literature (`0` JSON floats, `0` verifier `assert`s).
- **Companion Upper Bound (`C_21b < t_ub_num_dec / 10^1000`):** **EXPLICITLY DISCLOSED CONDITIONAL** (`ub_conditional_on` in `cert_c21b.json`) — combines our self-contained 1,000-digit 2D real Krawczyk enclosure of the unique nondegenerate real double zero $(t^\ast, z^\ast) \in B_{2D} \subset (t_{\mathrm{lb}}, t_{\mathrm{ub}}) \times \mathbb{R}$ with **`[Ray2026e]` Theorem 2.1's global nonreal-zero exclusion** outside its 30-digit box.  
**Live Upstream Status (`2026-12-21`, `teorth/optimizationproblems` `main` `5196f84308a2b310d3465a5ce19979576fbfdc22`):** **LIVE UNCONTESTED WORLD RECORD (`0` open PRs on `21b`)**

---

## 1. Certified World-Record Result & Strict Dominance Over Live `main` (`5196f843`)

For the principal Epstein zeta function of discriminant $-15$,

$$Q_{15}(s) = \frac{1}{2} \sum_{(m,n) \in \mathbb{Z}^2 \setminus \{(0,0)\}} (m^2 + mn + 4n^2)^{-s}, \qquad C(s) = s(s-1)\left(\frac{2\pi}{\sqrt{15}}\right)^{-s} \Gamma(s) Q_{15}(s),$$

the heat-flow family $H_t(z) = \int_0^\infty e^{t v^2} \Phi_{15}(v) \cos(zv)\,dv$ satisfies $\partial_t H_t = -\partial_z^2 H_t$, and $C_{21b}$ is the infimum of real $t$ for which all zeros of $H_t$ are real. Both independent zero-float Arb engines evaluate $H_t^{(m)}(z)$ using **self-contained Analytic-Strip Poisson Summation** (`eta = 1/2`, `quad_h_den = 825`, `quad_N_q = 3120`, `quad_K_max = 1680`) with explicit closed-form theta-series truncation, strip aliasing, and discrete truncation bounds (zero black-box integrators), certifying:

1. **Pillar 0 (Theta Functional Self-Duality Check):** Verifies $|g'(0) + 1/2| \le 2.28 \times 10^{-1159}$ (Engine 1) / $\le 1.29 \times 10^{-1177}$ (Engine 2) directly from exact integer enumeration of $r_{15}(k)/2$.
2. **Pillar 1 (100% UNCONDITIONAL Tier-1 Lower Bound `C_21b > t_lb_num_dec / 10^1000`):** At $t_{\mathrm{lb}}$, evaluates $H_{t_{\mathrm{lb}}}(z_{\mathrm{off}})$ and $H'_{t_{\mathrm{lb}}}(z_{\mathrm{off}})$ at exact rational $z_{\mathrm{off}} = (x_{\mathrm{off}} + i y_{\mathrm{off}}) / 10^{1090}$ with $y_{\mathrm{off}} \approx 1.07614 \times 10^{-500} \gg \rho = 10^{-550}$ so $\overline{D}(z_{\mathrm{off}}, \rho) \subset \{\Im(z) > 0\}$. With certified global derivative bound $M_2 \le 8.0211850 \times 10^7$, proves $|H(z_{\mathrm{off}})| + \tfrac{1}{2} M_2 \rho^2 \le 4.010592490 \times 10^{-1093} < |H'(z_{\mathrm{off}})| \rho \ge 5.170304843 \times 10^{-1058}$ (safety margin $\ge 1.289 \times 10^{35}\times$). By Rouché's theorem, $H_{t_{\mathrm{lb}}}$ has an off-axis zero strictly in $\{\Im(z) > 0\}$, unconditionally proving $C_{21b} > t_{\mathrm{lb}}$.
3. **Pillar 2 (Companion 1,000-Digit 2D Real Krawczyk Enclosure, Disclosed Conditional UB):** Certifies a unique nondegenerate real double zero $(t^\ast, z^\ast)$ of $(H_t(z), H'_t(z)) = (0, 0)$ in $B_{2D} = [t_c \pm 10^{-1005}] \times [z_c \pm 10^{-1005}] \subset (t_{\mathrm{lb}}, t_{\mathrm{ub}}) \times \mathbb{R}$ (`step_inf <= 4.637203301e-1021`, contraction `q_2d <= 7.024913360e-989 < 1`), strictly nested inside `[Ray2026e]` Theorem 2.1's 30-digit box. Combined with `[Ray2026e]` Theorem 2.1 global nonreal-zero exclusion, this yields the companion 1,000-digit upper bound $C_{21b} < t_{\mathrm{ub}}$.

| Metric | Live Upstream `main` (`5196f843`, `2026-12-21`) | **NEW LIVE WR #93 (`v2.15`)** | Improvement & Epistemic Scope |
|---|---:|---:|---|
| **Lower Bound** | `[Tir2026-21b]` (`50` digits) | **`1,000` decimal digits** (`t_lb_num_dec / 10^1000`) | **`+950` new certified digits** — **100% UNCONDITIONAL Tier 1** (complex-disc Rouché, zero reliance on `[Ray2026e]`) |
| **Upper Bound** | `[Ray2026e]` (`30` digits) | **`1,000` decimal digits** (`t_ub_num_dec / 10^1000`) | **`+970` new certified digits (`10^970 ×` narrower)** — **DISCLOSED CONDITIONAL** on `[Ray2026e]` Thm 2.1 global nonreal-zero exclusion |
| **Interval Width** | `≈ 3.105 × 10^-31` (`[Ray2026e]` UB − `[Tir2026-21b]` LB) | **`1 × 10^-1000`** (`999` shared decimal digits + exact `...246 < C_21b < ...247`) | Exact 1,000-digit bracket strictly nested inside BOTH live endpoints |
| **Live Open PRs on `21b`** | `0` | **`0`** | **Uncontested LIVE World Record** |

*(Historical archive continuity: Wave-15 Breaker H previously certified `C_21b` to `100` digits [Referee Suite 7 `SOUND_VERIFIED`]; `WR #93` advances `C_21b` to `1,000` certified decimal digits with a 100% unconditional Tier-1 Rouché lower bound.)*

---

## 2. Exact 1,000-Digit Certified Endpoints (`width = 10^-1000`)

### 100% Unconditional Lower Bound (`t_lb_num_dec / 10^1000`, strictly `< C_21b`)

```text
0.
3052707130243073402593374142166894993691966245997154950376738445118955114616104581031679428439791293
4140656219284014952205788426204257014335710410556879373368365068789650485266567257843662901886037576
0446092379095679692152033994984506700421810402600851823753113488166977670190633610832351097806535050
1661680751037215294330974394035827798548398474875713150895159728442745729814132397751092544236136228
0443357379630401937803989951782264657034627955092566699214578029606999528850072556490259703660581414
5923988403825203738398198459376199494380879207264309880704734450411026556292719903670952563365960006
2057312408683064685056766293407833289952971552293612551944368005040586514581174744140802499816683050
9940526085190892382704571710092883686763448805815218075089829231309212587921076637043416507752140221
2446917045837470934627611270127169926941132879957439947167684511440769976824637976171200160688993690
8790491141578202271883002361776199928984853159363561665433680334480730608767477092297596456094258246
```

### Companion Upper Bound (`t_ub_num_dec / 10^1000`, conditional on `[Ray2026e]` Thm 2.1)

```text
0.
3052707130243073402593374142166894993691966245997154950376738445118955114616104581031679428439791293
4140656219284014952205788426204257014335710410556879373368365068789650485266567257843662901886037576
0446092379095679692152033994984506700421810402600851823753113488166977670190633610832351097806535050
1661680751037215294330974394035827798548398474875713150895159728442745729814132397751092544236136228
0443357379630401937803989951782264657034627955092566699214578029606999528850072556490259703660581414
5923988403825203738398198459376199494380879207264309880704734450411026556292719903670952563365960006
2057312408683064685056766293407833289952971552293612551944368005040586514581174744140802499816683050
9940526085190892382704571710092883686763448805815218075089829231309212587921076637043416507752140221
2446917045837470934627611270127169926941132879957439947167684511440769976824637976171200160688993690
8790491141578202271883002361776199928984853159363561665433680334480730608767477092297596456094258247
```

- **Shared `999`-digit prefix:** `0.3052707130...609425824`, followed by `6` (LB) and `7` (UB), exact width `1 × 10^-1000`.
- **2D Krawczyk double-zero center (`t_center_num_dec / 10^1020`):** ends `...609425824657903881152512741927` (`r_2d = 10^-1005`, strictly interior to `(t_lb, t_ub)`).
- **Cross-check at live upstream boundaries:**
  - Digits `1..30`: `305270713024307340259337414216` (strictly inside `[Ray2026e]` `(305270...414216, 305270...414217) × 10^-30`).
  - Digits `1..50`: `30527071302430734025933741421668949936919662459971`, followed by `5495037673...` (strictly above `[Tir2026-21b]` 50-digit LB).

---

## 3. Immutable File Inventory & SHA-256 Checksums

| File | Role | Bytes | SHA-256 |
|---|---|---:|---|
| [`cert_c21b.json`](cert_c21b.json) | Zero-float off-axis Rouché witness, 2D Krawczyk double-zero center & 1,000-digit endpoints (`0` JSON floats) | `6,312` | `f51437c5b9ecceb1421fc730b1f73421fa4dd001596271194621fdcf1b441f39` |
| [`generate_cert_c21b.py`](generate_cert_c21b.py) | Staged 2D Newton double-zero & off-axis complex root certificate generator (`python-flint Arb`) | `14,320` | `3de0f7cf881dd14d4272734ce5d6ffde256a8a90d950f51f796a14003f027af0` |
| [`verify_c21b_independent.py`](verify_c21b_independent.py) | **Engine 1:** Zero-float, zero-`assert` `python3 -B -O` + `python-flint Arb` verifier (`10/10` NCs) | `20,501` | `36400457420b1d1bfb466620e8a815f15aba98ede2b328d5596d563161f61e4d` |
| [`verify_c21b_engine2.jl`](verify_c21b_engine2.jl) | **Engine 2:** Independent zero-float, zero-`@assert` Julia `Arblib.jl` verifier (`10/10` NCs) | `26,039` | `316ceb700eac68ee9980e359125d5c240a56c3ff6288ed99424fdaac54e0ad22` |

---

## 4. One-Line Independent Replay Commands & Dual-Engine Verification Receipts

Run directly inside `teorth_world_records/wave23_wr93_c21b_epstein_1000digits/`:

### Engine 1 — Standalone Python (`python-flint` Arb, `python3 -B -O`, Zero Floats, Zero `assert`s)

```bash
python3 -B -O verify_c21b_independent.py cert_c21b.json
```

**Observed In-Repo Replay Receipt (Windows `python-flint 0.9.0`):**
- `[AST SELF-AUDIT] PASS (0 floats, 0 float() calls, 0 asserts)`
- `[CERT LOAD] cert_c21b.json (6,312 bytes, SHA-256=f51437c5b9ecceb1421fc730b1f73421fa4dd001596271194621fdcf1b441f39)`
- `[ENGINE 1 VERIFY] PASS in 17,440 ms` (`total = 25,140 ms` including all 10 adversarial negative controls)
- `Pillar 0 (theta self-duality): |g'(0) + 1/2| <= 2.2758472e-1159`
- `Pillar 1 (UNCONDITIONAL LB): Rouché LHS <= 4.010592490e-1093 < RHS >= 5.170304843e-1058 (margin >= 1.289162351e+35x, M2 <= 8.0211850e+7)`
- `Pillar 2 (2D Krawczyk enclosure): step_inf <= 4.637203301e-1021, q_2d <= 7.024913360e-989 < 1`
- `Certified 1,000-digit bracket: P = 1000 (width = 1 * 10^(-1000))`
- `Strictly beats live main [Tir2026-21b] (50d LB, +950 new digits, 100% UNCONDITIONAL) & nests inside [Ray2026e] (30d): PASS`
- **Adversarial Negative Controls:** **`10 / 10` REJECTED** (`1_json_float_injected`, `2_wrong_constant_id`, `3_t_lb_pushed_to_t_ub`, `4_rouche_disk_crosses_real_axis`, `5_perturbed_x_off_fails_rouche`, `6_negated_y_off_not_uhp`, `7_inverted_t_bounds`, `8_shifted_krawczyk_t_center`, `9_krawczyk_box_escapes_t_ub`, `10_too_coarse_quad_h_den`)

### Engine 2 — Independent Julia (`Arblib.jl` + `SHA`, Zero Shared Code with Engine 1)

```bash
julia --startup-file=no verify_c21b_engine2.jl cert_c21b.json
```

**Observed In-Repo Replay Receipt (Linux / WSL `Julia 1.12.7` + `Arblib.jl`):**
- `[CERT LOAD] cert_c21b.json (6312 bytes, SHA-256=f51437c5b9ecceb1421fc730b1f73421fa4dd001596271194621fdcf1b441f39)`
- `[ENGINE 2 JULIA ARBLIB VERIFY] PASS in 22,862 ms` (`total = 35,241 ms`, wall `0:37.04`, peak RSS `402,212 KB = 392.79 MiB <= 2,048 MiB`)
- `Pillar 0 (theta self-duality): |g'(0) + 1/2| <= 1.28479...e-1177`
- `Pillar 1 (UNCONDITIONAL LB): Rouché LHS <= 4.01059248954...e-1093 < RHS >= 5.17030484292...e-1058 (margin >= 1.28916235105e+35x, M2 <= 80211849.7908...)`
- `Pillar 2 (2D Krawczyk enclosure): step_inf <= 4.63720330074...e-1021, q_2d <= 7.02491335968...e-989 < 1`
- `Certified 1,000-digit bracket: P = 1000 (width = 1 * 10^(-1000))`
- **Adversarial Negative Controls:** **`10 / 10` REJECTED** (+ raw JSON float literal rejected by strict zero-float parser)
