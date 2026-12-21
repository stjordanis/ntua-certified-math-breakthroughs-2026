# WR #95 — `C_21c` (de Bruijn–Newman Constant of Davenport–Heilbronn $D(s)$): 1,000-Digit Enclosure

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr) · ORCID `0000-0002-1217-5591`)  
**Release:** Priority Release `v2.16` (December 21, 2026)  
**Epistemic Scope (`MATH-INV-01` Full Disclosure — Matching `C_21b` Standard):**
- **Lower Bound (`C_21c > t_lb_num_dec / 10^1000`):** **Tier 1 — 100% UNCONDITIONAL**, proved directly via complex-disc Rouché's theorem on $\overline{D}(z_{\mathrm{off}}, 10^{-550}) \subset \{\Im(z) > 0\}$ with **zero** reliance on `[Ray2026f]` or any external literature (`0` JSON floats, `0` verifier `assert`s).
- **Companion Upper Bound (`C_21c < t_ub_num_dec / 10^1000`):** **EXPLICITLY DISCLOSED CONDITIONAL** (`epistemic_disclosure.upper_bound` in `cert_c21c.json`) — combines our self-contained 1,000-digit 2D real Krawczyk enclosure of the unique nondegenerate real double zero $(t^\ast, z^\ast) \in B_{2D} \subset (t_{\mathrm{lb}}, t_{\mathrm{ub}}) \times \mathbb{R}$ with **`[Ray2026f]` Theorem 2.2's global nonreal-zero exclusion** outside its 30-digit box.  
**Live Upstream Status (`2026-12-21`, `teorth/optimizationproblems` `main` `5196f84308a2b310d3465a5ce19979576fbfdc22`):** **LIVE UNCONTESTED WORLD RECORD (`0` open PRs on `21c`)**

---

## 1. Certified World-Record Result & Strict Dominance Over Live `main` (`5196f843`)

For the Davenport–Heilbronn function $D(s) = \frac{1 - i\kappa}{2} L(s, \chi) + \frac{1 + i\kappa}{2} L(s, \overline{\chi})$ ($\chi$ primitive mod $5$ with $\chi(2)=i$, $\kappa = (\sqrt{10 - 2\sqrt{5}} - 2)/(\sqrt{5} - 1)$), the completed heat-flow entire function is

$$H_{DH,t}(z) = 2 \int_0^\infty e^{t v^2} \Phi_{DH}(v) \cos(z v)\,dv, \qquad \Phi_{DH}(v) = 8 e^{3v} \sum_{n=1}^\infty c_n n e^{-\frac{\pi}{5} n^2 e^{4v}},$$

with $c_n = (0, 1, \kappa, -\kappa, -1)$ for $n \equiv 0, 1, 2, 3, 4 \pmod 5$. Both independent zero-float Arb engines evaluate $H_{DH,t}^{(d)}(z)$ via **self-contained Analytic-Strip Poisson Summation** (`eta = 1/4 < pi/8`, `quad_h_den = 1950`, `quad_N_q = 4193`, `theta_N_max = 76`, `work_dps = 1320`) with closed-form theta-tail, strip-aliasing, and discrete-truncation bounds (zero black-box integrators), certifying:

1. **Pillar 0 (Modular Theta Functional Equation Self-Check):** Independently certifies $|\theta_{DH}(2/3) - (3/2)^{3/2} \theta_{DH}(3/2)| \le 1.923 \times 10^{-1319}$ (Engine 1) / $\le 8.346 \times 10^{-1338}$ (Engine 2), verifying $\Phi_{DH}(-v) = \Phi_{DH}(v)$ to `> 1,300` digits.
2. **Pillar 1 (100% UNCONDITIONAL Tier-1 Lower Bound `C_21c > t_lb_num_dec / 10^1000`):** At $t_{\mathrm{lb}}$, evaluates $H, H', H''$ at exact rational upper-half-plane witness $z_{\mathrm{off}} = x_{\mathrm{off}} + i y_{\mathrm{off}}$ with $y_{\mathrm{off}} \approx 9.51774 \times 10^{-501} \gg \rho = 10^{-550}$, proving $|H(z_{\mathrm{off}})| + \tfrac{1}{2} M_2 \rho^2 \le 4.806975447 \times 10^{-1154} < |H'(z_{\mathrm{off}})| \rho \ge 8.653229741 \times 10^{-1131}$ (margin $\ge 1.800 \times 10^{23}\times$ E1 / $4.201 \times 10^{41}\times$ E2). By Rouché's theorem, $H_{DH, t_{\mathrm{lb}}}$ has a nonreal zero strictly in $\{\Im(z) > 0\}$, proving $C_{21c} > t_{\mathrm{lb}}$ **unconditionally**.
3. **Pillar 2 (Companion 1,000-Digit 2D Real Krawczyk Enclosure, Disclosed Conditional UB):** Certifies a unique nondegenerate real double zero $(t^\ast, z^\ast)$ in $B_{2D} = [t_c \pm 10^{-1005}] \times [z_c \pm 10^{-1005}] \subset (t_{\mathrm{lb}}, t_{\mathrm{ub}}) \times \mathbb{R}$ (`step_inf <= 1.081e-1073` E1 / `3.251e-1083` E2, `q_2d <= 2.448079730e-922 < 1`), strictly nested inside `[Ray2026f]` Theorem 2.2's 30-digit box. Combined with `[Ray2026f]` Theorem 2.2 global nonreal-zero exclusion, this yields the companion 1,000-digit upper bound $C_{21c} < t_{\mathrm{ub}}$.

| Metric | Live Upstream `main` (`5196f843`, `2026-12-21`) | **NEW LIVE WR #95 (`v2.16`)** | Improvement & Epistemic Scope |
|---|---:|---:|---|
| **Lower Bound** | `[Tir2026-21c-v2]` (`120` digits, `*`) | **`1,000` decimal digits** (`t_lb_num_dec / 10^1000`) | **`+880` new certified digits** (`+1.4178218 × 10^-121`) — **100% UNCONDITIONAL Tier 1** (complex-disc Rouché, zero reliance on `[Ray2026f]`) |
| **Upper Bound** | `[Ray2026f]` (`30` digits, `*`) | **`1,000` decimal digits** (`t_ub_num_dec / 10^1000`) | **`+970` new certified digits (`10^970 ×` narrower)** — **DISCLOSED CONDITIONAL** on `[Ray2026f]` Thm 2.2 global nonreal-zero exclusion |
| **Interval Width** | `≈ 4.650 × 10^-31` (`[Ray2026f]` UB − `[Tir2026-21c-v2]` LB) | **`1 × 10^-1000`** (`999` shared decimal digits + exact `...842 < C_21c < ...843`) | Exact 1,000-digit bracket strictly nested inside BOTH live endpoints |
| **Live Open PRs on `21c`** | `0` | **`0`** | **Uncontested LIVE World Record** |

*(Historical archive continuity: Wave-15 Breaker H previously certified `C_21c` to `100` digits [Referee Suite 7 `SOUND_VERIFIED`]; `WR #95` advances `C_21c` to `1,000` certified decimal digits with a 100% unconditional Tier-1 Rouché lower bound.)*

---

## 2. Exact 1,000-Digit Certified Endpoints (`width = 10^-1000`)

### 100% Unconditional Lower Bound (`t_lb_num_dec / 10^1000`, strictly `< C_21c`)

```text
0.
2306073618964546098606595074855350275979184367701596338458912385850857226046527985310802458543055437
4166228547285500121814178218000580458891764005395086695292746564108704978272342518588587151879748179
4539379430544458524062098479668147788649744584215486953561780317726994833259873544002024338694477706
6005440951947756462496391091188128272040224004696271677983224371466474914468604576155237437009300368
5438161970946850120833971444423926028350799876131112660091452158055548693086548045594333442548961063
6222805385254433975077824959010398554229663874908661240149660533592055212191636148789625420689957760
0018045672582390008991770708534458040871672240319199880866244247346209330436517143086311521062575576
0440946183139883343484356108135587682217938234598475432443667395386782374127666189721396685521121323
8062813313628283611669501341438193411203240489518144083687141888671135964971933822665833915382502788
6615349839903912528569125017708942050689001892943630234962728141421971071579245443767717191012383842
```

### Companion Upper Bound (`t_ub_num_dec / 10^1000`, conditional on `[Ray2026f]` Thm 2.2)

```text
0.
2306073618964546098606595074855350275979184367701596338458912385850857226046527985310802458543055437
4166228547285500121814178218000580458891764005395086695292746564108704978272342518588587151879748179
4539379430544458524062098479668147788649744584215486953561780317726994833259873544002024338694477706
6005440951947756462496391091188128272040224004696271677983224371466474914468604576155237437009300368
5438161970946850120833971444423926028350799876131112660091452158055548693086548045594333442548961063
6222805385254433975077824959010398554229663874908661240149660533592055212191636148789625420689957760
0018045672582390008991770708534458040871672240319199880866244247346209330436517143086311521062575576
0440946183139883343484356108135587682217938234598475432443667395386782374127666189721396685521121323
8062813313628283611669501341438193411203240489518144083687141888671135964971933822665833915382502788
6615349839903912528569125017708942050689001892943630234962728141421971071579245443767717191012383843
```

- **Shared `999`-digit prefix:** `0.2306073618...9101238384`, followed by `2` (LB) and `3` (UB), exact width `1 × 10^-1000`.
- **Cross-check at live upstream boundaries:** Digits `1..30` lie strictly inside `[Ray2026f]` (`...507485` to `...507486`), and digits `1..120` match `[Tir2026-21c-v2]` (`...2855001218`) followed immediately by `1417821800...` (`+1.4178218 × 10^-121` strictly larger).

---

## 3. Immutable File Inventory & SHA-256 Checksums

| File | Role | Bytes | SHA-256 |
|---|---|---:|---|
| [`cert_c21c.json`](cert_c21c.json) | Zero-float off-axis Rouché witness, 2D Krawczyk double-zero center & 1,000-digit endpoints (`0` JSON floats) | `6,585` | `2a2c8d4c6f37cf49ea7380efa3d0e6c8ac92adc169167e4b97de8580db8f416a` |
| [`generate_cert_c21c.py`](generate_cert_c21c.py) | Staged 2D Newton double-zero & off-axis complex root certificate generator (`python-flint Arb`) | `11,606` | `4393412f09b34fab6afddf0e98ad9def579ebf580d2bc9e28594407ba1980028` |
| [`verify_c21c_independent.py`](verify_c21c_independent.py) | **Engine 1:** Zero-float, zero-`assert` `python3 -B -O` + `python-flint Arb` verifier (`10/10` NCs) | `23,456` | `bc858cdae08372e886a13acb117a71b8c05b8fa1377c3b4749811bfd47e8ad51` |
| [`verify_c21c_engine2.jl`](verify_c21c_engine2.jl) | **Engine 2:** Independent zero-float, zero-`@assert` Julia `Arblib.jl` verifier (`10/10` NCs) | `29,722` | `c866c62cb3261f52d25cf0c2a7bc1763fb227ff1a39a577515c3c800c6927fe3` |

---

## 4. One-Line Independent Replay Commands & Dual-Engine Verification Receipts

Run directly inside `teorth_world_records/wave24_wr95_c21c_davenport_heilbronn_1000digits/`:

### Engine 1 — Standalone Python (`python-flint` Arb, `python3 -B -O`, Zero Floats, Zero `assert`s)

```bash
python3 -B -O verify_c21c_independent.py cert_c21c.json
```

**Observed In-Repo Replay Receipt (Windows `python-flint 0.9.0`):**
- `AST Self-Audit: PASS (0 float literals, 0 float() calls, 0 asserts)`
- `Certificate: cert_c21c.json (6585 bytes, SHA-256=2a2c8d4c6f37cf49ea7380efa3d0e6c8ac92adc169167e4b97de8580db8f416a)`
- `ENGINE 1 (Windows Python -B -O + python-flint Arb): PASS | NCs=10/10 REJECTED | verify_ms=10949 | total_ms=19753`
- `Pillar 0`: `|theta_DH(2/3) - (3/2)^(3/2) theta_DH(3/2)| <= 1.922964553e-1319`
- `Pillar 1 (UNCONDITIONAL LB)`: `y_off - rho >= 9.517744811e-501 > 0`, `M2_off <= 9.091680763e-81`, `LHS <= 4.806975447e-1154 < 8.653229741e-1131 <= RHS (margin >= 1.800140200e+23x)`
- `Pillar 2 (2D Krawczyk, cond. [Ray2026f] Thm 2.2 UB)`: `step_inf <= 1.081157451e-1073`, `q_2d <= 2.448079730e-922 < 1`, `width = 1 * 10^(-1000)`
- **Adversarial Negative Controls:** **`10 / 10` REJECTED**

### Engine 2 — Independent Julia (`Arblib.jl` + `SHA`, Zero Shared Code with Engine 1)

```bash
julia --startup-file=no verify_c21c_engine2.jl cert_c21c.json
```

**Observed In-Repo Replay Receipt (Linux / WSL `Julia 1.12.7` + `Arblib.jl`):**
- `Strict Zero-Float JSON Parser: PASS (rejects raw float literals, 0 @assert)`
- `Certificate: cert_c21c.json (6585 bytes, SHA-256=2a2c8d4c6f37cf49ea7380efa3d0e6c8ac92adc169167e4b97de8580db8f416a)`
- `ENGINE 2 (WSL Julia 1.12.7 + Arblib.jl): PASS | NCs=10/10 REJECTED | verify_ms=14758 | total_ms=24888` (wall `0:31.04`, peak RSS `404,180 KB = 394.71 MiB <= 2,048 MiB`)
- `Pillar 0`: `<= 8.345594314e-1338`; `Pillar 1 (UNCONDITIONAL LB)`: `LHS <= 2.059844429e-1172 < 8.653229741e-1131 <= RHS (margin >= 4.200914214e+41x)`; `Pillar 2`: `step_inf <= 3.250608199e-1083`, `q_2d <= 2.448079730e-922 < 1`, `width = 1 * 10^(-1000)`
- **Adversarial Negative Controls:** **`10 / 10` REJECTED** (+ raw JSON float literal rejected by strict zero-float parser)
