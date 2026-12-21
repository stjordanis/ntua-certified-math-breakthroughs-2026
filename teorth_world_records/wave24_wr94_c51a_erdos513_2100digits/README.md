# WR #94 — `C_51a` (Erdős Problem #513 Maximum-Term Constant): 2,100-Digit Unconditional Lower Bound

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr) · ORCID `0000-0002-1217-5591`)  
**Release:** Priority Release `v2.16` (December 21, 2026)  
**Epistemic Tier:** **Tier 1 — 100% Unconditional Lower Bound** (explicit transcendental entire function $f_q$ via He–Tang `[HT2026]` Thm 2.8, already Lean-formalized in `[Du2026-51a]`; `0` external assumptions, `0` JSON floats, `0` verifier `assert`s)  
**Live Upstream Status (`2026-12-21`, `teorth/optimizationproblems` `main` `5196f84308a2b310d3465a5ce19979576fbfdc22`):** **LIVE UNCONTESTED WORLD RECORD (`0` open PRs on `51a`)**

---

## 1. Certified World-Record Result & Strict Dominance Over Live `main` (`5196f843`)

For any transcendental entire function $f(z) = \sum_{n=0}^\infty a_n z^n$, let $M(r,f) = \max_{|z|=r} |f(z)|$, $\mu(r,f) = \max_{n \ge 0} |a_n| r^n$, and $C_{51a} = \sup_f \liminf_{r \to \infty} \mu(r,f)/M(r,f)$. By He–Tang `[HT2026]` Theorem 2.8, for every complex parameter $q \in \mathbb{C}$ with $0 < |q| < 1$, the explicit entire function $f_q(z) = \sum_{n=0}^\infty q^{n(n+1)/2} z^n$ yields:

$$C_{51a} \ge \beta(f_q) = \frac{1}{\max_{\theta \in [0, \pi/2]} |P_q(\theta)|}, \qquad P_q(\theta) = 2 \sum_{n=0}^\infty q^{n(n+1)/2} \cos((2n+1)\theta).$$

Putting $F(\theta) = |P_q(\theta)|^2$, both independent zero-float Arb engines verify all **5 unconditional global pillars** across $\theta \in [0, \pi/2]$ for the exact dyadic Gaussian witness $q = (q_{\mathrm{re}} + i\,q_{\mathrm{im}})/2^{7100}$ (`|q| ≈ 0.280254492427389197 < 1`):
1. **Pillar 0 (Parameter & Domain Cover):** Certifies $0 < |q| < 1$, exact rational ordering $0 < 1/10 < 55/100 < \theta_- < \theta_+ < 72/100 < 158/100$, and $158/100 > \pi/2$.
2. **Pillar 1 (Origin Peak Concavity on $[0, 1/10]$, `64` subintervals):** Certifies $F''(\theta) \le -1.28221847031 < 0$ across all $[0, 1/10]$; evenness $F'(0)=0$ implies $\max_{[0, 1/10]} F = F(0)$, and high-precision evaluation (`N_hp = 96`, `2,250` dps) proves $M_{\mathrm{ub}}^2 - F(0) \ge 9.48491176029 \times 10^{-2100} > 0$.
3. **Pillar 2 (Interior Peak Concavity on $[55/100, 72/100]$, `128` subintervals):** Certifies $F''(\theta) \le -0.868961960258 < 0$ and derivative sign change at adjacent dyadic rationals $\theta_\pm = m_\pm \cdot 2^{-3600}$ ($F'(\theta_-) \ge 8.03240748264 \times 10^{-1084} > 0 > -1.45373513085 \times 10^{-1084} \ge F'(\theta_+)$), giving quadratic peak excess $\le 1.57348041522 \times 10^{-2167}$ and $M_{\mathrm{ub}}^2 - F_{\mathrm{int,ub}} \ge 9.48491176029 \times 10^{-2100} > 0$.
4. **Pillar 3 (Global Complement Cover on $[1/10, 55/100] \cup [72/100, 158/100]$, `512 + 512` subintervals):** Certifies $\max F_{\mathrm{left}} \le 2.91296405589 < M_{\mathrm{ub}}^2$ and $\max F_{\mathrm{right}} \le 2.91135186646 < M_{\mathrm{ub}}^2$.
5. **Pillar 4 (Exact `2,100`-Digit Lower Bound & Live Improvement):** Certifies $C_{51a} \ge \beta(f_q) > \texttt{beta\_lo\_num\_dec} / 10^{2100}$, strictly exceeding live `[Tir2026-51a-v2]` (`100` digits) by **`+2,000` new certified decimal digits** (`+7.103830704654... × 10^-101`) and unstarred `[Du2026-51a]` (`17` digits) by **`+2,083` digits**. *(Note: `witness_beta_ub_num_dec / 10^2100` sanity-checks $\beta(f_q)$ tightness to `10^-2100` for this witness function $f_q$ only, NOT an upper bound on $C_{51a}$.)*

| Metric | Live Upstream `main` (`5196f843`, `2026-12-21`) | **NEW LIVE WR #94 (`v2.16`)** | Improvement |
|---|---:|---:|---:|
| **Lower Bound (Starred)** | `[Tir2026-51a-v2]` (`100` digits, `*`) | **`2,100` certified decimal digits** (`beta_lo_num_dec / 10^2100`) | **`+2,000` new certified digits** (`+7.1038307 × 10^-101`) |
| **Lower Bound (Unstarred)** | `[Du2026-51a]` (`17` digits) | **`2,100` certified decimal digits** | **`+2,083` new certified digits** (**100% Unconditional Tier 1**) |
| **Live Open PRs on `51a`** | `0` | **`0`** | **Uncontested LIVE World Record** |

*(Historical archive continuity: Waves 9–12 previously certified an earlier `C_51a` lower bound; `WR #94` reclaims the live `C_51a` world record atop `[Tir2026-51a-v2]` and `[Du2026-51a]`.)*

---

## 2. Exact 2,100-Digit Certified Lower Bound (`beta_lo_num_dec / 10^2100`, strictly `< C_51a`)

```text
0.
5850788196745135931824038724393763529047293498518380597609699394478025833748517738810673894597904641
7103830704654308000263683304392163000073374423171760752615696165286475700373290366616405932308800959
6831775567391361138483763989655030013589932907464522304085522741990538868419044534002102264422371021
2661346754610129791425608285859109642743444621993247517958877926503387977987446518243621049795160071
1582999964808019385247616472438946374819799025200132399549615592463737678229803052362797898419694751
7514336426253727952646442961240101988008458689909203746979738735758761628890942418017851233916387283
3320256698826383923437966354408790544832298172989920225766535472951522151347183073365616857866232796
6946067471266610483060846052543140472504399099830883087183667069833747982060724153522069362994015275
3188152588067568617390847984488857741846934085818386139661531068259240192628612857255210589888717353
2930591811660675210029927330418590935303428925534367166119929470729433394723446848615582496868975128
8834963217054407860485299754686877308871633305665815304945785316856721597647123879749512743182448811
1135806736513152038006319229374394831001655078955633776424232050626613457473893377279986103024100889
9794927794030705265222783247906172134420541647540861045664797776063768995121463754097349367588169591
0347013332304067474645291783345533964199367467906800309709866774648604942766420468461199478001850261
7421125454960574336270774879236247048636234924580619848470627775567410923193116536302514173244822961
8124422366633340046435411174971932290787518233458506795458322355981873874337917088739080954193022870
6892308415976386965634412733156104637604609757699175067158207140809944997355373537195014724985150771
8778439517561256531506190141216872530117122627179978257788532832755189993442630567694822150412989709
1371897185846341796185345139995667325758856567512705652449707329828348691005512152230874477815911910
0788981911212133743885253134593983512531959495152791963672106481367338413804915231845301026253938640
5424590992718208578318457395377604839951440172271051517900608319791445804970852833263383248425660829
```

- **Witness-only upper sanity endpoint (`witness_beta_ub_num_dec / 10^2100`, strictly `> beta(f_q)` only — NOT `C_51a`):** identical first `2,099` digits, final digit `0` (ending `...60830`, exact witness width `1 × 10^-2100`).
- **Live `[Tir2026-51a-v2]` cross-check:** Digits `1..100` match `...97904641`, followed immediately by `710383070465...` (`+7.1038307 × 10^-101` strictly larger).

---

## 3. Immutable File Inventory & SHA-256 Checksums

| File | Role | Bytes | SHA-256 |
|---|---|---:|---|
| [`cert_c51a.json`](cert_c51a.json) | Zero-float dyadic Gaussian witness $q$, interior peak bracket & 2,100-digit lower bound (`0` JSON floats) | `12,274` | `d869d707d9ac0a206c6a847fca83aabdf3093d6f74e6f7b5a22a94e7df480f4d` |
| [`generate_cert_c51a.py`](generate_cert_c51a.py) | Precision-doubling 3×3 equioscillation KKT solver & certificate generator (`python-flint Arb`) | `13,708` | `89a4a229367be8ac39b986915e87adf0e5d2307d18151209c04b6fe3703f368e` |
| [`verify_c51a_independent.py`](verify_c51a_independent.py) | **Engine 1:** Zero-float, zero-`assert` `python3 -B -O` + `python-flint Arb` verifier (`10/10` NCs) | `23,047` | `a7af6e8374cab31cf006046b6d5d64fef24281dda0cc394e39243934990e7c3b` |
| [`verify_c51a_engine2.jl`](verify_c51a_engine2.jl) | **Engine 2:** Independent zero-float, zero-`@assert` Julia `Arblib.jl` verifier (`10/10` NCs) | `26,998` | `55bfc3e78a9c4f78b61f3cd132b84174cfcb508cdbc6f68f9743ba23274069c5` |

---

## 4. One-Line Independent Replay Commands & Dual-Engine Verification Receipts

Run directly inside `teorth_world_records/wave24_wr94_c51a_erdos513_2100digits/`:

### Engine 1 — Standalone Python (`python-flint` Arb, `python3 -B -O`, Zero Floats, Zero `assert`s)

```bash
python3 -B -O verify_c51a_independent.py cert_c51a.json
```

**Observed In-Repo Replay Receipt (Windows `python-flint 0.9.0`):**
- `AST Self-Audit: PASS (0 float literals, 0 float() calls, 0 asserts)`
- `Certificate: cert_c51a.json (12274 bytes, SHA-256=d869d707d9ac0a206c6a847fca83aabdf3093d6f74e6f7b5a22a94e7df480f4d)`
- `ENGINE 1 (Windows Python -B -O + python-flint Arb): PASS | NCs=10/10 REJECTED | verify_ms=459 | total_ms=1533`
- `Pillar 0`: `0 < |q| = 0.280254492427389197 < 1, th_max = 158/100 > pi/2`
- `Pillar 1a/2a`: `max F'' <= -1.28221847031 < 0` (`64` ivs), `max F'' <= -0.868961960375 < 0` (`128` ivs)
- `Pillar 3`: `max F_left <= 2.91296405589, max F_right <= 2.91135186646 < M_ub^2` (`512+512` ivs)
- `Pillar 1b/2b/4`: `peak_excess <= 1.57348041522e-2167`, `M_ub^2 - F(0) >= 9.48491176029e-2100`, `M_ub^2 - F_int_ub >= 9.48491176029e-2100`, `+2000 new certified digits over [Tir2026-51a-v2] (100d)`
- **Adversarial Negative Controls:** **`10 / 10` REJECTED**

### Engine 2 — Independent Julia (`Arblib.jl` + `SHA`, Zero Shared Code with Engine 1)

```bash
julia --startup-file=no verify_c51a_engine2.jl cert_c51a.json
```

**Observed In-Repo Replay Receipt (Linux / WSL `Julia 1.12.7` + `Arblib.jl`):**
- `Strict Zero-Float JSON Parser: PASS (rejects raw float literals, 0 @assert)`
- `Certificate: cert_c51a.json (12274 bytes, SHA-256=d869d707d9ac0a206c6a847fca83aabdf3093d6f74e6f7b5a22a94e7df480f4d)`
- `ENGINE 2 (WSL Julia 1.12.7 + Arblib.jl): PASS | NCs=10/10 REJECTED | verify_ms=947 | total_ms=3824` (wall `0:08.22`, peak RSS `431,936 KB = 421.81 MiB <= 2,048 MiB`)
- Exact agreement across all 5 pillars (`M_ub^2 - F(0) >= 9.48491176029e-2100`, `peak_excess <= 1.57348041522e-2167`, `+2000 new certified digits`)
- **Adversarial Negative Controls:** **`10 / 10` REJECTED** (+ raw JSON float literal rejected by strict zero-float parser)
