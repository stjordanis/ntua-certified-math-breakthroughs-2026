# WR #100 (CENTURY MILESTONE!) — `C_80a` (Ising Perceptron Capacity Threshold): 1,000-Digit Two-Sided Gardner Root Enclosure

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr) · ORCID `0000-0002-1217-5591`)  
**Release:** Historic Century-Milestone Priority Release `v2.17` (December 21, 2026) — **`100 / 100` Dual-Verified `teorth/optimizationproblems` World Records (`0` Retractions!)**  
**Epistemic Scope (`MATH-INV-01` Full Disclosure):**
- **Scalar Gardner Root Enclosure (`alpha* in (alpha_lo, alpha_hi)`, width `10^-1000`):** **Tier 1 — 100% UNCONDITIONAL**, proved completely from first principles via explicit trapezoidal sums with closed-form elementary analytic-strip Poisson summation aliasing bounds, real-axis truncation tails, independent Maclaurin `erfc` cross-check, 535-dps IVT fixed-point certification, and exact quadratic Envelope Theorem error bounds (**ZERO black-box numerical integrators**, `0` JSON floats, `0` verifier `assert`s).
- **Capacity Transfer (`C_80a = alpha*`):** **EXPLICITLY DISCLOSED** — inherits **`[DS2025]` Proposition 1.3** and **`[Shm2026]` Theorem 1.1** identifying the zero-margin Ising perceptron capacity threshold $C_{80a}$ with the Krauth–Mézard/Gardner root $\alpha^\ast$, on the **exact same footing** as all recent upstream records (`[Shm2026]`, `[Fen2026]`, `[Du2026-80a]`, `[Tir2026-80a]`, `[NW2026-80a]`, `[Tir2026-80a-v2]`).  
**Live Upstream Status (`2026-12-21`, `teorth/optimizationproblems` `main` `5196f84308a2b310d3465a5ce19979576fbfdc22`):** **LIVE UNCONTESTED TWO-SIDED WORLD RECORD (`0` open PRs on `80a`)**

---

## 1. Certified Century-Milestone Result & Dual-Sided Dominance Over Live `main` (`5196f843`)

For the zero-margin Ising perceptron $Z(G) = |\{\sigma \in \{-1,1\}^N : G\sigma \ge 0\}|$ ($M = \lfloor \alpha N \rfloor$), the Krauth–Mézard/Gardner capacity threshold $\alpha^\ast$ is the unique root of the replica-symmetric free entropy $G(\alpha, q^\ast(\alpha)) = 0$ coupled to the fixed point $q = \Psi(\alpha, q)$.

Both independent zero-float Arb engines evaluate all 6 Gaussian integrals ($I_1, I_2, I_3, I_4, I_1', \partial_{\hat{q}}\Psi$) directly with **ZERO black-box integrators** across all **5 self-contained proof pillars**:
1. **Pillar 0 (Dual-Sided Exact Integer Live Dominance):** Pure integer verification that `alpha_hi < [NW2026-80a]` (`+940` new digits, `-6.454105386e-61`) AND `alpha_lo > [Tir2026-80a-v2]` (`+900` new digits, `+4.116887906e-101`), matching ALL 100 digits of `[Tir2026-80a-v2]` verbatim with `width = 1 × 10^-1000`.
2. **Pillar 1 (Independent Maclaurin `erfc` Cross-Check + Closed-Form Analytic-Strip Poisson Bounds):** Cross-checks Arb `erfc(u)` against direct alternating Maclaurin series at 5 test points (`1/4, 1/2, 1, 2, 3`) to `< 10^-75`; certifies $\delta = c\eta_1/\sqrt{2} \le 0.7639412311 < \sqrt{\ln 2}$ (`2 - exp(delta^2) >= 0.2075091218 > 0`, `eta1 = 19/20`, `h1 = 1/412`, `R = 70`, `err12 <= 7.1249013e-1063`) and $s\eta_2 \le 1.284081323 < \pi/2$ (`cos(s*eta2) >= 0.2828028603 > 0`, `eta2 = 4/5`, `h2 = 1/486`, `R = 70`, `err34 <= 3.9626355e-1060`).
3. **Pillar 2 (Box Derivative Enclosures + 535-dps IVT Fixed Points + Exact Quadratic Envelope Theorem):** Certifies `dqhat/dq = 11.26989061 > 0` and contraction slope `dPsi/dq = 0.7435239880 < 1` uniformly on the entire box; encloses $q_L, q_U$ to width $2 \times 10^{-506}$ via 535-dps IVT (`f_lo >= +2.1631756e-507`, `f_hi <= -2.9663446e-507`); applies exact analytical Envelope Theorem $\partial_q G(\alpha, q) = \frac{1}{2}(\partial_q \hat{q})(q - \Psi(\alpha, q))$ yielding $|G(\alpha, q^\ast) - G(\alpha, q_{\mathrm{mid}})| \le \varepsilon_{\mathrm{env}} \le 1.6715190 \times 10^{-1012}$.
4. **Pillar 3 (1,045-dps Rigorous Free-Entropy Sign Certification):** Certifies `G(alpha_lo, q_L) >= +1.04024146721e-1000 > 0` AND `G(alpha_hi, q_U) <= -4.65365526329e-1002 < 0` after adding full strip, truncation, and Envelope Theorem error enclosures.
5. **Pillar 4 (Global Strict Monotonicity & Independent Envelope FD Cross-Check):** Certifies $\frac{d}{d\alpha} G(\alpha, q^\ast(\alpha)) = I_2(c) \le -1.086778020 < 0$ across the entire bracket (proving uniqueness of $\alpha^\ast \in (\alpha_{\mathrm{lo}}, \alpha_{\mathrm{hi}})$) and cross-checks the Envelope Theorem by central finite difference (`|FD - Env| <= 2.1786193e-40`).

| Metric | Live Upstream `main` (`5196f843`, `2026-12-21`) | **NEW LIVE WR #100 (`v2.17`)** | Improvement & Epistemic Scope |
|---|---:|---:|---|
| **Upper Bound** | `[NW2026-80a]` (`60` digits, `*`) | **`1,000` frac digits** (`alpha_hi_num_dec / 10^1000`) | **`+940` new certified digits** (`-6.454105386e-61`) — **Gardner root Tier 1 Unconditional; transfer inherits `[DS2025]` Prop. 1.3 & `[Shm2026]` Thm 1.1** |
| **Lower Bound** | `[Tir2026-80a-v2]` (`100` digits, `*`) | **`1,000` frac digits** (`alpha_lo_num_dec / 10^1000`) | **`+900` new certified digits** (`+4.116887906e-101`) — **Gardner root Tier 1 Unconditional; transfer inherits `[DS2025]` Prop. 1.3 & `[Shm2026]` Thm 1.1** |
| **Interval Width** | `≈ 6.454 × 10^-61` (live UB − live LB) | **`1 × 10^-1000`** (`999` shared frac digits) | Matches all `100/100` digits of `[Tir2026-80a-v2]` verbatim |
| **Live Open PRs on `80a`** | `0` | **`0`** | **Uncontested LIVE Two-Sided Century-Milestone World Record** |

*(Historical archive continuity: Wave-13 Breaker F previously certified `C_80a` to `50` digits on both sides [Referee Suite 6 `SOUND_VERIFIED`]; `WR #100` advances `C_80a` to `1,000` certified decimal digits on BOTH sides.)*

---

## 2. Exact 1,000-Fractional-Digit Two-Sided Endpoints (`width = 10^-1000`)

### Certified Lower Bound (`alpha_lo_num_dec / 10^1000`, strictly `< alpha*`)

```text
0.
8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498722
4116887905849888877151719535675422305279986144930645206720146338300248072522661700524024220582555138
0346485182379463325049630860302678696275446328138826581111162729804947863989774712540101789673733056
3083389112497094352462982560883458085885120791122218660882522078179234793886580410413402925918439805
6349324329756760109556436230603965838192977944584786043842296316949060321219434988979215552606114342
8531222010947641505337038966123862771820705622922466153912027336785547476186071489207321158136875494
4162760655611082055628382848527992031085863978799098486730793540875693295361907540472516505376622510
6887171914359375166998813353558136932711064846516834260929101439045548924661286127861141379782925432
1832449708510186537822355636184002652603483685504834772794278188706615887839000051501964843833433441
5515686939760945187114597969428481518977757071236510402453442701224280331004796014834283410850108778
```

### Certified Upper Bound (`alpha_hi_num_dec / 10^1000`, strictly `> alpha*`)

```text
0.
8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498722
4116887905849888877151719535675422305279986144930645206720146338300248072522661700524024220582555138
0346485182379463325049630860302678696275446328138826581111162729804947863989774712540101789673733056
3083389112497094352462982560883458085885120791122218660882522078179234793886580410413402925918439805
6349324329756760109556436230603965838192977944584786043842296316949060321219434988979215552606114342
8531222010947641505337038966123862771820705622922466153912027336785547476186071489207321158136875494
4162760655611082055628382848527992031085863978799098486730793540875693295361907540472516505376622510
6887171914359375166998813353558136932711064846516834260929101439045548924661286127861141379782925432
1832449708510186537822355636184002652603483685504834772794278188706615887839000051501964843833433441
5515686939760945187114597969428481518977757071236510402453442701224280331004796014834283410850108779
```

- **Shared `999`-fractional-digit prefix:** `0.8330785997...1483428341085010877`, followed by `8` (LB) and `9` (UB), exact width `1 × 10^-1000`.

---

## 3. Immutable File Inventory & SHA-256 Checksums

| File | Role | Bytes | SHA-256 |
|---|---|---:|---|
| [`cert_c80a.json`](cert_c80a.json) | Zero-float 506d fixed-point brackets, quadrature params & 1,000d endpoints (`0` JSON floats) | `6,746` | `17947b5eb15f1d4384d428c5b4399e221b8bdffa361218d27dd386e0148aa1e0` |
| [`generate_cert_c80a.py`](generate_cert_c80a.py) | Analytic-strip Poisson summation & Gardner root generator (`python-flint Arb`) | `12,087` | `29d414f7d3ca18de6d8d9fae77e1621cd77ef37bdea7d70d9d76899e8a10d496` |
| [`verify_c80a_independent.py`](verify_c80a_independent.py) | **Engine 1:** Zero-float, zero-`assert` `python3 -B -O` + `python-flint Arb` verifier (`10/10` NCs) | `32,555` | `f93f74ec4078d711749602c04dc1dafc032ed78f96458de601c2065bbe4b30c6` |
| [`verify_c80a_engine2.jl`](verify_c80a_engine2.jl) | **Engine 2:** Independent zero-float, zero-`@assert` Julia `Arblib.jl` verifier (`10/10` NCs) | `36,472` | `7b0e42a914585c7cae1f2d96caccea4e34fa93aaf7a83fa93a4e13daf6b7b191` |

---

## 4. One-Line Independent Replay Commands & Dual-Engine Verification Receipts

Run directly inside `teorth_world_records/wave26_wr100_c80a_ising_perceptron_1000digits/`:

### Engine 1 — Standalone Python (`python-flint` Arb, `python3 -B -O`, Zero Floats, Zero `assert`s)

```bash
python3 -B -O verify_c80a_independent.py cert_c80a.json
```

**Observed In-Repo Replay Receipt (Windows `python-flint 0.9.0`):**
- `AST SELF-AUDIT: PASS (0 float literals, 0 float() calls, 0 asserts)`
- `Certificate: cert_c80a.json (6746 bytes, SHA-256=17947b5eb15f1d4384d428c5b4399e221b8bdffa361218d27dd386e0148aa1e0)`
- `MAIN CERTIFICATE VERIFICATION: PASS (120585 ms)` (`ENGINE 1 COMPLETE: PASS`, `total 309750 ms`)
- `Pillar 0`: UB gain `+940`d (`6.454105386e-61`), LB gain `+900`d (`4.116887906e-101`); `Pillar 1`: `err12 <= 7.1249013e-1063`, `err34 <= 3.9626355e-1060`; `Pillar 2`: `dPsi/dq = 0.7435239880 < 1`, `eps_env <= 1.6715190e-1012`; `Pillar 3`: `G(alpha_lo, q_L) >= +1.04024146721e-1000 > 0`, `G(alpha_hi, q_U) <= -4.65365526329e-1002 < 0`; `Pillar 4`: `I2 <= -1.086778020 < 0`, `|FD-Env| <= 2.1786193e-40`
- **Adversarial Negative Controls:** **`10 / 10` REJECTED**

### Engine 2 — Independent Julia (`Arblib.jl` + `SHA`, Zero Shared Code with Engine 1)

```bash
julia --startup-file=no verify_c80a_engine2.jl cert_c80a.json
```

**Observed In-Repo Replay Receipt (Linux / WSL `Julia 1.12.7` + `Arblib.jl`):**
- `Certificate: cert_c80a.json (6746 bytes, SHA-256=17947b5eb15f1d4384d428c5b4399e221b8bdffa361218d27dd386e0148aa1e0)`
- `MAIN CERTIFICATE VERIFICATION: PASS (121834 ms)` (`ENGINE 2 COMPLETE: PASS`, `total 343887 ms`, wall `5:53.96`, peak RSS `399,796 KB = 390.43 MiB <= 2,048 MiB`)
- Exact agreement across all 5 pillars (`G(alpha_lo, q_L) >= +1.0402414672121e-1000`, `G(alpha_hi, q_U) <= -4.6536552632863e-1002`, `I2 <= -1.0867780198483`, `|FD-Env| <= 2.1786193408375e-40`)
- **Adversarial Negative Controls:** **`10 / 10` REJECTED** (+ raw JSON float literal rejected by strict zero-float parser)
