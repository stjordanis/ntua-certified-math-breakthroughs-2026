# WR #97 — `C_59a` (Bohr Radius for the Bidisc $K_2$): 1,000-Digit Unconditional Upper Bound

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr) · ORCID `0000-0002-1217-5591`)  
**Release:** Priority Release `v2.16` (December 21, 2026)  
**Epistemic Tier:** **Tier 1 — 100% Unconditional Upper Bound** (exact integer Pythagorean unitary colligation + explicit finite-Schur Wiener Banach algebra witness $f_E \in S_2$ at $E = 10^{1030}, N = 2{,}000$; `0` external assumptions, `0` JSON floats, `0` verifier `assert`s)  
**Live Upstream Status (`2026-12-21`, `teorth/optimizationproblems` `main` `5196f84308a2b310d3465a5ce19979576fbfdc22`):** **LIVE UNCONTESTED WORLD RECORD (`0` open PRs on `59a`)**

---

## 1. Certified World-Record Result & Strict Dominance Over Live `main` (`5196f843`)

For the bidisc Schur class $S_2 = \{f : \mathbb{D}^2 \to \mathbb{D} \text{ analytic}\}$ , the bidisc Bohr radius is $C_{59a} = K_2 := \sup\{r > 0 : \|f_r\|_1 \le 1\;\forall f \in S_2\}$ (Boas–Khavinson 1997; exact value strictly open). Given the exact 560-digit rational parameter $t = p_t / q_t \in (0, 1)$, setting $c = (q_t^2 - p_t^2)/(q_t^2 + p_t^2)$ and $s = 2 p_t q_t / (q_t^2 + p_t^2)$ satisfies $c^2 + s^2 = 1$ identically, so $U = \begin{pmatrix} c & -s \\ s & c \end{pmatrix} \in O(2) \subset U(2)$ is exactly unitary and the Herglotz function

$$H(z,w) = \frac{N(z,w)}{D(z,w)} = \frac{1 + i s(z+w) - zw}{1 - c(z+w) + zw}$$

has $\Re H(z,w) > 0$ on $\mathbb{D}^2$. Thus for explicit finite integer $E = 10^{1030}$, the Cayley transform $f_E = (E D - N)/(E D + N)$ lies unconditionally in $S_2$. Both independent zero-float Arb engines verify all **5 unconditional pillars**:
1. **Pillar 0 (Exact Integer Pythagorean Unitarity):** Certifies $0 < t < 1$, $0 < r_{\mathrm{ub}} < 1$, and exact integer identity $(q_t^2 - p_t^2)^2 + (2 p_t q_t)^2 = (q_t^2 + p_t^2)^2$, proving $f_E \in S_2$.
2. **Pillar 1 (Wiener Disk & Live Dominance):** Certifies $1 - 2cr - r^2 \ge 0.438823208284 > 0$, Wiener norm bound $M_r \le 1.79812016294$, $E + 1 > M_r$, and exact integer strict improvement over live `[Tir2026-59a-v3]` (`100`d, `*`) by **`-8.68929160419 × 10^-101` (`+900` new digits)** and unstarred `[Feng2026g]` (`39`d) by **`+961` new digits**.
3. **Pillar 2 (Direct Bivariate Series-Division Cross-Check, `deg <= 8`):** Directly solves $D H = N$ and $(E D + N) f_E = E D - N$ in bivariate Arb arithmetic, confirming exact ball overlap with the $b_{j,k}$ recurrence.
4. **Pillar 3 (Full Adaptive-Precision Arb Partial Sum, `N = 2,000`):** Certifies $S_{2000}(r_{\mathrm{ub}}) - 1 \ge 4.413564843 \times 10^{-1000} > 0$ (ball radius $\le 1.35 \times 10^{-1055}$).
5. **Pillar 4 (Explicit Finite-Schur Wiener Banach Algebra Bridge, $E = 10^{1030}$):** Certifies $\Lambda_E \ge 4.413564843 \times 10^{30} > 0$, proving $\|(f_E)_{r_{\mathrm{ub}}}\|_1 > 1$ strictly for the explicit finite Schur function $f_E \in S_2$, hence unconditionally $C_{59a} = K_2 < r_{\mathrm{ub}}$.

| Metric | Live Upstream `main` (`5196f843`, `2026-12-21`) | **NEW LIVE WR #97 (`v2.16`)** | Improvement |
|---|---:|---:|---:|
| **Upper Bound (Starred)** | `[Tir2026-59a-v3]` (`100` digits, `*`) | **`1,000` certified decimal digits** (`r_ub_num_dec / 10^1000`) | **`+900` new certified digits** (`-8.6892916 × 10^-101`) |
| **Upper Bound (Unstarred)** | `[Feng2026g]` (`39` digits) | **`1,000` certified decimal digits** | **`+961` new certified digits** (**100% Unconditional Tier 1**) |
| **Live Open PRs on `59a`** | `0` | **`0`** | **Uncontested LIVE World Record** |

*(Historical archive continuity: Waves 9–12 certified `C_59a` LB and Wave-13 Breaker F certified `C_59a` UB to `64` digits [Referee Suite 6 `SOUND_VERIFIED`]; `WR #97` reclaims the live `C_59a` UB world record atop `[Tir2026-59a-v3]` and `[Feng2026g]`.)*

---

## 2. Exact 1,000-Digit Certified Upper Bound (`r_ub_num_dec / 10^1000`, strictly `> C_59a`)

```text
0.
3028252794909875948218341940631738557256672769117227532257507837938813995943003792847868638896665988
1310708395806421602445324727178539833615755579146646449595426716664409076517753479959261839271581417
4266300548991274303817222793673063605569750622527675389553422310087848159239537266508866922737994430
6541588284548549966988432499621259988595872356546442812545773021126019650008491033304592589219488023
7097978521396052571123190518589762993964630747444000822508682240310797478358078047159770541243707790
1594919459318960368634360699536975129084751196386455837913240216389498232878701362745227258024400184
1515996462218550701562040402166616455867648046046574867427535008912360372346677155107208405512871029
8317326337883218254189834234430103895167235140869186186879140955071927762627833630958137593510191356
2950226274749501026977844958382239325307088844397956902263850666725029920414158218207372035786220160
0006406171110779677497061834187130374771500143441216253970678231927065572607917607115445883203783326
```

- **Live `[Tir2026-59a-v3]` cross-check:** Digits `1..99` match `...9666598`, digit 100 is `8` (vs `9` in `[Tir2026-59a-v3]`), followed by `1310708395...` (`-8.68929160419... × 10^-101` strictly smaller).

---

## 3. Immutable File Inventory & SHA-256 Checksums

| File | Role | Bytes | SHA-256 |
|---|---|---:|---|
| [`cert_c59a.json`](cert_c59a.json) | Zero-float 560-digit rational parameter $t$, finite $E = 10^{1030}$ & 1,000-digit upper bound (`0` JSON floats) | `2,243` | `5dba7c40551d07a7df135d720fa34362e21920b5fffc2064ba20d5e02698fb30` |
| [`generate_cert_c59a.py`](generate_cert_c59a.py) | Precision-doubling 2D Newton optimizer & certificate generator (`python-flint Arb`) | `10,065` | `442431be5c0401a3ce6a07213514410b0fcdd368e47eb560f799219dd865cdf9` |
| [`verify_c59a_independent.py`](verify_c59a_independent.py) | **Engine 1:** Zero-float, zero-`assert` `python3 -B -O` + `python-flint Arb` verifier (`10/10` NCs) | `18,858` | `e9d1b8b4d2ff8b0056885e2f084e5851ba9e8ba255a0e2a8c30545b7553ea36a` |
| [`verify_c59a_engine2.jl`](verify_c59a_engine2.jl) | **Engine 2:** Independent zero-float, zero-`@assert` Julia `Arblib.jl` verifier (`10/10` NCs) | `22,525` | `8bf81555535ef819a66d1782cb489ce94bb61fd051889a8606c73718a9cd0adf` |

---

## 4. One-Line Independent Replay Commands & Dual-Engine Verification Receipts

Run directly inside `teorth_world_records/wave25_wr97_c59a_bidisc_bohr_1000digits/`:

### Engine 1 — Standalone Python (`python-flint` Arb, `python3 -B -O`, Zero Floats, Zero `assert`s)

```bash
python3 -B -O verify_c59a_independent.py cert_c59a.json
```

**Observed In-Repo Replay Receipt (Windows `python-flint 0.9.0`):**
- `[AST-AUDIT] PASS (0 float literals, 0 float() calls, 0 asserts)`
- `[CERT] cert_c59a.json (2243 bytes, SHA-256=5dba7c40551d07a7df135d720fa34362e21920b5fffc2064ba20d5e02698fb30)`
- `[TIMING] Primary verification: 14301 ms` (`Total = 55475 ms` including AST audit + 10/10 NCs)
- `[Pillar 0–4]`: Pythagorean `c^2 + s^2 = 1` exact, `1 - 2cr - r^2 >= 0.438823208284 > 0`, `M_r <= 1.79812016294`, direct bivariate division `deg <= 8` PASS, `S_2000(r_ub) - 1 >= 4.413564843e-1000` (rad `1.3478e-1055`), `Lambda_E >= 4.413564843e+30 > 0`
- **Adversarial Negative Controls:** **`10 / 10` REJECTED**

### Engine 2 — Independent Julia (`Arblib.jl` + `SHA`, Zero Shared Code with Engine 1)

```bash
julia --startup-file=no verify_c59a_engine2.jl cert_c59a.json
```

**Observed In-Repo Replay Receipt (Linux / WSL `Julia 1.12.7` + `Arblib.jl`):**
- `[CERT] cert_c59a.json (2243 bytes, SHA-256=5dba7c40551d07a7df135d720fa34362e21920b5fffc2064ba20d5e02698fb30)`
- `[TIMING] Primary verification: 11179 ms` (`Total = 31595 ms`, wall `0:39.29`, peak RSS `383,236 KB = 374.25 MiB <= 2,048 MiB`)
- Exact agreement across all 5 pillars (`S_2000(r_ub) - 1 >= 4.413564843e-1000`, rad `1.2674e-1068`, `Lambda_E >= 4.413564843e+30 > 0`)
- **Adversarial Negative Controls:** **`10 / 10` REJECTED** (+ raw JSON float literal rejected by strict zero-float parser)
