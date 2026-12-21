# WR #91 — `C_83a` (The Wirsing Constant): 1,087-Digit Unconditional Two-Sided Enclosure

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr) · ORCID `0000-0002-1217-5591`)  
**Release:** Priority Release `v2.14` (December 21, 2026)  
**Epistemic Tier:** **Tier 1 — 100% Unconditional** (self-contained Wirsing 1974 Collatz–Wielandt theorem on `[0, 1]`; `0` external assumptions, `0` JSON floats, `0` verifier `assert`s)  
**Live Upstream Status (`2026-12-21`, `teorth/optimizationproblems` `main` `5196f84308a2b310d3465a5ce19979576fbfdc22`):** **LIVE UNCONTESTED WORLD RECORD (`0` open PRs on `83a`)**

---

## 1. Certified World-Record Result & Strict Dominance Over Live `main` (`5196f843`)

Using an exact dyadic-rational eigenfunction witness $h(1/2 + y) = \sum_{n=0}^{2300} (c_n / 2^{3660}) y^n$ for Wirsing's positive operator $V$ in the shifted Taylor basis $y = x - 1/2$ (`D = 2300`, `scale_bits = 3660`, `K = 4`, `S_cert = 2310`, `N_cert = 3760`, `R_y = 49/50`, `L = 64` positivity subintervals), both independent zero-float Arb engines certify the unconditional two-sided Collatz–Wielandt enclosure:

$$\frac{\text{lo\_num\_dec}}{10^{1090}} \; < \; \mu_0 - \frac{E_1 + E_2 + E_3}{h_{\min}} \; \le \; C_{83a} \; \le \; \mu_0 + \frac{E_1 + E_2 + E_3}{h_{\min}} \; < \; \frac{\text{hi\_num\_dec}}{10^{1090}}$$

| Metric | Live Upstream `[Tir2026-83a-v2]` (`5196f843`) | **NEW LIVE WR #91 (`v2.14`)** | Improvement |
|---|---:|---:|---:|
| **Shared Certified Decimal Digits** | `604` | **`1,087`** | **`+483` new certified digits** |
| **Endpoint Precision** | `10^-610` | **`10^-1090`** | `+480` decimal places |
| **Interval Width** | `159,039 × 10^-610` | **`252 × 10^-1090`** | **`17671/28 × 10^480 ≈ 6.311 × 10^482 ×` narrower** |
| **Strict Two-Sided Nesting** | `[...8616387914, ...8616546953] × 10^-610` | **`...8616467766...`** (strictly inside BOTH endpoints) | **BOTH lower & upper bounds strictly improved** |
| **Live Open PRs on `83a`** | `0` | **`0`** | **Uncontested LIVE World Record** |

*(Historical archive continuity: Wave-13 Breaker F previously certified `C_83a` to `300` digits [Referee Suite 6 `SOUND_VERIFIED`]; `WR #91` reclaims the live `C_83a` world record atop `[Tir2026-83a-v2]`, advancing the archive to `91 / 91` certified `teorth/optimizationproblems` records across `78` distinct constants with `0` retractions.)*

---

## 2. Exact 1,090-Digit Certified Endpoints (`1,087` Shared Digits, Width `252 × 10^-1090`)

### Lower Bound (`lo_num_dec / 10^1090`, strictly `< C_83a`)

```text
0.
3036630028987326585974481219015562331108773522536578951882454814672269952942469109843408119343636368
1109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977
2877251105833517592204447240865911965077810558929579186714752925653642591844121784234492057255294269
1004065778800676732430364396401389692767134073782286711534915435462112848419717968616143405897758499
1088315085544113211472674475135919927789084165033930626951545887882271890169391267356789089140566774
6639330944211291601600157080934122501238365782698794276933974109683384661483509838944237508606311656
8616467766051153757685764990696083261579701707388158065962027228775292705091324890734037706859523282
5669090689724161003520178885561167121566025331218400953802471423913121137624716607708954986776761330
4028159373531711514688051683843813807034455238669701344349591829099923756827214988188860526527522964
6753817336297137006934346126283687958174968790097588297666570777959319561451951901221303882844187920
079454245135660263100075061654151585201966217368758261479213586654303919062524462035863662
```

### Upper Bound (`hi_num_dec / 10^1090`, strictly `> C_83a`)

```text
0.
3036630028987326585974481219015562331108773522536578951882454814672269952942469109843408119343636368
1109827226371061693847461485974580131606526538181823787913244613989647642974095044629375949048702977
2877251105833517592204447240865911965077810558929579186714752925653642591844121784234492057255294269
1004065778800676732430364396401389692767134073782286711534915435462112848419717968616143405897758499
1088315085544113211472674475135919927789084165033930626951545887882271890169391267356789089140566774
6639330944211291601600157080934122501238365782698794276933974109683384661483509838944237508606311656
8616467766051153757685764990696083261579701707388158065962027228775292705091324890734037706859523282
5669090689724161003520178885561167121566025331218400953802471423913121137624716607708954986776761330
4028159373531711514688051683843813807034455238669701344349591829099923756827214988188860526527522964
6753817336297137006934346126283687958174968790097588297666570777959319561451951901221303882844187920
079454245135660263100075061654151585201966217368758261479213586654303919062524462035863914
```

- **Shared 1,087-digit prefix:** digits `1..1087` match identically (`0.3036630028...2035863`).
- **Divergence at digits `1088..1090`:** lower tail `...662`, upper tail `...914` (exact width `914 - 662 = 252` in units of `10^-1090`).
- **Cross-check at `[Tir2026-83a-v2]` boundary (digits `601..610`):** `[Tir2026-83a-v2]` brackets `...8616387914` to `...8616546953`; our enclosure gives `...8616467766`, strictly nested inside both endpoints.

---

## 3. Immutable File Inventory & SHA-256 Checksums

| File | Role | Bytes | SHA-256 |
|---|---|---:|---|
| [`cert_c83a.json`](cert_c83a.json) | Zero-float dyadic-rational witness & 1,090-digit endpoints (`0` JSON floats) | `2,002,309` | `4482ee4d0cc3ea4e6873fdf530aac7a550e51f12cdf04a2796c5007be9d62248` |
| [`generate_cert_c83a.py`](generate_cert_c83a.py) | Progressive-precision Anderson-accelerated generator (`python-flint Arb`) | `15,753` | `5ec74d61c699b5ac163d1e1ad3678866dec4e9755fb7f2fb07caecb1599aab20` |
| [`verify_c83a_independent.py`](verify_c83a_independent.py) | **Engine 1:** Zero-float, zero-`assert` `python3 -B -O` + `python-flint Arb` verifier (`10/10` NCs) | `16,931` | `515c9fc6ac40b7b3de47224095ea9ac96bce5100202fc8ee10f4876f23bc0c37` |
| [`verify_c83a_engine2.jl`](verify_c83a_engine2.jl) | **Engine 2:** Independent zero-float, zero-`@assert` Julia `Arblib.jl` verifier (`10/10` NCs) | `21,759` | `dcc62e16ed8024780a59ee5943e641945796343150a5d39426e39a52b823ece5` |

*(Provenance note: `generate_cert_c83a.py` constructs the exact dyadic witness `(D=2300, scale_bits=3660, K=4, S_cert=2310, N_cert=3760, Ry=49/50, L=64)` and prints endpoints at default `P = 1070`; `cert_c83a.json` exports the identical dyadic witness with decimal endpoints sharpened to `P = 1090` [matching the certified residual margin `<= 1.2547e-1088`], verified unconditionally from scratch by both independent verifiers below.)*

---

## 4. One-Line Independent Replay Commands & Dual-Engine Verification Receipts

Run directly inside `teorth_world_records/wave20_wr91_c83a_wirsing_1087digits/`:

### Engine 1 — Standalone Python (`python-flint` Arb, `python3 -B -O`, Zero Floats, Zero `assert`s)

```bash
python3 -B -O verify_c83a_independent.py cert_c83a.json
```

**Observed Replay Receipt (Windows `python-flint 0.9.0`):**
- `[AST SELF-AUDIT] PASS (0 floats, 0 float() calls, 0 asserts)`
- `[CERT LOAD] cert_c83a.json (2,002,309 bytes, SHA-256=4482ee4d0cc3ea4e6873fdf530aac7a550e51f12cdf04a2796c5007be9d62248)`
- `[ENGINE 1 VERIFY] PASS in 20,833 ms` (`total = 43,943 ms` including all 10 adversarial negative controls)
- `h_min >= 0.610892652671...`
- `E1 <= 7.664871916e-1089`, `E2 <= 1.486456586e-1094`, `E3 <= 5.198025515e-1262`
- `margin = eps / h_min <= 1.254702728e-1088`
- `Shared certified decimal digits: 1087 (width = 252 * 10^(-1090))`
- `Strict nesting inside [Tir2026-83a-v2] (604 digits): PASS (BOTH endpoints strictly improved!)`
- **Adversarial Negative Controls:** **`10 / 10` REJECTED** (`1_json_float_injected`, `2_wrong_constant_id`, `3_tightened_lo_past_c_lo`, `4_tightened_hi_past_c_hi`, `5_inverted_bounds`, `6_negated_h_fails_positivity`, `7_perturbed_mu_0`, `8_perturbed_c_1`, `9_truncated_c_nums_length`, `10_invalid_Ry_ge_1`)

### Engine 2 — Independent Julia (`Arblib.jl` + `SHA`, Zero Shared Code with Engine 1)

```bash
julia --startup-file=no verify_c83a_engine2.jl cert_c83a.json
```

**Observed Replay Receipt (Linux / WSL `Julia 1.12.7` + `Arblib.jl`):**
- `[CERT LOAD] cert_c83a.json (2002309 bytes, SHA-256=4482ee4d0cc3ea4e6873fdf530aac7a550e51f12cdf04a2796c5007be9d62248)`
- `[ENGINE 2 JULIA ARBLIB VERIFY] PASS in 26,331 ms` (`total = 52,511 ms`, peak RSS `804,928 KB = 786.06 MiB <= 2,048 MiB`)
- `h_min >= 0.610892652685...`
- `E1 <= 7.66487191575...e-1089`, `E2 <= 1.48645658569...e-1094`, `E3 <= 5.19802551488...e-1262`
- `margin = eps / h_min <= 1.25470272831...e-1088`
- `Shared certified decimal digits: 1087 (width = 252 * 10^(-1090))`
- `Strict nesting inside [Tir2026-83a-v2] (604 digits): PASS (BOTH endpoints strictly improved!)`
- **Adversarial Negative Controls:** **`10 / 10` REJECTED**
