# Wave-18 OpenCode Pure-Math Hunter Nu (`WR #87–#90`) — Certified Portfolio Report

- **Target Catalog:** `teorth/optimizationproblems` (live `main` commit `49382f8b36ad451c5b5253691f4d83c657cfd5d6`, pre-work + pre-finalization scanned across all `101` live open PRs on `2026-12-18 UTC`)
- **Portfolio Expansion:** **`86 / 86` across `74` distinct constants -> `90 / 90` across `78` distinct constants** (`0` collisions with all `74` previously held constants)
- **Epistemic & License Split:** **`2 / 4` Unconditional (`unconditional: true`)** (`C_36a`, `C_22b`) + **`2 / 4` Permissive-Bridged (`unconditional: false`)** (`C_95a`: `Apache-2.0` + `MIT`; `C_90a`: `MIT` + `Apache-2.0`); **`0` `CC-BY-NC-SA` dependencies**
- **GitHub Archive Size Cap (`<= 35 MiB`):** Max certificate size is **`155,846 B` (`0.149 MiB`)** (`235x` below the `35 MiB` cap)
- **Hardened Dual-Engine Verification:** **`4 / 4` Three-Way Cross-OS Bit-Identical** (`Windows Python -B -O` == `WSL Python3 -B -O` == `WSL Pure-Base Julia 1.12.7`, `0 B` stderr), **`180 / 180`** built-in negative controls + **`96 / 96`** external hostile CLI probes = **`276 / 276` adversarial rejections (`0` failures)**, peak WSL RSS **`801,996 KB` (`783.2 MB <= 2,048 MB`)**
- **OpenCode Go Chinese/Free Firewall:** **`$0.00` overage**, `0` American models, `0` Codex CLI calls, Stage-1 ideation + Stage-2 adversarial peer review completed via `opencode-go/beam-contributor` (logged in `opencode_nu_receipts.jsonl`)

---

## 1. World-Record Summary & Margins vs Live `main` and All Open PRs

| WR | Constant | Problem | Unconditional / License | Certified Bound | Live `main` SOTA (`49382f8b`) | Best Competing Open PR | Exact Improvement vs Best Live Target |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **WR #87** | **`C_36a` (UB)** | Sphere packing density in $\mathbb{R}^4$ ($\Delta_4$) | **`true`** (100% original unconditional) | **`126626373/200000000`** (`0.633131865`; exact witness `1425686215283739/2251799813685248 = 0.633131864839...`) | `0.633175978821*` (`[NW2026-36a]`); refereed `0.636108` (`[CdLS2022]`) | `0` open PRs | **`-44113821/1000000000000`** (`-0.000044113821` vs `#1`; `-0.002976135` vs `[CdLS2022]`) |
| **WR #88** | **`C_95a` (UB)** | Schrijver–Seymour–Winkler ring loading constant | **`false`** (`Apache-2.0` + `MIT` bridge) | **`24855/19964`** (`1.244990983771...`, quarter `Q = 4991/100`) | `24895/19996*` (`[A2026-95a]`, `Q = 4999/100`); formal `249/200` (`[Xu2026-95a-v2]`) | `0` open PRs | **`-200/24950009`** (`-0.000008016029...` vs `#1`; `-9/998200` vs `249/200`) |
| **WR #89** | **`C_22b` (UB)** | Tight alternating knot constant | **`true`** (100% original unconditional) | **`35327/5000`** (`7.0654`, $T(2, 148n+1)$ with $N=37, K=10$) | `< 7.06712445*` (`[NW2026-22b]`); formal `7.06780` (`[Du2026-22b]`) | `0` open PRs | **`-34489/20000000`** (`-0.00172445` vs `#1`; `-3/1250` vs `[Du2026-22b]`) |
| **WR #90** | **`C_90a` (UB)** | Erdős distinct covering systems maximum minimum modulus | **`false`** (`MIT` + `Apache-2.0` bridge) | **`13080`** (excludes all $d_1 \ge 13081$) | `<= 13098*` (`[NW2026-90a]`); parent `13099*` (`[Son2026-90a-ub]`) | `PR #1143`: `<= 13081*` | **`-18`** vs live `main` AND **`-1`** vs live open `PR #1143` |

---

## 2. Three-Way Cross-OS Bit-Identical Replay, WSL RSS & Adversarial Hardening

| WR | Constant | 3-Way Bit-Identical Stdout SHA-256 (`Win Py == WSL Py3 == WSL Julia`) | Stderr | WSL Py3 Elapsed / Peak RSS | WSL Julia 1.12.7 Elapsed / Peak RSS | Built-In NCs (E1 + E2) | External Hostile CLI Probes (E1 + E2) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **WR #87** | `C_36a` | `b9590eef4d740d86f9e608b162d673bab10a395b17052920e45717684843a02a` | `0 B` | `7:44.73` / `25,268 KB` (`24.7 MB`) | `0:36.18` / `523,968 KB` (`511.7 MB`) | `22 + 22 = 44` | `12 + 12 = 24` |
| **WR #88** | `C_95a` | `4a124c35a176dd0f57d80cbad2f3c2376b2f46b95f3b6daea566a662a1a216ee` | `0 B` | `0:13.78` / `27,092 KB` (`26.5 MB`) | `0:13.36` / `527,560 KB` (`515.2 MB`) | `24 + 24 = 48` | `12 + 12 = 24` |
| **WR #89** | `C_22b` | `0c57aa90d199fa2c79d6a1b6c827641614e5c2e52e508094cc84ef382242eae8` | `0 B` | `1:01.72` / `25,968 KB` (`25.4 MB`) | `0:35.56` / `676,332 KB` (`660.5 MB`) | `22 + 22 = 44` | `12 + 12 = 24` |
| **WR #90** | `C_90a` | `3e6d33fd17ae786a29b9197836ca861b670ff2d974c2e2c909a82e59853ae08b` | `0 B` | `1:03.15` / `88,296 KB` (`86.2 MB`) | `1:32.94` / `801,996 KB` (`783.2 MB`) | `22 + 22 = 44` | `12 + 12 = 24` |
| **Total** | **4 WRs** | **`4 / 4` Bit-Identical** | **`0 B`** | Max `86.2 MB` | Max **`783.2 MB <= 2,048 MB`** | **`180 / 180`** | **`96 / 96`** |

All 8 exported verifiers satisfy:
- **Zero floats** (`Fraction`/`int` in pure stdlib Python; `Rational{BigInt}`/`BigInt`/`Int128` + exact 256-bit `smul256`/`sadd256` in pure Base Julia `1.12.7`).
- **Zero third-party imports** (`0` `using`/`import` in Julia; stdlib-only in Python).
- **Zero `assert`/`@assert`**, zero `eval`/`exec`/`compile`/`pickle`.
- **Strict RFC-8259 zero-float JSON parser** rejecting floats, exponents, duplicate keys, leading zeros, control chars, trailing tokens, and unexpected top-level keys.
- **NIST FIPS 180-4 SHA-256 self-tests (`20 / 20` vectors)** in Engine 2 + canonical SHA-256 pinning of `sota_reference` (all 4 WRs) and `upstream_bridge` + auxiliary proof tables (`wr88_c95a`, `wr90_c90a`).

---

## 3. Mathematical Summaries & Tier A-1 / B Toolbox Provenance

### WR #87 — `C_36a` (UB): $\Delta_4 \le 126626373/200000000 = 0.633131865$ (`unconditional: true`)
- **Framework:** Pure decoupled-origin truncated three-point Cohn–de Laat–Salmon SDP in $\mathbb{R}^4$ with $R/r = 17/9 < 2$ ($\rho_0 = 9$, $\rho_1 = 289/9$, $\beta = 1/4$), Laguerre degree $D_2 = 37$, Gegenbauer harmonic degree $L = 16$, radial Chebyshev degree $m = 9$, and exact dyadic denominator $2^{44}$.
- **Discovery Breakthrough:** Normalizing all-short rows by $e_w + e_v + e_u$ eliminated a `320x` row-norm conditioning disparity, and switching from LP cutting planes to strictly-convex Fejér-monotone QP projection (`Clarabel`, $P = I$) over Chebyshev-clustered dense grids (including equilateral and isosceles faces) converged in 5 iterations to fat interior margins (`minEig = 1.59e-10`, `minQ = +3.10e-7`, `maxP = -2.95e-7`, `contSh = -9.84e-7`, `contFa = -5.80e-7`).
- **5-Layer Zero-Float Certification (Tier B Julia `1.12.7` prototype -> dual E1/E2):**
  - *Layer 0:* Exact $Q(0) = \sum_k (-1)^k c_k = 1$ and $\Delta_4 \le \frac{81}{128}(\sum_k c_k + A_0[0,0]) = 1425686215283739/2251799813685248 \le 0.633131865$.
  - *Layer 1:* Exact $\mathbb{Q}$ $LDL^T$ strict positive definiteness on all `17` symmetric blocks ($A_0 \in \mathbb{Q}^{10\times 10}$, $A_1,\dots,A_{16} \in \mathbb{Q}^{9\times 9}$; min pivot $> 1.079 \times 10^{-9}$).
  - *Layer 2:* Exact primitive-integer Sturm sequences certifying `0` real roots of $Q(w) > 0$ on $[0,\infty)$ (`seq=38`) and `0` real roots of $P(z) < 0$ on $[289/9,\infty)$ (`seq=38`).
  - *Layer 3:* Exact 80-bit integer interval B&B certifying $F_{\text{pair}}(u) < 0$ on $[9, 289/9]$ (`3,883` leaves).
  - *Layer 4 & Layer 5:* Exact 80-bit integer contracted Degree-3 Taylor Model (`TM3`) B&B certifying cyclic all-short negativity on $9 \le u \le v \le w \le 289/9$ (`14,296` leaves) and boundary-conforming $(u, v, s)$ far negativity for $s \in [0, 1]$, $\tau = -1 + s(\tau_{\max}(u,v)+1)$ (`41,546` leaves). Because $R/r = 17/9 < 2$, $\sqrt{\rho_1} < 2\sqrt{\rho_0}$, so every triple $(u, v, w) \in [\rho_0, \rho_1]^3$ satisfies the Euclidean triangle inequality with zero missed boundary configurations.

### WR #88 — `C_95a` (UB): $C_{95a} \le 24855/19964 = 1.244990983771\dots$ (`unconditional: false`, `Apache-2.0` + `MIT`)
- **Framework:** Bridges the permissive `Apache-2.0` rational quarter-width framework (`Foundation-0/math0 @ 2cdaf296`, building on `MIT` `[Qian2026]` `Civitasmass/ring-loading-19999-16000 @ 0e56915b`), pushing quarter width down from $Q = 4999/100$ to **`Q = 4991/100`** (`radius = 42`, `odd = 23`, `k_split = 418/10`, `overrun_eps = 9/100`, `short = 21/10`, `long = 41/10`, `junction = 99/5`, `aux_price_tight = 2099/50`, `aux_price_formula = 2091/50`).
- **Toolbox & Exact Verification:** Discovered feasible quarter-width + step schedule via Tier A-1 WSL **`cvc5 1.5.0`** QF_LRA margin checks, then exported a zero-float certificate re-verified symbolically from scratch at $Q = 4991/100$ via exact rational Fourier–Motzkin elimination (`99` descent proofs, `36` antipode proofs, and all `45` QF_LRA margin blocks at BOTH tight and formula auxiliary prices) with pinned SHA-256 hashes of `sota_reference`, `upstream_bridge`, and `lra_margin_blocks`.

### WR #89 — `C_22b` (UB): $C_{22b} \le 35327/5000 = 7.0654$ (`unconditional: true`)
- **Framework:** Self-contained unconditional $C^{1,1}$ periodic four-strand Fourier-modulated superhelix family realizing alternating torus knots $T(2, 148n + 1)$ (`gcd(2, 148n+1) = 1`, single alternating component with $148n+1$ crossings and $O(1/n) \to 0$ closing-cap overhead), with twist parameter $N = 37$, Fourier order $K = 10$, and exact rational parameters (`DEN = 10^7`, `R_n = 26509394`, `h_n = 116357159`).
- **Exact Verification:** Pure 80-bit integer interval arithmetic across `256` kinematic cells certifying unit curvature radius ($\kappa \le 1$), global non-local chord separation $\ge 2$ across all same-strand and cross-strand periodic classes including tail (`body_delta_tail_int = 10`) and cap (`cap_u_hi_int = 10`) clearance, and exact period arc length divided by `148` strictly below `35327/5000`.

### WR #90 — `C_90a` (UB): $C_{90a} \le 13080$ (`unconditional: false`, `MIT` + `Apache-2.0`)
- **Framework:** Bridges permissive `MIT` parent framework (`SonnyChecksIn/erdos-covering-90a-ub @ 1114c5b5`, $C_{90a} \le 13099$) and `Apache-2.0` perturbation peeling (`Foundation-0/math0 @ 294c8ffe`, PR #1143 $C_{90a} \le 13081$), strictly beating live `main` (`13098`) by `18` AND live open PR `#1143` (`13081`) by `1`.
- **Discovery & Exact Verification (Tier A-1 `python-flint`/`gmpy2` + Tier B Julia `1.12.7`):** Introduces exact 2D + $P_0$-conditional $(D_2, D_3)$ tilted cubic averaging (`tilt_scale_bits = 60`), extended 31-smooth divisor credit up to $H = 3 \times 10^{12}$, and exact $W(\operatorname{supp} R_0)$-weighted dual $Q_2/Q_3$ peeling (`perturb_scale_bits = 96`) covering all `19` moduli in `[13081, 13099]` (`18` individually factored non-31-smooth moduli including $13081 = 103 \times 127$ plus the sole 31-smooth modulus $13090 = 2 \cdot 5 \cdot 7 \cdot 11 \cdot 17$), certifying strict contradiction `< 1` simultaneously against BOTH MPFR-256 and Arb-256 parent endpoints with pinned hashes of `sota_reference`, `upstream_bridge`, and `sonny_schedule`.

---

## 4. OpenCode Go Chinese/Free Receipts & Stage-2 Adversarial Peer Review

- **Stage-1 Ideation (`2026-12-18T07:15–07:20Z`):** `opencode-go/beam-contributor` (`ok`, `38,925 ms`, `2,978` in / `1,110` out, `` `$0.00` ``); `glm-5.3-flash` and `kimi-k3.1-pro` timed out at `150 s` (logged cleanly at `` `$0.00` ``).
- **Stage-2 Adversarial Peer Review (`2026-12-18T15:22:03Z`):** `opencode-go/beam-contributor` (`ok`, `83,334 ms`, `3,591` in / `1,752` out, `6,240` chars, `` `$0.00` ``) audited all 4 WRs:
  - *WR #87 (`C_36a`):* Confirmed $R/r = 17/9 < 2$ enforces Euclidean triangle realizability; demanded full dual ingestion, exact `LDL^T` pivot-sign checks, endpoint+multiplicity Sturm checks, and closed Layer 4/5 $\tau$-coverage — **all 100% enforced in E1 & E2**.
  - *WR #88 (`C_95a`):* Warned against incremental updates when lowering $Q$ to `4991/100` — **already resolved**: E1 & E2 substitute `Q = 4991/100` symbolically from scratch across all inequalities and all `99 + 36 + 90` Fourier–Motzkin proofs.
  - *WR #89 (`C_22b`):* Demanded single-component alternating verification, 256-cell curvature/chord checks, and finite-$n$ closing-cap clearance — **all 100% enforced in E1 & E2**.
  - *WR #90 (`C_90a`):* Caught prompt factorization typo (`13081 = 103 * 127`) and demanded per-modulus composite handling across `[13081, 13099]` — **all 100% enforced in E1 & E2** (`deleted_31_smooth_moduli = [13090]` + `18` individually factored peeled moduli including `13081 = 103 * 127`).

---

## 5. Exact Deliverables Table (`15` Spotless Files)

| # | Relative Path | Bytes | SHA-256 |
| :-: | :--- | --: | :--- |
| 1 | `wr87_c36a/c36a_ub_cert.json` | `33,148` | `75aace664794eef544b0cb4c6c272a389aad20f8253e63972a7ef4a0ebe140c4` |
| 2 | `wr87_c36a/verify_c36a_ub_independent.py` | `53,067` | `eb9f9f5db765b8595c7442550af15f270deb3da182078d209405de9eb416c096` |
| 3 | `wr87_c36a/verify_c36a_ub_engine2.jl` | `62,964` | `0306fc20d95a94e7e6b7c53aea326188d9fd403e2a9af0494f1680df6b7bb55a` |
| 4 | `wr88_c95a/c95a_ub_cert.json` | `155,846` | `680c867f93e7dacdddcd38e11ad13b4c87477b1dd2dcb62795b45e7d68832115` |
| 5 | `wr88_c95a/verify_c95a_ub_independent.py` | `42,374` | `fdaa5be10acea96231c8e19157918002d6d8f22d7e791029f542b02de8d39a6e` |
| 6 | `wr88_c95a/verify_c95a_ub_engine2.jl` | `53,446` | `8d0881c9f79ea9af7871d8b824361bfcbb437aa0051c6e0638f876f8bc8c40d0` |
| 7 | `wr89_c22b/c22b_ub_cert.json` | `70,109` | `bf455b5e22c76fb6163b5c4a5d7c3aaab721cd94f916bf27fba9183362730a3e` |
| 8 | `wr89_c22b/verify_c22b_ub_independent.py` | `61,932` | `297a84483445a1e5e95e0c754e90b2c7c902eed6f079fc687fb08c3a5546994a` |
| 9 | `wr89_c22b/verify_c22b_ub_engine2.jl` | `68,453` | `62259edcb0ccd78470c6a3846cb3a695e05d8c3add2c12b61036c2a64706ef88` |
| 10 | `wr90_c90a/c90a_ub_cert.json` | `152,180` | `69e2b08288f48643814984bce1255ae4ed6d648beb52d5d7950e19893c9b5f2a` |
| 11 | `wr90_c90a/verify_c90a_ub_independent.py` | `49,941` | `8618c52a368413f512f6bf0d4fc16abfe64d5c3ddf7f40d9bf4451ab45619269` |
| 12 | `wr90_c90a/verify_c90a_ub_engine2.jl` | `60,121` | `dd9abfc2ebe3fcf9685037fd2b86b547d0d79a6fca16dd7ed52c10b0f8a2098e` |
| 13 | `manifest.json` | `13,231` | `1493183848aeb866ab5a666cdae8f2354f1191200bbe692f41dd711c4662c609` |
| 14 | `opencode_nu_receipts.jsonl` | `1,074` | `532b8712ceda7687729ff746d7b2b6d7b7c4c01fdc0290817b43ce5e53c5db68` |
| 15 | `HUNTER_NU_REPORT.md` | *(self)* | *(computed post-write; see parent summary)* |
