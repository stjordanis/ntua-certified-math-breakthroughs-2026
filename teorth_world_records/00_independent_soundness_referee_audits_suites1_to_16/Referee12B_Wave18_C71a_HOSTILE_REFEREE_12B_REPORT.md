# Wave-18 Independent Hostile Soundness Referee #12B Report — World Record #50 (`C_71a` Lower Bound)

- **Audit Date:** 2026-12-16
- **Target Constant:** `C_71a` — Fourier Entropy-Influence (FEI) constant (`C_71 >= C_mon > 65218511676814 / 10^13 = 6.5218511676814`)
- **Epistemic Tier:** **Tier 2** — Certified Finite Explicit Monotone Boolean Construction & Unconditional Exact Outward Interval Proof (Full FEI conjecture `C_71 < infinity` remains strictly **OPEN**).
- **Overall Release-Gate Verdict:** **`REJECTED`** *(for immediate unpatched GitHub push of Hunter `edbaf570`'s current `verify_c71a_lb_independent.py`, `verify_c71a_lb_engine2.jl`, and `manifest.json` due to 2 experimentally reproduced verifier-soundness defects + docstring/float/metadata defects documented below)*
- **Underlying Mathematical Theorem & Certificate `c71a_lb_cert.json` Verdict:** **`MATHEMATICALLY_SOUND_CERTIFIED`** *(100% unconditional, zero proof gaps, independently certified from scratch by Referee #12B's zero-shared-code 192/224-bit outward interval & jet verifier using the **corrected** Eq. (4) bound `1/sqrt(m)`, exact AD derivative cross-check, and exhaustive `2^15` Walsh-Hadamard transform!)*

> [!IMPORTANT]
> **Why `REJECTED` even though the theorem is true:** As an uncompromising Hostile Soundness Referee gating submission to `teorth/optimizationproblems`, we cannot pass verifier scripts containing an **unconservative mathematical formula bug** (`sqrt((1-m)/m)` instead of `1/sqrt(m)` in `verify_eq4_self_proof`, present in **both** Python Engine 1 and Julia Engine 2 and propagated into `manifest.json` as `0.031863517025` instead of the true `0.031872219717`) and an **accepted sub-interval coverage-gap forgery** (`n_sub_hi = 0` skips the entire `[b_min, b_star]` half of $\mathcal{B}$ and returns `CERTIFIED_PASS`!). Both bugs are trivial to patch (exact 6-point patch checklist in Section 6), after which the package will be 100% bulletproof.

---

## 1. Live GitHub Verification (`teorth/optimizationproblems`)

Verified live via [check_live_github.py](outputs/wave18_20261216/soundness_referee_12b_c71a/check_live_github.py) with archived snapshot [live_constants_71a.md](outputs/wave18_20261216/soundness_referee_12b_c71a/live_constants_71a.md) and [live_github_check.json](outputs/wave18_20261216/soundness_referee_12b_c71a/live_github_check.json):

| Check | Result |
| --- | --- |
| Live `constants/71a.md` latest commit | `fb254302ff` (`2026-12-15T18:24:19Z`): `71a: improved lower bound C_71 >= C_mon > 6.521851167681* [Kaw2026-71a]` |
| Live baseline value | `6521851167681 / 10^12 = 6.521851167681` (`[Kaw2026-71a]`) |
| Candidate target value | `65218511676814 / 10^13 = 32609255838407 / 5000000000000 = 6.5218511676814` |
| Strict improvement over live baseline | **`+4 / 10^13` (`+4.0e-13`) — STRICTLY BEATS LIVE RECORD** |
| Total live open PRs scanned | `40` |
| Competing open PRs touching `constants/71a.md` | **`0`** (`[]`) |

---

## 2. Hostile Mathematical & Proof-Gap Audit (From Scratch — Zero Shared Code)

### 2.1 Unconditional / Zero External Preprint Dependency Check
- **Result: 100% UNCONDITIONAL.**
- The entire proof uses only elementary, self-contained Boolean Fourier analysis on explicit finite monotone Boolean functions:
  - Parseval's identity, Cauchy–Schwarz, Jensen's inequality (concavity of $\log_2$), Mean Value Theorem, Taylor's theorem with Lebesgue/improper integral remainder ($h \in C^1(\mathbb{R})$, $h' \in \mathrm{AC}_{\mathrm{loc}}$, $h'' \in L^1_{\mathrm{loc}}$), and Fubini's theorem.
  - O'Donnell–Tan block-composition amplification (`[OT2013]`, peer-reviewed ICALP 2013, and directly proved in 5 lines from Eq. (1)): any balanced finite monotone Boolean function $F$ with $\Psi_0(F) > 0$ has $I_0(F) > 1$ (since $I_0(F)=1 \implies F$ is a dictator $\implies \Psi_0(F)=0$) and block-iterating $F$ yields $C_{71} \ge C_{\mathrm{mon}} \ge H_0(F)/(I_0(F)-1) > C$.
  - Exhaustive finite combinatorics on the 9-variable $\mathrm{AG}(2,3)$ core $L$ ($2^9 = 512$ states) and 15-variable monotone seed $G_0$ ($2^{15} = 32,768$ states).
- **No dependency on unrefereed preprints:** `[Num2026]`, `[Vat2026]`, `[Gu2026]`, and `[Kaw2026-71a]` serve purely as historical context and numerical calibration brackets. The known defect in `[Vat2026]` Remark 3.3 (noted in `constants/71a.md`) is never used.

### 2.2 First-Principles Verification of Every Core Component
Tested via [test_math_foundations_ref12b.py](outputs/wave18_20261216/soundness_referee_12b_c71a/test_math_foundations_ref12b.py) and our completely independent 192/224-bit `isqrt`-reduced outward interval & Taylor-model verifier [verify_ref12b_c71a.py](outputs/wave18_20261216/soundness_referee_12b_c71a/verify_ref12b_c71a.py) (receipt: [ref12b_independent_verify.json](outputs/wave18_20261216/soundness_referee_12b_c71a/ref12b_independent_verify.json)):

1. **9-Variable $\mathrm{AG}(2,3)$ Core $L$:**
   - Zero overlap between row/column positive lines and slope $\pm 1$ negative lines across all 512 inputs.
   - Strictly monotone on all $9 \times 256 = 2,304$ directed hypercube edges.
   - Exact counts: `247` $+1$ points, `247` $-1$ points, `18` zero points forming `9` isolated gap edges (one per coordinate).
   - **Pairwise non-adjacency explicitly verified:** every pair of vertices from distinct gap edges has Hamming distance $\ge 2$, which guarantees global monotonicity of $N((B_i)) = L + \sum_i E_i B_i$ for any monotone edge gates $B_i$ sharing core bit $X_i$ as marker.
   - Exact sign-change duality $\pi(r,c) = (r+c, r-c) \pmod 3$: fixes bit $0$, swaps $U = \{1,2,3,6\} \leftrightarrow V = \{4,5,7,8\}$, and satisfies $L(-\pi(x)) = -L(x)$ for all 512 inputs.
   - Exact uniform singleton Walsh-Hadamard coefficients: $\widehat{L}(\{i\}) = 114/512 = 57/256$ for all $i \in \{0,\dots,8\}$.

2. **Exact Conditionally-Shared-Input Composition Formula Eq. (2):**
   - Independently re-derived from first principles and cross-checked against an exact brute-force $2^{13} = 8,192$ $p$-biased Fourier transform on a concrete 9-core + 4-private-variable asymmetric test gate $N((B_i))$ with 13 distinct non-uniform input biases:
     - Parseval check: `1.000000000000000`
     - `|M_bruteforce - M_eq2| = 6.939e-18`
     - `|Psi_bruteforce - Psi_eq2| = 2.776e-17`

3. **Asymmetric 6-Signal Inner Gate `B(4U, 2V)` & 7-Level Merging Tower `[7, 7, 7, 7, 8, 8, 7]`:**
   - `B` connects signals of mean $b$ to bits `{1,2,3,4,5,6}` of the outermost $W_{16}$ of $R_{17}$ (bits `{7,8}` remain uniform). Monotonicity is preserved (composition of monotone gates on disjoint inputs). Symmetry of `B` is **not** required because `B` enters `D` only on the four uniform-marker edges $V = \{4,5,7,8\}$ evaluated with exact Eq. (2) (`use_eq4 = False`).
   - All 7 merging levels (`depths = [7,7,7,7,8,8,7]`) and end-expansion layers (`hi: [8,9,9,9]`, `lo: [7,9,9,9]`) define a valid finite explicit monotone Boolean circuit on disjoint copies.
   - **Independent Automatic-Differentiation Cross-Check (`cg == dM/db`):** On **all 160/160 sub-intervals**, the pivotal-probability sum `cg` overlapped the forward-mode AD derivative `M.dv = dM_n(b)/db` (max endpoint separation across each sub-interval radius $h$: `5.826e-7`), independently proving that the wiring derivative recurrence has zero omitted factors or double-counted signals!
   - Every intermediate positivity condition ($v_i > 0, P_i > 0, Q_i > 0, 1 - M^2 > 0, g_i > 0$) was explicitly asserted and passed on every gate across all 160 sub-intervals.

4. **CRITICAL FINDING — Eq. (4) Private-Loss Self-Proof Bug in Hunter's Code vs True Bound:**
   - For $R_j(y, u) = A(u) + y D(u)$ with $D \in \{0,1\}$, $\mathbb{E}[D]=m$, $\sum_{T \neq \varnothing} D_T^2 = m(1-m) = W$, and $\sum_{T \neq \varnothing} A_T^2 = 1-m$:
     $$\sum_{T \neq \varnothing, D_T \neq 0} \frac{D_T^2}{W}\frac{|A_T|}{|D_T|} \le \frac{\sqrt{W}\sqrt{1-m}}{W} = \sqrt{\frac{1-m}{m(1-m)}} = \frac{1}{\sqrt{m}}.$$
   - Therefore the **TRUE** Eq. (4) Cauchy–Schwarz upper bound is:
     $$m(1-m)\left(\frac{3}{\ln 2} + 2\log_2\!\left(\frac{1}{\sqrt{m}} + x_{\max}\right)\right).$$
   - **DEFECT FOUND IN BOTH HUNTER ENGINES:** Both [verify_c71a_lb_independent.py](outputs/wave18_20261216/opencode_math_discovery/c71a_lb/verify_c71a_lb_independent.py#L586) and [verify_c71a_lb_engine2.jl](outputs/wave18_20261216/opencode_math_discovery/c71a_lb/verify_c71a_lb_engine2.jl#L481) erroneously compute `sqrt((1 - m) / m)` instead of `1 / sqrt(m)` (forgetting the `(1-m)` cancellation in the denominator of $\sqrt{(1-m)/(m-m^2)}$)!
   - Exact 192-bit comparison at $j = 16, 17$ with $x_{\max} = 1/100$:
     - **TRUE Cauchy–Schwarz LHS (`1/sqrt(m)`):** `[0.031872219716, 0.031872219717]` — **STILL STRICTLY `< 4/125 = 0.032`** (headroom `+1.2778e-4`)!
     - **Hunter's buggy LHS (`sqrt((1-m)/m)`):** `[0.031863517025, 0.031863517026]` — **UNCONSERVATIVE UNDER-BOUND by `8.703e-6`**!
   - **Conclusion:** The mathematical theorem & `c71a_lb_cert.json` (`coeff_upper_bound = 4/125`) remain **100% VALID**, because the true LHS `0.031872219717 < 0.032`; however, Hunter's verifier code and receipts contain an unconservative formula error (confirmed experimentally by Probe `P1` below).

5. **Degree-3 Concave Lyapunov Potential, Closing Gate `Z`, Exhaustive `2^15` Seed `G_0`, and Finite-Round Transfer Theorem:**
   - Independent 192/224-bit Referee #12B certification across all **160/160 contiguous sub-intervals** covering $\mathcal{B} = [40257/10^8, 46082/10^8]$ with exact union check (`[Num2026]` & `[Vat2026]` 18-digit calibration brackets independently passed):

| Metric | Referee #12B (192/224-bit `isqrt`, TRUE Eq. 4) | Hunter Engine 1 (128/160-bit) | Hunter Engine 2 (256-bit MPFR) | Status |
| --- | --- | --- | --- | --- |
| Eq. (4) LHS (`j=16, 17`) | `[0.031872219716, 0.031872219717]` (`< 0.032`) | `[0.031863517025, 0.031863517025]` *(BUG: `sqrt((1-m)/m)`)* | *(BUG: `sqrt((1-m)/m)`)* | **THEOREM OK / HUNTER CODE BUG** |
| `max Phi(b)` on $\mathcal{B}$ | `[-0.000000693030, -0.000000693029] < 0` | `-0.000000693029 < 0` | `-6.9302948e-7 < 0` | **EXACT MATCH** |
| `max lambda(b)` on $\mathcal{B}$ | `[0.999994776149, 0.999994776150] <= 1` | `0.999994776149 <= 1` | `0.99999477615 <= 1` | **EXACT MATCH** |
| `min Delta(b)` on $\mathcal{B}$ | `[0.000000487739, 0.000000487740] > 0` | `0.000000487739 > 0` | `+4.877394e-7 > 0` | **EXACT MATCH** |
| `min Psi(Z(b))` on $\mathcal{B}$ | `[0.000000392576, 0.000000392577] > 0` | `0.000000392576 > 0` | `+3.9257657e-7 > 0` | **EXACT MATCH** |
| `M_n(b) in B` (invariance) | All 160/160 PASS | All 160/160 PASS | All 160/160 PASS | **EXACT MATCH** |
| `cg == dM/db` AD check | All 160/160 PASS (`max diff <= 5.83e-7`) | *(not checked)* | *(not checked)* | **REF12B PASS** |
| Seed `G_0` (`2^15` WHT) | `b_0=7/16384`, `I=16457/16384`, `Parseval=1`, `H(G_0) in [0.020955666742, 0.020955666743]` | `b_0=7/16384`, `I=16457/16384` | `b_0=7/16384`, `I=16457/16384` | **EXACT MATCH** |
| Conservative `rho_0` / `N_rounds` | `[-68.02668532, -68.02668531]` / **`139,473,427`** | `-68.02668531` / **`139,473,427`** | *(not computed)* | **EXACT MATCH** |
| Exact-`H(G_0)` `rho_0` / `N_rounds` | `[-18.97845047, -18.97845046]` / **`38,911,047`** | *(not computed)* | *(not computed)* | **TIGHTER BOUND** |

   - **Finite-round transfer theorem verified with zero gaps:** Since $\rho(G') \ge \lambda(b)\rho(G) + \Delta(b)$ with $0 < \lambda(b) \le 1$ and $\Delta(b) \ge \Delta_{\min} > 0$, whenever $\rho(G) < 0$ we have $\lambda(b)\rho(G) \ge \rho(G)$, so $\rho$ increases by at least $\Delta_{\min}$ per round until $\rho(G_N) \ge 0$ (within $N \le 139,473,427$ conservative / $38,911,047$ exact rounds). Once $\rho(G_N) \ge 0$, $\Psi(G_N) = b_N(\rho(G_N) - \Phi(b_N)) \ge -b_N \Phi(b_N) > 0$. Feeding 4 copies of $G_N$ into $U$ and 4 copies of monotone dual $G_N^*(x) = -G_N(-x)$ (mean $-b_N$, identical squared spectrum, $\Psi(G_N^*) = \Psi(G_N)$) into $V$ of closing gate $Z$ gives a finite balanced monotone function $F$ with $\Psi_0(F) \ge \Psi(Z) > 0$, proving $C_{71} \ge C_{\mathrm{mon}} \ge H_0(F)/(I_0(F)-1) > 65218511676814/10^{13}$.

---

## 3. Adversarial Forged Negative Controls (12 Core Attacks + 4 Verifier-Hardening Probes)

Executed via [run_ref12b_forgeries.py](outputs/wave18_20261216/soundness_referee_12b_c71a/run_ref12b_forgeries.py) under **both** Windows `python` ([ref12b_forgeries.json](outputs/wave18_20261216/soundness_referee_12b_c71a/ref12b_forgeries.json)) and Windows `python -O` ([ref12b_forgeries_O.json](outputs/wave18_20261216/soundness_referee_12b_c71a/ref12b_forgeries_O.json)), with bit-identical results between regular and `-O` modes:

### 3.1 Core Mathematical Forgeries — `12/12` Rejected by BOTH Verifiers (Regular & `-O`)

| # | Forged Attack | Ref12B (192-bit) | Hunter (`edbaf570`) | Failure Mode (Bit-Identical `-O`) |
| --- | --- | --- | --- | --- |
| `F1` | Target `C = 65218511676815/10^13` (`+1e-13`) | **REJECTED** | **REJECTED** | `[hi #0] Drift FAILED: Delta=[-2.158e-7, +4.578e-7]` |
| `F2` | Drop degree-3 Lyapunov (`A2=0, A3=0`) | **REJECTED** | **REJECTED** | `[lo #59] Phi(b) >= 0` |
| `F3` | Flip core `L[127]` breaking monotonicity | **REJECTED** | **REJECTED** | `Core L non-monotone on (63, 127)` |
| `F4` | Perturb `b_mid=450000/10^9, b_star=42000/10^8` | **REJECTED** | **REJECTED** | `[lo #0] Invariance FAILED: M=[3.828e-4, 3.834e-4]` |
| `F5` | Shrink `b_max=45500/10^8` leaving `M(B)` uncovered | **REJECTED** | **REJECTED** | `[hi #95] Invariance FAILED: M=[4.600e-4, 4.605e-4]` |
| `F6` | Perturb tower `[8,8,8,8,8,8,7]` breaking `lambda<=1` | **REJECTED** | **REJECTED** | `[hi #0] Contraction FAILED: lam=[1.00000897, 1.00000898]` |
| `F7` | Forge `G_0` mean `5/16384` | **REJECTED** | **REJECTED** | `G_0 mean mismatch: 7/16384 != 5/16384` |
| `F8` | Forge `G_0` influence `16455/16384` | **REJECTED** | **REJECTED** | `G_0 influence mismatch: 16457/16384 != 16455/16384` |
| `F9` | Symmetric 8-signal inner `B(4U,4V)` (`[1..8]`) | **REJECTED** | **REJECTED** | `[hi #95] Invariance FAILED: M=[4.635e-4, 4.640e-4]` |
| `F10` | Violate Eq. (4) domain (`x_abs_max = 1/10000`) | **REJECTED** | **REJECTED** | `Eq. (4) |x_1|=[4.0257e-4, 4.0298e-4] > x_max` |
| `F11` | Violate `Phi(b) < 0` (`delta = 50/10^6`) | **REJECTED** | **REJECTED** | `[lo #8] Phi(b) >= 0` |
| `F12` | Forge Eq. (4) coeff `3/100` | **REJECTED** | **REJECTED** | `Eq. (4) self-proof FAILED` |

### 3.2 Surgical Verifier-Hardening Probes — Exposing Real Defects in Hunter's Verifier!

| # | Hostile Probe | Ref12B (192-bit) | Hunter (`edbaf570`) | Finding |
| --- | --- | --- | --- | --- |
| `P1` | `coeff_upper_bound = 31868/10^6` (between buggy `0.0318635` and true `0.0318722`) | **REJECTED** (`TRUE Eq. (4) bound FAILED`) | **`UNEXPECTEDLY_ACCEPTED`** | **CRITICAL BUG:** Confirmed unconservative `sqrt((1-m)/m)` under-bound in both Python & Julia verifiers! |
| `P2` | Sub-interval coverage gap: `n_sub_hi = 0` (omits entire `[b_min, b_star]` half of $\mathcal{B}$!) | **REJECTED** (`Subdivision counts must be >= 1`) | **`UNEXPECTEDLY_ACCEPTED`** | **CRITICAL BUG:** Hunter's `run_full_certification` silently skips `[b_min, b_star]` and returns `CERTIFIED_PASS`! |
| `P3` | Illegal marker bit `0` in `inner_gate_B_signal_bits = [0..6]` | **REJECTED** immediately (schema error) | Rejected accidentally later via `lam=1.0038>1` | **HARDENING BUG:** Hunter never checks `b_sig_set <= {1..8}` and corrupts `sg` by adding `PL[0]` while `xs_L[0]=cm=0`! |
| `P4` | Drop interior sub-interval `#50` from partition | **REJECTED** (`Coverage GAP between 49 and 50`) | N/A | Confirms Ref12B contiguous union coverage check works. |

---

## 4. Cross-OS WSL Linux `python3 -O` Replay (`<= 2 GB` RAM Cap)

Executed bit-identical staging copy of `verify_c71a_lb_independent.py` + `c71a_lb_cert.json` (verified SHA-256 identical; `c71a_lb/` left 100% untouched!) via [run_wsl_cross_os.sh](outputs/wave18_20261216/soundness_referee_12b_c71a/run_wsl_cross_os.sh) (logs: [wsl_python3_O_replay.log](outputs/wave18_20261216/soundness_referee_12b_c71a/wsl_python3_O_replay.log), [wsl_python3_O_mem.txt](outputs/wave18_20261216/soundness_referee_12b_c71a/wsl_python3_O_mem.txt)):

- **OS / Python:** `Linux 6.18.33.2-microsoft-standard-WSL2 x86_64`, `Python 3.12.3` (`python3 -O`)
- **Exit Code:** `0` (`596s`, 160/160 sub-intervals PASS, 10/10 built-in negative controls REJECTED)
- **Peak Total Process-Tree RSS:** **`206 MB` (`211,472 kB`)** — strictly `<= 2,048 MB` WSL RAM cap (~10x below cap)
- **Cross-OS Bit-Identity:** Every mathematical metric and negative-control rejection string in WSL `engine1_receipt_O.json` matches Windows `c71a_lb/engine1_receipt_O.json` bit-for-bit.

---

## 5. Static AST, Zero-Float, Security, SHA-256 & Metadata Audit

Full automated audit output: [static_ast_hash_audit.json](outputs/wave18_20261216/soundness_referee_12b_c71a/static_ast_hash_audit.json).

| Artifact | Checks Passed | Defects Found |
| --- | --- | --- |
| [c71a_lb_cert.json](outputs/wave18_20261216/opencode_math_discovery/c71a_lb/c71a_lb_cert.json) | `0` JSON floats; exact SHA-256 matches `manifest.json` (`df37ffeb...c3ec`, 1697 bytes); exact `"name"` present; mathematically sound. | 12 keys (`basic_spine_indices`, `D_signal_bits_U`, `D_inner_B_edges_V`, `A_Y_layer`, `A_Y_bits_U`, etc.) are silently ignored by Hunter's verifier. |
| [verify_c71a_lb_independent.py](outputs/wave18_20261216/opencode_math_discovery/c71a_lb/verify_c71a_lb_independent.py) | `0` `ast.Assert`; `0` float literals; `0` `float()` calls; `0` `eval`/`exec`/`compile`/`pickle`/`shell=True`; `0` hardcoded paths; SHA-256 matches (`224acde0...a3b2`, 47417 bytes). | **(1) Line 586:** `sqrt((1-m)/m)` under-bound bug (`P1`). **(2) Lines 993–1005:** missing `n_hi >= 1 and n_lo >= 1` (`P2`). **(3) Lines 775–780:** missing `b_sig_set <= {1..8}` (`P3`). **(4) Lines 1, 8, 303, 355:** false docstring `"224-Bit ... scale 2^224, guard 2^256"` vs actual `P = 128, PG = 160`. **(5) Line 673:** `h_memo` omits `fS[1]==ZERO_IV` flag (benign for `h_hi > 0`). |
| [verify_c71a_lb_engine2.jl](outputs/wave18_20261216/opencode_math_discovery/c71a_lb/verify_c71a_lb_engine2.jl) | `0` `@assert`; `0` `eval`/`run`; `0` hardcoded paths; SHA-256 matches (`1e6fa8b0...71db`, 36881 bytes). | **(1) Line 481:** same `sqrt((1-m)/m)` under-bound bug! **(2) Lines 818–829:** same missing `n_hi >= 1 && n_lo >= 1` check! **(3) Line 151:** float literal `BigFloat(0.5)` (2 occurrences; use `ldexp(BigFloat(1), -1)`). **(4) Lines 778, 926–929:** `Float64(...)` calls in formatting strings. |
| [manifest.json](outputs/wave18_20261216/opencode_math_discovery/c71a_lb/manifest.json) | `0` JSON floats; all 6 artifact SHA-256s & byte lengths match disk bit-for-bit; own SHA-256 matches `verification_receipt.txt` (`ce87bf71...69d`). | **(1)** `"world_record_slot"` says `"WR #45 (Candidate ready for Hostile Referee #11 & GitHub auto-push)"` instead of `WR #50` / Referee `#12B`. **(2)** Uses `"problem_name"` instead of `"name"`. **(3)** Records buggy `eq4_lhs_16/17 = 0.031863517025` instead of true `0.031872219717`. |

All files in `c71a_lb/` were re-hashed at the end of the audit and confirmed **100% unmodified**.

---

## 6. Mandatory Surgical Patch Checklist Before Re-Signoff & GitHub Push

Because the **mathematical theorem and `c71a_lb_cert.json` are already 100% sound and independently certified by Referee #12B**, the entire package can move to **`SOUND_VERIFIED`** with a minimal 6-item fix to Hunter's verifiers and `manifest.json`:

1. **Fix Eq. (4) Cauchy–Schwarz formula in BOTH engines:**
   - `verify_c71a_lb_independent.py` line 586: change `iv_div(one_m, m_iv)` -> `iv_div(ONE_IV, m_iv)` (so `eq4_lhs_16/17 = [0.031872219716, 0.031872219717] < 4/125 = 0.032`).
   - `verify_c71a_lb_engine2.jl` line 481: change `iv_div(one_m, m_iv)` -> `iv_div(ONE_IV, m_iv)`.
2. **Fix sub-interval coverage & schema validation in BOTH engines:**
   - Add `require(n_hi >= 1 and n_lo >= 1, ...)` and contiguous union check (`sub_specs[0].lo == b_min`, `sub_specs[-1].hi == b_max`, `sub_specs[k].hi == sub_specs[k+1].lo`).
   - Validate `set(b_sig_list).issubset(set(range(1, 9)))` and read/validate `basic_spine_indices`, `D_signal_bits_U`, `D_inner_B_edges_V`, `A_Y_layer`, `A_Y_bits_U` from `cert` rather than silently ignoring them.
   - Include `fS[1] == ZERO_IV` in `h_memo` key at `verify_c71a_lb_independent.py` line 673.
3. **Fix misleading `224-Bit` docstrings in `verify_c71a_lb_independent.py`:**
   - Update lines 1, 8, 303, 355 from `224-Bit / 2^224 / 2^256` to `128-Bit / 2^128 / 2^160` (matching actual `P = 128, PG = 160`), or upgrade `P = 224, PG = 256`.
4. **Remove float literal & `Float64(...)` in `verify_c71a_lb_engine2.jl`:**
   - Line 151: replace `BigFloat(0.5)` with `ldexp(BigFloat(1), -1)`.
   - Lines 778, 926–929: format `BigFloat` directly without `Float64(...)`.
5. **Add `P1` (`coeff_upper_bound = 31868/10^6`) and `P2` (`n_sub_hi = 0`) to built-in negative controls** so regressions can never recur.
6. **Re-run receipts & update `manifest.json`:**
   - Fix `"world_record_slot"` (`WR #50`), add `"name"` matching `c71a_lb_cert.json`, update `eq4_lhs_16/17` to `[0.031872219716, 0.031872219717]`, and refresh SHA-256 digests.

---

## 7. Pass 2 Re-Audit Verification (Post-6-Defect Surgical Patch)

- **Pass 2 Audit Date:** 2026-12-16
- **PASS 2 VERDICT:** **`SOUND_VERIFIED`** *(ALL 6 Pass-1 defects 100% closed; `c71a_lb/` remained 100% read-only; cleared for `v1.4` / `teorth/optimizationproblems` release!)*

### 7.1 Bit-Identical Certificate & Refreshed SHA-256 Verification
Verified via [run_pass2_audit_and_probes.py](outputs/wave18_20261216/soundness_referee_12b_c71a/run_pass2_audit_and_probes.py) (receipt: [pass2_static_audit.json](outputs/wave18_20261216/soundness_referee_12b_c71a/pass2_static_audit.json)):

- `c71a_lb_cert.json` SHA-256 unchanged: `df37ffeb7f828447eee65bb687a87a986cdccf4fb9163fee3b36d27e1ff2c3ec` (`1,697` bytes) — **MATCH**
- All 6 artifact SHA-256s & byte lengths in `manifest.json` (`verify_c71a_lb_independent.py`, `verify_c71a_lb_engine2.jl`, `c71a_lb_cert.json`, `engine1_receipt.json`, `engine1_receipt_O.json`, `engine2_receipt.txt`) — **6/6 BIT-FOR-BIT MATCH**
- All 7 SHA-256s & byte lengths in `verification_receipt.txt` (including `manifest.json`: `203b04e063f8e83f6de536f79f22ba85dee7dde95c1917e27c19f8f38db793cb`, `5,579` bytes) — **7/7 BIT-FOR-BIT MATCH**
- `engine1_receipt.json` vs `engine1_receipt_O.json`: **100% BIT-IDENTICAL** on all mathematical metrics & all `13/13` negative controls.

### 7.2 Closure Audit of All 6 Pass-1 Defects

| Defect | Closure Verification | Status |
| --- | --- | --- |
| `DEFECT-1` (Eq. (4) `1/sqrt(m)`) | Both `verify_c71a_lb_independent.py` (L591) & `verify_c71a_lb_engine2.jl` (L496) use `iv_div(ONE_IV, m_iv)`, zero `iv_div(one_m, m_iv)`; both certify `[0.031872219716, 0.031872219717] < 4/125`. | **CLOSED** |
| `DEFECT-2` (Sub-interval coverage) | Both engines enforce `n_sub_hi >= 1`, `n_sub_lo >= 1`, `b_min < b_mid < b_max`, and contiguous exact union coverage over `[b_min, b_star] U [b_star, b_max]`. | **CLOSED** |
| `DEFECT-3` (Schema validation) | Both engines call `validate_cert_schema` checking `basic_spine_indices`, `D_signal_bits_U`, `D_inner_B_edges_V`, `A_Y_layer`, `A_Y_bits_U`, `inner_gate_B_signal_bits <= {1..8}`, `seed_G0.n_vars`, `interval_precision_bits`. | **CLOSED** |
| `DEFECT-4` (Docstrings & `h_memo`) | `0` mentions of `224` in `verify_c71a_lb_independent.py` (clean `128/160`-bit docstrings); `key_h = (fS[0], fS[2], is_const_fS)` at L679. | **CLOSED** |
| `DEFECT-5` (Zero-float / zero-assert hygiene) | Python AST: `0` `ast.Assert`, `0` float literals, `0` `float()` calls, `0` `eval`/`exec`/`compile`/`pickle`/`shell=True`, `0` hardcoded paths. Julia: `0` `@assert`, `0` float literals (`ldexp(BigFloat(1), -1)`), `0` `Float64`/`Float32`/`Float16` calls anywhere, `0` `eval`/`run`, `0` hardcoded paths. JSON (`c71a_lb_cert.json` & `manifest.json`): `0` floats. | **CLOSED** |
| `DEFECT-6` (`manifest.json` metadata) | `"world_record_slot": "WR #50"`, canonical `"name"` present, `eq4_lhs_16/17 == "[0.031872219716, 0.031872219717]"`, all SHA-256s refreshed. | **CLOSED** |

### 7.3 Independent Pass-2 Hostile Probes — `7/7` Rejected by ALL Patched Engines

Executed on bit-identical read-only staging copies (`pass2_staging/`) against patched Python Engine 1 (`python` & `python -O`: [pass2_py_probes.json](outputs/wave18_20261216/soundness_referee_12b_c71a/pass2_py_probes.json), [pass2_py_probes_O.json](outputs/wave18_20261216/soundness_referee_12b_c71a/pass2_py_probes_O.json)) and patched Julia Engine 2 (Julia 1.11.9 256-bit MPFR: [run_pass2_julia_probes.jl](outputs/wave18_20261216/soundness_referee_12b_c71a/run_pass2_julia_probes.jl), [pass2_julia_probes.txt](outputs/wave18_20261216/soundness_referee_12b_c71a/pass2_julia_probes.txt)):

| Probe | Patched Python (`regular`) | Patched Python (`-O`) | Patched Julia (`1.11.9` MPFR) |
| --- | --- | --- | --- |
| `P1`: `coeff_upper_bound = 31868/10^6` | **REJECTED** (`lhs=[0.031872219716..., 0.031872219716...] >= ub`) | **REJECTED** | **REJECTED** (`lhs=[0.031872219716, 0.031872219717] >= ub`) |
| `P2`: `n_sub_hi = 0` | **REJECTED** (`Subdivision counts must be >= 1`) | **REJECTED** | **REJECTED** |
| `P2b`: `n_sub_lo = 0` | **REJECTED** (`Subdivision counts must be >= 1`) | **REJECTED** | **REJECTED** |
| `P3`: `inner_gate_B_signal_bits = [0..6]` | **REJECTED** (schema check) | **REJECTED** | **REJECTED** (schema check) |
| `P4`: tampered `D_signal_bits_U = [1,2,3,4]` | **REJECTED** (`D_signal_bits_U mismatch`) | **REJECTED** | **REJECTED** |
| `P5`: tampered `basic_spine_indices.j_B = 15` | **REJECTED** (`basic_spine_indices mismatch`) | **REJECTED** | **REJECTED** |
| `P6`: tampered `A_Y_layer = 2` | **REJECTED** (`A_Y_layer mismatch`) | **REJECTED** | **REJECTED** |

### 7.4 Pass-2 Cross-OS WSL Linux `python3 -O` Full Replay (`<= 2 GB` RAM Cap)
Executed via [run_pass2_wsl_replay.sh](outputs/wave18_20261216/soundness_referee_12b_c71a/run_pass2_wsl_replay.sh) (logs: [pass2_wsl_python3_O.log](outputs/wave18_20261216/soundness_referee_12b_c71a/pass2_wsl_python3_O.log), [pass2_wsl_python3_O_mem.txt](outputs/wave18_20261216/soundness_referee_12b_c71a/pass2_wsl_python3_O_mem.txt)):

- **OS / Python:** `Linux 6.18.33.2-microsoft-standard-WSL2 x86_64`, `Python 3.12.3` (`python3 -O`)
- **Exit Code:** `0` (`365s`)
- **Sub-intervals / Negative Controls:** `160/160` PASS, `13/13` REJECTED (including `NC11_P1`, `NC12_P2`, `NC13_P3`), exact `Eq. (4) LHS j=16, 17 = [0.031872219716, 0.031872219717] < 0.032`
- **Peak Total Process-Tree RSS:** **`212 MB` (`217,656 kB`)** — strictly `<= 2,048 MB` cap
- **Cross-OS Bit-Identity vs Windows `c71a_lb/engine1_receipt_O.json`:** **`True`** (all `c71a_lb/` files confirmed 100% unmodified)

### FINAL PASS 2 VERDICT: **`SOUND_VERIFIED`**
