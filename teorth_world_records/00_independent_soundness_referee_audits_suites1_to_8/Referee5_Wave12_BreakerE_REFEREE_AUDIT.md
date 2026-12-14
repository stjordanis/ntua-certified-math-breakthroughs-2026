# Wave-12 Independent Adversarial Mathematical Soundness Referee Audit — Breaker E

**Audit Date:** 2026-12-13  
**Audited Bundle:** [teorth_gpu_breaker_e/REPORT.md](outputs/wave12_20261213/teorth_gpu_breaker_e/REPORT.md) & [world_records_receipt.json](outputs/wave12_20261213/teorth_gpu_breaker_e/world_records_receipt.json)  
**Machine-Readable Audit Receipt:** [audit_receipt.json](outputs/wave12_20261213/breaker_e_soundness_audit/audit_receipt.json)  
**Methodology:** Zero-trust, clean-room from-scratch verification built exclusively from canonical constant definitions ([89b.md](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/89b.md), [50a.md](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/50a.md), [3e.md](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/3e.md)), pinned upstream proofs (`[Nutz2026]` @ `a790712`, `[Eri50a2026]` @ `d978bf5`, `[O2026b]` @ `b11c5e3`), and raw witness JSONs. **Zero lines of code shared with Breaker E.**

---

## 1. Executive Verdict Summary

| Constant / Regime | Claimed World Record | Independent Clean-Room Result | Independent Margin vs. Dec 12 SOTA | Verdict | Tier (`MATH-INV-01`) |
| :--- | :--- | :--- | :--- | :---: | :--- |
| **`C_89b`** (Ramsey multiplicity of $K_5$ UB — Primary `q=3339/10823` & Compact `q=29/94`) | Primary: `11114973126536130661058214451 / 6741334162328407996261105401856` (`0.0016487794342918463846305...`)<br>Compact: `38166257399267207 / 23148188657298440192` (`0.0016487794342920947686773...`) | Bit-for-bit exact match via 8-prime CRT + 9th check prime, all-512-root zero-symmetry check, 9-generator $\mathbb{Q}$-automorphism proof, and degree-$\le 10$ interpolation (`c7..c10 = 0`) | Primary: **`-1.5265249690e-13`** vs. `[Nutz2026]`<br>Compact: **`-1.5240411285e-13`** vs. `[Nutz2026]` | **`SOUND_VERIFIED`** | **Tier 2** (Certified Finite Weighted Graphon) |
| **`C_50a` ($d = 1$)** (Quantum Max Cut LB, `[APS25]+[BBKL26]`) | `>= 6148091/10000000 = 0.61480910` (witness $B_{\mathrm{lo}}$ enclosure `0.614809100025625`) | Clean-room 80-dps `mpmath.iv` Taylor-jet Simpson-Peano (ignoring witness `B_lo_fp`): **`>= 0.614809104391019238`**<br>Using witness `B_lo_fp`: **`>= 0.614809100025625375`**<br>True unrounded min ($s^*=-0.419793038531957$): `0.614809108838140063` | vs. `[Eri50a2026]` cert (`0.61480`): **`+9.10e-6`** (`+9.104391e-6` clean-room iv)<br>vs. `[Eri50a2026]` exact (`0.614809095742976389`): **`+4.282649e-9`** (witB iv) / **`+8.648043e-9`** (clean iv) / **`+1.309516e-8`** (exact) | **`SOUND_VERIFIED`** | **Tier 2** (Certified Exact SDP + Outward-Interval Proof) |
| **`C_50a` ($d = 14/15$)** (Quantum Max Cut LB, `[GSS25]`) | `>= 12237027/20000000 = 0.61185135` (witness $B_{\mathrm{lo}}$ enclosure `0.611851350000274`) | Clean-room 80-dps `mpmath.iv` Taylor-jet Simpson-Peano (ignoring witness `B_lo_fp`): **`>= 0.611851355898659747`**<br>Using witness `B_lo_fp`: **`>= 0.611851350000274295`**<br>True unrounded min ($s^*=-0.427937776746179$): `0.611851360025643724` | vs. `[Eri50a2026]` cert (`0.61184`): **`+1.135e-5`** (`+1.135590e-5` clean-room iv)<br>vs. `[Eri50a2026]` exact (`0.611850719233968502`): **`+6.307663e-7`** (witB iv) / **`+6.366647e-7`** (clean iv) / **`+6.407917e-7`** (exact) | **`SOUND_VERIFIED`** | **Tier 2** (Certified Exact SDP + Outward-Interval Proof) |
| **`C_3e`** (Unnormalized single-set sum-difference exponent LB) | `>= 1.272558363897331399551101155013720292996322627769614576275470` ($B=18000, N=10^{36}$) | Clean-room C99 exhaustive $M^2$ ($2.15\times 10^8$ pairs) + 100-dps `mpmath.iv`: **`>= 1.2725583638973313995511011550137202929963226277696145762754706696`** (width `1.2935e-61`)<br>Csiszár–Körner (no Stirling): `>= 1.272558363897331399551101155013325...`<br>Unmodified upstream `[O2026b]` 70-digit stdlib replay: `"valid": true`, `"1.27255836389733139955110115501"` | vs. `[O2026b]` Lean 4 (`1.2725583638973`): **`+3.13995511e-14`**<br>vs. `[O2026b]` 70-digit replay (`1.27255836389733107323031910434`): **`+3.263207821e-16`** | **`SOUND_VERIFIED`** | **Tier 2** (Certified Carry-Free Finite Simplex) |

**Overall Verdict:** **4 / 4 certified regimes across all 3 claimed world-record constants are `SOUND_VERIFIED`.** Zero mathematical soundness defects, zero hash mismatches, zero PII/Colab/email leaks in `REPORT.md` / `world_records_receipt.json` / witnesses, and zero shared-code circularity across verification engines. Four minor, non-fatal documentation/portability nits are recorded in Section 6 for complete transparency.

---

## 2. Clean-Room Audit of `C_89b` (Ramsey Multiplicity of $K_5$ UB)

**Clean-Room Verifiers:** [cleanroom_verify_c89b.c](outputs/wave12_20261213/breaker_e_soundness_audit/cleanroom_verify_c89b.c) + [cleanroom_verify_c89b.py](outputs/wave12_20261213/breaker_e_soundness_audit/cleanroom_verify_c89b.py)  
**Audited Witness:** [c89b_r512_world_record.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c89b_r512_world_record.json)

### Checks Performed
1. **Canonical Alignment & Blow-Up Soundness:** Verified against [89b.md](corpora/open_problems_and_ai_2026/teorth_optimizationproblems/constants/89b.md) and `[Nutz2026]` (`Erdos_C89b_Breakthrough.lean` @ `a790712`). For any symmetric $M \times M$ step graphon $R \in [0, 1]^{M \times M}$ with uniform weights $1/M$ (summing to $1$), random block assignment + independent edge sampling yields for every $N \ge 5$ a 2-coloring of $K_N$ with $k_5 / \binom{N}{5} \le \frac{1}{M^5}\sum_{x_0,\dots,x_4} \left(\prod_{a<b} R(x_a,x_b) + \prod_{a<b} (1 - R(x_a,x_b))\right)$ with zero asymptotic error.
2. **Raw Matrix & Bitmask Validity:**
   - `PIN_H` and `PIN_F` match `[Nutz2026]` lines 2219–2220 digit-for-digit (`|H| = 120`, `|F| = 16`, `H & F == 0`, diagonal bit `0` is `0`, and all 16 fractional offsets satisfy $\langle 73, z \rangle \equiv 1 \pmod 2$).
   - Symbolic $512 \times 512$ matrix $R_{512}(q)$ checked entry-by-entry on all $262{,}144$ entries: strictly symmetric (`M[u][v] == M[v][u]`), entry distribution `{0: 122880, q: 8192, 1: 131072}`, all probabilities in $[0, 1]$ for $q \in \{141/457, 29/94, 3339/10823\}$, equal weights $1/512$ summing to $1$.
3. **Exact Vertex-Transitivity over $\mathbb{Q}$ AND Zero-Symmetry All-512-Root Check:**
   - Constructed **9 explicit exact bijections** on $\{0, \dots, 511\}$ (half-swap, 7 even-73 gauge-translations, plus an explicit odd-73 gauge-translation at $t = 1$), checked entrywise on all $512 \times 512$ entries, and proved via BFS that their orbit from vertex $0$ has size **512** (full vertex-transitivity over $\mathbb{Q}$!).
   - Independently ran our C99 counter (`-O3 -Wall -Wextra -Werror -fopenmp`) self-tested against a naive $O(n^5)$ 5-nested-loop reference on 3 random symmetric $16 \times 16$ matrices with nonzero diagonals (`SELFTEST_OK`), then evaluated **ALL 512 roots with ZERO symmetry assumed** for $q = 3339/10823 \pmod{134217689}$: `all_red_eq=1`, `all_blue_eq=1`, `full_sum = 87328030 == 512 * root0 (mod 134217689)`.
4. **9-Prime Exact CRT + Exact Degree-$\le 10$ Polynomial Interpolation:**
   - Used 9 certified 27-bit primes (`134217689` down to `134217497`, 8-prime product $\approx 1.03 \times 10^{65} \gg 2 \cdot 512^5 \cdot 10823^{10} \approx 1.55 \times 10^{54}$ + 9th independent check prime):
     - `[Nutz2026]` calibration ($q = 141/457$): `62996970773869175491 / 38208246329257435856896` — **EXACT BIT-FOR-BIT MATCH**.
     - Wave-12E Compact ($q = 29/94$): `38166257399267207 / 23148188657298440192 = 0.001648779434292094768677269808...`, margin **`-1.5240411285e-13`** vs. `[Nutz2026]`.
     - Wave-12E Primary ($q = 3339/10823$): `11114973126536130661058214451 / 6741334162328407996261105401856 = 0.001648779434291846384630519119...`, margin **`-1.5265249690e-13`** vs. `[Nutz2026]`.
   - Independently interpolated the exact degree-$\le 10$ polynomial $P(q) = 512^5 d(R_{512}(q))$ over $q = 0, 1, \dots, 10$ via 5-prime CRT + exact `Fraction` Lagrange interpolation, confirming $c_7 = c_8 = c_9 = c_{10} = 0$ and matching `c_0..c_6 = [58866532352, -5505024000, 8745123840, 314572800, 175636480, -31457280, 5242880]` bit-for-bit.

**Verdict for `C_89b`:** **`SOUND_VERIFIED`**

---

## 3. Clean-Room Audit of `C_50a` (Quantum Max Cut LB — Both `d=1` & `d=14/15`)

**Clean-Room Verifier:** [cleanroom_verify_c50a.py](outputs/wave12_20261213/breaker_e_soundness_audit/cleanroom_verify_c50a.py)  
**Audited Witnesses:** [c50a_cert_d1.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c50a_cert_d1.json) (`d=1`) & [c50a_cert_d14_15.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c50a_cert_d14_15.json) (`d=14/15`)

### First-Principles & Algebraic Verification (Zero Hidden Assumptions)
1. **Upstream Framework Audit (`[Eri50a2026]` @ `d978bf5`):** Audited the full paper (`ARR-2026-6QPQZ4FN4V94N9WH.tex`) and Lean 4.36.0 proofs (`TwoQubitExtremal.lean`, `MatchingReduction.lean`) line-by-line. Confirmed Breaker E introduces **zero** new assumptions beyond `[Eri50a2026]` (`d=1` under `[APS25]+[BBKL26]`, `d=14/15` under `[GSS25]`), optimizing only the exact Pythagorean Bloch radius $(c, s_c)$ and matching interpolation weight $\mu$ inside the identical theorem.
2. **Explicit $4 \times 4$ Computational-Basis SDP Primal/Dual Verification (Theorem 1):**
   - Verified exact Pythagorean triples: $538593^2 + 172376^2 = 565505^2$ ($q_{\mathrm{crit}} = 627/859$, $t_{\mathrm{crit}} = 48377/737881 > 0$) and $26549^2 + 8580^2 = 27901^2$ ($q_{\mathrm{crit}} = 139/191$, $t_{\mathrm{crit}} = 2161/36481 > 0$).
   - Constructed explicit $4 \times 4$ computational-basis Pauli matrices $X_1, Y_1, Z_1, X_2, Y_2, Z_2$ and $h^{\mathrm{QMC}} = \frac{1}{2}(I - X_1 X_2 - Y_1 Y_2 - Z_1 Z_2)$ at 100 dps across 13 alignment values $q \in [0, 1]$ spanning Branch 2, the boundary $q = q_{\mathrm{crit}}$, and Branch 1:
     - `d=1` triple: `max_err = 1.31e-89`, `min_eig_rho = -1.43e-101`, `min_eig_Y = -1.31e-89`, `min_gain = 0.0487217 > 0`.
     - `d=14/15` triple: `max_err = 3.41e-90`, `min_eig_rho = -7.14e-102`, `min_eig_Y = -3.39e-98`, `min_gain = 0.0496311 > 0`.
   - Confirmed ALL 6 single-qubit Pauli marginals, zero duality gap $\operatorname{Tr}(Y \rho^*) = 0$, and strictly positive matching gain $\Delta_{\mathrm{eq}}(c, t) > 0$.
3. **1D Gaussian Angular Density First-Principles Check:** Verified $\int_{-1}^1 p_s(t)\,dt = 1$ and $\int_{-1}^1 t\, p_s(t)\,dt = F_1(s) = \frac{8}{3\pi} s\, {}_2F_1(\frac{1}{2}, \frac{1}{2}; \frac{5}{2}; s^2)$ to $< 10^{-35}$ across 5 correlations $s \in \{-0.8, -0.5, -0.42, -0.2, 0.2\}$.
4. **Full 80-dps `mpmath.iv` Outward-Interval Certification (All 732 Segments):**
   - **Complete Domain Coverage:** Exact rational contiguity from $s_a^{(0)} = -1$ to $s_b^{(\text{last})} = -1/3$ (exact `-1/3`, zero gaps, zero negative $y_{\mathrm{lo}}$ clamping needed) for both `d=1` (338 segments) and `d=14/15` (394 segments), plus Regime 1 $[0, 1/3)$ ($R(s) \ge 1$) and Regime 2 $[-1/3, 0]$.
   - **Independent Rigorous Integral Enclosure (Zero Trust in `B_lo_fp` or `NIntegrate`):** Implemented an independent order-4 Taylor-jet (`JetIV`) composite Simpson integrator ($M = 64$ subintervals) with exact Peano remainder $-\frac{h^5}{120} \mathrm{Jet}_4([t_j, t_{j+1}])$ in 80-dps `mpmath.iv` (self-tested against 110-dps `mp.diff` across all 5 derivative orders and against `mp.quad`, width $\le 4.36 \times 10^{-11}$):
     - **`d=1`:** Every single `Nt > 0` segment (336/336) satisfies $B_{\text{wit}} < B_{\text{clean,lo}}$ with minimum margin `+2.8594591e-8`. Clean-room 80-dps `mpmath.iv` global lower bound (ignoring witness `B_lo_fp`): **`0.614809104391019238`** (bottleneck seg 174); using witness `B_lo_fp`: **`0.614809100025625375`** (bottleneck seg 89, matching Wolfram `0.614809100025625`); Regime 2 LB: `0.615465428905170106`; true 35-dps unrounded minimum: `0.614809108838140063` at $s^* = -0.419793038531957$. Strictly beats `[Eri50a2026]` certified `0.61480` by `+9.10e-6` and `[Eri50a2026]` true exact min (`0.614809095742976389`) by `+4.282649e-9` (witness `B_lo` iv) / `+8.648043e-9` (clean-room iv) / `+1.309516e-8` (exact).
     - **`d=14/15`:** Every single `Nt > 0` segment (392/392) satisfies $B_{\text{wit}} < B_{\text{clean,lo}}$ with minimum margin `+5.7713369e-8`. Clean-room 80-dps `mpmath.iv` global lower bound (ignoring witness `B_lo_fp`): **`0.611851355898659747`** (bottleneck seg 171); using witness `B_lo_fp`: **`0.611851350000274295`** (bottleneck seg 171, matching Wolfram `0.611851350000274`); Regime 2 LB: `0.612783963889290358`; true 35-dps unrounded minimum: `0.611851360025643724` at $s^* = -0.427937776746179$. Strictly beats `[Eri50a2026]` certified `0.61184` by `+1.135e-5` and `[Eri50a2026]` true exact min (`0.611850719233968502`) by `+6.307663e-7` (witness `B_lo` iv) / `+6.366647e-7` (clean-room iv) / `+6.407917e-7` (exact).

**Verdict for `C_50a (d=1)`:** **`SOUND_VERIFIED`**  
**Verdict for `C_50a (d=14/15)`:** **`SOUND_VERIFIED`**

---

## 4. Clean-Room Audit of `C_3e` (Unnormalized Single-Set Sum-Difference Exponent LB)

**Clean-Room Verifiers:** [cleanroom_c3e_sumset.c](outputs/wave12_20261213/breaker_e_soundness_audit/cleanroom_c3e_sumset.c) + [cleanroom_verify_c3e.py](outputs/wave12_20261213/breaker_e_soundness_audit/cleanroom_verify_c3e.py)  
**Audited Witness:** [c3e_cert_B18000_N1e36.json](outputs/wave12_20261213/teorth_gpu_breaker_e/witnesses/c3e_cert_B18000_N1e36.json)

### Checks Performed
1. **Carry-Free Projection & Exact Cardinalities:** Verified $M \subseteq [0, 18000]$ with $\min M = 0$, $\max M = 18000$, carry-free base $Q = 2B + 1 = 36001$ guaranteeing Freiman 2-isomorphism $|A \pm A| = |\mathcal{V}_N \pm \mathcal{V}_N|$, and $|A + A| \ge 2$ via $\{0, 284\} \subset M$ with $w(0) = 0, w(284) = 8860 \le L$.
2. **Exhaustive Brute-Force C99 Verification (`-O3 -Wall -Wextra -Werror`):**
   - Enumerated all $(s, t) \in \langle 4, 5 \rangle^2$ with $71s + 72t \le 18000$: matches witness `M` and `w` element-by-element (`|M| = 14658`).
   - Enumerated all $|M|^2 \approx 2.15 \times 10^8$ pairs $(a, b) \in M^2$: exact `|M + M| = 32658`, exact `|M - M| = 36001`.
   - Enumerated all $(u, v) \in \langle 4, 5 \rangle^2$ with $71u + 72v \le 36000$ and cross-checked against $O(1)$ `minCostUV(z)` across all $z \in [0, 36000]$: `mismatch_o1 = 0`, `mismatch_m_o1 = 0`, `violation_rel_le_exact = 0`, and remarkably `extra_rel_z = 0`, `strict_rel_lt_exact = 0` ($w_+^{\mathrm{rel}}(z) = w_+(z)$ identically at $B = 18000$!).
3. **Difference Witness Audit:** Checked all 36,001 entries of `diff_terms`: pairwise distinct $d \in [-18000, 18000]$, every witness $(a, b) \in M^2$ with $a - b = d$, every count $n_d \ge 1$, exact conservation $\sum n_d = N = 10^{36}$, and exact budget equality $L_a = L_b = L = 16933370782363233829102004301900459353482$.
4. **100-dps Outward-Interval Verification + Unmodified Upstream `[O2026b]` Replay:**
   - Self-tested Robbins factorial bounds on $n \in \{1, 2, 3, 5, 10, 50\}$.
   - 100-dps `mpmath.iv` Robbins + exact $Z(y)$:
     $$C_{3e} \ge 1.2725583638973313995511011550137202929963226277696145762754706696$$
     (upper enclosure `...799`, width `1.2934913e-61`), beating `[O2026b]` Lean 4 (`1.2725583638973`) by **`+3.13995511e-14`** and `[O2026b]` 70-digit replay (`1.27255836389733107323031910434`) by **`+3.263207821e-16`**.
   - Independently verified via Stirling-free Csiszár–Körner bound (`>= 1.272558363897331399551101155013325...`, margin `+3.263207821e-16`).
   - Independently fetched and executed the **unmodified upstream `[O2026b]` (`b11c5e3`) 70-digit stdlib `decimal` replayer** (`replay_c3e_stdlib.py`) on `c3e_cert_B18000_N1e36.json`: returned `"valid": true`, `"La_equals_Lb": true`, `"certified_lower_bound_floor": "1.27255836389733139955110115501"`, `"enclosure_width_of_LB_D_over_UB_S": "1.2943E-61"`.

**Verdict for `C_3e`:** **`SOUND_VERIFIED`**

---

## 5. Integrity, SHA-256 Ledger, PII/Colab Leak, Circularity & Negative-Control Audits

1. **SHA-256 & File Integrity ([audit_hashes_and_pii.py](outputs/wave12_20261213/breaker_e_soundness_audit/audit_hashes_and_pii.py)):**
   - **18 / 18** SHA-256 entries in `world_records_receipt.json` matched disk bytes identically.
   - **18 / 18** rows (both exact byte sizes and SHA-256 digests) in `REPORT.md` Section 5 matched disk bytes identically, in exact 1-to-1 bijection with `world_records_receipt.json`.
   - Zero bytes modified inside `outputs/wave12_20261213/teorth_gpu_breaker_e/` during this audit.
2. **Zero-PII / Colab / Email Leak Audit:**
   - `REPORT.md`, `world_records_receipt.json`, and all 4 witness JSON files contain **0** emails, **0** Colab references, **0** mail domains, **0** OS user paths, **0** secret tokens/keys, and **0** IP addresses.
   - *Informational note:* 9 GPU exploration scripts under `teorth_gpu_breaker_e/scripts/` contain the generic word `Colab` in comments/docstrings, with **0** emails, handles, credentials, or tokens.
3. **Shared-Code Circularity & Breaker E Verifier Code Audit:**
   - **`C_89b`:** `c89b_exact_crt.c` (C99 6-prime CRT — all 6 primes independently confirmed prime, product $9.81 \times 10^{55} > 1.55 \times 10^{54}$) and `verify_c89b_wolfram.wl` (exact Wolfram integer matrix traces) share zero code.
   - **`C_50a`:** `c50a_jordansolver_sdp.jl` (`CleanRoomSDPExact` exact `Rational{BigInt}` $LDL^T$), `cert_c50a_zf.c` + `certify_c50a_zero_float.py` (genuinely zero-float: 0 float literals, 0 float/double, 0 `<math.h>`), and `verify_c50a_wolfram.wl` share zero code. Note that `certify_c50a_zero_float.py` and `cert_c50a_zf.c` form a coupled generator/verifier pair (the C99 binary supplies `B_lo_fp` to Python), while `verify_c50a_wolfram.wl` cross-checked `B_lo_fp < B_c(s_a)` via non-interval 30-digit `NIntegrate`; our clean-room 80-dps `JetIV` Simpson-Peano interval verifier closed that rigorous-integration gap independently.
   - **`C_3e`:** `certify_c3e_world_record.py` (100-dps `mpmath.iv`), `verify_c3e_wolfram.wl` (120-digit Wolfram `Interval`), and upstream `[O2026b]` `replay_c3e_stdlib.py` (70-digit stdlib `decimal`) share zero code.
4. **Adversarial Negative-Control Suite ([adversarial_mutation_tests.py](outputs/wave12_20261213/breaker_e_soundness_audit/adversarial_mutation_tests.py)):**
   - **13 / 13** mutation tests passed (single-entry asymmetry, out-of-range $q > 1$, corrupted CRT check prime, tie non-WR, $10^{-6}$ segment gap, missing right endpoint near $-1/3$, `+1e-7` inflated `B_lo_fp`, non-Pythagorean $(c, s_c)$, overclaimed `C_50a` target `0.61480912`, non-carry-free $Q = 2B$, single count `+1` conservation break, mutated witness $a - b \ne d$, and overclaimed 60th-digit `C_3e` bound).

---

## 6. Minor Non-Fatal Reporting & Hygiene Nits (Do Not Affect Soundness)

None of the following affect the mathematical validity of any of the 4 certified world-record bounds, all of which are `SOUND_VERIFIED`:

1. **`C_89b` continuous-minimum gap prose (`REPORT.md` L37, `world_records_receipt.json` L38):** States `"distance_to_continuous_min_on_R512": "< 2.0e-21"`. Exact 50-dps evaluation gives $d(3339/10823) - d(q^*) = 5.145444816 \times 10^{-21}$ (`< 6e-21`, not `< 2e-21`). The exact rational record and `-1.5265249690e-13` margin vs. `[Nutz2026]` are unaffected and bit-for-bit exact.
2. **`C_50a` unrounded-minimum float estimates (`REPORT.md` L16–17, L56, L61):** Reported unrounded estimates `0.614809108851` ($d=1$) and `0.611851360037` ($d=14/15$) are `+1.29e-11` and `+1.14e-11` above the true 35-dps unrounded minima (`0.614809108838140063` and `0.611851360025643724`). All certified bounds (`0.61480910` / `0.614809100025625` and `0.61185135` / `0.611851350000274`) lie strictly below the true minima and are 100% sound.
3. **`verify_c50a_wolfram.wl` header comment (L3):** Mentions "Bell-basis primal/dual PSD & 0 gap", whereas the script body verifies `c^2 + sc^2 == 1`, contiguity, 30-digit `NIntegrate` $B_{\mathrm{lo}}$ soundness, and 60-digit `Interval` Möbius endpoints (exact Bell-basis SDP PSD is verified in `c50a_jordansolver_sdp.jl`, `certify_c50a_zero_float.py`, and our clean-room verifier). `REPORT.md` accurately describes what the Wolfram script actually checks.
4. **Hardcoded paths in Breaker E scripts (`AUD-INV-03`):** `c50a_jordansolver_sdp.jl` (L6), `certify_c50a_zero_float.py` (L273), `verify_c50a_wolfram.wl` (L99), and `verify_c3e_wolfram.wl` (L13) contain hardcoded `<posix-mount>/...` or `<win-drive>:/...` paths; also `c89b_exact_crt.c` (L82) uses a fixed stack buffer `S[280][280]` (safe for `R512` max degree `272 <= 280`, though fragile for denser graphs).

---

## 7. Clean-Room Audit Artifact Ledger

| Artifact | Bytes | SHA-256 |
| :--- | ---: | :--- |
| [cleanroom_verify_c89b.c](outputs/wave12_20261213/breaker_e_soundness_audit/cleanroom_verify_c89b.c) | 11,829 | `2b0b3824d7a5e50e9231e24028b89dfe125ebd83e065516fbd3f4baf9609316a` |
| [cleanroom_verify_c89b.py](outputs/wave12_20261213/breaker_e_soundness_audit/cleanroom_verify_c89b.py) | 17,361 | `57201df6700a91bab819b2213702772d36de880f71801985e0dc149db216d34d` |
| [cleanroom_verify_c50a.py](outputs/wave12_20261213/breaker_e_soundness_audit/cleanroom_verify_c50a.py) | 28,264 | `13b4fb405ee627532c44e5b8bebfbe2c9f155e39d0deb0070e84ed45be54d891` |
| [cleanroom_c3e_sumset.c](outputs/wave12_20261213/breaker_e_soundness_audit/cleanroom_c3e_sumset.c) | 5,969 | `582d28e150a1b57c76790a088b7fe52f3f4fefd73e6132a1682bdf2fabc0ab89` |
| [cleanroom_verify_c3e.py](outputs/wave12_20261213/breaker_e_soundness_audit/cleanroom_verify_c3e.py) | 12,730 | `a2928c504809b0ec6db6ec111962acccddb89bc6cab8d357a906784add1131cd` |
| [audit_hashes_and_pii.py](outputs/wave12_20261213/breaker_e_soundness_audit/audit_hashes_and_pii.py) | 5,755 | `fc077c072d324c299a480fa5ba07204d824dd9a859274b74af10e6d923245b63` |
| [adversarial_mutation_tests.py](outputs/wave12_20261213/breaker_e_soundness_audit/adversarial_mutation_tests.py) | 6,686 | `bfecaab47908ec2237eb9eef9376eec40f09cd2a9d57bd83cefb1ca5ec5e6ceb` |
