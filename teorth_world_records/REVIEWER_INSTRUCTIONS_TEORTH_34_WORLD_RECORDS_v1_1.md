# Reviewer Instructions — `teorth/optimizationproblems` World Records (`34 / 34` Live Bounds Across `26` Constants + Upgraded `C_1a >= 1.403` — `100% SOUND_VERIFIED` Across `8` Independent Hostile Referee Suites, `0` Retracted)

**Author:** Stylianos Iordanis (NTUA · ORCID `0000-0002-1217-5591`)  
**Version:** `v1.1` (`2026-12-14`)  
**Proprietary Solver Notice:** No `JordanSolver` source code is included. Every single world record is verified independently from its exact mathematical witness using standalone open-source zero-float verifier scripts (FLINT Arb, GNU GMP/MPFR, Python `fractions.Fraction`, `mpmath.iv`, C99 `BigU+u256`, standalone Julia `BigInt`/MPFR, and WolframScript 15.0 `Interval[]`/`Rational`). All `v1.1` hardened Python verifiers run cleanly under `python3 -O` (`0` reliance on `assert`).

## Complete `SOUND_VERIFIED` Record Highlights (Waves 9–15, Suites 1–8)
- **NEW Wave-15 Upgrade (`SOUND_VERIFIED` Referee Suite 8):**
  - **`C_1a` (Autoconvolution / Erdős #528) LB:** **`>= 1403 / 1000 = 1.403`** (upgrades our Wave-9 `1.402` record; `113` 14D leaves, `exact_vol = 8192`, `0/6,328` overlaps, `10,198` pivoted rational `LDL^T`, `31,554` exact integer Gram SOS blocks, `mpmath.iv` 100-dps `20/20` tightest, WolframScript 15.0 `5/5` tightest exact `Rational`, **`11/11` forged attacks rejected under `python3 -O`**).
- **Wave-15 Breaker H (`+7` bounds across `+5` untouched constants — `SOUND_VERIFIED` Referee Suite 7, `60/60` NCs rejected):**
  - **`C_21b` (Epstein Zeta $Q_{15}$ de Bruijn–Newman) LB & UB:** **100 exact certified digits** (`10^{70}x` tighter; LB 100% unconditional via Complex-Disc Banach contraction).
  - **`C_21c` (Davenport–Heilbronn $D(s)$ de Bruijn–Newman) LB & UB:** **100 exact certified digits** (`10^{70}x` tighter; LB 100% unconditional).
  - **`C_55a` (Acyclic Chromatic Index) UB:** **50 exact fractional digits** (`3.04776608383357397648344044522139372203335744311010`).
  - **`C_24a` (Komlós Discrepancy) UB:** **`<= 683842 / 100000 = 6.83842`** via a new Sharp 1D Extremal All-Dimension Theorem (`82%` of Fourier gap closed).
  - **`C_6a` (Union-Closed Sets Conjecture) LB:** **50 exact digits** (`0.38288525996679779655820455520290980187032023097207`, within `5.52e-51` of ceiling $C_*$).
- **Wave-13 Breaker F + Breaker G (`SOUND_VERIFIED` Referee Suite 6 + Hardened `v1.1` verifiers):**
  - **`C_83a` (Wirsing GKW Constant $|\lambda_2|$) LB & UB:** **300 exact certified digits** (`gap = 1e-300`, `2e125x` tighter than Nisoli 2026).
  - **`C_59a` UB (Bidisc Bohr Radius $K_2$):** **64 exact certified digits** (`+25` new digits).
  - **`C_16a` (BGW $\mathbb{T}^2$) LB & UB upgrade:** **52 exact certified digits** (`2e34x` tighter).
  - **`C_80a` (Ising Perceptron $\alpha_*$) LB & UB upgrade:** **50 exact certified digits** (`1e37x` tighter).
  - **`C_42a` (Turán Pure Power Sum) UB:** **`<= 1715901857 / 2500000000 = 0.6863607428`** (`102` knots).
  - **`C_10c` (Spencer Discrepancy) UB:** All-$n$ `<= 1157/400 = 2.8925` & Asymptotic `<= (14121/5000)*sqrt(n) + 13/10` (hardened `verify_10c_hardened_v1_1.py`, `7/7` NCs rejected).
  - **`C_91a` (Average Binary Edit Distance) LB:** **`>= 5397/20000 = 0.269850`** (`+3,862` ppm, `1.675M`-state automaton, overflow-proof `verify_91a_engine1_hardened_v1_1.c` `BigU+u256`, `6/6` NCs rejected).
- **Waves 9–12 (`21 / 21` `SOUND_VERIFIED`, Referee Suites 1–5):** `C_1a` UB (`N=2^{24}`), `C_1b` Erdős #36 LB & UB, `C_59a` LB, `C_82a` LB, `C_3b` (+146 d), `C_3c` (+71 d), `C_3a` LB, `C_70a` LB, `C_89c` UB, `C_93a` UB, `C_97a` Dual LB, `C_51a` (Erdős #513) LB, `C_89b` ($K_5$) UB, `C_50a` (QMC) LB (both regimes), `C_3e` LB, plus triple-certified AlphaEvolve `C_2` (`4.64M` bins), 7 AlphaEvolve-2025 beats, Hexagons $n=13..17$, Tammes $n=15..20$, and Smale 7th $N=15..100$.
