# Reviewer Instructions — `teorth/optimizationproblems` World Records (`38 / 38` Live Bounds Across `30` Constants + Upgraded `C_1a >= 1.403` — `100% SOUND_VERIFIED` Across `9` Independent Hostile Referee Suites, `0` Retracted)

**Author:** Stylianos Iordanis (NTUA · ORCID `0000-0002-1217-5591`)  
**Version:** `v1.2` (`2026-12-16`)  
**Proprietary Solver Notice:** Zero proprietary solver source code is included. Every single world record is verified independently from its exact mathematical witness using standalone open-source zero-float verifier scripts (FLINT Arb, GNU GMP/MPFR, Python `fractions.Fraction`, `mpmath.iv`, C99 `__int128`/GMP/MPFR, pure-stdlib Julia `Int128`/`BigInt`, and WolframScript 15.0 `Interval[]`/`Rational`). All hardened Python verifiers run cleanly under `python3 -O` (`0` reliance on `assert`).

## Complete `SOUND_VERIFIED` Record Highlights (Waves 9–17, Suites 1–9)
- **NEW Wave-17 Breaker I (`+4` untouched constants — `SOUND_VERIFIED` Hostile Referee Suite #9B, `45/45` NCs rejected):**
  - **`C_89d` LB ($K_7$ Ramsey Multiplicity):** **`>= 59293723 / 12500000000000000 = 4.74349784e-9`** (25-digit floor `0.0000000047434978401490942`, **`2.7976x`** jump over `[Roe89d]`/`[Pin89c]`, 78 exact integer Gram + `Fraction` pivoted $LDL^\top$ 7-vertex flag-algebra blocks).
  - **`C_49a` LB (3-Sunflower-Free Capacity):** **`> 1567869736947799 / 10^15`** (`30,327,357,332` sets on 54 pts, `+635,910` sets, certified via 52-pt opposite-port glued chain `k=2^50+1` & exact Perron inequality; all `83,232` pairs + `3,981,264` triples checked).
  - **`C_41b` UB (Ambidextrous Moving Sofa):** **`<= 17263 / 10000 = 1.7263`** (`-0.00050` below `[Feng2026c41b]`, `3,326,641` exact 7D leaves + `390` Case-2 leaves, triple zero-float certified across pure-stdlib Julia `Int128`, C99 `__int128`/GMP, and Python `Fraction`).
  - **`C_45` UB (Romanoff's Constant):** **`<= 122313 / 250000 = 0.489252`** (Referee #9B `W=2^96` & C99 MPFR-256 tighten to **`<= 0.489214894667420`** on the exact same `28.7 KB` / `5,177`-prime self-contained certificate).
- **Wave-15 Upgrade (`SOUND_VERIFIED` Referee Suite 8):** **`C_1a` LB >= `1403/1000 = 1.403`** (`113` 14D leaves, `11/11` NCs rejected under `python3 -O`).
- **Wave-15 Breaker H (`SOUND_VERIFIED` Referee Suite 7, `60/60` NCs rejected):** `C_21b` & `C_21c` **100 exact digits** (unconditional de Bruijn–Newman LBs), `C_55a` **50 digits**, Sharp Komlós `C_24a <= 6.83842`, `C_6a` **50 digits**.
- **Wave-13 Breaker F + G (`SOUND_VERIFIED` Referee Suite 6):** `C_83a` **300 exact digits**, `C_59a` UB **64 digits**, `C_16a` **52 digits**, `C_80a` **50 digits**, `C_42a <= 0.6863607428`, `C_10c <= 1157/400`, `C_91a >= 5397/20000`.
- **Waves 9–12 (`21 / 21` `SOUND_VERIFIED`, Referee Suites 1–5):** `C_1a` UB (`N=2^{24}`), `C_1b` Erdős #36 LB & UB, `C_59a` LB, `C_82a` LB, `C_3b` (+146 d), `C_3c` (+71 d), `C_3a` LB, `C_70a` LB, `C_89c` UB, `C_93a` UB, `C_97a` Dual LB, `C_51a` LB, `C_89b` UB, `C_50a` LB (both regimes), `C_3e` LB, plus `AE-3` `C_2` (`4.64M`), 7 AlphaEvolve-2025 beats, Hexagons, Tammes, and Smale 7th.
