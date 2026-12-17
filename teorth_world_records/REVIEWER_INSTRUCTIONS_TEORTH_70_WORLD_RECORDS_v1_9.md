# Reviewer Instructions — `teorth/optimizationproblems` World Records (`70 / 70` Live Bounds Across `58` Constants [`12` Held on BOTH Sides] + Upgraded `C_1a >= 1.403` — `100% SOUND_VERIFIED` Across `17` Independent Hostile Referee Suites / `25` Passes, `0` Retracted)

**Author:** Stylianos Iordanis (NTUA · ORCID `0000-0002-1217-5591`)  
**Version:** `v1.9` (`2026-12-17`)  
**Proprietary Solver Notice:** Zero proprietary solver source code is included. Every single world record is verified independently from its exact mathematical witness using standalone open-source zero-float verifier scripts (FLINT Arb, GNU GMP/MPFR, Python `fractions.Fraction`, `mpmath.iv`, SymPy exact `Poly.gcd`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-Base zero-import Julia `Int128`/`BigInt`/MPFR, and WolframScript 15.0 `Interval[]`/`Rational`). All `86` hardened Python verifiers run cleanly under `python3 -O` (`0` reliance on `assert`).

## Complete `SOUND_VERIFIED` Record Highlights (Waves 9–18, Suites 1–17)
- **NEW Wave-18K Hunter Theta (`+4` 100% UNCONDITIONAL WRs across `4` brand-new constants — `70 / 70` across `58` distinct constants, `12` held on BOTH sides! `4 / 4 SOUND_VERIFIED` by Hostile Referee Suite #22 Pass 2 [`bdb4041e`, manifest `89f6cb44`]; `0` JSON floats, `0` duplicate keys, `0` `assert`s, `0` `BigFloat`, `0` `setrounding`, `0` `CC-BY-NC-SA`, `0` Julia `using`/`import`; Pass 2 closed all `8/8` Pass-1 defects + `2/2` advisories with an embedded pure-Base Julia FIPS 180-4 `Sha256Ctx` passing `19/19` NIST vectors, four independently recomputed upstream SHA-256 pins, direct analytic $W=1$ evaluation at `q_cert`, exact $2^{N-1}$ angular enumeration, and a Pass-2 re-optimized `(5, 43)` retiming grid defeating external PR `#1053` while keeping `C_38a`/`C_86a`/`C_10a` raw cert JSONs `100%` immutable; tested across `100 / 100` hostile probe runs [`50` probes x E1/E2], `132 / 132` built-in negative controls [`66/66` Python + `66/66` Julia], `4/4` Clean-Room E3 PASS, `12/12` 3-way cross-OS bit-identical, max WSL RSS `1,327.7 MB <= 2 GB`):**
  1. **`WR-67` — `C_38a` LB (2D Square-Lattice SAW Connective Constant $\mu_{\mathbb{Z}^2}$ — 100% UNCONDITIONAL!):** Exact zero-float decoupled-horizon `H1` seam renewal subsolution on $G = 64$ grid (`2,047` partition masks, direct analytic $W=1$ at `q_cert` with `0` finite-degree transport, SHA-256-pinned MIT base/fresh tables, `min_slack = 744,891,985,398 > 0`, `TOTAL_MASS = 1.000026650869 > 1`, `17` built-in NCs) certifying **`C_38a >= 9007199254740992/3420487744140625 = 2^64/7005158900000000000 = 2.633308442683...`**, beating BOTH live `teorth` `main` `[Tir2026-38a]` (`+6.917e-7`) AND external open PR `#1040` (`2.633308226535349*`, `+2.161e-7`).  
     *Certificate:* `c38a_lb/c38a_lb_cert.json` (`4,130,592` B, SHA-256 `8fed3528e65897f4fdb60647a20e20a59f4452dd6d76412aa3f6c5b8e122b64c`).
  2. **`WR-68` — `C_4b` LB (Furstenberg–Sárközy Square-Difference Exponent — 100% UNCONDITIONAL!):** Exact rational multi-prime whitelisted Paley chain (`{3, 7, 11, 31, 59, 103}`) + Pass-2 cancellation-free re-optimized `(5, 43)` retimed grid (`4,913` verified distinct length-`(3,3)` words, `6,031,254` edges) + SHA-256-pinned `(19, 23)` 437-chord + original depth-32 binary prefix dictionary (`452` leaves, `66,435` directed 2-adic precedence edges, `18` built-in NCs, Apache-2.0 + public-domain basis) certifying **`C_4b >= 75807646554311/100000000000000 = 0.75807646554311`** (exact surplus `1991/2500000000000000`), beating BOTH live `teorth` `main` `[Tir2026-4b]` (`+6.10e-13`) AND external open PR `#1053` (`0.758076465542968*`, `+1.42e-13`).  
     *Certificate:* `c4b_lb/c4b_lb_cert.json` (`2,641,477` B, SHA-256 `d776dd82b400006d32ad759d3dbc6a81775b1bc73c16a46586299254d0b43b2f`).
  3. **`WR-69` — `C_86a` UB (Schur–Siegel–Smyth Trace Constant — 100% UNCONDITIONAL!):** Smith `[Smi24]` Prop. 5.15 / Thm. 1.5 certified via exact Rabin $\mathbb{F}_p[x]$ irreducibility (`27` polynomials), exact Gershgorin disjoint root disks (`223` roots), and 128-bit pure-integer outward-rounded interval verification of Layer B (`min_int_lo = 2.845e-7 > 0`) & Layer C (`3,797` active cells, `39,587` leaves, `max_depth = 12`, `min_f_lo = 8.8e-11 > 0`, `15` built-in NCs, MIT `[Son2026-86a-ub]` polynomial set + original `3,800`-knot exact `2^25` measure) certifying **`C_86a <= 214564422549623364744811784731/118842243771396368000731840512 = 1.805455835741...`**, beating live `teorth` `main` `[NW2026-86aC]` by `-5.950e-6` (`>8.3x` larger improvement on `1,620` fewer knots, `0` open PRs).  
     *Certificate:* `c86a_ub/c86a_ub_cert.json` (`115,003` B, SHA-256 `afb54f31d40be8dce77f6d4b51ea73749cabbda6afe69b2aceb1eb07228f421e`).
  4. **`WR-70` — `C_10a` LB (Real Grothendieck Constant $K_G^{\mathbb{R}}$ — 100% UNCONDITIONAL!):** Full-spectrum all-$r$ $\lambda=0$ Gaussian heat evolution + SHA-256-pinned 16-row `[HJM2026]`/`[Uyar2026]` Gram & `fibre_receipt` witnesses verified by exact rational $LDL^\top$ (`768` PD blocks), exact $2^{N-1}$ sign-enumeration angular cap costs, and `120`-panel exact rational Bernstein polynomial envelope on $[0, 1]$ (`16` built-in NCs, MIT + Apache-2.0 basis) certifying **`C_10a >= 10000000000/5639315367 = 1.77326489994117...`** (`b_max_hi = 0.563931536507359`), beating live `teorth` `main` `[Kaw2026-10a]` by `+7.386e-6` (`0` LB open PRs).  
     *Certificate:* `c10a_lb/c10a_lb_cert.json` (`388,617` B, SHA-256 `31d388fd2ba9d359cf3070f1a62f4b4cbc519810e550d36d1343380f7e30f3f2`).

### One-Command Verification for NEW Wave-18K Hunter Theta `WR-67` – `WR-70` (All 3 Independent Engines!)
```bash
cd wave18_hunter_theta_4wr_sound_verified
# Engine 1 (Zero-Float Pure-Stdlib Python under -O):
python3 -B -O c38a_lb/verify_c38a_lb_independent.py c38a_lb/c38a_lb_cert.json  # 2D SAW (17 built-in NCs)
python3 -B -O c4b_lb/verify_c4b_lb_independent.py   c4b_lb/c4b_lb_cert.json   # Furstenberg-Sarkozy (18 built-in NCs)
python3 -B -O c86a_ub/verify_c86a_ub_independent.py c86a_ub/c86a_ub_cert.json # Schur-Siegel-Smyth (15 built-in NCs)
python3 -B -O c10a_lb/verify_c10a_lb_independent.py c10a_lb/c10a_lb_cert.json # Real Grothendieck (16 built-in NCs)

# Engine 2 (Zero-Float Zero-BigFloat Pure-Base Zero-Import Julia 1.12.7 --startup-file=no):
julia --startup-file=no c38a_lb/verify_c38a_lb_engine2.jl c38a_lb/c38a_lb_cert.json
julia --startup-file=no c4b_lb/verify_c4b_lb_engine2.jl   c4b_lb/c4b_lb_cert.json
julia --startup-file=no c86a_ub/verify_c86a_ub_engine2.jl c86a_ub/c86a_ub_cert.json
julia --startup-file=no c10a_lb/verify_c10a_lb_engine2.jl c10a_lb/c10a_lb_cert.json

# Engine 3 (Portable Offline Clean-Room Referee #22 Verifiers under -O; c38a/c4b pure stdlib, c10a/c86a mpmath):
python3 -B -O referee22/cleanroom_e3_c38a.py
python3 -B -O referee22/cleanroom_e3_c4b.py
python3 -B -O referee22/cleanroom_e3_c10a.py
python3 -B -O referee22/cleanroom_e3_c86a.py
```

- **Wave-18J Hunter Eta (`WR-63` – `WR-66` — `4/4 SOUND_VERIFIED` Hostile Referee Suite #20 Pass 2, LIVE in GitHub `v1.8` `ad6de939`):** Cond. `[Wik2026b]` `C_68a` LB (`>= 5275503/10^7`, `+59x` gain), 100% unconditional `C_22a` UB (`<= 8568889/10^6`), 100% unconditional MIT `SK2026` `C_89a` UB (`<= 30138829/10^9`), and cond. ERH+`[PT2018]` `C_81a` UB (`<= 1038049/500000`).
- **Wave-18I Hunter Zeta (`WR-59` – `WR-62` — `4/4 SOUND_VERIFIED` Hostile Referee Suite #18 Pass 2, LIVE in GitHub `v1.7` `dcd78e74` & Zenodo `v1.7` `10.5281/zenodo.25316224`):** 100% unconditional `C_57c` UB (`< 65626791/10^8`, `150x` gain), cond. Gu/NW `C_57a` UB (`log k < -2769/250000000`), 100% exact-integer cond. Lu `C_4a` LB (`2D > 111485823021/50000000000`), and 100% unconditional `[Doc01b]` `C_82a` UB (`<= 2518616293/10^10`, completing BOTH sides of `C_82a`).
- **Wave-18H Hunter Epsilon (`WR-55` – `WR-58` — `4/4 SOUND_VERIFIED` Hostile Referee Suite #16 Pass 3, LIVE in GitHub `v1.6` `f884f13f`):** 100% unconditional `C_10b` UB (`<= 14048973759/10^10`, `7.6x` gain), 100% unconditional `C_13b` UB (`< 844082253048/10^12`), `C_98a` LB (`> 1568111390427/10^12`, cond. `[Pre2026a]`), and 100% unconditional `C_100a` UB (`<= 546523451501/10^12`, `4.92x` gain).
- **Wave-18G Hunter Delta (`WR-51` – `WR-54` — `4/4 SOUND_VERIFIED` Hostile Referee Suite #14 Pass 2, LIVE in GitHub `v1.5` `50c48e11`):** `C_96a` UB (`< 33839/100000`), `C_17a` UB (`< 3421997331/10^9 < 3.422`), `C_57b` LB (`>= 209/400`), and 100% unconditional `C_47a` LB (`> 17074484668471/10^13`, `5.3x` jump).
- **Wave-18F Hunter Alpha + `C_71a` (`WR-45` – `WR-50` — `6/6 SOUND_VERIFIED` Hostile Referee Suites #12 & #12B Pass 2, LIVE in Zenodo `v1.4` `10.5281/zenodo.25310143`):** `C_20c` UB, `C_75a` UB (`<= 3/2 - 5.073e-18`), 100% unconditional `C_53a` UB (`<= 463/142`), `C_12a` LB & UB (both sides), and 100% unconditional `C_71a` LB (`> 65218511676814/10^13`).
- **Wave-18 Breaker J (`+6` WRs — `SOUND_VERIFIED` Hostile Referee Suite #10B):** `C_103a` LB (`>= 1/5558`), `C_97a` UB (both sides), `C_30a` UB & LB (both sides), `C_15b` LB, `C_31a` UB.
- **Wave-17 Breaker I (`+4` untouched constants — `SOUND_VERIFIED` Hostile Referee Suite #9B):** `C_89d` LB, `C_49a` LB, `C_41b` UB, `C_45` UB.
- **Wave-15 Upgrade (`SOUND_VERIFIED` Referee Suite 8):** **`C_1a` LB >= `1403/1000 = 1.403`** (`113` 14D leaves).
- **Wave-15 Breaker H (`SOUND_VERIFIED` Referee Suite 7):** `C_21b` & `C_21c` 100 digits, `C_55a` 50 digits, `C_24a <= 6.83842`, `C_6a` 50 digits.
- **Wave-13 Breaker F + G (`SOUND_VERIFIED` Referee Suite 6):** `C_83a` 300 digits, `C_59a` UB 64 digits, `C_16a` 52 digits, `C_80a` 50 digits, `C_42a <= 0.6863607428`, `C_10c <= 1157/400`, `C_91a >= 5397/20000`.
- **Waves 9–12 (`21 / 21` `SOUND_VERIFIED`, Referee Suites 1–5):** `C_1a` UB (`N=2^{24}`), `C_1b` Erdős #36 LB & UB, `C_59a` LB, `C_82a` LB, `C_3b`, `C_3c`, `C_3a` LB, `C_70a` LB, `C_89c` UB, `C_93a` UB, `C_97a` Dual LB, `C_51a` LB, `C_89b` UB, `C_50a` LB (both regimes), `C_3e` LB, plus `AE-3` `C_2` (`4.64M`), 7 AlphaEvolve-2025 beats, Hexagons, Tammes, and Smale 7th.
