# Reviewer Instructions — `teorth/optimizationproblems` World Records (`50 / 50` Live Bounds Across `39` Constants + Upgraded `C_1a >= 1.403` — `100% SOUND_VERIFIED` Across `12` Independent Hostile Referee Suites / `14` Passes, `0` Retracted)

**Author:** Stylianos Iordanis (NTUA · ORCID `0000-0002-1217-5591`)  
**Version:** `v1.4` (`2026-12-16`)  
**Proprietary Solver Notice:** Zero proprietary solver source code is included. Every single world record is verified independently from its exact mathematical witness using standalone open-source zero-float verifier scripts (FLINT Arb, GNU GMP/MPFR, Python `fractions.Fraction`, `mpmath.iv`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-stdlib Julia `Int128`/`BigInt`/MPFR, and WolframScript 15.0 `Interval[]`/`Rational`). All hardened Python verifiers run cleanly under `python3 -O` (`0` reliance on `assert`).

## Complete `SOUND_VERIFIED` Record Highlights (Waves 9–18, Suites 1–12)
- **NEW Wave-18 Hunter Alpha + `C_71a` (`+6` WRs across `5` brand-new constants — `50 / 50` across `39` distinct constants, `11` held on BOTH sides! `6 / 6 SOUND_VERIFIED` by Hostile Referee Suites #12 & #12B; `0 / 40` competing open PRs on `teorth/optimizationproblems`; `0` floats, `0` `assert`s, `6 / 6` cross-OS WSL Linux + Julia Engine-2 + Engine-3 bit-identical PASS):**
  1. **`WR-45` — `C_20c` UB (Buser / Cheeger–Poincaré Transfer & Log-Concave KLS Constant):** Exact `K = 8` rational spectral-weighted Buser certificate (`w_0 > 0` plus `K = 8` exponential atoms `(s_k, c_k)` on `t >= a = 1/1250`) achieving `I(w) <= 281301274614922 / 10^14` (`I(w) in [2.81301274614914, 2.81301274614915]`), yielding:
     - **Universal Buser transfer (unconditional):** `C_buser = I(w)^2 / pi < 2.5188` (`[2.518799087767, 2.518799087768]`, beating `[Iqb2026r]` `< 2.5195`),
     - **Unconditional `[BK2026]` constant:** `C_20c < 7.9354` (`[7.935362448822, 7.935362448823]`, beating `[Iqb2026r]` `< 7.9365*`),
     - **Conditional `KLS14` constant (`C_P <= 13810833 / 10^6`):** `C_20c < 5.8981` (`[5.898026242880, 5.898026242881]`, beating `[Iqb2026r]` `< 5.8989*`).  
     *Certificate:* `c20c_ub/c20c_ub_cert.json` (SHA-256 `4f393e06cd73a2dd463efd8d87714763a5bc4bc811745b613ee99ef48bb079af`). *Scope disclosure:* Universal Buser & `[BK2026]` unconditional; `< 5.8981` conditional on `KLS14`.
  2. **`WR-46` — `C_75a` UB (Metric TSP Subtour-LP Integrality Gap / KKO–Song Constant — First Bound Breaking `3/2 - 5e-18`!):** Exact `52`-interval `12`-row Song Def. 4.2 hierarchy-invariant 2-row mixture schedule (`d_0 = 2e-8`) achieving **`C_75a <= 3/2 - 5.073e-18`** (exact 2-row mixture saving `5.0733879222e-18`; zero-mix single-row fallback saving `5.0632981645e-18`), beating live `teorth` `[Gu2026]` `3/2 - 4.90e-18*` (`4.9003740127e-18`).  
     *Certificate:* `c75a_ub/c75a_ub_cert.json` (SHA-256 `77b335e19eb9f5bf5bffe6760c470d3ee4d86a80bcd4879a0769080be6baf36c`). *Scope disclosure:* Conditional on KKO K1/K2 + Song `arXiv:2609.34600v1` Def. 4.2 & §4 (identical to `[Gu2026]`). Bundled Referee #12 hardened Engine-3 verifier `referee12/verify_ref12_c75a.py` additionally certifies exact `n = 3` Subcases 3.1/3.2 (`c_horiz = p*(1 - gamma*(1 + alpha)) > a` with margin `>= +5e-6 * a` across all `12` rows and `52` intervals).
  3. **`WR-47` — `C_53a` UB (Davenport Constant Ratio `(D(C_n^3) - 1) / (n - 1)` — 100% UNCONDITIONAL):** Exact rational proof of `eta(C_7^3) <= 95` (`A(7) = 31`, `c(7) = 19`) via exhaustive `1,764` rank-2 + `1,512` rank-3 quadric classification, `2,065` dual-LP origins (`27` `GL_3(F_7)` orbits, `30` branch-and-bound leaves), `41` elliptic cylinder base origins (`|R_MF| <= 24 <= 36`), Lemma F0 + `C_7` length-6 zero-sum-free uniqueness + Reserve-and-Absorb, and exact `239`-divisor sweep (`720720` + direct `2..10000`), certifying **`(D(C_n^3) - 1) / (n - 1) <= 463/142`** (`~3.26056338`, global bottleneck `n = 143`; `n = 77` drops to `13/4`, `n = 1001` drops to `1623/500`), beating live `teorth` `[Eri53a2026]` `62/19 ~ 3.263158*` (`n = 77`) by `-7/2698` globally!  
     *Certificate:* `c53a_ub/c53a_ub_cert.json` (SHA-256 `e5a243de98a170fe880c757d6ae8ad94c9b7843de014a31fe78ef962db98dfbb`). *Scope disclosure:* **100% unconditional exact finite rational proof (zero unrefereed dependencies).**
  4. **`WR-48` — `C_12a` LB (2D Beardwood–Halton–Hammersley TSP Constant $\beta_2$ Lower Bound):** Radial-stratified (`18` radial strata [`19` `r_edges` on `[0, 62/100]`] and `19` `v`-intervals [`20` `v_edges` on `[0, 9]`], `nr2=24, nsub=14, nr3=14, N_sec2=64, N_sec3=48`) exact outward-interval refinement over `[KC2026]` `B_5 >= 66562728386664149 / 10^17` + `[Gu2026]` §§1–2, 3.1 certifying **`C_12a > 665767 / 1000000 = 0.665767`** (exact `0.665767505785`, `12/12` digits identical across all 3 engines; added surplus `+0.000140221918`, Class 2 `0.000160477493`, Class 3 `0.000119966343`), beating live `teorth` `[Gu2026]` `> 0.66575*` (`0.6657529784`).  
     *Certificate:* `c12a_lb/c12a_lb_cert.json` (SHA-256 `64c6c94d451a25014a61a24a063c970011787e1e41eef2ee341c94c1df10ab5b`). *Scope disclosure:* Conditional on `[KC2026]` `B_5` + `[Gu2026]` §§1–2, 3.1.
  5. **`WR-49` — `C_12a` UB (2D Beardwood–Halton–Hammersley TSP Constant $\beta_2$ Upper Bound — BOTH Sides of $\beta_2$ Held!):** Clipped-domain short-overlap-independent construction over `[Du2026-12a]` `g_* = 2085559 / 2500000` + `[Gu2026]` §§6.2–6.3 certifying **`C_12a < 8342192 / 10000000 = 0.8342192`** (exact `0.834219182548`, `12/12` digits identical across all 3 engines; saving `0.000004417451`, `p_lo = 0.004204062777`, `p_ub = 0.006800393724`, `K0_hi = 0.363499377756`), beating live `teorth` `[Gu2026]` `< 0.83422*` (`0.8342199225`).  
     *Certificate:* `c12a_ub/c12a_ub_cert.json` (SHA-256 `022fdbc47f087a1907c174a1b179fe092d76caf8b74acd4ef0621d663c4564a5`). *Scope disclosure:* Conditional on `[Du2026-12a]` `g_*` + `[Gu2026]` §§6.2–6.3. Bundled Referee #12 hardened Engine-3 verifier `referee12/verify_ref12_c12a_ub.py` incorporates the strict `a_max_dn` fix in `h_min_hi_strict`, confirming `12/12` identical digits with Julia Engine 2 and Python Engine 1.
  6. **`WR-50` — `C_71a` LB (Fourier Entropy–Influence Constant — 100% UNCONDITIONAL):** Explicit iterated monotone Boolean composition on the `9`-variable monotone `AG(2,3)` core `L` (`247` ones, `247` minus-ones, `9` isolated gap edges) with basic spine `j = 16, 17`, asymmetric 6-signal inner gate `B(4U, 2V)`, `7`-level merging tower `[7,7,7,7,8,8,7]`, exact `2^15`-state Walsh–Hadamard seed `G_0` (`mean = 7/16384`, `I(G_0) = 16457/16384`, Parseval exact `1`), and `160`-subinterval outward Taylor-model certification of `phi < 0` (`max_phi_hi in [-0.000000693030, -0.000000693029]`, `max_lam_hi in [0.999994776149, 0.999994776150]`, `min_delta_lo in [0.000000487739, 0.000000487740]`, `min_psiZ_lo in [0.000000392576, 0.000000392577]`, exact Eq. (4) LHS `1/sqrt(m) in [0.031872219716, 0.031872219717] < 4/125`), proving **`C_71a > 65218511676814 / 10^13 = 32609255838407 / 5000000000000 = 6.5218511676814`**, strictly beating live `teorth` `[Kaw2026-71a]` `6521851167681 / 10^12` (`6.521851167681`) by `+4 / 10^13`!  
     *Certificate:* `c71a_lb/c71a_lb_cert.json` (SHA-256 `df37ffeb7f828447eee65bb687a87a986cdccf4fb9163fee3b36d27e1ff2c3ec`). *Scope disclosure:* **100% unconditional finite explicit Boolean construction (full FEI conjecture `C_71 < infinity` remains strictly open).** Hostile Referee #12B Pass 2 certified `SOUND_VERIFIED` (`13/13` built-in + `7/7` independent probes rejected across Python regular, Python `-O`, and Julia `1.11.9` MPFR; bit-identical WSL Linux `python3 -O` replay).

### One-Command Verification for NEW Wave-18 `WR-45` – `WR-50` (All 3 Independent Engines!)
```bash
cd wave18_hunter_alpha_and_c71a_6wr_sound_verified
# Engine 1 (Zero-Float Python stdlib under -O):
python3 -O c20c_ub/verify_c20c_ub_independent.py
python3 -O c75a_ub/verify_c75a_ub_independent.py
python3 -O c53a_ub/verify_c53a_ub_independent.py
python3 -O c12a_lb/verify_c12a_lb_independent.py
python3 -O c12a_ub/verify_c12a_ub_independent.py
python3 -O c71a_lb/verify_c71a_lb_independent.py   # ~6 min full 160-interval + 13-control replay

# Engine 2 (Zero-Float Pure-Stdlib Julia):
julia c20c_ub/verify_c20c_ub_engine2.jl
julia c75a_ub/verify_c75a_ub_engine2.jl
julia c53a_ub/verify_c53a_ub_engine2.jl
julia c12a_lb/verify_c12a_lb_engine2.jl
julia c12a_ub/verify_c12a_ub_engine2.jl
julia c71a_lb/verify_c71a_lb_engine2.jl

# Engine 3 (Clean-Room Hardened Referee #12 & #12B Verifiers under -O):
python3 -O referee12/verify_ref12_c20c.py
python3 -O referee12/verify_ref12_c75a.py          # checks exact n=3 Subcases 3.1/3.2 (optional argv[2]: Song .tex)
python3 -O referee12/verify_ref12_c53a.py
python3 -O referee12/verify_ref12_c12a_lb.py
python3 -O referee12/verify_ref12_c12a_ub.py       # includes strict a_max_dn fix
python3 -O referee12b/verify_ref12b_c71a.py        # independent 192/224-bit outward interval verifier
```

- **Wave-18 Breaker J (`+6` WRs — `SOUND_VERIFIED` Hostile Referee Suite #10B, `42/42` NCs rejected):** `C_103a` LB (`>= 1/5558`, lattice-transfer scope disclosed), `C_97a` UB (`< 851051119654438985519329/10^24`, both sides held), `C_30a` UB (`< 40384/3125`) & LB (`>= 26817/2500`, both sides held), `C_15b` LB (`> 233262811691165649905762705511/(5*10^29)`, cond. `[OAI2026]` Lemma 12.1), `C_31a` UB (`< 82196291938169199/10^17`, cond. `[Tom2026]`/`[Gu2026]`).
- **Wave-17 Breaker I (`+4` untouched constants — `SOUND_VERIFIED` Hostile Referee Suite #9B, `45/45` NCs rejected):** `C_89d` LB (`2.7976x` jump), `C_49a` LB (`+635,910` sets), `C_41b` UB (`<= 17263/10000`), `C_45` UB (`<= 0.489214894667420`).
- **Wave-15 Upgrade (`SOUND_VERIFIED` Referee Suite 8):** **`C_1a` LB >= `1403/1000 = 1.403`** (`113` 14D leaves, `11/11` NCs rejected under `python3 -O`).
- **Wave-15 Breaker H (`SOUND_VERIFIED` Referee Suite 7, `60/60` NCs rejected):** `C_21b` & `C_21c` **100 exact digits**, `C_55a` **50 digits**, Sharp Komlós `C_24a <= 6.83842`, `C_6a` **50 digits**.
- **Wave-13 Breaker F + G (`SOUND_VERIFIED` Referee Suite 6):** `C_83a` **300 exact digits**, `C_59a` UB **64 digits**, `C_16a` **52 digits**, `C_80a` **50 digits**, `C_42a <= 0.6863607428`, `C_10c <= 1157/400`, `C_91a >= 5397/20000`.
- **Waves 9–12 (`21 / 21` `SOUND_VERIFIED`, Referee Suites 1–5):** `C_1a` UB (`N=2^{24}`), `C_1b` Erdős #36 LB & UB, `C_59a` LB, `C_82a` LB, `C_3b` (+146 d), `C_3c` (+71 d), `C_3a` LB, `C_70a` LB, `C_89c` UB, `C_93a` UB, `C_97a` Dual LB, `C_51a` LB, `C_89b` UB, `C_50a` LB (both regimes), `C_3e` LB, plus `AE-3` `C_2` (`4.64M`), 7 AlphaEvolve-2025 beats, Hexagons, Tammes, and Smale 7th.
