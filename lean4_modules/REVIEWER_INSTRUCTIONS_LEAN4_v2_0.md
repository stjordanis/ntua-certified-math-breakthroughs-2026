# Reviewer Instructions — 194 Kernel-Verified Lean 4.33.1 Modules (`133,825` Lines) + All 45/45 LIVE CI-Green `lefttosolve` PRs

- **Toolchain:** `leanprover/lean4:v4.33.1` with Mathlib `v4.33.1`.
- **Verified Scope:** **`194` standalone `.lean` modules** (**`133,825` lines** · **`4,252` proved declarations** · **`1,626` `#print axioms`** [`1,540` inline + `86` external Wave-13 Swarm Beta; plus all `40/40` Batch 3–10 `main` theorems externally verified strictly inside `{propext, Classical.choice, Quot.sound}`] · **`0` `sorry` · `0` `admit` · `0` `native_decide` · `0` custom axioms**).
- **NEW `v2.0` Highlights (`+5` Batch-10 standalone modules `#190`–`#194` [`+4,201` L, `+149` decls] + ALL `45 / 45` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs [`#304537`..`#309137`, `Open (45) / Closed (0)`, `0` duplicates, `0` failures] + Queued PR #6):**
  - **Batch-10 Standalone Mirrors (`21_wave18_lefttosolve_batch10/`, `+4,201` lines, `+149` proved declarations, `0` warnings, `-D maxHeartbeats=200000`, `0` `sorry`/`admit`/`native_decide`):**
    1. **`#190`** `OeisA326408SquareMazeMinesweeperReduction.lean` (`772` L, `35,486` B, `25` decls, SHA-256 `da7f6c80...`) — OEIS A326408 Square Maze Minesweeper (shell bijection, checkerboard parity, a(n)<=4 for n>=10, ray equivalence & Bateman-Horn local admissibility): proves `maze_inj`, `maze_mod_two`, `a_le_four_of_ge_ten`, `ray_mines_eq_four_iff`, `ray_locally_admissible`, `certified_witnesses`, reducing `OMA.S_oeis_a326408.main` to `OMA.R_oeis_a326408_R1` (live CI-GREEN PR `#309111`, `oeis-a326408.R1.lean`, commit `83a51a70cacf`, GitHub Actions run `50157584717`).
    2. **`#191`** `OeisA322906ThreeFibonacciPisanoZerosReduction.lean` (`1,247` L, `55,459` B, `47` decls, SHA-256 `12baa211...`) — OEIS A322906 3-Fibonacci Pisano period zeros (Cassini identity, divisibility lattice, unconditional a(p^e)=a(p), Binet C2 obstruction): proves `fib3_cassini_int`, `dvd_fib3_iff_z_dvd`, `a_prime_pow_eq_a_prime`, `a_ne_two_of_C2`, `certified_small_primes`, reducing `OMA.S_oeis_a322906.main` to `OMA.R_oeis_a322906_R1` (live CI-GREEN PR `#309116`, `oeis-a322906.R1.lean`, commit `7feb8144b718`, GitHub Actions run `50155253002`).
    3. **`#192`** `OeisA079404DoubleHarmonicTwoAdicReduction.lean` (`1,365` L, `66,034` B, `34` decls, SHA-256 `8e6ef3a3...`) — OEIS A079404 double harmonic 2-adic denominator valuations (Newton identity, dyadic 2-adic units, 75% unconditional block elimination): proves `two_mul_S_eq`, `den_val_S_eq`, `lower_half_exact_val`, `top_quarter_exact_val`, `consecutive_pair_separation`, `certified_a2_a3_a4`, reducing `OMA.S_oeis_a079404.main` to `OMA.R_oeis_a079404_R1` (live CI-GREEN PR `#309123`, `oeis-a079404.R1.lean`, commit `45dc2e058089`, GitHub Actions run `50155581197`).
    4. **`#193`** `OeisA321136Base14PersistenceReduction.lean` (`428` L, `18,721` B, `22` decls, SHA-256 `cd568673...`) — OEIS A321136 base-14 multiplicative persistence 12 (persistence-2 infinitude sharpness, 13-smoothness & 2-vs-7 obstruction, 12-step first-term orbit): proves `dp_injOn_isReduced`, `pers_two_reduced_infinite`, `dp_thirteen_smooth`, `finite_reduced_of_pers_ge_three`, `certified_first_term_pers12`, reducing `OMA.S_oeis_a321136.main` to `OMA.R_oeis_a321136_R1` (live CI-GREEN PR `#309129`, `oeis-a321136.R1.lean`, commit `77e9208fdc74`, GitHub Actions run `50155591863`).
    5. **`#194`** `OeisA369055BilinearPrimeFormReduction.lean` (`389` L, `18,732` B, `21` decls, SHA-256 `16d9c12e...`) — OEIS A369055 Karttunen bilinear prime form 12m-1 = pq+pr+qr (shifted factorization, mod-8 monochromatic & mod-12 dichotomies, 7 infinite families): proves `shifted_factorization_iff`, `mod8_monochromatic_dichotomy`, `mod12_sum_dvd_forces_even`, `isRep_of_monochromatic_divisors`, `certified_small_witnesses`, reducing `OMA.S_oeis_a369055.main` to `OMA.R_oeis_a369055_R1` (live CI-GREEN PR `#309137`, `oeis-a369055.R1.lean`, commit `2a0f7deed6f1`, GitHub Actions run `50157860078`).
  - **ALL `45 / 45` LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs (`Open (45) / Closed (0)`, `0` duplicates) + Queued PR #6 (bundled bit-identically under `lefttosolve_submissions/` with `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `"`, `0` `set_option maxHeartbeats`):**
    1. PR `#304537` *(Batch 1)* — `reductions/oeis-a362006.R1.lean` (`151` L, `7,898` B, SHA-256 `26044b06...`) — CI `check` `success`
    2. PR `#305030` *(Batch 2)* — `reductions/oeis-a347009.R1.lean` (`621` L, `29,972` B, SHA-256 `f3cf6968...`) — CI `check` `success`
    3. PR `#305035` *(Batch 2)* — `reductions/oeis-a351261.R1.lean` (`161` L, `7,453` B, SHA-256 `787a8b53...`) — CI `check` `success`
    4. PR `#305040` *(Batch 2)* — `reductions/oeis-a319116.R1.lean` (`125` L, `5,576` B, SHA-256 `95ab756f...`) — CI `check` `success`
    5. PR `#305048` *(Batch 2)* — `reductions/oeis-a383047.R1.lean` (`218` L, `9,216` B, SHA-256 `9f0cae4a...`) — CI `check` `success`
    6. PR `#305765` *(Batch 3)* — `reductions/oeis-a379446.R1.lean` (`199` L, `8,345` B, SHA-256 `82df6549...`) — CI `check` `success`
    7. PR `#305767` *(Batch 3)* — `reductions/oeis-a241605.R1.lean` (`279` L, `13,465` B, SHA-256 `cc62b095...`) — CI `check` `success`
    8. PR `#305770` *(Batch 3)* — `reductions/oeis-a341685.R1.lean` (`369` L, `16,783` B, SHA-256 `3856bc75...`) — CI `check` `success`
    9. PR `#305775` *(Batch 3)* — `reductions/oeis-a262136.R1.lean` (`604` L, `31,172` B, SHA-256 `f9e142e8...`) — CI `check` `success`
    10. PR `#305780` *(Batch 3)* — `reductions/oeis-a246055.R1.lean` (`557` L, `26,861` B, SHA-256 `628f515d...`) — CI `check` `success`
    11. PR `#306399` *(Batch 4)* — `reductions/oeis-a386482.R1.lean` (`443` L, `17,651` B, SHA-256 `8d2134b5...`) — CI `check` `success`
    12. PR `#306403` *(Batch 4)* — `reductions/oeis-a396908.R1.lean` (`600` L, `27,725` B, SHA-256 `3f5be7b1...`) — CI `check` `success`
    13. PR `#306416` *(Batch 4)* — `reductions/oeis-a376971.R1.lean` (`760` L, `33,556` B, SHA-256 `91ddb0d4...`) — CI `check` `success`
    14. PR `#306421` *(Batch 4)* — `reductions/arxiv-2002.03617.R1.lean` (`507` L, `26,377` B, SHA-256 `e07ae8bc...`) — CI `check` `success`
    15. PR `#306423` *(Batch 4)* — `reductions/arxiv-1906.09614.R1.lean` (`378` L, `17,192` B, SHA-256 `6dd12e81...`) — CI `check` `success`
    16. PR `#306835` *(Batch 5)* — `reductions/oeis-a371473.R1.lean` (`343` L, `15,624` B, SHA-256 `b0dd4a74...`) — CI `check` `success`
    17. PR `#306841` *(Batch 5)* — `reductions/arxiv-1805.09362.R1.lean` (`597` L, `30,116` B, SHA-256 `0905e838...`) — CI `check` `success`
    18. PR `#306846` *(Batch 5)* — `reductions/oeis-a286657.R1.lean` (`298` L, `13,398` B, SHA-256 `f9bef42f...`) — CI `check` `success`
    19. PR `#306850` *(Batch 5)* — `reductions/arxiv-2007.00438.R1.lean` (`633` L, `32,950` B, SHA-256 `281359cf...`) — CI `check` `success`
    20. PR `#306856` *(Batch 5, commit `7a5983e59b`)* — `reductions/arxiv-2103.05659.R1.lean` (`865` L, `46,097` B, SHA-256 `405769a7...`) — CI `check` `success`
    21. PR `#307418` *(Batch 6)* — `reductions/oeis-a398129.R1.lean` (`346` L, `14,716` B, SHA-256 `2b4daf5f...`) — CI `check` `success`
    22. PR `#307423` *(Batch 6)* — `reductions/arxiv-2008.05916.R1.lean` (`493` L, `24,125` B, SHA-256 `76128171...`) — CI `check` `success`
    23. PR `#307430` *(Batch 6)* — `reductions/oeis-a224416.R1.lean` (`1,348` L, `64,878` B, SHA-256 `fb29274e...`) — CI `check` `success`
    24. PR `#307437` *(Batch 6)* — `reductions/arxiv-2308.04204.R1.lean` (`585` L, `30,536` B, SHA-256 `4113c67a...`) — CI `check` `success`
    25. PR `#307444` *(Batch 6)* — `reductions/arxiv-2412.01811.R1.lean` (`792` L, `41,335` B, SHA-256 `fd62165b...`) — CI `check` `success`
    26. PR `#307739` *(Batch 7)* — `reductions/oeis-a396889.R1.lean` (`280` L, `12,578` B, SHA-256 `c8d11dc6...`) — CI `check` `success`
    27. PR `#307742` *(Batch 7)* — `reductions/oeis-a394416.R1.lean` (`444` L, `17,745` B, SHA-256 `5f1afe43...`) — CI `check` `success`
    28. PR `#307743` *(Batch 7)* — `reductions/oeis-a143106.R1.lean` (`880` L, `40,266` B, SHA-256 `91b70b26...`) — CI `check` `success`
    29. PR `#307746` *(Batch 7)* — `reductions/arxiv-2606.03176.R1.lean` (`696` L, `34,455` B, SHA-256 `0cbdb34a...`) — CI `check` `success`
    30. PR `#307747` *(Batch 7)* — `reductions/arxiv-1901.09443.R1.lean` (`1,793` L, `94,070` B, SHA-256 `86baf8cf...`) — CI `check` `success`
    31. PR `#308185` *(Batch 8)* — `reductions/oeis-a377335.R1.lean` (`1,665` L, `72,486` B, SHA-256 `075e5160...`) — CI `check` `success`
    32. PR `#308194` *(Batch 8)* — `reductions/oeis-a393217.R1.lean` (`242` L, `11,814` B, SHA-256 `2e80f6cc...`) — CI `check` `success`
    33. PR `#308204` *(Batch 8)* — `reductions/oeis-a396869.R1.lean` (`856` L, `39,005` B, SHA-256 `95ee9da8...`) — CI `check` `success`
    34. PR `#308209` *(Batch 8)* — `reductions/arxiv-2507.16984.R1.lean` (`663` L, `33,775` B, SHA-256 `371dc922...`) — CI `check` `success`
    35. PR `#308215` *(Batch 8)* — `reductions/arxiv-2512.17524.R1.lean` (`522` L, `25,353` B, SHA-256 `8335b8b2...`) — CI `check` `success`
    36. PR `#308448` *(Batch 9)* — `reductions/oeis-a265196.R1.lean` (`630` L, `26,247` B, SHA-256 `e559b7c2...`) — CI `check` `success`
    37. PR `#308462` *(Batch 9)* — `reductions/oeis-a398130.R1.lean` (`457` L, `20,541` B, SHA-256 `0c3587cd...`) — CI `check` `success`
    38. PR `#308470` *(Batch 9)* — `reductions/oeis-a109411.R1.lean` (`373` L, `16,713` B, SHA-256 `4e9e838f...`) — CI `check` `success`
    39. PR `#308475` *(Batch 9)* — `reductions/oeis-a370502.R1.lean` (`384` L, `15,655` B, SHA-256 `7432f03c...`) — CI `check` `success`
    40. PR `#308476` *(Batch 9)* — `reductions/oeis-a278341.R1.lean` (`611` L, `23,671` B, SHA-256 `599f5669...`) — CI `check` `success`
    41. PR `#309111` *(NEW `v2.0` Batch 10, CI run `50157584717`)* — `reductions/oeis-a326408.R1.lean` (`728` L, `33,388` B, SHA-256 `f25b1a0e...`) — CI `check` `success`
    42. PR `#309116` *(NEW `v2.0` Batch 10, CI run `50155253002`)* — `reductions/oeis-a322906.R1.lean` (`1,185` L, `52,712` B, SHA-256 `a75880e9...`) — CI `check` `success`
    43. PR `#309123` *(NEW `v2.0` Batch 10, CI run `50155581197`)* — `reductions/oeis-a079404.R1.lean` (`1,333` L, `64,678` B, SHA-256 `6ea4f059...`) — CI `check` `success`
    44. PR `#309129` *(NEW `v2.0` Batch 10, CI run `50155591863`)* — `reductions/oeis-a321136.R1.lean` (`392` L, `17,089` B, SHA-256 `44b094fe...`) — CI `check` `success`
    45. PR `#309137` *(NEW `v2.0` Batch 10, CI run `50157860078`)* — `reductions/oeis-a369055.R1.lean` (`365` L, `17,801` B, SHA-256 `e0fdc593...`) — CI `check` `success`
    46. Queued PR #6 (`2261c2e5`) — `proofs/oeis-a362006.R1.H1.lean` (`288` L, `13,847` B, SHA-256 `9e8c3dda...`) — ready the instant `#304537` merges!
- **Prior `v1.9` Highlights (`18_wave18_lefttosolve_batch7/`, `19_wave18_lefttosolve_batch8/`, `20_wave18_lefttosolve_batch9/`, `#175–#189`, `+11,375` L, `+440` decls):** Batch 7 (`A396889`, `A394416`, `A143106`, `2606.03176`, `1901.09443`), Batch 8 (`2512.17524`, `2507.16984`, `A396869`, `A377335`, `A393217`), and Batch 9 (`A265196`, `A278341`, `A398130`, `A109411`, `A370502`).
- **Prior `v1.8` Highlights (`15_wave18_lefttosolve_batch4/`, `16_wave18_lefttosolve_batch5/`, `17_wave18_lefttosolve_batch6/`, `#160–#174`, `+10,101` L, `+344` decls):** Batch 4 (`A386482`, `A396908`, `A376971`, `2002.03617`, `1906.09614`), Batch 5 (`A371473`, `1805.09362`, `A286657`, `2007.00438`, `2103.05659`), and Batch 6 (`A398129`, `2008.05916`, `A224416`, `2308.04204`, `2412.01811`).
- **Prior `v1.7` Highlights (`14_wave18_lefttosolve_batch3/`, `#155–#159`, `+2,074` L, `+79` decls):** `OeisA379446BinaryPopcountReduction.lean`, `OeisA241605FibonacciQNRReduction.lean`, `OeisA341685PadicFactorialReduction.lean`, `OeisA262136AlternatingHarmonicReduction.lean`, and `OeisA246055MeanMedianReduction.lean`.
- **Prior `v1.6` Highlight (`#154`, `13_wave18_lefttosolve_batch2/OeisA362006R1H1Proof.lean`):** `395` L, `22` decls, `1` `#print axioms`, SHA-256 `ba92154e...`, complete kernel-checked proof of all `100` finite cases $1 \le n \le 100$ of `OMA.R_oeis_a362006_R1.H1` up to $e^{100}$ via 180-bit integer interval arithmetic.
- **Prior `v1.5` Highlights (`12_wave18_lefttosolve_7modules/`, `#147–#153`, `1,350` L, `75` decls, `13` `#print axioms`):** `Mo103196BinaryPolyWeightDrop.lean`, `Mo238012SL2F2TripleSum.lean`, `Mo112419TotientLambertSeries.lean`, `OeisA362006TaylorFloorReduction.lean`, `OeisA398229GF2ContinuantAlgebra.lean`, `OeisA397445KrawtchoukPermanentVanishing.lean`, and `Arxiv260705739TanArctanSumAlgebra.lean` (`14.69%` positive density of $\mathbb{N}$).
- **Prior `v1.4` Highlights (`#136–#146`, `+5,597` lines, `+198` proved declarations, `158 / 158` `#print axioms` standard only):** Wave-18F OpenCode Go (`10_wave18f_opencode_open_conjectures/`, `#136–#140`) & Hunter Beta Macaulay2 `1.22` + WolframScript `15.0` → Lean `4.33.1` (`11_wave18_hunter_beta_m2_wolfram_nullstellensatz_sos/`, `#141–#146`).
- **Verification Command:** Inside any Lean 4.33.1 + Mathlib `v4.33.1` Lake project matching included `lean-toolchain` and `lakefile.toml`, run:
```bash
lake env lean path/to/Module.lean
```
