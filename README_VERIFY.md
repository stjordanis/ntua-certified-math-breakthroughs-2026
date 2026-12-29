# Quickstart Verification Guide — GitHub Repository (`v2.44` — `50 / 50` Consecutive First-Pass CI-Green · `403` Lean Files & `557,532` Rust `nanoda_bin` Decls! Dual-Kernel Tier-2 Advances on Happy Bases & Composite Wieferich Pseudoprimes, December 29, 2026)

> **:warning: PRIMARY-SOURCE ATTRIBUTION.** The mathematical proof of Brualdi's 1985 cohesiveness conjecture for `C_n = J_n − I_n + E_00`, all `n ≥ 4` — the `v2.27` flagship verified below — is due to **Jon McBee**, *Permanent minimization on Brualdi's family of faces*, Hexagon preprint, **11 December 2026**, DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867). What this archive holds is an independent end-to-end pure-kernel Lean `4.33.1` **formalization** of that result — a formalization, not a discovery. As McBee records, **Minc's Problem 14 in general remains OPEN**; nothing here closes it.

> **:warning: `v2.28` RESEARCH NOTES CARRY `0` LEAN 4 CLAIMS.** The two new [`research_notes/`](research_notes/) packages (OEIS A111035 / Luca–Marques Question 1.20, and three Wave-50 open-conjecture findings) contain **no** `.lean` files, no reductions and no upstream submissions, and every upstream statement they touch still carries `sorry`. **Question 1.20 remains strictly OPEN.** Verify both facts directly with step 2 below.

> **:white_check_mark: `v2.44` HISTORIC `50 / 50` CONSECUTIVE FIRST-PASS CI-GREEN RELEASE (`403` LEAN FILES & `557,532` RUST `nanoda_bin` DECLARATIONS)! 100% 6-CHANNEL R65+-CLEAN DUAL-KERNEL TIER-2 ADVANCES ON HAPPY BASES (`#282`) & COMPOSITE WIEFERICH PSEUDOPRIMES (`#283`).** Two new standalone modules — [`57_wave72_wikipedia_happy_base/HappyBaseObstructions.lean`](lean4_modules/57_wave72_wikipedia_happy_base/HappyBaseObstructions.lean) (`859` L, `42` proved decls [`26` public `theorem`s + `16` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 21575 declarations with no typechecker errors`**, `405.09` MiB RSS) + zero-float [`verify_happy_base.py`](lean4_modules/57_wave72_wikipedia_happy_base/verify_happy_base.py), and [`58_wave72_wikipedia_wieferich_pseudoprime/WieferichPseudoprimeObstructions.lean`](lean4_modules/58_wave72_wikipedia_wieferich_pseudoprime/WieferichPseudoprimeObstructions.lean) (`906` L, `46` proved decls [`26` public `theorem`s + `20` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 11193 declarations with no typechecker errors`**, `244.95` MiB RSS) + zero-float [`verify_wieferich_pseudoprime.py`](lean4_modules/58_wave72_wikipedia_wieferich_pseudoprime/verify_wieferich_pseudoprime.py). **Strict `MATH-INV-01` Honesty:** Both general `HappyBase.happy_bases` (crediting El-Sedy–Siksek 2000, Grundman–Teeple 2001, Wikipedia, and upstream test lemmas) and general `WieferichPseudoprime.exists_composite_wieferich_pseudoprime` (crediting Wieferich 1909, Meissner 1913, Beeger 1922, Crandall–Dilcher–Pomerance 1997, Ordowski 2016 / OEIS A001220, Wikipedia, and upstream test lemmas) remain **STRICTLY OPEN** (`283` standalone [`211,628` L] + `120` PR = **`403` `.lean` files / `374,693` L**; cumulative Rust `nanoda_bin` total **`524,764 → 557,532`** with `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.43` HISTORIC `401` LEAN FILES & `524,764` RUST `nanoda_bin` DECLARATIONS MILESTONE! 100% 6-CHANNEL R65+-CLEAN DUAL-KERNEL TIER-2 ADVANCES ON FALLAT–XING SYMMETRIC MATRIX SPREAD (`#280`) & LIH–WANG PERMANENT CONVEXITY (`#281`).** Two new standalone modules — [`55_wave72_arxiv2510_symmetric_spread/SymmetricSpreadConjecture.lean`](lean4_modules/55_wave72_arxiv2510_symmetric_spread/SymmetricSpreadConjecture.lean) (`1,449` L, `42` proved decls [`31` public `theorem`s + `11` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 36094 declarations with no errors`**, `268.80` MiB RSS) + zero-float [`verify_symmetric_spread.py`](lean4_modules/55_wave72_arxiv2510_symmetric_spread/verify_symmetric_spread.py), and [`56_wave72_lihwang_permanent_convexity/LihWangPermanentConvexity.lean`](lean4_modules/56_wave72_lihwang_permanent_convexity/LihWangPermanentConvexity.lean) (`1,033` L, `29` proved decls [`25` public `theorem`s + `4` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 20318 declarations with no errors`**, `133.05` MiB RSS) + zero-float [`verify_lihwang_permanent.py`](lean4_modules/56_wave72_lihwang_permanent_convexity/verify_lihwang_permanent.py). **Strict `MATH-INV-01` Honesty & `R73-N1` Attribution:** Both general `Arxiv.«2510.15919».fallat_xing` (crediting Fallat–Xing 2012, Calkin et al. `arXiv:2510.15919` §8, Mirsky 1956, and upstream `fallat_xing.variants.order_two` [`n = 2`]) and general `LihWang.permanent_convexity` for `n ≥ 4` (crediting Lih–Wang 1982, Udayan–Somasundaram 2024, OPNLA MI-17, van der Waerden 1926) remain **STRICTLY OPEN** (`281` standalone [`209,863` L] + `120` PR = **`401` `.lean` files / `372,928` L**; cumulative Rust `nanoda_bin` total **`468,352 → 524,764`** with `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.42` 100% 6-CHANNEL R65+-CLEAN DUAL-KERNEL TIER-2 ADVANCES ON OEIS A000110 BELL-NUMBER PERFECT-POWER OBSTRUCTIONS (`#278`) & OEIS A000142 TRIANGULAR FACTORIALS (`#279`) — `207,381` STANDALONE LEAN LINES & `468,352` CUMULATIVE RUST `nanoda_bin` DECLARATIONS.** Two new standalone modules — [`53_wave72_oeis110_bell_perfect_power/BellPerfectPowerObstructions.lean`](lean4_modules/53_wave72_oeis110_bell_perfect_power/BellPerfectPowerObstructions.lean) (`949` L, `61` proved decls [`19` public `theorem`s + `42` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 6594 declarations with no typechecker errors`**, `292.58` MiB RSS) + zero-float [`verify_bell_perfect_power.py`](lean4_modules/53_wave72_oeis110_bell_perfect_power/verify_bell_perfect_power.py), and [`54_wave72_oeis142_triangular_factorials/TriangularFactorialsObstructions.lean`](lean4_modules/54_wave72_oeis142_triangular_factorials/TriangularFactorialsObstructions.lean) (`717` L, `40` proved decls [`15` public `theorem`s + `25` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 36910 declarations with no typechecker errors`**, `310.24` MiB RSS) + zero-float [`verify_triangular_factorials.py`](lean4_modules/54_wave72_oeis142_triangular_factorials/verify_triangular_factorials.py). **Strict `MATH-INV-01` Honesty:** Both general `OeisA110.bell_not_perfect_power` (`OEIS/110.lean`, `0` third-party Lean 4 formalizations worldwide, crediting Touchard 1933, Hall 1934, Williams 1945, Lunnon–Pleasants–Stephens 1979) and general `OeisA142.triangular_factorials` (`OEIS/142.lean`, `0` third-party Lean 4 formalizations worldwide, crediting Tomaszewski 2005, Brocard 1876, Ramanujan 1913, Berndt–Galway 2000) remain **STRICTLY OPEN** for arbitrary `n : ℕ` (`279` standalone [`207,381` L] + `120` PR = `399` `.lean` files / `370,446` L; cumulative Rust `nanoda_bin` total `424,848 → 468,352` with `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.41` 100% 6-CHANNEL R65+-CLEAN DUAL-KERNEL TIER-2 ADVANCES ON KOUROVKA PROBLEM 20.12 UNIQUE $n$-PRODUCT GROUPS (`#276`) & KOUROVKA PROBLEM 21.114 WEAKLY AB-MAXIMAL GROUPS (`#277`) — `205,715` STANDALONE LEAN LINES & `424,848` CUMULATIVE RUST `nanoda_bin` DECLARATIONS (CROSSING `400,000+`!).** Two new standalone modules — [`51_wave72_kourovka20_12_unique_n_product/UniqueNProductGroups.lean`](lean4_modules/51_wave72_kourovka20_12_unique_n_product/UniqueNProductGroups.lean) (`1,254` L, `38` proved decls [`25` public `theorem`s + `13` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 8195 declarations with no errors`**, `42.09` MiB RSS) + zero-float [`verify_unique_n_product_groups.py`](lean4_modules/51_wave72_kourovka20_12_unique_n_product/verify_unique_n_product_groups.py), and [`52_wave72_kourovka21_114_weakly_ab_maximal/WeaklyAbMaximalGroups.lean`](lean4_modules/52_wave72_kourovka21_114_weakly_ab_maximal/WeaklyAbMaximalGroups.lean) (`1,440` L, `34` proved decls [`22` public `theorem`s + `12` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 18852 declarations with no errors`**, `105.89` MiB RSS) + zero-float [`verify_weakly_ab_maximal_groups.py`](lean4_modules/52_wave72_kourovka21_114_weakly_ab_maximal/verify_weakly_ab_maximal_groups.py). **Strict `MATH-INV-01` Honesty:** Both general `kourovka_20_12` (`u.-n-p. ↔ u.-2-p.` across arbitrary unique-product groups, `Kourovka/20_12.lean`, `0` third-party Lean 4 formalizations worldwide, crediting Bergman *Kourovka* 20.12, Strojnowski 1980, Passman 1977, Gardam 2021) and general `kourovka_21_114` (existence of a uniform derived-length bound $N$, `Kourovka/21_114.lean`, `0` third-party Lean 4 formalizations worldwide, crediting Sabatini *Kourovka* 21.114 & Lisi–Sabatini 2024, with transparent Mathlib `v4.33.1` `_root_.derivedSeries` namespace disclosure) remain **STRICTLY OPEN** (`277` standalone [`205,715` L] + `120` PR = `397` `.lean` files / `368,780` L; cumulative Rust `nanoda_bin` total `397,801 → 424,848` with `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.40` DUAL-KERNEL TIER-2 ADVANCES ON KOUROVKA PROBLEM 19.12 CONJUGACY-EXPANSIVE GROUPS (`#274`) & VAN DAM–HAEMERS SPECTRAL GRAPHS (`#275`) — `203,021` STANDALONE LEAN LINES & `397,801` CUMULATIVE RUST `nanoda_bin` DECLARATIONS.** Two new standalone modules — 100% 6-channel R65+-clean [`49_wave68_kourovka19_12_conjugacy_expansive/ConjugacyExpansiveGroups.lean`](lean4_modules/49_wave68_kourovka19_12_conjugacy_expansive/ConjugacyExpansiveGroups.lean) (`984` L, `31` proved decls [`19` public `theorem`s + `12` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 10011 declarations with no errors`**, `50.78` MiB RSS) + zero-float [`verify_conjugacy_expansive_groups.py`](lean4_modules/49_wave68_kourovka19_12_conjugacy_expansive/verify_conjugacy_expansive_groups.py), and [`50_wave68_arxiv2309_09788_van_dam_haemers/VanDamHaemersSpectralGraphs.lean`](lean4_modules/50_wave68_arxiv2309_09788_van_dam_haemers/VanDamHaemersSpectralGraphs.lean) (`1,416` L, `42` proved decls [`19` public `theorem`s + `23` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 19044 declarations with no errors`**, `206.52` MiB RSS) + zero-float [`verify_van_dam_haemers_spectral.py`](lean4_modules/50_wave68_arxiv2309_09788_van_dam_haemers/verify_van_dam_haemers_spectral.py). **Strict `MATH-INV-01` Honesty & `R70-F1` Attribution:** Both general `kourovka_19_12` for arbitrary non-abelian finite simple groups (`Kourovka/19_12.lean`, `0` third-party Lean 4 formalizations worldwide, crediting Bezerra–Halasi–Maróti–Sidki *Kourovka* 19.12, Bezerra 2019, Arad–Herzog 1985) and asymptotic `van_dam_haemers_conjecture` as $n \to \infty$ (`arXiv:2309.09788`, `0` third-party Lean 4 formalizations of `arXiv:2309.09788` / `determinedSpectra` worldwide, crediting Collatz–Sinogowitz 1957, van Dam–Haemers 2003/2009, Wang–Xu 2006 / `arXiv:2108.01888`, Koval–Kwan 2024 / `arXiv:2309.09788`, and general `SimpleGraph` spectral libraries `TauCeti`, `formal-papers`, `CFSG-applications`, `OMA` `arxiv-2108.01888`) remain **STRICTLY OPEN** (`275` standalone [`203,021` L] + `120` PR = `395` `.lean` files / `366,086` L; cumulative Rust `nanoda_bin` total `368,746 → 397,801` with `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.39` 100% 6-CHANNEL R65+-CLEAN DUAL-KERNEL TIER-2 ADVANCES ON RYSER–WOODALL COMBINATORIAL DESIGNS (`#272`) & HAJEBI–LI–SPIRKL FOREST `$\eta$`-BOUNDEDNESS (`#273`) — `200,621` STANDALONE LEAN LINES & `368,746` CUMULATIVE RUST `nanoda_bin` DECLARATIONS.** Two new standalone modules — [`47_wave67_arxiv1907_12482_ryser_design/RyserDesignTheory.lean`](lean4_modules/47_wave67_arxiv1907_12482_ryser_design/RyserDesignTheory.lean) (`1,460` L, `29` proved decls [`18` public `theorem`s + `11` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 9627 declarations with no errors`**, `51.55` MiB RSS) + zero-float [`verify_ryser_design_theory.py`](lean4_modules/47_wave67_arxiv1907_12482_ryser_design/verify_ryser_design_theory.py), and [`48_wave67_arxiv2302_04986_eta_bounded_forests/EtaBoundedForests.lean`](lean4_modules/48_wave67_arxiv2302_04986_eta_bounded_forests/EtaBoundedForests.lean) (`1,167` L, `33` proved decls [`20` public `theorem`s + `13` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 7982 declarations with no errors`**, `54.07` MiB RSS) + [`verify_eta_bounded_forests.py`](lean4_modules/48_wave67_arxiv2302_04986_eta_bounded_forests/verify_eta_bounded_forests.py). **Strict `MATH-INV-01` Honesty:** Both general `every_ryser_design_type_one` for arbitrary $(v, \lambda)$ (`arXiv:1907.12482`, `0` third-party Lean 4 formalizations worldwide, crediting de Bruijn–Erdős 1948, Ryser 1968, Woodall 1970, Bridges–Kramer 1970, Bridges 1970, Kramer 1969/1974, Parulekar–Sane 2020) and general `eta_bounded_of_isAcyclic` for arbitrary forests (`arXiv:2302.04986`, `0` third-party Lean 4 formalizations of `arXiv:2302.04986` worldwide, crediting Erdős–Szekeres 1935, Seinsche 1974, Hajebi–Li–Spirkl 2023/2024) remain **STRICTLY OPEN** (`273` standalone [`200,621` L] + `120` PR = `393` `.lean` files / `363,686` L; cumulative Rust `nanoda_bin` total `351,137 → 368,746` with `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.38` DUAL-KERNEL TIER-2 ADVANCES ON FANG–XIA SYMMETRIC-GROUP TRANSPOSITION TILINGS (`#270`) & NEWMAN–OLER–MELISSEN–GRAHAM–LUBACHEVSKY TRIANGULAR DISK PACKINGS (`#271`) — `351,137` CUMULATIVE RUST `nanoda_bin` DECLARATIONS.** Two new standalone modules — [`45_wave66_arxiv2506_00360_tiling_transpositions/TilingTranspositionsObstructions.lean`](lean4_modules/45_wave66_arxiv2506_00360_tiling_transpositions/TilingTranspositionsObstructions.lean) (`1,472` L, `45` proved decls [`24` public `theorem`s + `21` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 9235 declarations with no errors`**, `61.68` MiB RSS) + [`verify_tiling_transpositions.py`](lean4_modules/45_wave66_arxiv2506_00360_tiling_transpositions/verify_tiling_transpositions.py), and 100% 5-channel R65-clean [`46_wave66_arxiv_math_0406252_triangular_packing/TriangularPackingBounds.lean`](lean4_modules/46_wave66_arxiv_math_0406252_triangular_packing/TriangularPackingBounds.lean) (`981` L, `25` proved decls [`10` public `theorem`s + `15` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 19269 declarations with no errors`**, `121.11` MiB RSS) + zero-float [`verify_triangular_packing.py`](lean4_modules/46_wave66_arxiv_math_0406252_triangular_packing/verify_triangular_packing.py). **Strict `MATH-INV-01` Honesty & `R68-F1` Attribution:** Both general $n \ge 4$ transposition-tiling conjectures (`arXiv:2506.00360`, explicitly crediting Fang–Xia 2026, Rothaus–Thompson 1966, Nomura 1985, concurrent `lefttosolve2/open-math-agents` `arxiv-2506.00360` reductions by DevinWatson, `@bigdegenenergy`, `@dynamicwebpaige`, and Srinivas Kothapalli / `@sbkoth`, and `leanprover/lean-eval`) and general $k \ge 5$ `triangular_packing` (`arXiv:math/0406252`, `0` third-party Lean 4 formalizations worldwide, crediting Newman, Oler 1961, Melissen 1993, Graham–Lubachevsky 2004, Amore 2022) remain **STRICTLY OPEN** (`271` standalone + `120` PR = `391` `.lean` files / `361,059` L; cumulative Rust `nanoda_bin` total `322,633 → 351,137` with `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.37` 100% 5-CHANNEL R65-CLEAN DUAL-KERNEL TIER-2 CERTIFICATION OF GIRTH-5 `GP(7, 2)`, COMPLETE ORDER-10 MULTIPLICITY, & MULTI-TERMINAL PROPAGATOR ALGEBRA ON LUŽAR–SOTÁK PROBLEMS 5.1 & 5.2 (`#269`) — `322,633` CUMULATIVE RUST `nanoda_bin` DECLARATIONS.** New standalone module [`44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/GirthFiveAndMultiTerminalObstructions.lean`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/GirthFiveAndMultiTerminalObstructions.lean) (`1,868` L, `56` proved decls [`38` public `theorem`s + `18` private `lemma`s], Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 5041 declarations with no errors`**, `94.46` MiB RSS) + standalone `-O`-safe verifier [`verify_wave59_track9.py`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/verify_wave59_track9.py) delivers world-first dual-kernel machine-checked certification of girth-5 triangle-free bridgeless cubic obstruction `GP(7, 2)` (`Fin 14`, `CliqueFree 3`, `IsFourCycleFree`, `GP72_no_2hom` over arbitrary `α`), complete order-10 multiplicity (`G10a`/`G10b`/`G10c`, `G10b` & `G10c` diamond-free, pairwise non-isomorphic via `orderedTriangleCount` `18`/`12`/`6`), arbitrary-arity multi-terminal anti-equality (`multi_terminal_no_forced_outer_pair_eq`, $k \ge 2$), and 3-terminal `L21 = G22 - w` propagator forcing (`L21_three_terminal_hubs_pairwise_ne`), backed by a separate `556,471`-graph exhaustive $n \le 20$ cubic census. **Strict `MATH-INV-01` Honesty:** **Lužar–Soták Problems 5.1 & 5.2 (`arXiv:2511.02892`, live `main` `685248b9`, `0` proof PRs, `0` third-party Lean 4 formalizations; explicitly crediting Janicová et al. 2017, Hao–Liu–Romaniello `arXiv:2611.16649`, `unsolvedscience.org`, Sarvesh Kapre `sarveshkapre/math-frontier` [`0` `.lean` files], and our `v2.36` `G22`) remain STRICTLY OPEN** (`269` standalone + `120` PR = `389` `.lean` files / `358,606` L; cumulative Rust `nanoda_bin` total `317,592 → 322,633` with `0` double-counting and `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.36` 100% 5-CHANNEL R65-CLEAN DUAL-KERNEL TIER-2 STRUCTURAL ADVANCE ON LUŽAR–SOTÁK PROBLEM 5.2 (`#268`, `22 ≤ N` via `G22`) — `317,592` CUMULATIVE RUST `nanoda_bin` DECLARATIONS.** New standalone module [`43_wave59_arxiv2511_02892_homogeneous_colouring/HomogeneousColouringObstructions.lean`](lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/HomogeneousColouringObstructions.lean) (`793` L, `37` proved decls, Lean `4.33.1` `EXIT=0` + **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 4722 declarations with no errors`**, `86.5` MiB RSS) certifies the newly discovered 22-vertex connected bridgeless cubic obstruction `G22` (`Star + 3 * Prism3-(tri)`, `22`v, `33`e, `0` bridges, `0` cut vertices) advancing the certified lower bound on `Arxiv.«2511.02892».homogeneous_colouring_bridgeless` (`@[category research open, AMS 5]` on live `formal-conjectures` `main` `ba098c2f`, `0` proof/bound PRs, `0` prior Lean formalizations worldwide) strictly past the prior $n \le 16$ exhaustive search frontier (`unsolvedscience.org`) to **`22 ≤ N`**, together with the unified 4-member obstruction family (`G4`, `G10`, `G16`, `G22`) and Universal Freedom Lemma `two_terminal_no_forced_outer_eq`. **Strict `MATH-INV-01` Honesty:** Tier-2 structural advance only — **Lužar–Soták Problem 5.2 (`arXiv:2511.02892`; cubic bipartite Problem 5.1 resolved by Hao–Liu–Romaniello `arXiv:2611.16649`) remains STRICTLY OPEN** (`268` standalone + `120` PR = `388` `.lean` files / `356,738` L; cumulative Rust `nanoda_bin` total `312,870 → 317,592` with `0` double-counting and `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.35` DETERMINISTIC DUAL-KERNEL PROOF OF THE AXENOVICH–CLEMEN CLIQUES CONJECTURE IN ERDŐS PROBLEM #811 (`#267`) — `312,870` CUMULATIVE RUST `nanoda_bin` DECLARATIONS.** New standalone module [`42_wave57_erdos811_axenovich_clemen_cliques/Erdos811CliquesConjecture.lean`](lean4_modules/42_wave57_erdos811_axenovich_clemen_cliques/Erdos811CliquesConjecture.lean) (`2078` L, `58` proved decls, Lean `4.33.1` `EXIT=0` + **first zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 10318 declarations with no errors`**, `372.02` MiB RSS) proves verbatim `Erdos811.erdos_811.variants.cliques_conjecture` (`@[category research open, AMS 5]` on live `formal-conjectures` `main` `dcfa7ca3`, `0` PRs) via the new deterministic parity-uniform quadratic coloring `sqColor` on $(\mathbb{Z}/(m-1)\mathbb{Z})^2$ covering all $q \ge 6$ uniformly (`sidon_sum_card_bound` $q^2 - 9q + 10 \le 0$ for all $q \ge 8$, zero probabilistic pairing, zero LRAT files) + finite bases $K_{13}$ ($q = 4$) & $\mathbb{Z}_7$-invariant $K_{21}$ ($q = 5$). **Honest Attribution (`MATH-INV-01` & `R65-B1`, NO world-first conjecture resolution claim):** explicitly credits **Kenta Kitamura** (`KitaKen1/erdos-811-lean`, Sept 15, 2026 — earliest public Lean 4 proof), **Ansatz / Junyi Zhang et al.** (`arXiv:2610.02945`, Oct 2, 2026), **Axenovich & Clemen** (`arXiv:2209.13867`), **Clemen & Wagner** (`arXiv:2303.15476`) / **Gonzalo Olivares Velázquez** (`PALOMAR-2026-12-19-000293`, PR `#10891`), **`6l5uar`**, and **Samson Fraser**; general Erdős #811 classification remains **strictly OPEN** (`267` standalone + `120` PR = `387` `.lean` files / `355,945` L; cumulative Rust `nanoda_bin` total `302,552 → 312,870` with `0` double-counting and `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.34` INDEPENDENT DUAL-KERNEL DISPROOF OF MATT DEVOS'S 2008 RAINBOW DIRECTED CYCLE QUESTION (`#266`) — CROSSING `300,000+` RUST `nanoda_bin` DECLARATIONS (`302,552` CUMULATIVE).** New standalone module [`41_wave57_sands_sauer_woodrow_rainbow_cycle/SandsSauerWoodrowRainbowCycle.lean`](lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/SandsSauerWoodrowRainbowCycle.lean) (`321` L, `13` proved decls, Lean `4.33.1` `EXIT=0` + **first zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 4086 declarations with no errors`**, `39.59` MiB RSS) refutes verbatim `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` (`@[category research open]` on live `formal-conjectures` `main` `b8e02458`, `0` PRs). **Honest Attribution (`MATH-INV-01`, NO world-first disproof claim):** explicitly credits **Jose Antonio Ponce Cerón** (`jose-ponce-1/ssw-rainbow-cycle-lean`, Dec 24, 2026 — earliest public Lean 4 refutation), **`AccelerateHumanity/open-math-swarm`** (Dec 25, 2026 `07:06 UTC`), `vibemathing#8` (Sept 6, 2026), **K. Buehler** (`kbuehler17/ssw-four-colours-lean`, Dec 20, 2026), and **Galeana-Sánchez & Rojas-Monroy** (`2004`). Separate `kissat` SAT check (not in Lean) confirms `n = 5, C = 4` `UNSATISFIABLE` (`1.56 s`/`1.71 s`); original 3-colour `sands_sauer_woodrow` remains **strictly OPEN** (`266` standalone + `120` PR = `386` `.lean` files / `353,867` L; cumulative Rust `nanoda_bin` total `298,466 → 302,552` with `0` double-counting and `0` Rust decls claimed for Brualdi).

> **:trophy: `v2.33` WORLD-FIRST END-TO-END DUAL-KERNEL PROOF OF BALLANTINE–BECK–MERCA CONJECTURE 1(ii) (`arXiv:2408.13346`, `#259`–`#264`) + INDEPENDENT DUAL-KERNEL OEIS A003161 & A003162 (`#265`).** 6-file modular suite [`39_wave57_arxiv_2408_13346_ballantine_beck_merca/`](lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca/) (`8,019` L, `269` proved decls, Lean `4.33.1` + Rust `nanoda_bin v0.4.33` **`Checked 21506 declarations with no errors`**, `875.79` MiB RSS) proves the full unconditional `@[category research open]` conjecture `Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three` for ALL `n ≥ 21` inside the kernel with zero external scripts (explicitly crediting `n1ghtr1der365` / `n1ghtr1der365/partitions_e3` / PR `#11798` for the prior/concurrent asymptotic `n ≥ 100,000` Lean 4 + external Python hybrid proof); plus independent dual-kernel [`40_wave57_oeis_a003161_a003162_supercongruences/OeisA3161_3162.lean`](lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/OeisA3161_3162.lean) (`2,235` L, `51` proved decls, conservative deduplicated joint union Rust `nanoda_bin` **`Checked 15046 declarations with no errors`**, crediting Peter Bala & Wentao Li `VictorLiwentao/lean-oeis-proofs`) (`265` standalone + `120` PR = `385` `.lean` files / `353,546` L; cumulative Rust `nanoda_bin` total `261,914 → 298,466` with `0` double-counting and `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.32` DUAL-KERNEL FORMALIZATIONS OF `OeisA141057.conjecture2` (`#257`) & `WrittenOnTheWallII.GraphConjecture198a` (`#258`).** Two new standalone modules — [`37_wave56_oeis_a141057_conjecture2/OeisA141057.lean`](lean4_modules/37_wave56_oeis_a141057_conjecture2/OeisA141057.lean) (`1,445` total / `1,397` non-empty L, `30` proved decls, Rust `nanoda_bin` **`7,891` decls `0` errors**) and [`38_wave56_wowii_graph_conjecture_198a/GraphConjecture198a.lean`](lean4_modules/38_wave56_wowii_graph_conjecture_198a/GraphConjecture198a.lean) (`1,722` total / `1,664` non-empty L, `34` proved decls, Rust `nanoda_bin` **`11,451` decls `0` errors**) — both with `0` `sorry` / `0` `native_decide` / `0` `set_option` / `0` warnings and axioms strictly `[propext, Classical.choice, Quot.sound]`. **Honest Attribution (`MATH-INV-01`):** both are already `@[category research solved]` in live `formal-conjectures`; explicitly credits Tom Adamczewski / Epoch Research (`conjecture1`), Jack Burrus, and Jensen Kohlmeyer & Liam Kruer / Wentao Li (PR `#7240`) on `A141057`, and Ben Cohen, Luke Kabbash (PR `#4597`), Enzo Cage (PR `#6521`), AI Village, and R. Stong on `198a` (`0` new PRs, `0` new WRs, `0` new MIPLIB closures; `258` standalone + `120` PR = `378` `.lean` files / `343,292` L; cumulative Rust `nanoda_bin` total `242,572 → 261,914` with `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.31` DUAL-KERNEL FORMALIZATION OF `WrittenOnTheWallII.GraphConjecture100` (`#256`).** New standalone module `#256` [`lean4_modules/36_wave56_wowii_graph_conjecture_100/GraphConjecture100.lean`](lean4_modules/36_wave56_wowii_graph_conjecture_100/GraphConjecture100.lean) (`524` total / `502` non-empty L, `10` proved decls, `0` `sorry` / `0` `native_decide`, Lean `4.33.1` + Rust `nanoda_bin v0.4.33` **`Checked 14812 declarations with no errors`**) machine-checks the verbatim upstream `formal-conjectures` statement `WrittenOnTheWallII.GraphConjecture100.conjecture100`. **Honest Attribution (`MATH-INV-01`):** explicitly credits **Kias Henry's** prior/concurrent informal Zenodo proof (maximum independent sets + crossing-edge double counting + Cauchy–Schwarz/AM–GM); contributes an independent algebraic discriminant-SOS rediscovery (`2 ≤ α(G) ≤ 15`, strict `R`-term tie-breaking at `(4, 2)`) plus the dual-kernel machine-checked formalization (`0` new PRs, `0` new world records, `0` new MIPLIB closures; `256` standalone + `120` PR = `376` `.lean` files / `340,125` L; cumulative Rust `nanoda_bin` total `227,760 → 242,572` with `0` Rust decls claimed for Brualdi).

> **:white_check_mark: `v2.30` DUAL-KERNEL FORMALIZATION OF ALL FIVE `A111035` STRUCTURE THEOREMS — Q1.20 STILL STRICTLY OPEN.** New standalone module `#255` [`lean4_modules/35_wave56_a111035_fibonacci_means/FibonacciMeansA111035.lean`](lean4_modules/35_wave56_a111035_fibonacci_means/FibonacciMeansA111035.lean) (`3,107` L, `116` proved decls, `0` `sorry` / `0` `native_decide`, Lean `4.33.1` + Rust `nanoda_bin v0.4.33` `14,953` declarations checked with `0` errors) machine-checks all five original Wave-50 `A111035` structure theorems (plus a newly strengthened unconditional Theorem 3). **Luca–Marques / Mandal–Mohan Question 1.20 itself remains STRICTLY OPEN** (`0` new upstream PRs, `0` new world records, `0` new MIPLIB closures; `255` standalone + `120` PR = `375` `.lean` files / `339,601` L; cumulative Rust `nanoda_bin` total `212,807 → 227,760` with `0` Rust decls claimed for Brualdi).

> **:information_source: `v2.29` ADDS METHODOLOGY AND SKILLS, NOT COUNTS.** The new [`methodology/certified_math_proof_discovery_v2/`](methodology/certified_math_proof_discovery_v2/) directory contains **`0`** `.lean` files, **`0`** new upstream submissions and **`0`** new world records; every count in this guide is carried over from `v2.28` strictly unchanged. Confirm with step `0` below.

0. **NEW `v2.44` — Verify Happy Bases (`#282`) & Composite Wieferich Pseudoprimes (`#283`):**
   ```bash
   # #282 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + base <= 500 & 1715/2210 checks):
   python3 -B -O lean4_modules/57_wave72_wikipedia_happy_base/verify_happy_base.py

   # #282 — HappyBase.Track16 (859 L, 42 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 21575 declarations with no typechecker errors, 405.09 MiB RSS; general happy_bases STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/57_wave72_wikipedia_happy_base/HappyBaseObstructions.lean

   # #283 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + p <= 10,000, c <= 10,930,000 & 1830/2310 checks):
   python3 -B -O lean4_modules/58_wave72_wikipedia_wieferich_pseudoprime/verify_wieferich_pseudoprime.py

   # #283 — WieferichPseudoprime.Track16 (906 L, 46 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 11193 declarations with no typechecker errors, 244.95 MiB RSS; general conjecture STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/58_wave72_wikipedia_wieferich_pseudoprime/WieferichPseudoprimeObstructions.lean
   ```
   *(Manifests & epistemic scope: [`57_wave72_wikipedia_happy_base/README.md`](lean4_modules/57_wave72_wikipedia_happy_base/README.md) · [`58_wave72_wikipedia_wieferich_pseudoprime/README.md`](lean4_modules/58_wave72_wikipedia_wieferich_pseudoprime/README.md).)*
0-H. **LIVE `v2.43` — Verify Fallat–Xing Symmetric Matrix Spread (`#280`) & Lih–Wang Permanent Convexity (`#281`):**
   ```bash
   # #280 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + 64-matrix 3x3 & even/odd Mirsky checks):
   python3 -B -O lean4_modules/55_wave72_arxiv2510_symmetric_spread/verify_symmetric_spread.py

   # #280 — Arxiv.«2510.15919».Track15 (1,449 L, 42 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 36094 declarations with no errors, 268.80 MiB RSS; general fallat_xing STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/55_wave72_arxiv2510_symmetric_spread/SymmetricSpreadConjecture.lean

   # #281 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + Bernstein convexity & order-3 Schur-Birkhoff SOS checks):
   python3 -B -O lean4_modules/56_wave72_lihwang_permanent_convexity/verify_lihwang_permanent.py

   # #281 — LihWang.Track15 (1,033 L, 29 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 20318 declarations with no errors, 133.05 MiB RSS; general n >= 4 STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/56_wave72_lihwang_permanent_convexity/LihWangPermanentConvexity.lean
   ```
   *(Manifests & epistemic scope: [`55_wave72_arxiv2510_symmetric_spread/README.md`](lean4_modules/55_wave72_arxiv2510_symmetric_spread/README.md) · [`56_wave72_lihwang_permanent_convexity/README.md`](lean4_modules/56_wave72_lihwang_permanent_convexity/README.md).)*
0-G. **LIVE `v2.42` — Verify OEIS A000110 Bell-Number Perfect-Power Obstructions (`#278`) & OEIS A000142 Triangular Factorials (`#279`):**
   ```bash
   # #278 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + exact Bell cycles/density/B_0..B_25 checks):
   python3 -B -O lean4_modules/53_wave72_oeis110_bell_perfect_power/verify_bell_perfect_power.py

   # #278 — OeisA110.Track14 (949 L, 61 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 6594 declarations with no typechecker errors, 292.58 MiB RSS; general A000110 STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/53_wave72_oeis110_bell_perfect_power/BellPerfectPowerObstructions.lean

   # #279 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + Wilson-QR families & 97 QNR witnesses through 100!):
   python3 -B -O lean4_modules/54_wave72_oeis142_triangular_factorials/verify_triangular_factorials.py

   # #279 — OeisA142.Track14 (717 L, 40 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 36910 declarations with no typechecker errors, 310.24 MiB RSS; general A000142 STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/54_wave72_oeis142_triangular_factorials/TriangularFactorialsObstructions.lean
   ```
   *(Manifests & epistemic scope: [`53_wave72_oeis110_bell_perfect_power/README.md`](lean4_modules/53_wave72_oeis110_bell_perfect_power/README.md) · [`54_wave72_oeis142_triangular_factorials/README.md`](lean4_modules/54_wave72_oeis142_triangular_factorials/README.md).)*
0-F. **LIVE `v2.41` — Verify Kourovka Problem 20.12 Unique $n$-Product Groups (`#276`) & Kourovka Problem 21.114 Weakly Ab-Maximal Groups (`#277`):**
   ```bash
   # #276 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + torsion & H_3(Z) t.u.p./u.-n-p. checks):
   python3 -B -O lean4_modules/51_wave72_kourovka20_12_unique_n_product/verify_unique_n_product_groups.py

   # #276 — Kourovka.«20.12».Track13 (1,254 L, 38 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 8195 declarations with no errors, 42.09 MiB RSS; general Problem 20.12 STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/51_wave72_kourovka20_12_unique_n_product/UniqueNProductGroups.lean

   # #277 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + exhaustive dihedral/S_n/A_n/HeisenbergMod(p) checks):
   python3 -B -O lean4_modules/52_wave72_kourovka21_114_weakly_ab_maximal/verify_weakly_ab_maximal_groups.py

   # #277 — Kourovka.«21.114».Track13 (1,440 L, 34 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 18852 declarations with no errors, 105.89 MiB RSS; general Problem 21.114 STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/52_wave72_kourovka21_114_weakly_ab_maximal/WeaklyAbMaximalGroups.lean
   ```
   *(Manifests & epistemic scope: [`51_wave72_kourovka20_12_unique_n_product/README.md`](lean4_modules/51_wave72_kourovka20_12_unique_n_product/README.md) · [`52_wave72_kourovka21_114_weakly_ab_maximal/README.md`](lean4_modules/52_wave72_kourovka21_114_weakly_ab_maximal/README.md).)*
0-E. **LIVE `v2.40` — Verify Kourovka Problem 19.12 Conjugacy-Expansive Groups (`#274`) & van Dam–Haemers Spectral Graphs (`#275`):**
   ```bash
   # #274 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + exact finite-group class-product checks):
   python3 -B -O lean4_modules/49_wave68_kourovka19_12_conjugacy_expansive/verify_conjugacy_expansive_groups.py

   # #274 — Kourovka.«19.12».Track12 (984 L, 31 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 10011 declarations with no errors, 50.78 MiB RSS; general Problem 19.12 STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/49_wave68_kourovka19_12_conjugacy_expansive/ConjugacyExpansiveGroups.lean

   # #275 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + exhaustive 1,100-graph Faddeev-LeVerrier checks):
   python3 -B -O lean4_modules/50_wave68_arxiv2309_09788_van_dam_haemers/verify_van_dam_haemers_spectral.py

   # #275 — Arxiv.«2309.09788».Track12 (1,416 L, 42 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 19044 declarations with no errors, 206.52 MiB RSS; asymptotic van Dam-Haemers STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/50_wave68_arxiv2309_09788_van_dam_haemers/VanDamHaemersSpectralGraphs.lean
   ```
   *(Manifests & epistemic scope: [`49_wave68_kourovka19_12_conjugacy_expansive/README.md`](lean4_modules/49_wave68_kourovka19_12_conjugacy_expansive/README.md) · [`50_wave68_arxiv2309_09788_van_dam_haemers/README.md`](lean4_modules/50_wave68_arxiv2309_09788_van_dam_haemers/README.md).)*
0-D. **LIVE `v2.39` — Verify Ryser–Woodall Design Theory (`#272`) & Hajebi–Li–Spirkl Forest `$\eta$`-Boundedness (`#273`):**
   ```bash
   # #272 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + exact Fraction Ryser-Woodall checks):
   python3 -B -O lean4_modules/47_wave67_arxiv1907_12482_ryser_design/verify_ryser_design_theory.py

   # #272 — Arxiv.«1907.12482».Track11 (1,460 L, 29 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 9627 declarations with no errors, 51.55 MiB RSS; general (v, lam) STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/47_wave67_arxiv1907_12482_ryser_design/RyserDesignTheory.lean

   # #273 — Standalone -O-safe verifier (0 AST asserts; hygiene + exhaustive 1,099-graph combinatorial checks):
   python3 -B -O lean4_modules/48_wave67_arxiv2302_04986_eta_bounded_forests/verify_eta_bounded_forests.py

   # #273 — Arxiv.«2302.04986».Track11 (1,167 L, 33 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 7982 declarations with no errors, 54.07 MiB RSS; general forest conjecture STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/48_wave67_arxiv2302_04986_eta_bounded_forests/EtaBoundedForests.lean
   ```
   *(Manifests & epistemic scope: [`47_wave67_arxiv1907_12482_ryser_design/README.md`](lean4_modules/47_wave67_arxiv1907_12482_ryser_design/README.md) · [`48_wave67_arxiv2302_04986_eta_bounded_forests/README.md`](lean4_modules/48_wave67_arxiv2302_04986_eta_bounded_forests/README.md).)*
0-C. **LIVE `v2.38` — Verify Fang–Xia Transposition Tilings (`#270`) & Newman–Oler–Graham–Lubachevsky Triangular Disk Packings (`#271`):**
   ```bash
   # #270 — Standalone -O-safe verifier (0 AST asserts; hygiene + finite-group & Schur-Vieta invariant checks):
   python3 -B -O lean4_modules/45_wave66_arxiv2506_00360_tiling_transpositions/verify_tiling_transpositions.py

   # #270 — Arxiv.«2506.00360».Track10 (1,472 L, 45 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 9235 declarations with no errors, 61.68 MiB RSS; general n >= 4 STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/45_wave66_arxiv2506_00360_tiling_transpositions/TilingTranspositionsObstructions.lean

   # #271 — Standalone zero-float -O-safe verifier (0 AST asserts; hygiene + exact Fraction geometry & SOS checks):
   python3 -B -O lean4_modules/46_wave66_arxiv_math_0406252_triangular_packing/verify_triangular_packing.py

   # #271 — Arxiv.«math.0406252».Track10 (981 L, 25 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 19269 declarations with no errors, 121.11 MiB RSS; general k >= 5 STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/46_wave66_arxiv_math_0406252_triangular_packing/TriangularPackingBounds.lean
   ```
   *(Manifests & epistemic scope: [`45_wave66_arxiv2506_00360_tiling_transpositions/README.md`](lean4_modules/45_wave66_arxiv2506_00360_tiling_transpositions/README.md) · [`46_wave66_arxiv_math_0406252_triangular_packing/README.md`](lean4_modules/46_wave66_arxiv_math_0406252_triangular_packing/README.md).)*
0-B. **LIVE `v2.37` — Verify Girth-5 `GP(7, 2)`, Order-10 Multiplicity, & Multi-Terminal Propagators (`#269`):**
   ```bash
   # #269 — Standalone -O-safe verifier (0 AST asserts; hygiene + exact arbitrary-colour RGS on G10a/G10b/G10c/GP72 + L21):
   python3 -B -O lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/verify_wave59_track9.py

   # #269 — Arxiv.«2511.02892».Track9 (1,868 L, 56 proved decls, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 5041 declarations with no errors, 94.46 MiB RSS; Problems 5.1 & 5.2 STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/GirthFiveAndMultiTerminalObstructions.lean
   ```
   *(Manifest & epistemic scope: [`44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/README.md`](lean4_modules/44_wave59_arxiv2511_02892_girth5_gp72_multiterminal/README.md).)*
0-A. **LIVE `v2.36` — Verify the Dual-Kernel Tier-2 Advance on Lužar–Soták Problem 5.2 (`#268`, `22 ≤ N` via `G22`):**
   ```bash
   # #268 — Arxiv.«2511.02892».homogeneous_colouring_bridgeless_threshold_ge_22 (793 L, 37 proved decls,
   # 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 4722 declarations with no errors, 86.5 MiB RSS; Problem 5.2 STRICTLY OPEN):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D warningAsError=true -D maxHeartbeats=400000 \
     lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/HomogeneousColouringObstructions.lean
   ```
   *(Manifest & epistemic scope: [`43_wave59_arxiv2511_02892_homogeneous_colouring/README.md`](lean4_modules/43_wave59_arxiv2511_02892_homogeneous_colouring/README.md).)*
0-0. **LIVE `v2.35` — Verify the Deterministic Dual-Kernel Proof of the Axenovich–Clemen Cliques Conjecture (`#267`):**
   ```bash
   # #267 — Erdos811.erdos_811.variants.cliques_conjecture (2,078 L, 58 proved decls,
   # 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 10318 declarations with no errors, 372.02 MiB RSS):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D maxHeartbeats=400000 \
     lean4_modules/42_wave57_erdos811_axenovich_clemen_cliques/Erdos811CliquesConjecture.lean
   ```
   *(Manifest & honest prior-art attribution: [`42_wave57_erdos811_axenovich_clemen_cliques/README.md`](lean4_modules/42_wave57_erdos811_axenovich_clemen_cliques/README.md).)*
0-1. **LIVE `v2.34` — Verify the Independent Dual-Kernel Disproof of Matt DeVos's Rainbow Directed Cycle Question (`#266`):**
   ```bash
   # #266 — SandsSauerWoodrow.sands_sauer_woodrow_rainbow_cycle_false (321 L, 13 proved decls,
   # 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 4086 declarations with no errors, 39.59 MiB RSS):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D maxHeartbeats=400000 \
     lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/SandsSauerWoodrowRainbowCycle.lean
   ```
   *(Manifest & honest prior-art attribution: [`41_wave57_sands_sauer_woodrow_rainbow_cycle/README.md`](lean4_modules/41_wave57_sands_sauer_woodrow_rainbow_cycle/README.md).)*
0a-0. **LIVE `v2.33` — Verify the World-First End-to-End Dual-Kernel Proof of Ballantine–Beck–Merca Conjecture 1(ii) (`arXiv:2408.13346`, `#259`–`#264`) & Independent Dual-Kernel OEIS A003161/A003162 (`#265`):**
   ```bash
   # #259-#264 — Ballantine-Beck-Merca Conjecture 1(ii) (ALL n >= 21, 6 modules, 8,019 L, 269 proved decls,
   # 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option; Rust nanoda_bin: 21,506 decls 0 errors):
   DIR=lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca
   FLAGS="-D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true -D maxHeartbeats=400000"
   for m in PartitionsE3Core PartitionsE3Pentagonal PartitionsE3Tables PartitionsE3Small PartitionsE3Tail PartitionsElementarySymmetric; do
     LEAN_PATH="$DIR:$(lake env printenv LEAN_PATH)" lake env lean --root="$DIR" $FLAGS -o "$DIR/$m.olean" "$DIR/$m.lean"
   done

   # #265 — OeisA3161.conjecture & OeisA3162.conjecture (2,235 L, 51 proved decls, 0 errors, 0 warnings;
   # Rust nanoda_bin deduplicated joint union: 15,046 decls 0 errors; crediting Peter Bala & Wentao Li):
   lake env lean $FLAGS lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/OeisA3161_3162.lean
   ```
   *(Manifests & attribution: [`39_wave57_arxiv_2408_13346_ballantine_beck_merca/README.md`](lean4_modules/39_wave57_arxiv_2408_13346_ballantine_beck_merca/README.md) · [`40_wave57_oeis_a003161_a003162_supercongruences/README.md`](lean4_modules/40_wave57_oeis_a003161_a003162_supercongruences/README.md).)*
0a. **LIVE `v2.32` — Verify the Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin` Formalizations of `OeisA141057.conjecture2` (`#257`) & `WrittenOnTheWallII.GraphConjecture198a` (`#258`):**
   ```bash
   # #257 — OeisA141057.conjecture2 (EXIT=0, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 7891 declarations with no errors, 45.64 MiB peak RSS):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D maxHeartbeats=400000 \
     lean4_modules/37_wave56_oeis_a141057_conjecture2/OeisA141057.lean

   # #258 — WrittenOnTheWallII.GraphConjecture198a.conjecture198a (EXIT=0, 0 errors, 0 warnings, 0 sorry, 0 native_decide, 0 set_option;
   # Rust nanoda_bin v0.4.33: Checked 11451 declarations with no errors, 72.86 MiB peak RSS):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D maxHeartbeats=400000 \
     lean4_modules/38_wave56_wowii_graph_conjecture_198a/GraphConjecture198a.lean
   ```
   *(Module manifests & honest prior-art attribution: [`37_wave56_oeis_a141057_conjecture2/README.md`](lean4_modules/37_wave56_oeis_a141057_conjecture2/README.md) · [`38_wave56_wowii_graph_conjecture_198a/README.md`](lean4_modules/38_wave56_wowii_graph_conjecture_198a/README.md).)*
0a-2. **LIVE `v2.31` — Verify the Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin` Formalization of `WrittenOnTheWallII.GraphConjecture100` (`#256`):**
   ```bash
   # Standalone Lean 4.33.1 compile (EXIT=0, 0 errors, 0 warnings, 0 sorry, 0 native_decide;
   # verbatim formal-conjectures signature; axioms strictly [propext, Classical.choice, Quot.sound];
   # Rust nanoda_bin v0.4.33: Checked 14812 declarations with no errors, 81.79 MiB peak RSS):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D maxHeartbeats=400000 \
     lean4_modules/36_wave56_wowii_graph_conjecture_100/GraphConjecture100.lean
   ```
   *(Module README & attribution to Kias Henry: [`lean4_modules/36_wave56_wowii_graph_conjecture_100/README.md`](lean4_modules/36_wave56_wowii_graph_conjecture_100/README.md) · receipt: [`dual_kernel_receipt.json`](lean4_modules/36_wave56_wowii_graph_conjecture_100/dual_kernel_receipt.json) · axioms log: [`axioms_audit.txt`](lean4_modules/36_wave56_wowii_graph_conjecture_100/axioms_audit.txt) · Rust log: [`nanoda_console.txt`](lean4_modules/36_wave56_wowii_graph_conjecture_100/nanoda_console.txt).)*
0b. **LIVE `v2.30` — Verify the Pure-Kernel Lean `4.33.1` + Rust `nanoda_bin` Formalization of All Five OEIS A111035 Structure Theorems (`#255`):**
   ```bash
   # Standalone Lean 4.33.1 strict compile (EXIT=0, 0 errors, 0 warnings, 0 sorry, 0 native_decide;
   # 104/104 public proved declarations strictly in {propext, Classical.choice, Quot.sound};
   # Rust nanoda_bin v0.4.33: Checked 14953 declarations with no errors, 95.09 MiB peak RSS):
   lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D pp.unicode.fun=true \
     -D weak.linter.mathlibStandardSet=true -D maxSynthPendingDepth=3 -D maxHeartbeats=200000 \
     lean4_modules/35_wave56_a111035_fibonacci_means/FibonacciMeansA111035.lean
   ```
   *(Module README: [`lean4_modules/35_wave56_a111035_fibonacci_means/README.md`](lean4_modules/35_wave56_a111035_fibonacci_means/README.md) · receipt: [`dual_kernel_receipt.json`](lean4_modules/35_wave56_a111035_fibonacci_means/dual_kernel_receipt.json) · axioms log: [`axioms_audit.txt`](lean4_modules/35_wave56_a111035_fibonacci_means/axioms_audit.txt) · Rust log: [`nanoda_console.txt`](lean4_modules/35_wave56_a111035_fibonacci_means/nanoda_console.txt). **Luca–Marques / Mandal–Mohan Question 1.20 remains strictly OPEN.**)*
0c. **LIVE `v2.29` — Confirm the Methodology Directory Adds `0` Lean Files and Install the Portable Skills:**
   ```bash
   # the new directory is documentation + installable skills only
   find methodology/certified_math_proof_discovery_v2 -name '*.lean' | wc -l            # -> 0
   find methodology/certified_math_proof_discovery_v2 -type f | wc -l                     # -> 7
   find methodology/certified_math_proof_discovery_v2 -type f | xargs wc -l | tail -1      # -> 1434 total

   # install into any agent (see portable_agent_skills/README.md for all 7)
   SKILLS=methodology/certified_math_proof_discovery_v2/portable_agent_skills
   mkdir -p .agents/skills && cp -r "$SKILLS"/certified-math-stack "$SKILLS"/math-reasoning-trace-methodology .agents/skills/
   chmod +x .agents/skills/certified-math-stack/scripts/audit_dual_verify.sh
   .agents/skills/certified-math-stack/scripts/audit_dual_verify.sh --help
   ```
   *(Protocol: [`PROOF_DISCOVERY_METHODOLOGY_COGENTIC_CERTIFIED_STACK.md`](methodology/certified_math_proof_discovery_v2/PROOF_DISCOVERY_METHODOLOGY_COGENTIC_CERTIFIED_STACK.md) · bundle: [`portable_agent_skills/README.md`](methodology/certified_math_proof_discovery_v2/portable_agent_skills/README.md))*
1. **Verify Cryptographic Integrity (`SHA-256`):**
   ```bash
   sha256sum -c audits_and_manifests/SHA256SUMS.txt
   (cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
   ```
2. **NEW `v2.28` — Independently Re-Verify Every Bundled OEIS A111035 Entry, and Confirm the `0`-Lean-Claim Statement:**
   ```bash
   # two independent O(log k) Fibonacci engines re-decide m | F_{m+2} - 1 for every
   # bundled entry and every neighbour; 0 assert statements, so -O changes nothing
   cd research_notes/wave50_fibonacci_means_a111035
   python3 -O verify_a111035_catalogs.py
   #  -> 37 class-1 members / 322 pairs (279 new, 125 non-square) / 719 square pairs
   #  -> 373 class-15 members / 0 (even, odd) pairs / 0 consecutive triples
   #  -> membership decisions made : 3431 | engine disagreements : 0 | failures : 0
   #  -> VERDICT: PASS

   # the research notes make no Lean 4 claim at all:
   find research_notes -name '*.lean' | wc -l      # -> 0
   ```
   *(Epistemic framing first: [`REPORT_LUCA_MARQUES_Q1_20_A111035.md`](research_notes/wave50_fibonacci_means_a111035/REPORT_LUCA_MARQUES_Q1_20_A111035.md) · theorems: [`FIVE_STRUCTURE_THEOREMS.md`](research_notes/wave50_fibonacci_means_a111035/FIVE_STRUCTURE_THEOREMS.md) · bounds: [`SEARCH_BOUNDS.json`](research_notes/wave50_fibonacci_means_a111035/SEARCH_BOUNDS.json) · the three Wave-50 findings, each at its honest `MATH-INV-01` tier: [`research_notes/wave50_open_conjecture_findings/`](research_notes/wave50_open_conjecture_findings/))*
3. **LIVE `v2.27` COMBINATORIAL-ANALYSIS FORMALIZATION OF JON McBEE'S THEOREM — `119 / 119` UNIQUE LIVE CI-GREEN `lefttosolve` PRs as of the `v2.34` census snapshot `2026-12-25T10:30:29Z`, taken before the census query (the merged/open split is the state observed AT that instant, and merging an already-CI-green open PR only moves it between buckets, so the `119` total is invariant under later merges) (`111` MERGED, `8` Open CI-Green, `0` Rejected, `0` Pending-CI; `2` Self-Closed Superseded Drafts `#333194` → `#333501` & `#335181` → `#335227`; **all `119` live payloads bundled** + queued PR #6 = `120` PR `.lean` Files, `163,065` L) & `279` Standalone Lean `4.33.1` Modules (`207,381` Lines · `6,758` Decls · `0` `sorry` · `0` `native_decide`):**
   ```bash
   # LIVE v2.27 Combinatorial-Analysis Flagship Tier-1 FORMALIZATION of Jon McBee's theorem
   # (Brualdi 1985 / Minc Problem 14, all n >= 4; mathematics: McBee 2026-12-11,
   #  DOI 10.5281/zenodo.25108867; Minc's Problem 14 in general REMAINS OPEN)
   # (7 PRs, +34,947 L, 900 proved decls, 7/7 upstream CI-green on attempt 1, 7/7 MERGED, 91/91 steps):
   #   PR #337875 MERGED      (R1,           2,786 L, Run 51232645874 2m15s): audits_and_manifests/lefttosolve_submissions/reductions/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.lean
   #   PR #337951 MERGED      (R1.H2.R1,       432 L, Run 51234075559 2m27s): audits_and_manifests/lefttosolve_submissions/reductions/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H2.R1.lean
   #   PR #338003 MERGED      (R1.H1,        6,615 L, Run 51236363326 3m27s): audits_and_manifests/lefttosolve_submissions/proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H1.lean
   #   PR #338071 MERGED      (R1.H3,        4,926 L, Run 51237798708 3m16s): audits_and_manifests/lefttosolve_submissions/proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H3.lean
   #   PR #338106 MERGED      (R1.H2.R1.H2,  4,829 L, Run 51238779216 2m57s): audits_and_manifests/lefttosolve_submissions/proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H2.R1.H2.lean
   #   PR #338357 MERGED      (R1.H2.R1.H1,  6,911 L, Run 51244868244 7m34s): audits_and_manifests/lefttosolve_submissions/proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H2.R1.H1.lean
   #   PR #338458 MERGED        (R1.H4,      8,448 L, Run 51248341180 5m20s): audits_and_manifests/lefttosolve_submissions/proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H4.lean
   # LIVE v2.26 Differential-Geometry / PDE Flagship Tier-1 DISPROOF lefttosolve PR (+4,241 L):
   #   PR #338057 MERGED (mo-440115, 4,241 L, Run 51237454632 12m01s, OMA.disproof, 13/13 steps, single-kernel): audits_and_manifests/lefttosolve_submissions/proofs/mo-440115.lean
   # LIVE v2.25 Dual-Kernel Lie-Theory / Combinatorics Flagship Tier-1 lefttosolve PR (+3,571 L):
   #   PR #335227 (mo-331431, 3,571 L, Run 51075093302 6m42s, Rust nanoda_bin 34,545 decls 0 errs): audits_and_manifests/lefttosolve_submissions/proofs/mo-331431.lean

   # LIVE v2.24 Nonlocal Elliptic PDE Flagship Tier-1 lefttosolve PR (+7,953 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
   #   PR #334276 (mo-500179, 7,953 L, Run 51062465731 4m21s):                        audits_and_manifests/lefttosolve_submissions/proofs/mo-500179.lean

   # LIVE v2.23 Elliptic PDE Flagship Tier-1 lefttosolve PR (+8,441 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
   #   PR #334930 (mo-93456, 8,441 L, Run 51046232958 Shot #1 3m51s):                 audits_and_manifests/lefttosolve_submissions/proofs/mo-93456.lean

   # LIVE v2.22 Dual-Kernel Flagship Tier-1 lefttosolve PR (+2,710 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
   #   PR #333778 (mo-186183, 2,710 L, Run 50954642637, Rust nanoda_bin 72,267 decls 0 errs): audits_and_manifests/lefttosolve_submissions/proofs/mo-186183.lean

   # LIVE v2.21 Flagship Tier-1 lefttosolve PR (+8,419 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
   #   PR #333663 (mo-433240, 8,419 L, Run 50951092588, maxSynthPendingDepth=1,2,3):          audits_and_manifests/lefttosolve_submissions/proofs/mo-433240.lean

   # LIVE v2.20 Flagship Tier-1 lefttosolve PR (+6,904 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
   #   PR #333612 (mo-258206, 6,904 L, Run 50940236669, Rust nanoda_bin 67,252 decls 0 errs): audits_and_manifests/lefttosolve_submissions/proofs/mo-258206.lean

   # LIVE v2.19 Flagship Tier-1 lefttosolve PRs (+15,400 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
   #   PR #333501 (mo-426338, 9,194 L, Run 50931321826, Rust nanoda_bin 38,743 decls 0 errs): audits_and_manifests/lefttosolve_submissions/proofs/mo-426338.lean
   #   PR #333335 (mo-386537, 6,206 L, Run 50913215773, maxSynthPendingDepth=1,2,3):          audits_and_manifests/lefttosolve_submissions/proofs/mo-386537.lean

   # LIVE v2.18 Pure-Kernel Zero-Mathlib Tier-2 Standalone Module (#253; Rust nanoda_bin 2,183 decls 0 errs; NOT a new WR):
   lake env lean lean4_modules/34_wave27_29_flagship_lean4/TeorthWR_C88b_rescued.lean

   # LIVE v2.18 Flagship Tier-1 lefttosolve PRs (verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
   #   PR #332607 (mo-447394, 9,058 L, Run 50846931924): audits_and_manifests/lefttosolve_submissions/proofs/mo-447394.lean
   #   PR #332374 (mo-508919, 30 L, Run 50832012635, [propext] ONLY, Rust nanoda_bin 1,323 decls): audits_and_manifests/lefttosolve_submissions/proofs/mo-508919.lean
   ```
   *(Complete `283`-module & `120`-PR manifest: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_44.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_44.md) · `minc-brualdi` flagship report: [`audits_and_manifests/lefttosolve_submissions/MINC_BRUALDI_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MINC_BRUALDI_FLAGSHIP_REPORT.md) · `mo-440115` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO440115_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO440115_FLAGSHIP_REPORT.md) · `mo-331431` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO331431_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO331431_FLAGSHIP_REPORT.md) & official CI verdict: [`pr_335227_verdict.json`](audits_and_manifests/lefttosolve_submissions/pr_335227_verdict.json) · `mo-500179` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO500179_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO500179_FLAGSHIP_REPORT.md) & official CI verdict: [`pr_334276_verdict.json`](audits_and_manifests/lefttosolve_submissions/pr_334276_verdict.json) · `mo-93456` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO93456_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO93456_FLAGSHIP_REPORT.md) · `mo-186183` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO186183_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO186183_FLAGSHIP_REPORT.md) · `mo-433240` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO433240_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO433240_FLAGSHIP_REPORT.md) · `mo-258206` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO258206_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO258206_FLAGSHIP_REPORT.md) · `mo-426338` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO426338_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO426338_FLAGSHIP_REPORT.md) · `mo-386537` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO386537_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO386537_FLAGSHIP_REPORT.md) · `mo-447394` report: [`audits_and_manifests/lefttosolve_submissions/MO447394_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO447394_FLAGSHIP_REPORT.md) · `mo-508919` & `C_88b` report: [`audits_and_manifests/lefttosolve_submissions/WAVE27_MO508919_AND_C88B_REPORT.md`](audits_and_manifests/lefttosolve_submissions/WAVE27_MO508919_AND_C88B_REPORT.md) · `v2.25` release notes: [`RELEASE_NOTES_v2.25.md`](RELEASE_NOTES_v2.25.md).)*
4. **LIVE `v2.17` CENTURY MILESTONE WRs #98–#100 (`100 / 100` Across `80` Constants, `14` Both-Sides, `12` Live Uncontested WRs): Verify `C_41a` (3,000d, 80th Constant!), `C_55a` (1,000d UB), & `C_80a` (1,000d BOTH Sides!; ALL THREE Strictly Ahead of Live `main` `5196f843`, `0` Open PRs!):**
   ```bash
   # WR #98 — C_41a (Moving Sofa Constant, 3,000d: 100% Unconditional Tier-1 LB +2,995d over [Gerver1992] + disclosed cond. [Baek2024] UB):
   cd teorth_world_records/wave26_wr98_c41a_moving_sofa_3000digits
   python3 -B -O verify_c41a_independent.py cert_c41a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
   julia --startup-file=no verify_c41a_engine2.jl cert_c41a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

   # WR #99 — C_55a (Acyclic Chromatic Index, 1,000d UB +983d over [NW2026-55a]: Tier-1 5,000-level Polya supersolution; transfer inherits [KLS2026] Lemma 7; gamma_lb is cutoff obstruction only):
   cd ../wave26_wr99_c55a_acyclic_chromatic_1000digits
   python3 -B -O verify_c55a_independent.py cert_c55a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
   julia --startup-file=no verify_c55a_engine2.jl cert_c55a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

   # WR #100 (CENTURY MILESTONE!) — C_80a (Ising Perceptron Capacity, 1,000d BOTH sides: +940d UB & +900d LB; Tier-1 Gardner root bracket; transfer inherits [DS2025] Prop. 1.3 & [Shm2026] Thm 1.1):
   cd ../wave26_wr100_c80a_ising_perceptron_1000digits
   python3 -B -O verify_c80a_independent.py cert_c80a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
   julia --startup-file=no verify_c80a_engine2.jl cert_c80a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)
   ```
   *(Exact endpoints & receipts: [`wave26_wr98_c41a_moving_sofa_3000digits/README.md`](teorth_world_records/wave26_wr98_c41a_moving_sofa_3000digits/README.md) · [`wave26_wr99_c55a_acyclic_chromatic_1000digits/README.md`](teorth_world_records/wave26_wr99_c55a_acyclic_chromatic_1000digits/README.md) · [`wave26_wr100_c80a_ising_perceptron_1000digits/README.md`](teorth_world_records/wave26_wr100_c80a_ising_perceptron_1000digits/README.md) · Full `100/100` guide: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md) · `v2.17` release notes: [`RELEASE_NOTES_v2.17.md`](RELEASE_NOTES_v2.17.md).)*
5. **LIVE `v2.16` WRs #94–#97: Verify `C_51a` (2,100d Unconditional LB), `C_21c` (1,000d: Unconditional Rouché LB + Disclosed Cond. `[Ray2026f]` Thm 2.2 UB), `C_48a` (3,000d Unconditional Two-Sided), & `C_59a` (1,000d Unconditional UB; ALL FOUR Strictly Ahead of Live `main` `5196f843`, `0` Open PRs!):**
   ```bash
   # WR #94 — C_51a (Erdos #513 Maximum-Term Constant, +2,000d over [Tir2026-51a-v2] LB & +2,083d over [Du2026-51a]):
   cd teorth_world_records/wave24_wr94_c51a_erdos513_2100digits
   python3 -B -O verify_c51a_independent.py cert_c51a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
   julia --startup-file=no verify_c51a_engine2.jl cert_c51a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

   # WR #95 — C_21c (Davenport-Heilbronn de Bruijn-Newman, +880d unconditional LB & +970d cond. UB on [Ray2026f] Thm 2.2):
   cd ../wave24_wr95_c21c_davenport_heilbronn_1000digits
   python3 -B -O verify_c21c_independent.py cert_c21c.json       # Engine 1 (python-flint Arb, 10/10 NCs)
   julia --startup-file=no verify_c21c_engine2.jl cert_c21c.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

   # WR #96 — C_48a (1D Convex Sub-Gaussian [DP2026], 3,000 digits, width 10^-3000, +2,995d on BOTH sides):
   cd ../wave25_wr96_c48a_subgaussian_3000digits
   python3 -B -O verify_c48a_independent.py cert_c48a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
   julia --startup-file=no verify_c48a_engine2.jl cert_c48a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

   # WR #97 — C_59a (Bohr Radius for the Bidisc K_2, +900d over [Tir2026-59a-v3] UB & +961d over [Feng2026g]):
   cd ../wave25_wr97_c59a_bidisc_bohr_1000digits
   python3 -B -O verify_c59a_independent.py cert_c59a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
   julia --startup-file=no verify_c59a_engine2.jl cert_c59a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)
   ```
   *(Exact endpoints & receipts: [`wave24_wr94_c51a_erdos513_2100digits/README.md`](teorth_world_records/wave24_wr94_c51a_erdos513_2100digits/README.md) · [`wave24_wr95_c21c_davenport_heilbronn_1000digits/README.md`](teorth_world_records/wave24_wr95_c21c_davenport_heilbronn_1000digits/README.md) · [`wave25_wr96_c48a_subgaussian_3000digits/README.md`](teorth_world_records/wave25_wr96_c48a_subgaussian_3000digits/README.md) · [`wave25_wr97_c59a_bidisc_bohr_1000digits/README.md`](teorth_world_records/wave25_wr97_c59a_bidisc_bohr_1000digits/README.md) · `v2.16` release notes: [`RELEASE_NOTES_v2.16.md`](RELEASE_NOTES_v2.16.md).)*
6. **LIVE `v2.15` WRs #92 & #93: Verify `C_16a` (2,058 Shared Frac Digits, Width `3 × 10^-2060`, 100% Unconditional Tier 1) & `C_21b` (1,000 Certified Digits, Width `10^-1000`, Unconditional Tier-1 Rouché LB + Disclosed Conditional 2D Krawczyk UB; BOTH Strictly Ahead of Live `main` `5196f843`, `0` Open PRs!):**
   ```bash
   # WR #92 — C_16a (Brezis-Gallouet-Wainger on T^2, +1,938d over [Tir2026-16a-v2] LB & +2,008d over [Du2026-16a] UB):
   cd teorth_world_records/wave23_wr92_c16a_bgw_2058digits
   python3 -B -O verify_c16a_independent.py cert_c16a.json   # Engine 1 (python-flint Arb, 10/10 NCs)
   julia --startup-file=no verify_c16a_engine2.jl cert_c16a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

   # WR #93 — C_21b (Epstein Zeta Q_15 de Bruijn-Newman, +950d unconditional LB & +970d cond. UB on [Ray2026e] Thm 2.1):
   cd ../wave23_wr93_c21b_epstein_1000digits
   python3 -B -O verify_c21b_independent.py cert_c21b.json   # Engine 1 (python-flint Arb, 10/10 NCs)
   julia --startup-file=no verify_c21b_engine2.jl cert_c21b.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)
   ```
   *(Exact endpoints & receipts: [`wave23_wr92_c16a_bgw_2058digits/README.md`](teorth_world_records/wave23_wr92_c16a_bgw_2058digits/README.md) · [`wave23_wr93_c21b_epstein_1000digits/README.md`](teorth_world_records/wave23_wr93_c21b_epstein_1000digits/README.md) · `v2.15` release notes: [`RELEASE_NOTES_v2.15.md`](RELEASE_NOTES_v2.15.md).)*
7. **LIVE `v2.14` WR #91: Verify `C_83a` (Wirsing Constant — 1,087 Shared Certified Decimal Digits, Width `252 × 10^-1090`, 100% Unconditional Tier 1, Strictly Ahead of Live `main` `5196f843` `[Tir2026-83a-v2]` by `+483` Digits / `≈ 6.311 × 10^482 ×` Narrower, `0` Open PRs!):**
   ```bash
   cd teorth_world_records/wave20_wr91_c83a_wirsing_1087digits
   # Engine 1 (Zero-Float, Zero-Assert python-flint Arb under -B -O; 10/10 NCs):
   python3 -B -O verify_c83a_independent.py cert_c83a.json
   # Engine 2 (Independent Zero-Float Julia Arblib.jl; 10/10 NCs):
   julia --startup-file=no verify_c83a_engine2.jl cert_c83a.json
   ```
   *(Certificate SHA-256 `4482ee4d0cc3ea4e6873fdf530aac7a550e51f12cdf04a2796c5007be9d62248`; summary with exact 1,090-digit endpoints: [`teorth_world_records/wave20_wr91_c83a_wirsing_1087digits/README.md`](teorth_world_records/wave20_wr91_c83a_wirsing_1087digits/README.md) · `v2.14` release notes: [`RELEASE_NOTES_v2.14.md`](RELEASE_NOTES_v2.14.md).)*
8. **Verify Hunter Nu Pass-2 World Records (`100 / 100` Certified `teorth` WRs Across `80` Constants [`14` Both Sides]; Zero Floats, Zero `assert`s, Zero-Import Julia; `WR #87` `C_36a` STILL STRICTLY LIVE WR AHEAD OF `5196f843`!):**
   ```bash
   cd teorth_world_records/wave18_hunter_nu_pass2_wrs87_90
   python3 -B -O wr87_c36a/verify_c36a_ub_independent.py wr87_c36a/c36a_ub_cert.json # stdout SHA-256: c1d8c0cb... (LIVE WR vs 5196f843!)
   python3 -B -O wr88_c95a/verify_c95a_ub_independent.py wr88_c95a/c95a_ub_cert.json # stdout SHA-256: 5c0bb9b5... (valid Dec-18 WR, superseded Dec 20)
   python3 -B -O wr89_c22b/verify_c22b_ub_independent.py wr89_c22b/c22b_ub_cert.json # stdout SHA-256: 4c6e2f15... (valid Dec-18 WR, superseded Dec 20)
   python3 -B -O wr90_c90a/verify_c90a_ub_independent.py wr90_c90a/c90a_ub_cert.json # stdout SHA-256: f63b83bc... (valid Dec-18 WR, superseded Dec 20)
   julia --startup-file=no wr87_c36a/verify_c36a_ub_engine2.jl wr87_c36a/c36a_ub_cert.json
   julia --startup-file=no wr88_c95a/verify_c95a_ub_engine2.jl wr88_c95a/c95a_ub_cert.json
   julia --startup-file=no wr89_c22b/verify_c22b_ub_engine2.jl wr89_c22b/c22b_ub_cert.json
   julia --startup-file=no wr90_c90a/verify_c90a_ub_engine2.jl wr90_c90a/c90a_ub_cert.json
   ```
   *(Referee #40 Pass 2 `4/4 SOUND_VERIFIED`: `6/6` Pass-1 defects `R40-B1`–`R40-B6` closed, `80/80` NIST SHA-256 vectors, `194/194` built-in NCs, `158/158` hostile PoC & deep-JSON regressions REJECTED with `0 B` stderr, `4/4` 3-way cross-OS bit-identical, peak WSL RSS `813.5 MiB <= 2,048 MiB`. Referee #40 Pass-2 verdict: [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md).)*
9. **Verify Prior Tier-1 & Batch-21 Lean 4.33.1 Modules (`281` Total Standalone Modules · `209,863` Lines · `6,829` Decls · `0 sorry` · `0 native_decide`) & `119 / 119` UNIQUE LIVE CI-Green `lefttosolve` PRs (`111` MERGED, `8` Open CI-Green, `0` Rejected, `0` Pending-CI; `120` PR `.lean` Files = `401` Total `.lean` Files):**
   ```bash
   # Tier-1 Breakthrough Closures (#250-#252; PR #329437 CI Run 50725437832 accepted):
   lake env lean lean4_modules/33_wave18_tier1_closer/Mo389948AbelianPushforward.lean
   lake env lean lean4_modules/33_wave18_tier1_closer/HesseGroupLawKernelCore.lean
   lake env lean lean4_modules/33_wave18_tier1_closer/TeorthC103aHeilbronnWR.lean

   # Batch 21 (#245-#249; ALL 5/5 PRs #329428-#329433 LIVE CI-GREEN incl. #329433 Run 50739901407):
   lake env lean lean4_modules/32_wave18_lefttosolve_batch21/Mo67057UniformThueEquationsReduction.lean
   lake env lean lean4_modules/32_wave18_lefttosolve_batch21/Mo271702SecondStagePrimeGapDensityReduction.lean
   lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA216063AdjacentDigitFreePowersReduction.lean
   lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA329415LexSevenWindowPrimeSumsReduction.lean
   lake env lean lean4_modules/32_wave18_lefttosolve_batch21/OeisA217016SmoothGapGoldbachBroadhurstReduction.lean
   ```
   *(All `119 / 119` unique live CI-green `lefttosolve2/open-math-agents` PR files **as of the `v2.34` census snapshot `2026-12-25T10:30:29Z`, taken before the census query** `#304537`..`#338458` [`111` MERGED, `8` Open CI-Green, `119 / 119` LIVE CI-GREEN, `0` Rejected, `0` Pending-CI; merged/open split as observed at the snapshot instant (`#338458` merged `97` s later; the `119` total is invariant under later merges); **all `119` live payloads bundled here — `0` deferred**; `2` self-closed superseded drafts `#333194` → `#333501` & `#335181` → `#335227`] and queued PR #6 `oeis-a362006.R1.H1.lean` are bundled under [`audits_and_manifests/lefttosolve_submissions/`](audits_and_manifests/lefttosolve_submissions/). Full `283`-module & `120`-PR guide: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_44.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_44.md) · Tier-1 report: [`audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md`](audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md) · Batch 21 report: [`audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_21_REPORT.md`](audits_and_manifests/lefttosolve_submissions/AUTONOMOUS_BATCH_21_REPORT.md).)*
10. **Verify Wave-18S Hunter Mu World Records (`WR #83` – `WR #86`: `C_9a`, `C_22c`, `C_18a`, `C_102a`, LIVE in `v2.7`):**
   ```bash
   cd teorth_world_records/wave18_hunter_mu_wrs83_86
   python3 -B -O c9a_lb/verify_c9a_lb_independent.py     c9a_lb/c9a_lb_cert.json     # stdout SHA-256: f5a1919e...
   python3 -B -O c22c_ub/verify_c22c_ub_independent.py   c22c_ub/c22c_ub_cert.json   # stdout SHA-256: 93edafb2...
   python3 -B -O c18a_ub/verify_c18a_ub_independent.py   c18a_ub/c18a_ub_cert.json   # stdout SHA-256: 1329acc4...
   python3 -B -O c102a_ub/verify_c102a_ub_independent.py c102a_ub/c102a_ub_cert.json # stdout SHA-256: 37e96827...
   ```
11. **Verify Wave-18P Hunter Lambda (`WR #79`–`#82`) & Wave-18N Hunter Kappa (`WR #75`–`#78`):**
   ```bash
   cd teorth_world_records/wave18_hunter_lambda_wrs79_82
   python3 -B -O c84b_ub/verify_c84b_ub_independent.py c84b_ub/c84b_ub_cert.json
   python3 -B -O c4c_ub/verify_c4c_ub_independent.py   c4c_ub/c4c_ub_cert.json
   python3 -B -O c13a_ub/verify_c13a_ub_independent.py c13a_ub/c13a_ub_cert.json
   python3 -B -O c94a_ub/verify_c94a_ub_independent.py c94a_ub/c94a_ub_cert.json
   ```
12. **Verify MIPLIB 2017 `ns1690781` Exact-Rational Dual Bound World Record (`-932.6852757600417`, `0.31995%` Gap) & `1,403 / 1,404` `viprchk` Certification:**
   Download official `ns1690781.mps.gz` from `https://miplib.zib.de/` (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:
   ```bash
   python3 -B -O miplib2017_zib_package/ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
     --raw-mps ns1690781.mps.gz \
     --run-sub-verifiers \
     --require-world-record \
     --check-manifest
   ```
   *(Full guide: [`miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md`](miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md).)*
13. **Verify Paper 11 (`Frontier Certified Math Software Stack`, `26` pp.):**
   ```bash
   pdftotext papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf - | head -n 40
   ```
   *(PDF: [`papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf) · LaTeX: [`paper11_frontier_certified_math_stack.tex`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.tex) · BibTeX: [`references.bib`](papers/paper11_frontier_certified_math_stack/references.bib).)*
