# NTUA Certified Mathematical Breakthroughs Archive (`v2.24` — The 110-PR Milestone & Fractional Harmonic Analyticity, December 22, 2026)

[![Zenodo v1.7 Live DOI](https://img.shields.io/badge/Zenodo%20v1.7%20DOI-10.5281%2Fzenodo.25316224-007ec6.svg)](https://doi.org/10.5281/zenodo.25316224)
[![Zenodo Concept DOI](https://img.shields.io/badge/Zenodo%20Concept%20DOI-10.5281%2Fzenodo.25161966-blue.svg)](https://doi.org/10.5281/zenodo.25161966)
[![teorth/optimizationproblems](https://img.shields.io/badge/teorth%2Foptimizationproblems-100%2F100%20Across%2080%20Constants%20%C2%B7%2012%20LIVE%20WRs-brightgreen.svg)](teorth_world_records/)
[![MIPLIB 2017](https://img.shields.io/badge/MIPLIB%202017-5%20Closures%20%2B%20ns1690781%20Exact%20WR-success.svg)](miplib2017_zib_package/)
[![Lean 4.33.1](https://img.shields.io/badge/Lean%204.33.1-253%20modules%20%C2%B7%20110%2F110%20CI--Green%20PRs%20%C2%B7%2088%20Merged%20%C2%B7%200%20sorry-brightgreen.svg)](lean4_modules/)
[![Refereed Papers](https://img.shields.io/badge/Papers%20%26%20Proposals-11%20Papers%20%2B%20DAIDALOS%20v2.2-brightgreen.svg)](papers/)
[![License](https://img.shields.io/badge/License-CC--BY--4.0%20%2F%20MIT-informational.svg)](LICENSE)

**Author:** Stylianos Iordanis — National Technical University of Athens (NTUA · [`stjordanis@mail.ntua.gr`](mailto:stjordanis@mail.ntua.gr))  
**ORCID:** [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)  
**The 110-PR Milestone & Fractional Harmonic Analyticity Priority GitHub Release (`v2.24` — [Release Notes](RELEASE_NOTES_v2.24.md)):**
1. **NEW `v2.24` 110-PR MILESTONE & FRACTIONAL HARMONIC ANALYTICITY — `110 / 110` UNIQUE LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs (`88` MERGED, `22` Open CI-Green, `0` Rejected, `0` Pending-CI; `1` Self-Closed Superseded Draft `#333194` Replaced by `#333501`; `111` Bundled PR `.lean` Files, `120,306` L) & `253` Untouched Standalone Lean `4.33.1` Modules (`173,405` L · `5,705` Decls) = `364` Total `.lean` Files (`293,711` L, `+7,953` L New):**
   - **NEW `v2.24` NONLOCAL ELLIPTIC PDE FLAGSHIP TIER-1 PROOF — `mo-500179` (`7,953` lines, `523,373` B = `511.11` KiB, `134` proved decls, PR [`#334276`](https://github.com/lefttosolve2/open-math-agents/pull/334276) LIVE & UPSTREAM CI GREEN IN `4m 21s` — 110TH UNIQUE LIVE CI-GREEN PR!):** First-ever machine-checked Lean `4.33.1` formalization of MathOverflow #500179 (*Real analyticity of weakly `s`-harmonic functions* — every weakly `s`-harmonic function $u$ on the open unit ball $B_1(0) \subset \mathbb{R}^n$ ($n > 0$, $0 < s < 1$) with weighted integrability $u / (1 + \|x\|^{n + 2s}) \in L^1(\mathbb{R}^n)$ agrees a.e. on $B_1(0)$ with a real-analytic function $v$ on $B_1(0)$; classical nonlocal elliptic regularity theorem; sole proof PR on `mo-500179`, `0` competing open PRs): Vieta quadrature & polar-coordinate fractional Poisson normalization / torsion fractional Laplacian (`poisson_1d_sum_eq_Cs`/`torsion_1d_eq_Cs`/`poissonKernel_integral_eq_one`/`torsion_fractionalLaplacian_eq`), sphere-inversion Kelvin transform & extended Poisson kernel fractional Laplacian (`sInv`/`riesz_pv_eq_zero`/`poissonKernelExt_fractionalLaplacian_eq`), boundary continuity + Fubini pointwise `s`-harmonicity + maximum principle + smooth Poisson representation (`continuous_poissonExt`/`poissonExt_fractionalLaplacian_eq_zero`/`fractionalLaplacian_max_principle`/`smooth_poisson_representation`), smooth bump mollification + $L^1_{2s}$ convergence + radius-averaged singularity-free Poisson kernel (`mollify_testKernel_eq_zero`/`avgPoissonKernel_bound`/`ae_eq_avgPoissonRep_on_ball`), and explicit multilinear power-series expansion + exhaustion gluing (`pqMLM`/`pTMLM`/`analyticOnNhd_avgPoissonRep`/`analytic_of_weak_fractional_harmonic`/`OMA.solution`). Head `598795fce068`, remote blob `ff14e420...` bit-identical (`a2784c84...`), upstream CI `check` Run [`51062465731`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51062465731) / Job [`157662027591`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51062465731/job/157662027591) **`completed/success`** (`4m 12s` job / `4m 21s` run, `14/14` steps green, `"verdict": "accepted"`, `OMA guard: ok`, `0` errors; official artifact archived bit-identically at [`pr_334276_verdict.json`](audits_and_manifests/lefttosolve_submissions/pr_334276_verdict.json), non-blocking Mathlib deprecation/linter warnings logged in `verdict.json` tail), `[propext, Classical.choice, Quot.sound]` (honestly noting `nanoda_bin` full-Mathlib PDE/Bochner DAG exceeds `<= 2 GiB` WSL RSS cap, matching `mo-93456`, `mo-433240` & `mo-386537`, and is NOT claimed as dual-kernel verified) ([`proofs/mo-500179.lean`](audits_and_manifests/lefttosolve_submissions/proofs/mo-500179.lean) · [`pr_334276_verdict.json`](audits_and_manifests/lefttosolve_submissions/pr_334276_verdict.json) · [Report](audits_and_manifests/lefttosolve_submissions/MO500179_FLAGSHIP_REPORT.md)).
   - **LIVE `v2.23` ELLIPTIC PDE FLAGSHIP TIER-1 PROOF — `mo-93456` (`8,441` lines, `516,010` B = `503.92` KiB, `173` proved decls, PR [`#334930`](https://github.com/lefttosolve2/open-math-agents/pull/334930) LIVE & UPSTREAM CI GREEN ON SHOT #1 IN `3m 51s`!):** First-ever machine-checked Lean `4.33.1` formalization of MathOverflow #93456 (*Analytic extension of harmonic functions with Robin boundary data* — Morrey–Nirenberg boundary analyticity for harmonic $u \in C^1(\overline{D}) \cap C^2(D)$ on open $D \subset \mathbb{R}^d$ ($d > 0$) with real-analytic boundary and Robin data $\partial_\nu u = \lambda u$; `0`-open-PR uncontested target): multi-index calculus & star-domain Cauchy extension (`Yy`/`Va`/`Ym`), half-cube Sobolev $L^2 \to L^\infty$ embedding (`W8`), 1D closure (`Uc`) + interior harmonic analyticity (`Xa`/`Vg`) + local-to-global patching (`Yx`), analytic boundary flattening into elliptic divergence-form Robin system (`Zo`/`V2`/`V5`/`Wn`/`Xr`), iterated tangential difference quotients & nested cutoffs (`Yg`/`Zw`/`Z8`/`Zq`), concentric tangential Caccioppoli induction (`Wi`/`W9`), elliptic normal-derivative bootstrap (`Xv`/`V7`), local boundary analytic extension (`Xf`), and global assembly (`mo_93456_main`/`OMA.solution`). Head `627c3a8713cb`, remote blob `6507eed2...` bit-identical (`4350fea1...`), upstream CI `check` Run [`51046232958`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51046232958) / Job [`157606630616`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51046232958/job/157606630616) **`completed/success` on Shot #1** (`3m 44s` job / `3m 51s` run, `"verdict": "accepted"`, `OMA guard: ok`, `0` errors; non-blocking Mathlib linter warnings logged in `verdict.json` tail), `[propext, Classical.choice, Quot.sound]` (honestly noting `nanoda_bin` full-Mathlib PDE/Bochner DAG exceeds `<= 2 GiB` WSL RSS cap, matching `mo-433240` & `mo-386537`, and is NOT claimed as dual-kernel verified) ([`proofs/mo-93456.lean`](audits_and_manifests/lefttosolve_submissions/proofs/mo-93456.lean) · [Report](audits_and_manifests/lefttosolve_submissions/MO93456_FLAGSHIP_REPORT.md)).
   - **LIVE `v2.22` DUAL-KERNEL FLAGSHIP TIER-1 PROOF — `mo-186183` (`2,710` lines, `135,865` B = `132.68` KiB, `139` proved decls, PR [`#333778`](https://github.com/lefttosolve2/open-math-agents/pull/333778) LIVE & UPSTREAM CI GREEN + Rust `nanoda_bin` Dual-Kernel Certified!):** First-ever dual-kernel machine-checked Lean `4.33.1` + Rust `nanoda_bin` formalization of MathOverflow #186183 (*Algebraicity of a ratio of Jacobi theta constants*: `∀ n : ℕ, 0 < n → let q := -exp(-π√n); theta3 q ≠ 0 ∧ IsAlgebraic ℚ (theta2 q / theta3 q)`; `0`-open-PR uncontested target): Jacobi theta identities (`jacobi_quartic_identity`/`E4_eq_theta8`/`discriminant_eq_theta24`), modular lambda lifting (`th3_ne_zero`/`lam_jInv_poly_eq_zero`/`isAlgebraic_lam_of_isAlgebraic_jInv`), rational `q`-expansions (`E4_Q`/`E6_Q`/`Delta_Q`/`qJ_Q`/`qExpansion_qJ_fn`), Hermite Normal Form Hecke orbits (`HnfMat`/`exists_hnf`/`unique_hnf`/`hnfRightActEquiv`), cyclotomic Galois invariance (`galois_fixed_hecke_coeffs`), modular polynomials `Φ_n(X, Y)` over `ℚ` (`heckePoly`/`exists_rat_poly_of_mul_delta_pow`/`exists_modular_poly`), and CM singular moduli algebraicity (`jInv_at_I`/`norm_jInv_bounds_atImInfty`/`jInv_imagPt_sqrt_isAlgebraic`/`main_proof`). Head `3c93ff203f2f`, remote blob `c8241920...` bit-identical (`c278a177...`), upstream CI `check` Run [`50954642637`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50954642637) / Job [`157302230589`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50954642637/job/157302230589) **`completed/success`** (`2m 51s`, `"verdict": "accepted"`, `OMA guard: ok`, `0` errors, `0` warnings), `[propext, Classical.choice, Quot.sound]`, Lean `4.33.1` (`maxSynthPendingDepth=1, 2`, `0` errs / `0` warns / `0` sorry), **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 72267 declarations with no typechecker errors`** (`9,575,602` exprs, `130.9 s`, `573.4 MiB` RSS) ([`proofs/mo-186183.lean`](audits_and_manifests/lefttosolve_submissions/proofs/mo-186183.lean) · [Report](audits_and_manifests/lefttosolve_submissions/MO186183_FLAGSHIP_REPORT.md)).
   - **LIVE `v2.21` PSEUDO-RIEMANNIAN PDE FLAGSHIP TIER-1 PROOF — `mo-433240` (`8,419` lines, `517,190` B = `505.07` KiB, `115` proved decls, PR [`#333663`](https://github.com/lefttosolve2/open-math-agents/pull/333663) LIVE & UPSTREAM CI GREEN!):** First-ever machine-checked Lean `4.33.1` formalization of the classical Myers–Steenrod / Calabi–Hartman / Taylor smoothness theorem for `C¹` pseudo-Riemannian isometries (MathOverflow #433240; `0`-open-PR uncontested target): compactly supported radial mollifiers (`stdBump`/`mollify`), weak-derivative `C¹` characterization (`contDiffOn_one_of_continuous_hasWeakPartial`), spectral normalization (`exists_normalized_local_isometry`), cofactor divergence identities (`weak_cofactor_smooth_test`/`decouple_weak_cofactor`), partial graph swap `Φ(x)=(x_+, f_-(x))` (`exists_partialGraphSwapData`), Nirenberg `W^{2,2}` difference-quotient regularity (`exists_H_weak_second_derivs`), smooth contraction transfer (`swap_contraction_derivs`/`exists_fixedPoint_swap_approx`/`exists_inverted_swap_approx`/`exists_f_W22_of_H_W22`), distributional Koszul `C¹ ⇒ C² ⇒ C^∞` bootstrap (`isom_term2_tendsto`/`contDiffAt_infty_of_normalized`/`contDiffAt_infty_of_local_isometry`), and smooth manifold chart assembly (`metric_in_chart_props`/`isometry_chart_pullback_eq`/`contMDiffAt_infty_of_pseudoRiemannian_isometry`). Head `25fcc8df68f4`, remote blob `3f740bb4...` bit-identical (`34b36d31...`), upstream CI `check` Run [`50951092588`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50951092588) / Job [`157290376258`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50951092588/job/157290376258) **`completed/success`** (`4m 16s`, `"verdict": "accepted"`, `OMA guard: ok`), `[propext, Classical.choice, Quot.sound]`, pure-kernel Lean `4.33.1` (`maxSynthPendingDepth=1, 2, 3`, `0` errs / `0` sorry / `8` non-blocking Mathlib linter warnings logged in `verdict.json`; honestly noting `nanoda_bin` smooth-manifold + Bochner-integral DAG exceeds `<= 2 GiB` WSL RSS cap, matching `mo-386537`) ([`proofs/mo-433240.lean`](audits_and_manifests/lefttosolve_submissions/proofs/mo-433240.lean) · [Report](audits_and_manifests/lefttosolve_submissions/MO433240_FLAGSHIP_REPORT.md)).
   - **LIVE `v2.20` DUAL-KERNEL FLAGSHIP TIER-1 PROOF — `mo-258206` (`6,904` lines, `395,845` B = `386.57` KiB, `209` decls, PR [`#333612`](https://github.com/lefttosolve2/open-math-agents/pull/333612) LIVE & UPSTREAM CI GREEN + Rust `nanoda_bin` Dual-Kernel Certified!):** Complete, self-contained modular-form / CM hypergeometric algebraicity proof resolving **unanswered 2016 MathOverflow question #258206 by Tito Piezas III** (*Algebraicity of the three Ramanujan–Sato hypergeometric series `₂F₁(a, a; a + 1/2; -α)` for `a ∈ {1/3, 1/4, 1/6}` and all integers `N > 1`*; `0`-open-PR uncontested target): Euler integral Picard–Fuchs ODE & Wronskian uniqueness (`hypergeom_eq_linear_phi`), computable pure-`ℤ`/`ℚ` `q`-expansion engine, Ramanujan's differential identities (`ramanujan_D_E2`/`ramanujan_D_E4`/`ramanujan_D_E6`), `Γ₀(2)`/`Γ₀(3)` Sturm bounds & four Master Level-2/3 modular identities, Galois-free HNF modular polynomials & CM algebraicity of `j(τ₃ N)`, `αI`, `αII`, `αIII` & all four Dedekind eta ratios, positive real eta calculus (`R_half`/`R_one`), exact `E₂` CM boundary values, and full evaluation across Cases III, II, I. Head `a94a552a1fc7`, remote blob `1f13cdb0...` bit-identical (`89f550d5...`), upstream CI `check` Run [`50940236669`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50940236669) **`completed/success`** (`3m 18s`, `"verdict": "accepted"`, `OMA guard: ok`), `[propext, Classical.choice, Quot.sound]`, **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 67252 declarations with no typechecker errors`** (`8,996,759` exprs, `139.4 s`, `608.3 MiB` RSS) ([`proofs/mo-258206.lean`](audits_and_manifests/lefttosolve_submissions/proofs/mo-258206.lean) · [Report](audits_and_manifests/lefttosolve_submissions/MO258206_FLAGSHIP_REPORT.md)).
   - **LIVE `v2.19` DUAL-KERNEL FLAGSHIP TIER-1 PROOF — `mo-426338` (`9,194` lines, `523,586` B, `239` decls, PR [`#333501`](https://github.com/lefttosolve2/open-math-agents/pull/333501) LIVE & UPSTREAM CI GREEN + Rust `nanoda_bin` Dual-Kernel Certified!):** First-ever machine-checked Lean `4.33.1` formalization of MathOverflow #426338 (*Rank-one elliptic curves of prime conductor have trivial rational torsion*; `0`-open-PR uncontested target, completely Mazur-free from first principles: global minimal integral models, Hasse bounds at $q \in \{2,3,5,7\}$, Tate normal form $\ell = 7, p = 2$ elimination, height-based 2-descent & Setzer–Neumann classification, explicit 3-/5-isogeny reduction to `11a3`/`19a3`/`37b3`, and monogenic cubic number-field 2-descent via `CR` + `CR.g64` [`grid64Check`, minified as `CR.g64` at `proofs/mo-426338.lean:6678`]). Head `4ce7893aa27c` (cleanly supersedes self-closed `#333194`), remote blob `cffd7f62...` bit-identical (`35dfd6f3...`), upstream CI `check` Run [`50931321826`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50931321826) **`completed/success`** (`"verdict": "accepted"`, `OMA guard: ok`), `[propext, Classical.choice, Quot.sound]`, **zero-shared-code Rust `nanoda_bin v0.4.33`: `Checked 38743 declarations with no typechecker errors`** (`8,402,566` exprs, `81.87 s`, `703.7 MiB` RSS) ([`proofs/mo-426338.lean`](audits_and_manifests/lefttosolve_submissions/proofs/mo-426338.lean) · [Report](audits_and_manifests/lefttosolve_submissions/MO426338_FLAGSHIP_REPORT.md)).
   - **LIVE `v2.19` RIEMANNIAN GEOMETRY FLAGSHIP TIER-1 PROOF — `mo-386537` (`6,206` lines, `355,650` B, `108` decls, PR [`#333335`](https://github.com/lefttosolve2/open-math-agents/pull/333335) LIVE & UPSTREAM CI GREEN!):** First-ever machine-checked Lean `4.33.1` formalization of MathOverflow #386537 / Hedicke–Minguzzi–Schinnerl–Steinbauer–Suhr (`arXiv:2105.08998`: *Stability of minimizing geodesics does not imply geodesic convexity*; `0`-open-PR uncontested target): Part 1 smooth 2D conformal catenoid $ds^2 = 4e^{4u}\,du^2 + 4e^{2u}\,dy^2$ via Goldschmidt excursion + Arzelà–Ascoli; Part 2 `C¹` autonomous ODE flow differentiability, local `exp` diffeomorphism, Gauss's Lemma, normal-annulus Pythagorean coercivity, local non-branching & maximal-agreement continuation. Head `f461377bfdff`, remote blob `dc349c55...` bit-identical (`779d7dec...`), upstream CI `check` Run [`50913215773`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50913215773) **`completed/success`** (`"verdict": "accepted"`, `OMA guard: ok`), `[propext, Classical.choice, Quot.sound]`, pure-kernel Lean `4.33.1` (`maxSynthPendingDepth=1, 2, 3`, `0` errs / `0` warns / `0` sorry; honestly noting `nanoda_bin` NDJSON export hit `320.4 MB` smooth-manifold DAG limit and was bounded cleanly) ([`proofs/mo-386537.lean`](audits_and_manifests/lefttosolve_submissions/proofs/mo-386537.lean) · [Report](audits_and_manifests/lefttosolve_submissions/MO386537_FLAGSHIP_REPORT.md)).
   - Joins LIVE `v2.18` flagships **`mo-447394`** (`9,058` L, PR [`#332607`](https://github.com/lefttosolve2/open-math-agents/pull/332607) Run [`50846931924`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50846931924), Beukers Thm 3 `Irrational period`), **`mo-508919`** (PR [`#332374`](https://github.com/lefttosolve2/open-math-agents/pull/332374) Run [`50832012635`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50832012635), `[propext]` ONLY, Rust `nanoda_bin` `1,323` decls), **`TeorthWR_C88b_rescued.lean`** (Tier 2, zero Mathlib, Rust `nanoda_bin` `2,183` decls; NOT a new WR), **`mo-389948`** (PR [`#329437`](https://github.com/lefttosolve2/open-math-agents/pull/329437) Run [`50725437832`](https://github.com/lefttosolve2/open-math-agents/actions/runs/50725437832), smooth projective Fermat/Hesse cubic abelian variety group scheme), Rust `nanoda_bin` audits of **`HesseGroupLawKernelCore.lean`** (`2,482` decls) & **`TeorthC103aHeilbronnWR.lean`** (`1,946` decls), and all `100` CI-green reduction PRs (`#304537`..`#329433`) + queued PR #6 (`oeis-a362006.R1.H1.lean`) = **`111` bundled PR `.lean` files** (`120,306` L).
2. **HISTORIC CENTURY MILESTONE (`v2.17`, 100% Untouched) — `100 / 100` Dual-Verified `teorth/optimizationproblems` World Records Across `80` Distinct Constants (`14` Held on BOTH Sides, `0` Retractions Across `26` Independent Referee Suites) — Headlined by `WR #98` `C_41a` (`3,000`d), `WR #99` `C_55a` (`1,000`d), & `WR #100` `C_80a` (`1,000`d BOTH Sides!) & `12` Live Uncontested WRs:**
   - **`WR #98` — `C_41a` (Moving Sofa Constant, 80th Distinct Constant & 14th Both-Sides):** Self-contained 5-pillar proof certifying **`3,000` fractional digits (`width = 10^-3000`, matching all `85/85` OEIS `A128463` digits; `0` open PRs)** — **Lower Bound (`+2,995`d over live `[Gerver1992]` `2.2195`) is 100% Unconditional Tier 1**, while **companion Upper Bound (`+2,995`d) is explicitly disclosed conditional on `[Baek2024]`**; dual zero-float verified on Windows `python-flint Arb` (`python3 -B -O`, `0` `assert`s) AND WSL Linux `Julia 1.12.7` `Arblib.jl` (`387.28 MiB` peak RSS, **`10 / 10` NCs REJECTED on BOTH engines**).
   - **`WR #99` — `C_55a` (Coefficient of the Acyclic Chromatic Index):** 5,000-level coupled Pólya vector supersolution certifying **`1,000` fractional digits UB (`+983` new digits strictly below live `[NW2026-55a]` 17d; `0` open PRs)** — **supersolution & `[Rex2026]` cutoff bracket are Unconditional Tier 1**, **graph-coloring transfer explicitly inherits `[KLS2026]` Lemma 7**, and **`2 + gamma_lb` is strictly the `[Rex2026]` test cutoff obstruction (NOT a lower bound on `C_55a`)**; dual zero-float verified (`705.65 MiB` peak RSS, **`10 / 10` NCs REJECTED on BOTH engines**).
   - **`WR #100` (CENTURY MILESTONE!) — `C_80a` (Ising Perceptron Capacity Threshold):** Analytic-strip Poisson summation + Envelope Theorem (**ZERO black-box integrators**) certifying **`1,000` fractional digits on BOTH sides (`width = 10^-1000`; `+940`d UB below `[NW2026-80a]` 60d AND `+900`d LB above `[Tir2026-80a-v2]` 100d; `0` open PRs)** — **scalar Gardner root bracket is Unconditional Tier 1**, **capacity transfer inherits `[DS2025]` Prop. 1.3 & `[Shm2026]` Thm 1.1**; dual zero-float verified (`390.43 MiB` peak RSS, **`10 / 10` NCs REJECTED on BOTH engines**).
   - Headlines **TWELVE STILL-LIVE UNCONTESTED WORLD RECORDS** verified against live `main` `5196f843` (`2026-12-21`, **`0` open PRs on all twelve**): **`WR #98` `C_41a` (`3,000`d)**, **`WR #96` `C_48a` (`3,000`d)**, **`WR #94` `C_51a` (`2,100`d)**, **`WR #92` `C_16a` (`2,058` frac d)**, **`WR #91` `C_83a` (`1,087`d)**, **`WR #100` `C_80a` (`1,000`d BOTH sides)**, **`WR #99` `C_55a` (`1,000`d UB)**, **`WR #93` `C_21b` (`1,000`d)**, **`WR #95` `C_21c` (`1,000`d)**, **`WR #97` `C_59a` (`1,000`d)**, **`WR #87` `C_36a <= 0.633131865`**, and **`WR #65` `C_89a <= 0.030138829`**!
3. **Academic Manuscripts (`11` Refereed Papers + DAIDALOS `v2.2`):** Includes **Paper 11 (`Frontier Certified Math Software Stack`, `26` pp., PDF + `.tex` + `references.bib`, `0` leaks, `0` `??`)** under [`papers/paper11_frontier_certified_math_stack/`](papers/paper11_frontier_certified_math_stack/) alongside all 10 prior refereed PDFs & DAIDALOS `v2.2`.
4. **Carry-Forward Untouched Certified Assets:** **MIPLIB 2017 `open-v31` `ns1690781` Exact-Rational Dual Lower Bound WR (`-512749152876815431 / 549755813888000 ≈ -932.6852757600417`, `0.31995%` gap, `1,403/1,404` `viprchk`, `5/5` `.vipr.gz` live; global optimality strictly open)** + **5 certified MIPLIB 2017 closures** + **`srg(85,42,20,21)` strict-LRAT closures** + Black-Hole Memgraph Waves 18H–18K receipts.  
*(Builds atop LIVE GitHub `v2.23` [`01e5f8b0`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.23) [Editorial Referee #53 `8/8 ACCEPT`, CI Run [`51055922542`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/51055922542) `completed/success`], LIVE GitHub `v2.22` [`ded5b361`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.22) [Editorial Referee #52 `8/8 ACCEPT`, CI Run [`50958608768`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50958608768) `completed/success`], LIVE `v2.21` [`41db58fa`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.21) [Editorial Referee #51 `8/8 ACCEPT`, CI Run [`50955619807`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50955619807) `completed/success`], LIVE `v2.20` [`0aad680d`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.20) [Editorial Referee #50 `8/8 ACCEPT`, CI Run [`50944658475`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50944658475) `completed/success`], LIVE `v2.19` [`314f5dff`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.19) [Editorial Referee #49 `8/8 ACCEPT`, CI Run [`50936786729`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50936786729) `completed/success`], LIVE `v2.18` [`8a8e36c4`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.18) [Editorial Referee #48 Pass-2 `8/8 ACCEPT`, CI Run [`50862634049`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/actions/runs/50862634049)], LIVE `v2.17` [`421b80b4`](https://github.com/stjordanis/ntua-certified-math-breakthroughs-2026/tree/v2.17) [Ref #47 `8/8 ACCEPT`], LIVE `v2.0`–`v2.16`, & LIVE Zenodo `v1.7` [`10.5281/zenodo.25316224`](https://doi.org/10.5281/zenodo.25316224).)*  
**Concept DOI (all versions):** [`https://doi.org/10.5281/zenodo.25161966`](https://doi.org/10.5281/zenodo.25161966)  
**Release Date:** December 22, 2026

---

> **Public Open-Mathematics Firewall (`CLEAN_ZERO_LEAK`):**  
> This public repository contains **100% pure public open mathematics**, **ZERO proprietary source code**, **ZERO confidential commercial documents**, and **ZERO compiled executables**. Every mathematical breakthrough, world-record bound, MIPLIB 2017 closure, exact `ns1690781` certificate, combinatorial non-existence proof, and formal theorem in this repository is **100% independently verifiable from scratch** using only the included mathematical witnesses, exact rational/combinatorial/VIPR/MIP certificates, standalone open-source zero-float verification scripts (`python3 -O`-hardened stdlib `fractions.Fraction`, pure-Python exact VIPR 1.0, pure-Python strict RUP LRAT, FLINT Arb, GNU GMP/MPFR, `mpmath.iv`, SymPy exact `Poly.gcd`, C99 `__int128`/GMP/MPFR, C++20 `__int128` DP, pure-Base zero-import Julia `Int128`/`BigInt`/MPFR, WolframScript 15.0), independent Rust kernel `nanoda_bin v0.4.33`, and **Lean 4.33.1** (`leanprover/lean4:v4.33.1` / Mathlib `v4.33.1`).

---

## Companion Public NTUA GitHub Repositories

This master archive is complemented by three dedicated standalone public repositories covering the knowledge graph, the 63-tool dual-verified proof stack, and the Mathlib Fermat/Hesse elliptic curve abelian variety formalization:

| Companion Repository | Public Focus | Link |
|---|---|---|
| **`black-hole-math-graph-universe`** | Sanitized `1.20M`-node / `2.87M`-edge multi-assistant mathematical knowledge graph, interactive explorer, zero-AI-token 4-engine cross-domain bridge miner (`30,485+` bridges), and companion technical papers | [`github.com/stjordanis/black-hole-math-graph-universe`](https://github.com/stjordanis/black-hole-math-graph-universe) |
| **`certified-math-stack`** | Dual-verified 63-tool zero-`sudo` frontier computer-assisted proof stack (`Lean 4.33.1` + Rust `nanoda_lib`, FLINT/Arb, VeriPB/CakePB, Julia CAP/SDP), portable `agentskills.io` bundles, and Paper 11 | [`github.com/stjordanis/certified-math-stack`](https://github.com/stjordanis/certified-math-stack) |
| **`hesse-elliptic-abelian-variety-lean4`** | First smooth projective Fermat/Hesse cubic elliptic curve abelian variety group scheme in Mathlib `4.33.1` (`mo-389948`) + Rust `nanoda_bin` dual-kernel verified algebraic core & $C_{103a} \ge 1/5558$ world record | [`github.com/stjordanis/hesse-elliptic-abelian-variety-lean4`](https://github.com/stjordanis/hesse-elliptic-abelian-variety-lean4) |

---

## Executive Highlights (`v2.24` — The 110-PR Milestone & Fractional Harmonic Analyticity)

| Pillar | Certified Result (`v2.24`, December 22, 2026) | Independent Verification & Audit Status | Directory |
|---|---|---|---|
| **NEW `v2.24` 110-PR MILESTONE: `253` Modules & `110 / 110` LIVE CI-GREEN `lefttosolve` PRs (`88` MERGED)** | **`253` standalone kernel-verified modules** (`173,405` lines · `5,705` proved declarations · `1,626` `#print axioms`) + **`110 / 110` UNIQUE LIVE CI-GREEN `lefttosolve2/open-math-agents` PRs (`88` MERGED, `22` Open CI-Green, `0` Rejected, `0` Pending-CI; `#333194` superseded by `#333501`; `111` PR `.lean` files, `120,306` L)** — adding **Nonlocal Elliptic PDE Flagship Tier-1 Proof `mo-500179`** (`7,953` L, `523,373` B, `134` proved decls, PR [`#334276`](https://github.com/lefttosolve2/open-math-agents/pull/334276), CI Run [`51062465731`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51062465731) `completed/success` in `4m 21s`, `0` errs, first-ever machine-checked Lean `4.33.1` formalization of interior real-analyticity for weakly `s`-harmonic functions on open balls; `nanoda_bin` full-Mathlib PDE/Bochner DAG exceeds `<= 2 GiB` WSL RSS cap matching `mo-93456`, `mo-433240` & `mo-386537`) atop `mo-93456` (`#334930`, `8,441` L, Shot #1 `3m 51s`), `mo-186183` (`#333778`, `2,710` L, Rust `nanoda_bin` `72,267` decls `0` errs), `mo-433240` (`#333663`, `8,419` L), `mo-258206` (`#333612`, Rust `nanoda_bin` `67,252` decls `0` errs), `mo-426338` (`#333501`, Rust `nanoda_bin` `38,743` decls `0` errs), `mo-386537` (`#333335`), `mo-447394` (`#332607`), `mo-508919` (`#332374`), `TeorthWR_C88b_rescued`, `mo-389948` (`#329437`), `HesseGroupLawKernelCore`, `TeorthC103aHeilbronnWR`, & Batches 1–21 | **`0 sorry` · `0 admit` · `0 native_decide` · `0` custom axioms** (`mo-508919`: `[propext]` ONLY; all others strictly inside `{propext, Classical.choice, Quot.sound}`); `-D maxSynthPendingDepth=2` (`mo-186183`: `1, 2`; `mo-433240` & `mo-386537`: `1, 2, 3`) & `-D maxHeartbeats=200000`, `#oma_guard`, & `tools/lint.py` verified; zero-shared-code Rust `nanoda_bin v0.4.33` dual-kernel PASS on `mo-186183` (`72,267` decls), `mo-258206` (`67,252` decls), `mo-426338` (`38,743` decls), `mo-508919` (`1,323` decls), `TeorthWR_C88b_rescued` (`2,183` decls), `HesseGroupLawKernelCore` (`2,482` decls), & `TeorthC103aHeilbronnWR` (`1,946` decls) | [`lean4_modules/`](lean4_modules/) |
| **CENTURY MILESTONE (`v2.17`, Untouched): `teorth/optimizationproblems` World Records (`100 / 100` Across `80` Constants)** | **`100 / 100` historically certified world-record bounds across `80` distinct constants (`14` held on BOTH sides!)** + Wave-15 **`C_1a >= 1403/1000 = 1.403`** — headlined by **TWELVE STILL-LIVE UNCONTESTED WORLD RECORDS** against live `main` `5196f843` (`2026-12-21`, `0` open PRs on all twelve): **`WR #98` `C_41a` (`3,000`d: 100% Unconditional Tier-1 LB + disclosed cond. `[Baek2024]` UB)**, **`WR #99` `C_55a` (`1,000`d UB: Tier-1 5,000-level Pólya supersolution; inherits `[KLS2026]` Lemma 7; `gamma_lb` is cutoff obstruction only)**, **`WR #100` `C_80a` (`1,000`d BOTH sides: Tier-1 Gardner root bracket; inherits `[DS2025]`+`[Shm2026]`)**, **`WR #96` `C_48a` (`3,000`d)**, **`WR #94` `C_51a` (`2,100`d)**, **`WR #92` `C_16a` (`2,058` frac d)**, **`WR #91` `C_83a` (`1,087`d)**, **`WR #93` `C_21b` (`1,000`d)**, **`WR #95` `C_21c` (`1,000`d)**, **`WR #97` `C_59a` (`1,000`d)**, **`WR #87` `C_36a <= 0.633131865`**, and **`WR #65` `C_89a <= 0.030138829`** | **`0` retractions across `26` Independent Referee Suites** (`25` `teorth` + MIPLIB Referee #26); `100%` untouched in `v2.24` (strictly `100 / 100` unchanged since `v2.17`); `0` `assert`s across **`116/116` hardened `teorth` `.py` + `68/68` whitelisted `.jl`** | [`teorth_world_records/`](teorth_world_records/) |
| **Academic Manuscripts & HPC Proposal (`11` Papers + DAIDALOS `v2.2`)** | **Paper 11 (`A Dual-Verified 63-Tool Frontier Computer-Assisted Proof Stack and Portable Cross-Agent Skill`, `26` pp., PDF + `.tex` + `references.bib`, `0` leaks)** alongside **10 prior refereed academic papers** (incl. Paper 9 `v2.1` [`46` pp.], Paper 10 `v2.0` [`33` pp.], Paper 8 `v1.2` [`32` pp.]) + **DAIDALOS `CERTCOMB-v2.2`** HPC proposal PDF (`12` PDFs total in archive) | **100% `pdftotext` audited (`0` `??`, `0` PII/IP leaks)** across all `12/12` bundled PDFs (`Paper 11` PDF `909ba9c1...` + `.tex` `4a6272c5...` + `references.bib` `baddd116...`; all `12/12` PDFs strictly untouched in `v2.24`) | [`papers/`](papers/) |
| **MIPLIB 2017 `open-v31` Closures & `ns1690781` Exact-Rational Dual Bound WR** | **`ns1690781` Exact-Rational Dual Lower Bound WR (`ZIB v1.4`, strictly untouched):** $d^*_{\text{exact}} = -\frac{512749152876815431}{549755813888000} \approx -932.6852757600417$ (`0.31995%` exact gap, `16/16` shards beating LLM4MIP `-932.721305`; global optimality strictly open) + **`1,403/1,404` opening boxes machine-checked** (`5/5` archived `.vipr.gz` live `< 50 MiB`, `9,139/9,139` derivations). **PLUS 5 certified global optimality closures:** `genus-sym-g62-2` (`-38`), `neos-3695882-vesdre` (`1037/2`), `xmas10` (`-497`), `xmas10-2` (`-497`), and `graph40-20-1rand` (`-15`). | **`100% SOUND_VERIFIED`** by Hostile Referee Suites 6, 8, #9A, #10A, & #26 (`34/34` MIPLIB `.py` verifiers have `0` AST `assert`s; `369/369` MIPLIB `SHA256SUMS.txt` strictly untouched) | [`miplib2017_zib_package/`](miplib2017_zib_package/) |
| **`srg(85,42,20,21)` Automorphism Closures** | Strict-LRAT closure manifests: `156/156` $A_5$ cubes, `d5:id:12`, `z10:id:4`, and **`18/18` (`100%`) `z10:refl:4` open cubes** (`3.2458 GB` verified LRAT) | Independently checked with canary-clean strict LRAT checker (`rc=0`, exact `c VERIFIED`) + Lean 4 structural formalization | [`srg85_receipts/`](srg85_receipts/) |
| **Receipts, Provenance & Cryptographic Integrity** | Full `SHA256SUMS.txt` (`1,709` entries across `1,710` tracked files; MIPLIB `SHA256SUMS.txt` `369` entries = `2,078` verified hashes; max `21.62 MiB < 50 MiB`), `RELEASE_NOTES_v2.24.md`, `GITHUB_v2_24_PROVENANCE.json`, Referee #9A..#40 reports & receipts, `lefttosolve_submissions/` (ALL `110` unique live CI-green PRs + queued PR #6 = `111` PR `.lean` files [`120,306` L] + `pr_334276_verdict.json` + flagship & Batch 1–21 reports), and GitHub Actions CI (`v2.24`) | **`CLEAN_ZERO_LEAK` (`0` violations)** across all text/code/JSON/Lean/YAML/TeX/Bib/log files (**`253` Lean modules + `111` PR files**, **`68` whitelisted `.jl` verifiers**, **`150` hardened Python `-O` verifiers** [`116` `teorth` + `34` MIPLIB]) and all `12` PDFs (`pdftotext`) | [`audits_and_manifests/`](audits_and_manifests/) |

---

## One-Command Verification Quickstarts

### 0. Verify Full Repository Cryptographic Integrity (`SHA-256`)

```bash
sha256sum -c audits_and_manifests/SHA256SUMS.txt
(cd miplib2017_zib_package && sha256sum -c SHA256SUMS.txt)
```

### 1. LIVE `v2.17` CENTURY MILESTONE WRs #98–#100: Verify `C_41a` (3,000d, 80th Constant!), `C_55a` (1,000d), & `C_80a` (1,000d BOTH Sides!)

```bash
# WR #98 — C_41a (Moving Sofa Constant, 3,000 frac digits: 100% unconditional Tier-1 LB + cond. [Baek2024] UB):
cd teorth_world_records/wave26_wr98_c41a_moving_sofa_3000digits
python3 -B -O verify_c41a_independent.py cert_c41a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c41a_engine2.jl cert_c41a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

# WR #99 — C_55a (Acyclic Chromatic Index, 1,000d UB: Tier-1 5,000-level Polya supersolution; transfer inherits [KLS2026] Lemma 7):
cd ../wave26_wr99_c55a_acyclic_chromatic_1000digits
python3 -B -O verify_c55a_independent.py cert_c55a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c55a_engine2.jl cert_c55a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

# WR #100 (CENTURY MILESTONE!) — C_80a (Ising Perceptron Capacity, 1,000d BOTH sides: Tier-1 Gardner root; transfer inherits [DS2025]+[Shm2026]):
cd ../wave26_wr100_c80a_ising_perceptron_1000digits
python3 -B -O verify_c80a_independent.py cert_c80a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c80a_engine2.jl cert_c80a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)
```

*(Exact endpoints & receipts: [`wave26_wr98_c41a_moving_sofa_3000digits/README.md`](teorth_world_records/wave26_wr98_c41a_moving_sofa_3000digits/README.md) · [`wave26_wr99_c55a_acyclic_chromatic_1000digits/README.md`](teorth_world_records/wave26_wr99_c55a_acyclic_chromatic_1000digits/README.md) · [`wave26_wr100_c80a_ising_perceptron_1000digits/README.md`](teorth_world_records/wave26_wr100_c80a_ising_perceptron_1000digits/README.md) · Full `100/100` `teorth` guide: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md).)*

### 2. LIVE `v2.16` WRs #94–#97: Verify `C_51a` (2,100d), `C_21c` (1,000d), `C_48a` (3,000d), & `C_59a` (1,000d)

```bash
# WR #94 — C_51a (Erdos #513 Maximum-Term Constant, 2,100 digits, 100% unconditional Tier-1 LB):
cd teorth_world_records/wave24_wr94_c51a_erdos513_2100digits
python3 -B -O verify_c51a_independent.py cert_c51a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c51a_engine2.jl cert_c51a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

# WR #95 — C_21c (Davenport-Heilbronn de Bruijn-Newman, 1,000d: unconditional Rouche LB + cond. [Ray2026f] Thm 2.2 UB):
cd ../wave24_wr95_c21c_davenport_heilbronn_1000digits
python3 -B -O verify_c21c_independent.py cert_c21c.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c21c_engine2.jl cert_c21c.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

# WR #96 — C_48a (1D Convex Sub-Gaussian [DP2026], 3,000 digits, width 10^-3000, 100% unconditional BOTH sides):
cd ../wave25_wr96_c48a_subgaussian_3000digits
python3 -B -O verify_c48a_independent.py cert_c48a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c48a_engine2.jl cert_c48a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

# WR #97 — C_59a (Bohr Radius for the Bidisc K_2, 1,000 digits, 100% unconditional Tier-1 UB):
cd ../wave25_wr97_c59a_bidisc_bohr_1000digits
python3 -B -O verify_c59a_independent.py cert_c59a.json       # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c59a_engine2.jl cert_c59a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)
```

*(Exact endpoints & receipts: [`wave24_wr94_c51a_erdos513_2100digits/README.md`](teorth_world_records/wave24_wr94_c51a_erdos513_2100digits/README.md) · [`wave24_wr95_c21c_davenport_heilbronn_1000digits/README.md`](teorth_world_records/wave24_wr95_c21c_davenport_heilbronn_1000digits/README.md) · [`wave25_wr96_c48a_subgaussian_3000digits/README.md`](teorth_world_records/wave25_wr96_c48a_subgaussian_3000digits/README.md) · [`wave25_wr97_c59a_bidisc_bohr_1000digits/README.md`](teorth_world_records/wave25_wr97_c59a_bidisc_bohr_1000digits/README.md).)*

### 3. LIVE `v2.15` WRs #92 & #93: Verify `C_16a` (2,058 Frac Digits, Unconditional) & `C_21b` (1,000 Digits)

```bash
# WR #92 — C_16a (Brezis-Gallouet-Wainger on T^2, 2,058 shared frac digits, width 3e-2060, 100% unconditional):
cd teorth_world_records/wave23_wr92_c16a_bgw_2058digits
python3 -B -O verify_c16a_independent.py cert_c16a.json   # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c16a_engine2.jl cert_c16a.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)

# WR #93 — C_21b (Epstein Zeta Q_15 de Bruijn-Newman, 1,000 digits, unconditional Rouche LB + cond. 2D Krawczyk UB):
cd ../wave23_wr93_c21b_epstein_1000digits
python3 -B -O verify_c21b_independent.py cert_c21b.json   # Engine 1 (python-flint Arb, 10/10 NCs)
julia --startup-file=no verify_c21b_engine2.jl cert_c21b.json # Engine 2 (Julia Arblib.jl, 10/10 NCs)
```

*(Exact endpoints & receipts: [`wave23_wr92_c16a_bgw_2058digits/README.md`](teorth_world_records/wave23_wr92_c16a_bgw_2058digits/README.md) · [`wave23_wr93_c21b_epstein_1000digits/README.md`](teorth_world_records/wave23_wr93_c21b_epstein_1000digits/README.md).)*

### 4. LIVE `v2.14` WR #91: Verify `C_83a` (Wirsing Constant — 1,087 Shared Digits, Width `252 × 10^-1090`)

```bash
cd teorth_world_records/wave20_wr91_c83a_wirsing_1087digits
# Engine 1 (Zero-Float, Zero-Assert python-flint Arb under -B -O; 10/10 NCs):
python3 -B -O verify_c83a_independent.py cert_c83a.json

# Engine 2 (Independent Zero-Float Julia Arblib.jl; 10/10 NCs):
julia --startup-file=no verify_c83a_engine2.jl cert_c83a.json
```

*(Certificate summary with exact 1,090-digit lower & upper endpoints & dual receipts: [`teorth_world_records/wave20_wr91_c83a_wirsing_1087digits/README.md`](teorth_world_records/wave20_wr91_c83a_wirsing_1087digits/README.md) · Full `100/100` `teorth` guide including live `5196f843` timestamps: [`teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md`](teorth_world_records/REVIEWER_INSTRUCTIONS_TEORTH_100_WORLD_RECORDS_v2_17.md).)*

### 5. Verify Hunter Nu Pass-2 World Records (`WR #87` – `WR #90`: `C_36a` STILL LIVE WR Ahead of `5196f843`, `C_95a`, `C_22b`, `C_90a`)

```bash
cd teorth_world_records/wave18_hunter_nu_pass2_wrs87_90
# Engine 1 (Zero-Float Pure-Stdlib Python -B -O):
python3 -B -O wr87_c36a/verify_c36a_ub_independent.py wr87_c36a/c36a_ub_cert.json # WR #87 C_36a UB (LIVE WR vs 5196f843, 100% unconditional, 23 NCs)
python3 -B -O wr88_c95a/verify_c95a_ub_independent.py wr88_c95a/c95a_ub_cert.json # WR #88 C_95a UB (valid Dec-18 WR, superseded Dec 20, 26 NCs)
python3 -B -O wr89_c22b/verify_c22b_ub_independent.py wr89_c22b/c22b_ub_cert.json # WR #89 C_22b UB (valid Dec-18 WR, superseded Dec 20, 24 NCs)
python3 -B -O wr90_c90a/verify_c90a_ub_independent.py wr90_c90a/c90a_ub_cert.json # WR #90 C_90a UB (valid Dec-18 WR, superseded Dec 20, 24 NCs)

# Engine 2 (Zero-Float Pure-Base Zero-Import Julia --startup-file=no; 80/80 NIST SHA-256):
julia --startup-file=no wr87_c36a/verify_c36a_ub_engine2.jl wr87_c36a/c36a_ub_cert.json
julia --startup-file=no wr88_c95a/verify_c95a_ub_engine2.jl wr88_c95a/c95a_ub_cert.json
julia --startup-file=no wr89_c22b/verify_c22b_ub_engine2.jl wr89_c22b/c22b_ub_cert.json
julia --startup-file=no wr90_c90a/verify_c90a_ub_engine2.jl wr90_c90a/c90a_ub_cert.json
```

*(Hunter Nu Pass-2 report: [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/HUNTER_NU_REPORT.md`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/HUNTER_NU_REPORT.md) · Referee #40 Pass-2 verdict: [`teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md`](teorth_world_records/wave18_hunter_nu_pass2_wrs87_90/REFEREE40_PASS2_VERDICT.md).)*

### 6. NEW `v2.24` 110-PR MILESTONE: Verify Any of the `253` Lean 4.33.1 Modules (`173,405` Lines · `5,705` Decls) & `110 / 110` LIVE CI-Green PRs (`88` Merged, `111` PR `.lean` Files)

```bash
# NEW v2.24 Nonlocal Elliptic PDE Flagship Tier-1 lefttosolve PR (+7,953 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
#   PR #334276 (mo-500179, 7,953 L, Run 51062465731 4m21s):                        audits_and_manifests/lefttosolve_submissions/proofs/mo-500179.lean

# LIVE v2.23 Elliptic PDE Flagship Tier-1 lefttosolve PR (+8,441 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
#   PR #334930 (mo-93456, 8,441 L, Run 51046232958 Shot #1 3m51s):                 audits_and_manifests/lefttosolve_submissions/proofs/mo-93456.lean

# LIVE v2.22 Dual-Kernel Flagship Tier-1 lefttosolve PR (+2,710 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
#   PR #333778 (mo-186183, 2,710 L, Run 50954642637, Rust nanoda_bin 72,267 decls): audits_and_manifests/lefttosolve_submissions/proofs/mo-186183.lean

# LIVE v2.21 Flagship Tier-1 lefttosolve PR (+8,419 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
#   PR #333663 (mo-433240, 8,419 L, Run 50951092588, maxSynthPendingDepth=1,2,3):   audits_and_manifests/lefttosolve_submissions/proofs/mo-433240.lean

# LIVE v2.20 Flagship Tier-1 lefttosolve PR (+6,904 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
#   PR #333612 (mo-258206, 6,904 L, Run 50940236669, Rust nanoda_bin 67,252 decls): audits_and_manifests/lefttosolve_submissions/proofs/mo-258206.lean

# LIVE v2.19 Flagship Tier-1 lefttosolve PRs (+15,400 L; verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
#   PR #333501 (mo-426338, 9,194 L, Run 50931321826, Rust nanoda_bin 38,743 decls): audits_and_manifests/lefttosolve_submissions/proofs/mo-426338.lean
#   PR #333335 (mo-386537, 6,206 L, Run 50913215773, maxSynthPendingDepth=1,2,3):  audits_and_manifests/lefttosolve_submissions/proofs/mo-386537.lean

# LIVE v2.18 Pure-Kernel Zero-Mathlib Tier-2 Standalone Module (#253; Rust nanoda_bin 2,183 decls 0 errs):
lake env lean lean4_modules/34_wave27_29_flagship_lean4/TeorthWR_C88b_rescued.lean

# LIVE v2.18 Flagship Tier-1 lefttosolve PRs (verify inside lefttosolve2/open-math-agents Lean 4.33.1 repo):
#   PR #332607 (mo-447394, 9,058 L, Run 50846931924): audits_and_manifests/lefttosolve_submissions/proofs/mo-447394.lean
#   PR #332374 (mo-508919, 30 L, Run 50832012635, Rust nanoda_bin 1,323 decls): audits_and_manifests/lefttosolve_submissions/proofs/mo-508919.lean

# Prior Tier-1 Breakthrough Closures (#250-#252; PR #329437 CI Run 50725437832 accepted):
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

*(Complete `253`-module & `111`-PR manifest with exact CI Run IDs & URLs: [`lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_24.md`](lean4_modules/REVIEWER_INSTRUCTIONS_LEAN4_v2_24.md) · `mo-500179` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO500179_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO500179_FLAGSHIP_REPORT.md) & official CI verdict: [`pr_334276_verdict.json`](audits_and_manifests/lefttosolve_submissions/pr_334276_verdict.json) · `mo-93456` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO93456_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO93456_FLAGSHIP_REPORT.md) · `mo-186183` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO186183_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO186183_FLAGSHIP_REPORT.md) · `mo-433240` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO433240_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO433240_FLAGSHIP_REPORT.md) · `mo-258206` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO258206_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO258206_FLAGSHIP_REPORT.md) · `mo-426338` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO426338_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO426338_FLAGSHIP_REPORT.md) · `mo-386537` flagship report: [`audits_and_manifests/lefttosolve_submissions/MO386537_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO386537_FLAGSHIP_REPORT.md) · `mo-447394` report: [`audits_and_manifests/lefttosolve_submissions/MO447394_FLAGSHIP_REPORT.md`](audits_and_manifests/lefttosolve_submissions/MO447394_FLAGSHIP_REPORT.md) · `mo-508919` & `C_88b` report: [`audits_and_manifests/lefttosolve_submissions/WAVE27_MO508919_AND_C88B_REPORT.md`](audits_and_manifests/lefttosolve_submissions/WAVE27_MO508919_AND_C88B_REPORT.md) · Prior Tier-1 report: [`audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md`](audits_and_manifests/lefttosolve_submissions/TIER1_CLOSER_REPORT.md).)*

### 7. Verify Wave-18S Hunter Mu World Records (`WR #83` – `WR #86`: `C_9a`, `C_22c`, `C_18a`, `C_102a`, LIVE in `v2.7`)

```bash
cd teorth_world_records/wave18_hunter_mu_wrs83_86
python3 -B -O c9a_lb/verify_c9a_lb_independent.py     c9a_lb/c9a_lb_cert.json     # C_9a LB   (20 NCs, 100% unconditional, AH2026C7b)
python3 -B -O c22c_ub/verify_c22c_ub_independent.py   c22c_ub/c22c_ub_cert.json   # C_22c UB  (20 NCs, 100% unconditional, [V2026e])
python3 -B -O c18a_ub/verify_c18a_ub_independent.py   c18a_ub/c18a_ub_cert.json   # C_18a UB  (22 NCs, cond. MIT [U2026]+[Iqb2026h], 15.791 MiB)
python3 -B -O c102a_ub/verify_c102a_ub_independent.py c102a_ub/c102a_ub_cert.json # C_102a UB (24 NCs, cond. MIT [Xia2026] Prop. prop:thmA)
```

*(Hunter Mu report: [`teorth_world_records/wave18_hunter_mu_wrs83_86/HUNTER_MU_REPORT.md`](teorth_world_records/wave18_hunter_mu_wrs83_86/HUNTER_MU_REPORT.md) · Referee #33 Pass 3 verdict: [`audits_and_manifests/referee_33_hunter_mu/REFEREE33_PASS3_VERDICT.md`](audits_and_manifests/referee_33_hunter_mu/REFEREE33_PASS3_VERDICT.md).)*

### 8. Verify Wave-18P Hunter Lambda (`WR #79`–`#82`) & Wave-18N Hunter Kappa (`WR #75`–`#78`)

```bash
cd teorth_world_records/wave18_hunter_lambda_wrs79_82
python3 -B -O c84b_ub/verify_c84b_ub_independent.py c84b_ub/c84b_ub_cert.json
python3 -B -O c4c_ub/verify_c4c_ub_independent.py   c4c_ub/c4c_ub_cert.json
python3 -B -O c13a_ub/verify_c13a_ub_independent.py c13a_ub/c13a_ub_cert.json
python3 -B -O c94a_ub/verify_c94a_ub_independent.py c94a_ub/c94a_ub_cert.json
```

*(Hunter Lambda report: [`teorth_world_records/wave18_hunter_lambda_wrs79_82/HUNTER_LAMBDA_REPORT.md`](teorth_world_records/wave18_hunter_lambda_wrs79_82/HUNTER_LAMBDA_REPORT.md) · Referee #30 Pass 2: [`audits_and_manifests/referee_30_hunter_lambda/REFEREE30_PASS2_VERDICT.md`](audits_and_manifests/referee_30_hunter_lambda/REFEREE30_PASS2_VERDICT.md) · Referee #27 Hunter Kappa: [`audits_and_manifests/referee_27_hunter_kappa/REFEREE_27_HUNTER_KAPPA_REPORT.md`](audits_and_manifests/referee_27_hunter_kappa/REFEREE_27_HUNTER_KAPPA_REPORT.md).)*

### 9. Verify MIPLIB 2017 `ns1690781` Exact-Rational Dual Bound WR & `1,403/1,404` `viprchk` Certification

Download official `ns1690781.mps.gz` from [miplib.zib.de](https://miplib.zib.de/) (SHA-256 `73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1`) and run:

```bash
python3 -B -O miplib2017_zib_package/ns1690781_exact_wr_v1_4/verify_ns169_closure6_all.py \
  --raw-mps ns1690781.mps.gz \
  --run-sub-verifiers \
  --require-world-record \
  --check-manifest
```

*(Full instructions for `ns1690781` and all 5 certified MIPLIB closures: [`miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md`](miplib2017_zib_package/REVIEWER_INSTRUCTIONS_MIPLIB_v2_1.md) and [`miplib2017_zib_package/README_ZIB_REVIEWERS.md`](miplib2017_zib_package/README_ZIB_REVIEWERS.md).)*

### 10. Build or Read Paper 11 (`Frontier Certified Math Software Stack`, `26` pp.)

- Compiled PDF: [`papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.pdf) (`26` pp., `751,264` B, SHA-256 `909ba9c1...`, `0` `??`, `0` leaks)
- LaTeX & BibTeX sources: [`paper11_frontier_certified_math_stack.tex`](papers/paper11_frontier_certified_math_stack/paper11_frontier_certified_math_stack.tex) · [`references.bib`](papers/paper11_frontier_certified_math_stack/references.bib)

---

## License

Dual-licensed (see [`LICENSE`](LICENSE)):
- **CC-BY-4.0** for all academic papers (`papers/**/*.pdf`, `.tex`, `.bib`), documentation, audit reports, receipts, and mathematical witnesses/certificates.
- **MIT** for all standalone open-source verification scripts (`.py`, `.c`, `.cpp`, `.wl`, `.jl`) and Lean 4 modules (`lean4_modules/**/*.lean`).
