# Flagship Tier-1 Lean `4.33.1` **Formalization** Report: **Jon McBee's Proof of Brualdi's 1985 Cohesiveness Conjecture / Minc's Problem 14** for the Almost-All-Ones Matrix `C_n` — a Complete `7`-PR Reduction/Proof Tree, `7 / 7` Upstream CI-Green and `7 / 7` Merged

> **:warning: PRIMARY-SOURCE ATTRIBUTION (added in `v2.28`).** The mathematical proof that Minc's candidate uniquely minimises the permanent on Brualdi's family of faces — i.e. the cohesiveness of `C_n = J_n − I_n + E_00` for all `n ≥ 4`, Brualdi's 1985 conjecture — is due to **Jon McBee**, *Permanent minimization on Brualdi's family of faces*, Hexagon preprint, **11 December 2026** (Zenodo record created `2026-12-12T01:34:48Z`), DOI [`10.5281/zenodo.25108867`](https://doi.org/10.5281/zenodo.25108867) (concept DOI [`10.5281/zenodo.25108866`](https://doi.org/10.5281/zenodo.25108866), ORCID [`0009-0000-7524-4470`](https://orcid.org/0009-0000-7524-4470), CC-BY-4.0). The contribution archived here is an **independent, end-to-end, pure-kernel Lean `4.33.1` formalization** of that result, completed **`12` days after the preprint** and verified by the upstream sandboxed checker as a `7`-PR reduction/proof tree. **It is a formalization, not a discovery.** As McBee states verbatim in the preprint abstract, *"The general characterization in Minc's Problem 14 remains open."* — **nothing here closes it**, and the `v2.27` title's pairing of "Brualdi's 1985 Cohesiveness Conjecture" with "Minc's Problem 14" is correct only as scoped to this specific face.

- **Problem:** `minc-brualdi-cohesiveness-almost-all-ones-matrix` — **Brualdi's cohesiveness conjecture for the almost-all-ones family `C_n`**, recorded as **Problem 14 of Minc's list of open problems on permanents** (<https://yair-lavi.com/mincs-list/problem-14/>) and restated in the survey update of **G.-S. Cheon & I. M. Wanless, *An update on Minc's survey of open problems involving permanents*, Linear Algebra and its Applications 403 (2005) 314–342, [`doi:10.1016/j.laa.2005.02.030`](https://doi.org/10.1016/j.laa.2005.02.030)**. The family `C_n` (every position allowed except the diagonal positions other than the first — i.e. `C_n = J_n − I_n + E_{00}` as a `(0,1)` support pattern) is attributed to **R. A. Brualdi (1985)** by both of those sources. The question: *for every `n ≥ 4`, is the permanent on the doubly-stochastic face of `C_n` minimised by a matrix that is strictly positive at **every** allowed position — that is, by a matrix in the **relative interior** of the face ("cohesiveness")?*
- **Answer: YES, for all `n ≥ 4`, with an explicit minimiser.** The mathematics is **Jon McBee's** (preprint of 2026-12-11, DOI `10.5281/zenodo.25108867`); what is machine-checked here is an independent Lean `4.33.1` formalization of it.
- **Classification & Honest Literature Provenance (`MATH-INV-01`):** **Tier 1 — Certified General Proof.** Machine-checked proof of the **exact verbatim upstream statement** `OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix.main` over **all** `n ≥ 4` (no `n`-range restriction, no genericity hypothesis, no numerical-only range), carried by a **complete `7`-pull-request reduction/proof tree** whose every node was independently typechecked by the upstream `lefttosolve2/open-math-agents` sandboxed CI. `0` prior formalisation in Mathlib or in `lefttosolve2/open-math-agents`; `0` competing open PRs on this problem; `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` custom axioms, `0` errors across all `7` payloads.
- **Upstream CI status (independently re-verified against the live GitHub REST API at census snapshot `2026-12-23T04:50:26Z`):** **`7 / 7` `completed / success`** on `run_attempt = 1`, **`7 / 7` `"verdict": "accepted"`**, **`7 / 7` `"ok": true`, `"errors": []`**, **`7 / 7` `OMA guard: ok`**, **`7 / 7`** axiom audits exactly `[propext, Classical.choice, Quot.sound]`, and — re-read from the live GitHub API at the `v2.28` census snapshot `2026-12-23T19:35:29Z` — **`7 / 7` MERGED into upstream `main`**, with all `7` payload paths independently confirmed present on `main`. Merge state keeps evolving after any snapshot — the CI verdicts and blob hashes recorded here do not.
- **Archived payloads (all `7` bit-identical to their upstream PR git blobs):** `2` reductions under [`reductions/`](reductions/) + `5` step proofs under [`proofs/`](proofs/), totalling **`34,947` lines / `2,103,984` bytes / `900` proved declarations (`41` `theorem` + `859` `lemma`)**.

---

## 1. The Statement, Verbatim

The upstream statement file `statements/minc-brualdi-cohesiveness-almost-all-ones-matrix.lean` (`1,435` B, SHA-256 `315fe6996a19055dc3930de3848bc06e03ac20f820d1bf39321812a33141baab`, upstream git blob `61d505f95f66d5bd35c0e3cf9ccd7ca5c4cc92cd`) fixes the problem as:

```lean
/-- Off-diagonal positions and the first diagonal position belong to `C_n`. -/
def Allowed {n : ℕ} (i j : Fin n) : Prop := i ≠ j ∨ i.val = 0

/-- The doubly stochastic face with the support constraints of `C_n`. -/
def InFace {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧
  (∀ i, ∑ j, X i j = 1) ∧
  (∀ j, ∑ i, X i j = 1) ∧
  (∀ i j, ¬ Allowed i j → X i j = 0)

theorem main : ∀ n : ℕ, 4 ≤ n →
    ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      InFace Y ∧ (∀ i j, Allowed i j → 0 < Y i j) ∧
        ∀ X : Matrix (Fin n) (Fin n) ℝ, InFace X → Y.permanent ≤ X.permanent
```

Three conjuncts must be delivered **simultaneously** for the *same* witness `Y`: membership in the face, **strict positivity at every allowed position** (this is precisely cohesiveness — the minimiser must not sit on a sub-face), and **global minimality of the permanent over the whole face**. Proving minimality alone, or exhibiting an interior point alone, proves nothing; the content of Brualdi's question is that the two coincide.

The archived reduction `reductions/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.lean` discharges `main` **as a type**, via Lean's `type_of%` elaborator:

```lean
theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix.main
```

so there is no restatement drift between what the upstream problem asks and what is proved — the goal is literally the type of the upstream `main`, and the upstream CI's `OMA guard` re-checks exactly that.

---

## 2. The Explicit Minimiser

The witness is a closed-form matrix built from **derangement numbers** `D_k := numDerangements k`. With

- `D_n^⋆ := (n − 1)·D_{n−1} + (n − 2)·D_{n−2}`   (the common denominator, `denomD`),
- `t⋆_n := (n − 2)·D_{n−2} / D_n^⋆`,   `a⋆_n := D_{n−1} / D_n^⋆`,   `b⋆_n := (D_{n−1} + D_{n−2}) / D_n^⋆`,

the minimiser is

```lean
Xstar n i j = if i.val = 0 then (if j.val = 0 then tStar n else aStar n)
              else (if j.val = 0 then aStar n else if i = j then 0 else bStar n)
```

— i.e. `t⋆` in the one allowed diagonal corner `(0,0)`, `a⋆` along the rest of the first row and first column, `b⋆` on all remaining off-diagonal positions, and `0` on the forbidden diagonal positions `i = j`, `i ≥ 1`. Its permanent is exactly

```lean
pStar n = (D_{n−1} : ℝ) * (bStar n) ^ (n − 1)
```

`Xstar` is **strictly positive at every allowed position** for `n ≥ 4` (`pos_Xstar`), lies in the face (`inFace_Xstar`), and `permanent_Xstar` evaluates its permanent in closed form — all three proved inside `R1` from derangement recurrences and an exact cofactor expansion, with no numerical evaluation.

---

## 3. Proof Architecture — a Complete `7`-Node Reduction/Proof Tree

The upstream protocol allows a problem to be split into a **reduction** (`type: "reduction"`, which reduces a target to explicitly-stated hypotheses `H1, …, Hk`) plus **step proofs** (`type: "step"`, each discharging one named hypothesis). Every node is typechecked independently; the tree is closed only when **every** hypothesis of **every** reduction is discharged. Here the tree has depth `2`:

```
S.main                                            (upstream statement)
 └── R1                        #337875  reduction  → H1, H2, H3, H4
      ├── R1.H1                #338003  step       outer sphere, n ≥ 22
      ├── R1.H2                                    outer sphere, 4 ≤ n ≤ 21
      │    └── R1.H2.R1        #337951  reduction  → H1, H2
      │         ├── R1.H2.R1.H1  #338357  step     low-degree part (k ≤ 6)
      │         └── R1.H2.R1.H2  #338106  step     degree-≥7 tail
      ├── R1.H3                #338071  step       inner ball, n ≥ 21
      └── R1.H4                #338458  step       inner ball, 4 ≤ n ≤ 20
```

**Closure audit.** `R1` states `4` hypotheses and `R1.H2.R1` states `2`, for `6` proof obligations in total. `R1.H1`, `R1.H3`, `R1.H4`, `R1.H2.R1.H1` and `R1.H2.R1.H2` are discharged by the `5` step PRs; `R1.H2` is discharged by the reduction `R1.H2.R1`. **`6 / 6` obligations discharged, `0` remaining** — this is read off the `"hypotheses"`, `"target"` and `"needsReduction"` fields of the `7` archived upstream verdict artifacts, not asserted.

### 3.1 The geometric skeleton (`R1`, `#337875` — `2,786` L, `59` proved decls)

`R1` turns the global minimisation into a **radius dichotomy** around the uniform matrix `J_n/n`. Writing `‖X − J_n/n‖_F²` for the squared Frobenius deviation, the reduction:

1. **Builds and evaluates the candidate** (§2 above): `Xstar`, `pStar`, exact cofactor permanents, derangement identities, and the *invariant-line comparison* `pStar n < d_n/(n−1)^n` (§4 of the file).
2. **Proves a Sphere-to-Exterior Lemma** (`theorem sphere_to_exterior`, L2150): if `c < per X` holds for **every** doubly-stochastic `X` on the sphere `‖X − J_n/n‖_F² = R²`, then `c < per X` holds on the whole **exterior** `R² ≤ ‖X − J_n/n‖_F²`. The proof is genuinely analytic — compactness of the Birkhoff polytope `Ω_n` and continuity of `X ↦ ‖X − J_n/n‖_F²` (`continuous_finsetSum`, `Continuous.matrix_elem`) produce a minimiser; **Hall's marriage theorem** (`Mathlib.Combinatorics.Hall.Finite`) gives strict positivity of the permanent on `Ω_n`; an **Alexandrov–Fenchel two-row inequality derived from real-stability of the permanent polynomial** (§2, L1168–L1830, via `Mathlib.Analysis.Complex.Polynomial.Basic`) plus a **row-mixing** argument then push any interior minimiser outward, contradicting minimality. This lemma is what lets the five leaves argue only on spheres and balls.
3. **Splits on `n` and on the radius.** For `n ≥ 22` the radius is the clean rational `r_n² = 729/(625(n−1))`; for `4 ≤ n ≤ 21` hypothesis `H2` supplies an **existential** radius `u` together with the sphere-strictness, which the reduction converts to a ball via `Real.sq_sqrt` and `sphere_to_exterior`. The four hypotheses are then exactly:

| Hypothesis | Range | Geometry | Discharged by |
|---|---|---|---|
| `H1` | `n ≥ 22` | **sphere**, `‖X − J/n‖² = 729/(625(n−1))`, strict `pStar < per X` | `#338003` |
| `H2` | `4 ≤ n ≤ 21` | **sphere**, `∃ u` admissible, strict `pStar < per X` | `#337951` → `#338357` + `#338106` |
| `H3` | `n ≥ 21` | **ball**, `‖X − J/n‖² ≤ 729/(625(n−1))`, `pStar ≤ per X` | `#338071` |
| `H4` | `4 ≤ n ≤ 20` | **ball**, piecewise rational radius, `pStar ≤ per X` | `#338458` |

The deliberate overlap at `n = 21` and the `≤ 20 / ≥ 21 / ≥ 22` boundaries make the case analysis in `R1.main` total over `n ≥ 4`; the `by_cases h22 : 22 ≤ n` / `h21 : n ≤ 21` / `h20 : n ≤ 20` chain plus `omega` closes it with no gap.

### 3.2 The outer-sphere leaves

- **`R1.H1` (`#338003`, `6,615` L, `154` proved decls) — large `n`.** Expands the permanent as a *centred matching expansion* `per(P + Y)/α_n = ∑_k H_k(Y)` (`Acoeff`, §1), develops the **signed permutation distinctness expansion** (§2), exact low-degree formulas for `σ_2, σ_3` and the key `σ_4 ≥ −3/8 + (3/4)·V` (§3), and **bipartite multigraph moments** with Lemma 4.1 `|t_G(Z)| ≤ 1` (§4). The tail is controlled by a **Parseval / discrete-Fourier Cauchy bound** `e_k(x)² ≤ (e/k)^k` (§2), an exact two-value constant `Enk` with a **Kahn–Kalai–Rosenthal-style two-value reduction** (§3), **Banach's polarization theorem** `‖T_k‖ = max|e_k|` (§4), and the resulting tail bound `|H_k(RZ)| ≤ R^k·M·min(√(n^k), A_k·S_k)` (§5). Two regimes are then closed separately: `outer_ge_60` (analytic, `n ≥ 60`) and **`outer_22_59` with *zero* sum-of-squares certificates** (§6) — the `22 ≤ n ≤ 59` window is decided by kernel-reducible exact rational arithmetic (`QPair`, `fastSqrt`) rather than by an imported SOS witness.
- **`R1.H2.R1` (`#337951`, `432` L, `15` proved decls) — the small-`n` splitter.** Replaces the existential radius of `H2` by **explicit per-`n` rationals**: `r_n = 543/1000, 510/1000, 480/1000, 450/1000, 430/1000, 410/1000, 400/1000, 390/1000` for `n = 4, …, 11` and `r_n = Nat.sqrt(116640000/(n−1))/10000` for `12 ≤ n ≤ 21` (a *kernel-computable* integer square root, so the radius is a literal rational, not a real-number oracle). It then splits the sphere statement into a **low-degree part** (`H1`: the `k ≤ min(n,6)` terms of the matching expansion must beat `pStar/α_n` plus an explicit allowance) and a **degree-≥7 tail allowance** (`H2`: the tail must not exceed per-`n` rationals `32361/10⁷, 79065/10⁷, …, 9383/10⁷` for `n = 7, …, 21`, and `0` for `n ≤ 6`). The admissibility `r_n² ≤ 729/(625(n−1))` needed by `R1` is re-derived inside the reduction from `Nat.sqrt_le` and `Nat.div_mul_le_self`.
- **`R1.H2.R1.H1` (`#338357`, `6,911` L, `234` proved decls) — exact small-`n` low-degree certificates.** The computational heart. It reduces the `k ≤ 6` symmetric functions to **active-vertex graph moments** (`evalM`, `evalActive`, `avgActive`), packs the relevant `3×3` canonical graphs into a `Mat4` representation with a **complete soundness proof** for a straight-line fast reducer (`reduce4`, then a zero-list / zero-`Fin` / pure-`Nat` variant `Mat4.reduce4Fast`), flattens everything into a `23`-coordinate integer vector `Vec23` driven by **true-strict call-by-name WHNF sequencers** (`sNat`, `sInt`) so the kernel evaluates without building thunks, gives **exact canonical expansions of `σ_2, …, σ_6`** with a universal **block-map / conjugacy engine** for `σ_5, σ_6` and a **pruned derangement generator** for `k = 5, 6`, and finally verifies **`12` balanced shared-reduction batch targets covering `n = 4..21`** through a **single-denominator integer certificate check** (`outer_4_21` → `outer_comparison`). Everything is integer/rational and kernel-reducible: `0` `native_decide`, `0` `set_option`, `0` floating point.
- **`R1.H2.R1.H2` (`#338106`, `4,829` L, `109` proved decls) — small-`n` tail.** Re-derives the polarization machinery (elementary symmetric polynomials and symmetric multilinear polarization, Parseval/Fourier `e_k(x)² ≤ (e/k)^k`, exact two-value constant `Enk` + KKR two-value reduction, Banach `‖T_k‖ = max|e_k|`) and applies Lemma 3.1 to bound the degree-`≥ 7` tail by exactly the per-`n` allowances that `R1.H2.R1` budgeted.

### 3.3 The inner-ball leaves

- **`R1.H3` (`#338071`, `4,926` L, `111` proved decls) — uniform analytic interior, `n ≥ 21`.** Sets up elementary tensor calculus on `(Fin k → Fin n) → ℝ`, proves the operator bound `OpBound B₀ (bStar n)` for the centred candidate `B₀ = Xstar n − J_n/n`, introduces the **projected tensor `w_k`** with a `1`-slot trace identity and slot bound (Eq. 6.2), expands `per(Xstar + Δ)/α` by slots with an exported `taylorTerm` bound, and derives an **exact closed formula together with an ODE recurrence for `c_k = H_k(Q)`** (§5). These combine into the uniform comparison `inner_ge_21`.
- **`R1.H4` (`#338458`, `8,448` L, `218` proved decls) — exact interior, `4 ≤ n ≤ 20`.** The largest payload (`500.90` KiB, just under the upstream `512.0` KiB per-file cap). It adds submatrix permanents and a minor-permanent Taylor expansion, a **projected Gram matrix `G`** with the Cauchy–Schwarz bound `|F_k(Δ)| ≤ √(L_k(Δ,Δ))·s^{k−1}`, **complementary permanents of `Xstar n`** (Eq. 5.9), a **five-edge-type tangent basis with a `5`-mode elementary decomposition** adapted to the `C_n` support (corner / first-row / first-column / generic-off-diagonal / forbidden-diagonal edge classes), and **fast integer-ceiling evaluators** for `L_2`, `L_k` and the slot bounds across `n = 4..20`, closing with `inner_comparison` for all `n ≥ 4`.

---

## 4. Per-PR Certification Receipts (All Independently Re-Verified Live)

Every row below was re-derived from the live GitHub REST API during packaging: the PR metadata, the `files` list, the **raw git blob fetched via `/git/blobs/{sha}` and compared byte-for-byte against the archived file**, the workflow run, the job's step list, and the verdict artifact **downloaded and unzipped in memory** (following the API's `302` to blob storage *without* forwarding the `Authorization` header) and compared byte-for-byte against the archived copy.

| PR | Kind | Node | Archived payload | L | Bytes (KiB) | Proved decls | Upstream state |
|---|---|---|---|---|---|---|---|
| [`#337875`](https://github.com/lefttosolve2/open-math-agents/pull/337875) | reduction | `R1` | [`reductions/…R1.lean`](reductions/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.lean) | `2,786` | `148,876` (`145.39`) | `59` (`3`+`56`) | **MERGED** `03:01:11Z` |
| [`#337951`](https://github.com/lefttosolve2/open-math-agents/pull/337951) | reduction | `R1.H2.R1` | [`reductions/…R1.H2.R1.lean`](reductions/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H2.R1.lean) | `432` | `26,011` (`25.40`) | `15` (`2`+`13`) | **MERGED** `03:19:46Z` |
| [`#338003`](https://github.com/lefttosolve2/open-math-agents/pull/338003) | step | `R1.H1` | [`proofs/…R1.H1.lean`](proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H1.lean) | `6,615` | `385,144` (`376.12`) | `154` (`10`+`144`) | **MERGED** `03:27:18Z` |
| [`#338071`](https://github.com/lefttosolve2/open-math-agents/pull/338071) | step | `R1.H3` | [`proofs/…R1.H3.lean`](proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H3.lean) | `4,926` | `287,560` (`280.82`) | `111` (`7`+`104`) | **MERGED** `03:34:50Z` |
| [`#338106`](https://github.com/lefttosolve2/open-math-agents/pull/338106) | step | `R1.H2.R1.H2` | [`proofs/…R1.H2.R1.H2.lean`](proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H2.R1.H2.lean) | `4,829` | `287,483` (`280.75`) | `109` (`9`+`100`) | **MERGED** `03:42:00Z` |
| [`#338357`](https://github.com/lefttosolve2/open-math-agents/pull/338357) | step | `R1.H2.R1.H1` | [`proofs/…R1.H2.R1.H1.lean`](proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H2.R1.H1.lean) | `6,911` | `455,987` (`445.30`) | `234` (`5`+`229`) | **MERGED** `04:44:03Z` |
| [`#338458`](https://github.com/lefttosolve2/open-math-agents/pull/338458) | step | `R1.H4` | [`proofs/…R1.H4.lean`](proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H4.lean) | `8,448` | `512,923` (`500.90`) | `218` (`5`+`213`) | open & CI-green at snapshot; **MERGED** `04:52:03Z` |
| **Total** | | **`7` nodes** | | **`34,947`** | **`2,103,984`** | **`900` (`41`+`859`)** | `6` merged + `1` open at snapshot (`7 / 7` merged since) |

### 4.1 Blob-identity, CI and verdict receipts

| PR | `head` commit | Upstream git blob | SHA-256 of archived file (`== remote blob bytes`) |
|---|---|---|---|
| `#337875` | `6ab2f03b1bf05da2e8addd1bf6e25886a9401432` | `8943f4640b36fe87a0bd8ec7229de4e9a97fb032` | `071f58f9ed09e2eac944d89b045a72ac1d997b18a28848118b7e84288be44749` |
| `#337951` | `ac59285852c1ba5182adce1854583f4c2afb2d1f` | `b7cc060a65ff0fc69d120496a3f80ea5f891fb0e` | `dc8e1bc7804ca49125aff5e26d7c40c34305c716fdce00b8c39900cf2ccd6260` |
| `#338003` | `e038801253eb69cb28370e02dcb9b86ad29cf258` | `28184d8acb80ca3959faadaf9612fddb81f24c35` | `37683a862cd1009ec0a860d6913454e0834f84d281e2fc358d98d3ee20d78835` |
| `#338071` | `85e9ffe8a3464b716fda124b97bcd5feaa760027` | `796fa14e9cbef37e578d89eb04fcdf715c75cc14` | `f6f9816c0fdd582934ae4362cb6b485dde40f6d866b26da12da311a0b9bd4a0c` |
| `#338106` | `9a560c4733e1045924cac4d602df9cc09d07dd00` | `33c1c209cdee07d3b98a63ec25aead0d3fc39151` | `553d0c0b1045cb78507575920fdc6e429842d38c35ada224f086e81295d8ee29` |
| `#338357` | `43e2c305e3bda70f4ed753a9a7a1df6fcac021d5` | `cc674730e62d2f60c4ec85bcb517510fd7547305` | `a8a2893315cdde1b3aef9390f985e5ffb2bb00ade59b18a446a56e3495a0d79a` |
| `#338458` | `bde579afd6a32cae112ce6222f8e1c7a2cc007b5` | `08be3ee91528c4a7c01f9e8a53e0b0d1b094be33` | `02b8f5311dfece8f76b100bb8e20c180ffde9072d14fcc049b0be4633b8e576c` |

Every PR has `commits = 1`, `changed_files = 1`, `deletions = 0`, `draft = false`, and `additions` exactly equal to the archived line count (`2786`, `432`, `6615`, `4926`, `4829`, `6911`, `8448`).

| PR | CI run (`run_attempt = 1`) | Job (`check`) | Wall clock | Steps | Artifact | Archived verdict | `OMA_AUDIT` |
|---|---|---|---|---|---|---|---|
| `#337875` | [`51232645874`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51232645874) | `158249546141` | `2m 15s` | **`13 / 13`** | `17619519056` (`1,078` B zip) | [`pr_337875_verdict.json`](pr_337875_verdict.json) (`3,482` B, `8f324e2e…`) | `d56911d0b56c99d1bc2918bd5c40d4da` |
| `#337951` | [`51234075559`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51234075559) | `158254252340` | `2m 27s` | **`13 / 13`** | `17622190393` (`1,246` B zip) | [`pr_337951_verdict.json`](pr_337951_verdict.json) (`3,822` B, `16dc49ff…`) | `1f5b7cb1a7877607b9b015a9df2a0d18` |
| `#338003` | [`51236363326`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51236363326) | `158261819953` | `3m 27s` | **`13 / 13`** | `17621974765` (`621` B zip) | [`pr_338003_verdict.json`](pr_338003_verdict.json) (`818` B, `2af7d147…`) | `fde6151fc49c22830f15c4fbe704a9f7` |
| `#338071` | [`51237798708`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51237798708) | `158266623316` | `3m 16s` | **`13 / 13`** | `17623815192` (`620` B zip) | [`pr_338071_verdict.json`](pr_338071_verdict.json) (`818` B, `51c3ab41…`) | `5330da24c4973a0dd9c5092a792ca260` |
| `#338106` | [`51238779216`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51238779216) | `158269837095` | `2m 57s` | **`13 / 13`** | `17623149469` (`627` B zip) | [`pr_338106_verdict.json`](pr_338106_verdict.json) (`854` B, `6031cae9…`) | `b80020d177d7a67dc48881cefaa9363c` |
| `#338357` | [`51244868244`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51244868244) | `158289900150` | `7m 34s` | **`13 / 13`** | `17626990540` (`629` B zip) | [`pr_338357_verdict.json`](pr_338357_verdict.json) (`854` B, `aada46b3…`) | `5bda10a7b050fd83f6c7410be32bdb66` |
| `#338458` | [`51248341180`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51248341180) | `158301303031` | `5m 20s` | **`13 / 13`** | `17628116721` (`620` B zip) | [`pr_338458_verdict.json`](pr_338458_verdict.json) (`818` B, `53869e5b…`) | `400839a6633e04919bb810e48af47d39` |

Total upstream kernel wall-clock across the tree: **`27m 16s`**, `91 / 91` CI steps `success`, `0` reruns.

All `7` verdicts carry, verbatim:

```json
"ok": true, "kind": "open", "polarity": "proof", "verdict": "accepted", "errors": [],
"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
```

with `"log"` beginning `OMA guard: ok` and ending in `depends on axioms: [propext, Classical.choice, Quot.sound]` — `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler` anywhere in the tree. The `"theorem"` field is `OMA.R_…_R1.main` / `OMA.R_…_R1_H2_R1.main` for the two reductions and `OMA.solution` for the five steps; the `"target"` fields chain exactly as drawn in §3.

---

## 5. Zero-Escape Static Audit of the `7` Archived Payloads

Comment-stripped scan (line comments and nested `/- … -/` blocks removed before matching) across all `34,947` lines:

| Token | Count |
|---|---|
| `sorry`, `admit`, `native_decide`, `sorryAx` | `0`, `0`, `0`, `0` |
| `axiom`, `set_option`, `partial`, `opaque`, `unsafe`, `extern`, `csimp`, `implemented_by` | `0` each |
| `macro`, `syntax`, `Lean.ofReduceBool`, `Lean.trustCompiler` | `0` each |
| `"` (double quote — forbidden by upstream lint and by this archive's CI) | `0` across all `7` files |
| Anonymous or named top-level `instance` declarations | **`0` across all `7` files** |

Structural hygiene: every file ends with exactly one trailing `LF`, contains `0` CR bytes, `0` BOM, `0` ASCII control characters, and is valid UTF-8. Declaration kinds across the tree: `41` `theorem`, `859` `lemma` (**`900` proved**), `564` `def`, `1` `abbrev`, `13` `structure`, `1` `inductive`, `0` `instance`, `0` `example`. Largest payload `512,923` B = `500.90` KiB, inside the upstream `512.0` KiB per-file cap.

---

## 6. Honest Scope — What Is *Not* Claimed

1. **Single-kernel certification only. This flagship is NOT claimed as dual-kernel verified.** Independent Rust `nanoda_bin v0.4.33` re-checking was **not run** on any node of this tree, and **no NDJSON declaration-DAG export, no `nanoda_bin` console log and no Rust declaration count exist for `minc-brualdi` in this archive or in the workspace it was packaged from**. Accordingly:
   - **No Rust declaration figure is reported for this flagship, and the cumulative Wave-28 Rust `nanoda_bin` flagship total remains *unchanged* at `212,807` declarations** across `mo-426338` / `mo-258206` / `mo-186183` / `mo-331431` — exactly as in `v2.25` and `v2.26`.
   - Any larger cumulative figure (for example a `403,829`-declaration total that would follow from crediting this tree with `191,022` declarations) is **not substantiated by any artifact in this archive and must not be cited.** This notice is deliberate: the figure was anticipated during planning, searched for during packaging, and **not found**, so it is withheld rather than restated.
   - What *is* certified is strong and fully reproducible: **`7 / 7` independent typechecks by the upstream `lefttosolve2/open-math-agents` sandboxed CI** (Lean `4.33.1` / Mathlib `v4.33.1`), each with an `OMA guard` target re-check and an `#print axioms` audit, each archived here as a bit-identical verdict artifact. This matches the single-kernel certification scope of `mo-93456`, `mo-433240`, `mo-386537`, `mo-500179` and `mo-440115`.
2. **The unified `Brualdi_Main.lean` is a documentary artifact, not a certified one.** [`lean4_modules/34_wave27_29_flagship_lean4/Brualdi_Main.lean`](../../lean4_modules/34_wave27_29_flagship_lean4/Brualdi_Main.lean) (`24` L, `1,166` B, SHA-256 `967d4429475d86253fc188e229c3d3af1b28e2c05bf2a33e9a028ae9c59a8c8d`) states the single end-to-end theorem
   `theorem OMA.solution : type_of% @OMA.S_minc_brualdi_cohesiveness_almost_all_ones_matrix.main`
   and proves it from `inFace_Xstar`, `pos_Xstar`, `permanent_Xstar`, `inner_comparison`, `outer_comparison`, `outerRadius_le_innerRadius` and `sphere_to_exterior`. It is included because it exhibits the whole result in one readable page — but it `import`s two **pre-compaction development modules** (`Sec4b_OuterSmall`, `Sec5b_InnerSmall`) that are **not archived here**, it was **never submitted to the upstream CI**, and **no build log or axiom print for it was persisted**. It is therefore **not independently compilable from this archive and carries no certification claim**: it is `0`-`sorry` and zero-leak by static scan, and nothing more is asserted. The certified, reproducible objects are the `7` upstream payloads in §4, whose composition under the upstream reduction protocol is what establishes `OMA.S_…main`.
3. **Pre-compaction development not archived.** The `7`-node tree was distilled from a larger local development (`Sec1_Stationary`, `Sec2_SphereExterior`, `Sec3a_MatchingGraph`, `Sec3b_PolarizationTail`, `Sec4a_OuterLarge`, `Sec4b_OuterSmall`, `Sec5a_InnerLarge`, `Sec5b_InnerSmall`). Those sources are **not persisted in this archive** and are therefore not re-verifiable from it; only the `7` compacted, upstream-typechecked payloads are hashed and certified.
4. **What the theorem does and does not settle.** The proof settles the formal statement `OMA.S_…main`: for every `n ≥ 4` there **exists** a face-interior permanent minimiser, and `Xstar n` is one. It does **not** claim uniqueness of the minimiser, does **not** compute the exact minimum beyond the closed form `pStar n = D_{n−1}·(b⋆_n)^{n−1}` for this witness, and says nothing about cohesiveness of other `(0,1)` support patterns in Minc's Problem 14 beyond the family `C_n`. The `n ≤ 3` cases are outside the statement's range by construction.
5. **Provenance of the mathematical route.** The architecture (derangement-ratio stationary matrix, centred matching expansion, Alexandrov–Fenchel/real-stability two-row inequality, Banach polarization, KKR two-value reduction, Carleman-free spectral radius dichotomy) draws on standard permanent-theory technique; the contribution claimed here is the **complete, machine-checked assembly over all `n ≥ 4`** — including the exact integer-certificate treatment of the finite windows `4 ≤ n ≤ 21` and `22 ≤ n ≤ 59` with `0` `native_decide` and `0` imported SOS witnesses — not the invention of the individual analytic tools.

---

## 7. Independent Reproduction

```bash
# 1. Byte-identity of every archived payload against its upstream PR blob
for pr in 337875 337951 338003 338071 338106 338357 338458; do
  gh api "repos/lefttosolve2/open-math-agents/pulls/$pr/files" \
    --jq '.[0] | "\(.filename) \(.sha) \(.additions)"'
done
# then: gh api repos/lefttosolve2/open-math-agents/git/blobs/<sha> --jq .content | base64 -d \
#         | cmp - audits_and_manifests/lefttosolve_submissions/<path>

# 2. Upstream CI verdicts (expect completed/success, run_attempt 1, 13/13 steps, verdict accepted)
for run in 51232645874 51234075559 51236363326 51237798708 51238779216 51244868244 51248341180; do
  gh api "repos/lefttosolve2/open-math-agents/actions/runs/$run" \
    --jq '"\(.id) \(.status)/\(.conclusion) attempt=\(.run_attempt)"'
done

# 3. Archive-side SHA-256 parity
sha256sum -c audits_and_manifests/SHA256SUMS.txt | grep minc-brualdi
```

Live census anchor for every PR count in this report: **`2026-12-23T04:50:26Z`**, counting only PRs with `created_at <= snapshot`.

---

**Author:** Stylianos Iordanis — Ph.D. Candidate & Researcher, Laboratory for Maritime Transport (LMT), School of Naval Architecture & Marine Engineering, National Technical University of Athens · `stjordanis@mail.ntua.gr` · ORCID [`0000-0002-1217-5591`](https://orcid.org/0000-0002-1217-5591)
