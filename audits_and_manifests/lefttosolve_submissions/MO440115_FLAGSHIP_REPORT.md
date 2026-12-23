# Flagship Tier-1 Lean `4.33.1` Disproof Report: `mo-440115` (`PR #338057` LIVE, UPSTREAM CI GREEN & **MERGED** — Landmark Differential-Geometry / PDE Disproof)

- **Problem:** `mo-440115` — *Conformal normalization of the mean curvatures of small geodesic spheres* (MathOverflow #440115, [*Conformal changes of metric and normal coordinates*](https://mathoverflow.net/questions/440115/conformal-changes-of-metric-and-normal-coordinates); a genuine **`0`-proof-PR open research question** in Riemannian geometry / geometric PDE at the time of submission). The upstream formalization `OMA.S_mo_440115.main` asserts: for every `n ≥ 2`, every smooth `n`-manifold-with-boundary `M` carrying a smooth Riemannian metric `g`, and every **interior** point `p ∈ (𝓡∂ n).interior M`, there exist a positive smooth conformal factor `c : M → ℝ`, a rescaled metric `g'` with `g'.inner x a b = c x * g.inner x a b`, and a radius `δ > 0` such that on the punctured ball `0 < r < δ` (where `r y := (radialDistance g' p y).toReal` is the `g'`-length distance from `p`) one has simultaneously
  - `x ∈ (𝓡∂ n).interior M`,
  - `ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r x` (smoothness of the distance),
  - `normSqGradient g' r x = 1` (unit gradient / eikonal equation), **and**
  - `laplacian g' r x = ((n : ℝ) - 1) / r x` (the mean curvature of every small geodesic sphere is *exactly* that of the Euclidean sphere of the same radius).
- **Classification & Honest Epistemic Provenance (`MATH-INV-01`):** **Tier 1 — Certified General Disproof** (`OMA.disproof`) — a complete, machine-checked **refutation** of the exact verbatim upstream statement `OMA.S_mo_440115.main`. The upstream question asked whether a conformal change can always normalize the mean curvatures of all small geodesic spheres about an interior point; our proof constructs an explicit smooth, conformally flat `3`-dimensional counterexample for which **no** such conformal factor exists, so the universally quantified statement is false (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `set_option`, `0` custom axioms, `0` errors; `0` competing open PRs on `mo-440115` at submission time).
  - **What is and is not established.** The refutation is of the *universally quantified* formal statement as written: `∀ n ≥ 2, ∀ M, ∀ g, ∀ interior p, ∃ c, g', δ, …`. Our witness lives in the single dimension `n = 3` on `M := ULift (EuclideanHalfSpace 3)` (`abbrev Zb`, `L996`) with base point `p := ULift.up ⟨EuclideanSpace.single 0 1, _⟩` (`def ZO`, `L1005`; interiority certified by `lemma PR`, `L1007`) and the explicit smooth metric `def UD` (`L1011`). Exhibiting one admissible `(n, M, g, p)` for which no `(c, g', δ)` exists suffices — and is exactly what is formalized. We make **no** claim that the normalization fails generically, nor that it fails for real-analytic metrics, nor in dimensions `n ≠ 3`; for smooth metrics the obstruction we exploit is precisely the infinite-order-flatness rigidity described below, and the question of which regularity or curvature hypotheses *would* rescue the normalization remains open.
  - **Relation to the classical theory.** That `r` is smooth with `|∇r|_{g'} = 1` on a small punctured ball about an interior point is standard (Gauss lemma / normal coordinates). The *additional* demand `Δ_{g'} r = (n-1)/r` is a pointwise identity forcing every small geodesic sphere to have the Euclidean trace of the second fundamental form, i.e. it pins the full radial expansion of the volume density of `g'` in `g'`-normal coordinates. Our construction shows that this over-determined system has no solution within the conformal class of `UD`.
- **Live Upstream PR:** [`lefttosolve2/open-math-agents#338057`](https://github.com/lefttosolve2/open-math-agents/pull/338057) (**`MERGED`** into `main`; `state=closed`, `merged=true`, `draft=false`, branch `mo-440115-conformal-geodesic-spheres-disproof`, `head`: `05e81cd2e414b63dcef79d070a77198e542ec376`, `commits=1`, `changed_files=1`: `proofs/mo-440115.lean`, `additions=4241`, `deletions=0`, remote git blob `2c9b76a4b3042d480474f48db85936a0872c1b1c`, created `2026-12-23T03:23:33Z`, merged `2026-12-23T03:42:00Z`)
- **Upstream GitHub Actions CI (`check`):** Run [`51237454632`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51237454632) — **`completed / success`** (`12m 01s` run / `11m 51s` job, `2026-12-23T03:25:27Z`–`03:37:28Z`, `run_attempt=1`), Job [`158265469976`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51237454632/job/158265469976) (`13 / 13` steps `completed / success`), official verdict artifact `17624140554` (archived bit-identically at [`pr_338057_verdict.json`](pr_338057_verdict.json)): `"verdict": "accepted"`, `"ok": true`, `"errors": []`, `"polarity": "disproof"`, `"kind": "open"`, `"theorem": "OMA.disproof"`, `"target": "type_of% @OMA.S_mo_440115.main"`, `"reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"`, `"OMA guard: ok"`, `OMA_AUDIT_29afee5d02ea19971131e750e5be1dd3`, `'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]`, `0` errors (non-blocking Mathlib linter warnings — `unusedSimpArgs`, `unusedVariables`, `unusedTactic`, and one `PiLp.norm_single` / `EuclideanSpace.single` deprecation note — logged verbatim in the `verdict.json` `log` tail)
- **Archived Bit-Identical Proof File:** [`proofs/mo-440115.lean`](proofs/mo-440115.lean)
- **SHA-256 (Disk == Remote Blob):** `cdab5201dc940fbb40059c6cc017d2a284486ed7fc9af3e3e3d0bde0ed904be2`
- **Archived Official CI Verdict Artifact:** [`pr_338057_verdict.json`](pr_338057_verdict.json) (`6,620` bytes, SHA-256 `935922cf26d1cf40cc9fefed23cc731c781d4973a80328eb28ec1e76312e6f95`, bit-identical to upstream Artifact `17624140554` `verdict.json`; companion `pr.txt` contains exactly `338057`)
- **Upstream Statement SHA-256 (`statements/mo-440115.lean`, blob `7df6cb02...`):** `6872f5f0277f74265f03b1399d3ded080752cceaee921f18db963abd15e57e01` (`3,643` bytes, `89` lines)
- **Size & Structure:** `4,241` lines (`523,935` bytes = `511.66` KiB ≤ `512.0` KiB upstream cap, Unix LF, trailing LF), **`593` proved declarations** (`4` `theorem` + `589` `lemma`), plus `447` `def`, `91` `abbrev`, `6` `structure`, `0` `inductive`, and **`2` anonymous top-level `instance` declarations** (`L997`, `L1002`), `0` `set_option`, `0` `partial`, `0` `opaque`, `0` `extern`, `0` `csimp`, `0` `macro`, `0` `syntax`, `0` double quotes.

---

## 1. Exact Target Statement (`OMA.S_mo_440115.main`)

Imported verbatim from `OMAStatements.S_mo_440115` (`L1` of the proof file):

```lean
theorem main :
    ∀ (n : ℕ) [NeZero n], 2 ≤ n →
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
      (g : SmoothMetric (n := n) (M := M)) (p : M),
      p ∈ (𝓡∂ n).interior M →
      ∃ (c : M → ℝ) (g' : SmoothMetric (n := n) (M := M)) (δ : ℝ),
        0 < δ ∧ ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 < c x) ∧
        (∀ x : M, ∀ a b : TangentSpace (𝓡∂ n) x, g'.inner x a b = c x * g.inner x a b) ∧
        ∀ x : M, 0 < radialDistance g' p x → radialDistance g' p x < ENNReal.ofReal δ →
          let r := fun y => (radialDistance g' p y).toReal
          x ∈ (𝓡∂ n).interior M ∧ ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r x ∧
          normSqGradient g' r x = 1 ∧ laplacian g' r x = ((n : ℝ) - 1) / r x
```

Refuted verbatim at [`proofs/mo-440115.lean`](proofs/mo-440115.lean) (`L4234`–`L4241`) by:

```lean
theorem OMA_disproof_local:¬(type_of% @OMA.S_mo_440115.main):= λa =>
 let ⟨b⟩:=Pj a
 let ⟨F⟩:=Pk b
 SR F
end
end OMA.Mo440115

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440115.main) :=
  OMA.Mo440115.OMA_disproof_local
```

That is: the hypothetical normalization `a` is instantiated at the explicit counterexample (`lemma Pj`, `L1383`), distilled into an infinite-order-flat solution package (`lemma Pk`, `L3062`), and shown contradictory by a tuned Carleman estimate (`theorem SR`, `L4221`).

---

## 2. Verification & Axiom Receipts (`Lean 4.33.1` Kernel + Upstream CI)

| Gate | Configuration / Tool | Result | Metrics / Receipt |
|---|---|---|---|
| Static token & size audit | Comment-stripped scan of the submitted single file | **`CLEAN`** | `523,935` B (`511.66` KiB ≤ `512.0` KiB), `4,241` L, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `axiom`, `0` `set_option`, `0` `partial`, `0` `unsafe`, `0` `implemented_by`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` double quotes |
| Upstream `#oma_guard` | `#oma_guard` on `OMA.disproof` against `@OMA.S_mo_440115.main` | **`OMA guard: ok`** | `OMA_AUDIT_29afee5d02ea19971131e750e5be1dd3` |
| Axiom audit | `#print axioms OMA.disproof` | **`[propext, Classical.choice, Quot.sound]`** | `0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool` — the three standard Lean 4 / Mathlib axioms only |
| Live Upstream GitHub Actions CI (`check`) | Run [`51237454632`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51237454632) / Job [`158265469976`](https://github.com/lefttosolve2/open-math-agents/actions/runs/51237454632/job/158265469976) / Artifact `17624140554` on PR [`#338057`](https://github.com/lefttosolve2/open-math-agents/pull/338057) | **`completed / success` (`"verdict": "accepted"`, PR `MERGED`)** | `12m 01s` run / `11m 51s` job (`2026-12-23T03:25:27Z`–`03:37:28Z`), `13 / 13` steps `completed / success`; remote git blob `2c9b76a4...` & SHA-256 `cdab5201...` bit-identical to the archived file; official artifact `verdict.json` archived bit-identically at [`pr_338057_verdict.json`](pr_338057_verdict.json) (`935922cf...`); `0` errors |
| Independent Rust `nanoda_bin` second kernel | **NOT RUN — transparently disclosed, NOT claimed** | **`SKIPPED`** | The submission opens with `import Mathlib` (`L2`) and the upstream statement file itself imports the full `Mathlib.Geometry.Manifold.*` / `Mathlib.Geometry.Manifold.Riemannian.*` stack; the transitive `Manifold` + `MeasureTheory`/`Bochner` declaration DAG exceeds the `<= 2 GiB` WSL RSS working cap, so NDJSON export plus `nanoda_bin v0.4.33` external typechecking could not be completed. This flagship is therefore **single-kernel (pure Lean `4.33.1`) certified and is NOT claimed as dual-kernel verified**, exactly matching the honest disclosures already recorded for [`mo-93456`](MO93456_FLAGSHIP_REPORT.md), [`mo-433240`](MO433240_FLAGSHIP_REPORT.md), [`mo-386537`](MO386537_FLAGSHIP_REPORT.md) and [`mo-500179`](MO500179_FLAGSHIP_REPORT.md). The cumulative Wave-28 Rust `nanoda_bin v0.4.33` flagship total therefore remains **`212,807` declarations, `0` errors** (unchanged from `v2.25`). |

**What the certification does and does not cover.** The Lean `4.33.1` kernel — a small, independently re-implementable trusted core — accepted `OMA.disproof` against the *verbatim* upstream target type, with `#print axioms` confined to `{propext, Classical.choice, Quot.sound}` and the upstream `#oma_guard` confirming that the proved proposition is literally `¬ (type_of% @OMA.S_mo_440115.main)` rather than a weakened variant. The upstream maintainers independently re-ran that check in CI and **merged** the PR. What is *not* covered here is a second, zero-shared-code kernel pass: unlike `mo-331431`, `mo-426338`, `mo-258206` and `mo-186183`, this proof was not re-checked by `nanoda_bin`, for the RSS reason stated above.

**Pre-compaction provenance.** The submitted file is a size-compacted single-file assembly (minified identifiers, one namespace `OMA.Mo440115`) of a modular development recorded at `14,525` lines across `7` zero-`sorry` Lean `4.33.1` modules, compacted to fit the `512` KiB upstream per-file cap. Those pre-compaction modules were **not persisted on disk**, are therefore **not** part of this archive, and are **not** independently re-verifiable from it — only the compacted single file (`4,241` L) is archived, hashed and kernel-certified. This mirrors the transient-intermediate disclosure already made for the `mo-331431` NDJSON export in `v2.25`.

---

## 3. Proof Architecture: A Lacunary Conformally Flat Metric Defeated by a Tuned Carleman Inequality (`4,241` Lines)

The refutation is a quantitative-unique-continuation argument. In outline: *any* conformal normalization would force the deviation of the squared `g'`-distance from the Euclidean squared distance to vanish to **infinite order** at `p` while satisfying a degenerate elliptic equation driven by the metric perturbation; a Carleman estimate whose weight is tuned to the `m`-th spherical-harmonic resonance then forbids this, because the perturbation deliberately carries energy at exactly that frequency on a shell at exactly the matching radius.

### 3.1 The Counterexample Metric — a Lacunary Spherical-Harmonic Conformal Factor (`L437`–`L1120`)

1. **Scales, frequencies and amplitudes (`L523`–`L528`).** With `m0 m := m + 5` (`L523`): radii `D m := 2^(-2·(m0 m)²)` (`L524`), spherical-harmonic degrees `H m := 2^((m0 m)²)` (`L525`), `ZN m := 2^((m0 m)² - 1) = (H m)/2` (`L526`), amplitudes `YW m := 2^(-2^((m0 m)² - 2))` (`L527`, i.e. `2^(-(H m)/4)` — *doubly* exponentially small against the frequency), and the resonance parameter `ZI m := √(H m (H m + 1)/2)` (`L528`).
2. **One spherical harmonic per shell (`L547`–`L557`).** `Zp l x := Re((x₀ + i·x₁)^l)` (`L547`, with `gw := Complex.I`, `L351`) is the standard degree-`l` solid harmonic; `Zj m x := Zp (H m) x / (‖x‖²)^(ZN m)` (`L556`) normalizes it to a degree-`0`-homogeneous **spherical harmonic of degree `H m`**. `Vg m x := H m · (1 - ‖x‖²/(D m)²)` (`L554`) and `Vh m x := V4 (Vg m x)` (`L555`, with `V4 t := expNegInvGlue t · expNegInvGlue (1 - t)`, `L492`) cut this off to a **smooth bump supported in the thin shell of relative width `1/H m` just inside radius `D m`**. The `m`-th building block is `Zk m x := YW m · Vh m x · Zj m x` (`L557`).
3. **The lacunary series (`L599`).** `YF x := ∑' m : ℕ, Zk m x` (`L599`). `lemma M5` establishes that the shells are pairwise disjoint (at most one summand is nonzero at any `x`), `lemma RA` that `YF = Zk m` on the `m`-th shell, `lemma Sr` that `YF = 0` in the gaps between consecutive shells, and `lemma QH` that `YF 0 = 0`. Because the amplitudes `YW m` beat every polynomial in the frequencies `H m`, `YF` is `C^∞` across the accumulation point `0` while carrying, at every scale `D m`, a pure degree-`H m` angular mode.
4. **Transport through a special conformal map and assembly of the metric (`L1069`–`L1120`).** `Z6 v y := 1 + 2⟪v,y⟫ + ‖v‖²‖y‖²` (`L1069`), `L v y := (Z6 v y)⁻¹ • (y + ‖y‖² • v)` (`L1070`) and `Ya v y := (1 + 2⟪v,y⟫) • y - ‖y‖² • v` (`L1072`) implement the Möbius / special-conformal change of variable; `ZG x := YF x / ‖x‖²` (`L600`) is the normalized perturbation. The inverse-metric coefficients are `ZQ v y i j := δᵢⱼ + ZG (L v y) · (Z6 v y)⁻² · (Ya v y) i · (Ya v y) j` (`L1106`) and `YE v y := (1 + YF (L v y))⁻¹ • ZQ v y` (`L1107`). The manifold is `Zb := ULift (EuclideanHalfSpace 3)` (`L996`) with `ChartedSpace` / `IsManifold` instances at `L997` / `L1002`, global chart `Yv` (`L1120`), smooth metric `UD : SmoothMetric (n := 3) (M := Zb)` (`L1011`), base point `ZO` (`L1005`) and interiority certificate `PR` (`L1007`).

### 3.2 From the Hypothetical Normalization to an Infinitely Flat Solution (`L1231`–`L3062`)

5. **`structure Z2` (`L1231`) — the normalized PDE package.** Applying the hypothesis at `(n, M, g, p) := (3, Zb, UD, ZO)` (`lemma Pj`, `L1383`, routed through `lemma Q2`, `L1368`, and the chart-transfer `lemma MR`, `L1249`) yields a chart-level package: a positive conformal factor `f0` with `f0 0 = 1` (field `fH`) and `fderiv f0 0 = 0` (field `fY`), a distance `fm` and its half-square `fa = ½ fm²` (field `fE`), satisfying on the punctured ball the **eikonal identity** `∑ᵢⱼ (YE v y) i j · ∂ᵢ fa · ∂ⱼ fa = 2 · fa · f0` (field `xU`) and the **mean-curvature identity** (field `xy`, the `n = 3` form of `Δ_{g'} r = (n-1)/r`), together with the quantitative near-Euclidean control `Fk`.
6. **`def ZW` (`L2730`) and `structure Zt` (`L2719`) — infinite-order flatness.** The deviation `ZW a y := (fa y - ½‖y‖²)/‖y‖²` measures how far the squared `g'`-distance departs from the Euclidean one. Via `lemma Ru` (`L2741`), `lemma Nv` (`L2742`) and `lemma MJ` (`L2699`), `lemma Pk` (`L3062`) upgrades a `Z2` package to a `Zt` package whose field `xm` states exactly: **for every `N : ℕ` there is `C` with `|u y| ≤ C‖y‖^N`, `|∂ᵢ u y| ≤ C‖y‖^N` and `|∂ᵢ∂ⱼ u y| ≤ C‖y‖^N`** on the punctured ball — i.e. `u := ZW a` and its first two derivatives vanish to *infinite* order at the base point. Field `F8` records the residual equation: `Yx u` equals the driving term built from `YF ∘ L v` up to an error bounded by `fb·‖y‖²·(|u| + ‖y‖∑|∂u| + ‖y‖²∑|∂²u|)` plus perturbation-quadratic terms, where `Yx f x := ‖x‖²·Δf x + ∑ᵢⱼ xᵢ xⱼ ∂ᵢ∂ⱼ f x` (`L1509`) is the radially degenerate Euler-type operator, `E f x := ∑ᵢ xᵢ ∂ᵢ f x` (`L1507`) the radial derivative, and `W i f x := fderiv ℝ f x eᵢ` (`L1038`) the coordinate derivative.

### 3.3 The Tuned Carleman Inequality and the Contradiction (`L3231`–`L4241`)

7. **`theorem PF` (`L3586`) — the Carleman estimate.** With the singular weight `wt γ x := ‖x‖^(-(3 + 2γ))` (`L3231`), cube integral `Z4 R f := ∫∫∫_{[-R,R]³} f` (`L1425`) and admissible-support class `A0 d R f` (`L3232`: smooth, vanishing off the annulus `d < ‖x‖ < R`), the file proves that for all `0 < d < R`, all `γ ≥ 2` satisfying the **non-resonance condition** `∀ k : ℕ, γ/2 ≤ |2γ² - k(k+1)|`, and all `w` with `A0 d R w`:

   ```
   ∫ wt γ · ( w² + ‖x‖²·∑ᵢ(∂ᵢw)² + ‖x‖⁴·∑ᵢⱼ(∂ᵢ∂ⱼw)² )  ≤  300·γ² · ∫ wt γ · (Yx w)²
   ```

   The numbers `k(k+1)` are precisely the eigenvalues of the spherical Laplacian on `S²`; the non-resonance hypothesis keeps `2γ²` a definite distance from that spectrum, which is what makes the constant `300γ²` uniform in `γ`. The proof substitutes `v := ‖x‖^{-γ}·w` (`lemma QP`, `L3542`) and reduces to a spectral/commutator identity in the conjugated variables (`def ZX`, `L3300`; `def Z9`, `L1515`).
8. **Resonance tuning (`L3639`).** `ZH m := ZI m + 1/4` (`L3639`) sets the Carleman parameter to `√(H m (H m + 1)/2) + ¼`, i.e. `2γ² ≈ H m (H m + 1)` — **exactly the eigenvalue of the degree-`H m` spherical harmonic carried by the `m`-th shell** — with the `+¼` offset supplying the required separation from the spectrum. This is the crux of the argument: the weight is sharpened to the single frequency from which the perturbation is built.
9. **`theorem SR` (`L4221`) — `Zt → False`.** Given `F : Zt`, the proof fixes uniform derivative bounds on the building blocks (`lemma Q4`, `L3682`; `lemma S7`, `L3853`), selects a scale `m` and cut-off radii meeting all smallness budgets simultaneously (`lemma Nl`, `L4172`; `lemma Mm`, `L4207`; arithmetic ledger `lemma NJ`, `L4209`), localizes `u` with the double cut-off `Sz` (`L3919`), bounds the localization error using the infinite-order-flatness field `F.xm` (`lemma RP`, `L4201`; `lemma NB`, `L4217`), and feeds the result through `PF` packaged as `structure VE` (`L4012`) and `lemma PD` (`L4053`). The left-hand side is bounded **below** by the energy the `m`-th shell injects (via the explicit constants `Mi := exp(-8)/16`, `L3927`, and `Px := 64·π·exp 4`, `L3933`); the right-hand side is bounded **above** by `300γ²·(residual)²`, which the amplitude choice `YW m = 2^{-(H m)/4}` renders negligible against `√(H m)`. The two bounds are incompatible, yielding `False`.
10. **Assembly (`L4234`–`L4241`).** `theorem OMA_disproof_local` (`L4234`) composes `Pj`, `Pk` and `SR`; `theorem OMA.disproof` (`L4240`–`L4241`) exports it at the verbatim upstream type `¬ (type_of% @OMA.S_mo_440115.main)`.

---

## 4. Non-Blocking Observations

1. **Anonymous instances.** `proofs/mo-440115.lean` declares `2` anonymous top-level `instance`s (`L997`, `L1002`) supplying the `ChartedSpace` / `IsManifold` structure on `Zb`. They are counted explicitly in the structure summary above and in `GITHUB_v2_28_PROVENANCE.json`; soundness, axioms, hashes and CI are unaffected. *(The same two-instance pattern in `mo-331431.lean` was Referee #55's non-blocking nit `R55-N1`, now corrected in [`MO331431_FLAGSHIP_REPORT.md`](MO331431_FLAGSHIP_REPORT.md).)*
2. **Linter warnings.** The upstream `verdict.json` `log` tail records non-blocking Mathlib linter output (`unusedSimpArgs`, `unusedVariables`, `unusedTactic`) and one `PiLp.norm_single` / `EuclideanSpace.single` deprecation note. None is an error; all are archived verbatim in [`pr_338057_verdict.json`](pr_338057_verdict.json).
3. **Single-kernel scope.** As stated in §2, this flagship is pure-Lean-`4.33.1` certified only; no dual-kernel claim is made.
