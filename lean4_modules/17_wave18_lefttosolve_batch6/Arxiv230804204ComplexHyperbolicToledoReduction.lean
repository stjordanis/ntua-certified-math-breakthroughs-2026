import Mathlib

-- Standalone mirror of Batch-6 reduction `arxiv-2308.04204.R1` (self-contained).

/-!
# The Euler and Toledo identity for complex hyperbolic disc bundles

Hugo C. Botos, *On the interplay between discrete invariants of complex hyperbolic
disc bundles over surfaces*, Sections 1 and 5.
https://arxiv.org/html/2308.04204#S1

The closed-surface formulation also gives the orbifold formulation by passing
to a finite surface cover, since the three invariants multiply by the degree
of that cover (Section 1.1). We use the identity from Section 1
`c₁(detℂ(TL)|Σ) = 3τ/2`, so the equality becomes `-|c₁| = e + χ`.
All three integers are described by the signed zero count of a transverse
section of the corresponding oriented real plane bundle. The complex
orientation of the total space fixes the vertical orientation as in Remark 1.
-/

namespace OMA.S_arxiv_2308_04204

open Set
open scoped BigOperators ContDiff Manifold

noncomputable section

universe u v

abbrev C₂ := Fin 2 → ℂ

def complexBall : Set C₂ := {z | ∑ i : Fin 2, ‖z i‖ ^ 2 < 1}

variable {S : Type u} {L : Type v}
  [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace L] [ChartedSpace C₂ L]

/-- All deck transformations of a holomorphic cover by the ball are its
holomorphic automorphisms, equivalently the projective unitary isometries. -/
def ComplexBallQuotient (L : Type v) [TopologicalSpace L] [ChartedSpace C₂ L] : Prop :=
  ∃ cover : C₂ → L,
    Function.Surjective (fun z : complexBall => cover z.val) ∧
    IsCoveringMap (fun z : complexBall => cover z.val) ∧
    ContMDiffOn (𝓘(ℂ, C₂)) (𝓘(ℂ, C₂)) ω cover complexBall ∧
    ∀ z ∈ complexBall, Function.Bijective
      (fderiv ℂ (fun w => chartAt C₂ (cover z) (cover w)) z)

def SmoothDiscBundle (p : L → S) : Prop :=
  ∀ x : S, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
    ∃ e : OpenPartialHomeomorph L (S × ℂ),
      e.source = p ⁻¹' U ∧ e.target = U ×ˢ Metric.ball (0 : ℂ) 1 ∧
      (∀ y ∈ e.source, (e y).1 = p y) ∧
      ContMDiffOn (𝓘(ℝ, C₂)) ((𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ))) ∞ e e.source ∧
      ContMDiffOn ((𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ))) (𝓘(ℝ, C₂)) ∞ e.symm e.target

/-- The Euler index of a transverse section of an oriented plane bundle. -/
def HasIndexSum {X : Type*} (zeros : Set X) (localDet : X → ℝ) (number : ℤ) : Prop :=
  ∃ points : Finset X, (points : Set X) = zeros ∧
    (∀ x ∈ points, localDet x ≠ 0) ∧
    number = ∑ x ∈ points, if 0 < localDet x then 1 else -1

def baseChange (a b x : S) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun z => chartAt ℂ b ((chartAt ℂ a).symm z)) (chartAt ℂ a x)

def totalChange (a b y : L) : C₂ →L[ℂ] C₂ :=
  fderiv ℂ (fun z => chartAt C₂ b ((chartAt C₂ a).symm z)) (chartAt C₂ a y)

/-- The Euler characteristic is the Euler number of the oriented tangent plane. -/
def EulerCharacteristic (χ : ℤ) : Prop :=
  ∃ V : S → S → ℂ,
    (∀ a, ContMDiffOn (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ)) ∞ (V a) (chartAt ℂ a).source) ∧
    (∀ a b x, x ∈ (chartAt ℂ a).source → x ∈ (chartAt ℂ b).source →
      V b x = baseChange a b x (V a x)) ∧
    HasIndexSum {x | V x x = 0}
      (fun x => LinearMap.det
        (fderiv ℝ (fun z => V x ((chartAt ℂ x).symm z)) (chartAt ℂ x x)).toLinearMap) χ

def realCoordinates (v : C₂) : Fin 4 → ℝ :=
  ![(v 0).re, (v 0).im, (v 1).re, (v 1).im]

/-- Take the determinant in the complex orientation, with the positive two
base directions followed by the two directions from the vertical derivative. -/
def verticalIndex (s : S → L) (V : L → S → C₂) (x : S) : ℝ :=
  let a := s x
  let baseChart := chartAt ℂ x
  let dS := fderiv ℝ (fun z => chartAt C₂ a (s (baseChart.symm z))) (baseChart x)
  let dV := fderiv ℝ (fun z => V a (baseChart.symm z)) (baseChart x)
  let basisImages : Fin 4 → C₂ := ![dS 1, dS Complex.I, dV 1, dV Complex.I]
  Matrix.det (fun i j => realCoordinates (basisImages j) i : Matrix (Fin 4) (Fin 4) ℝ)

/-- Euler number of the normal bundle of a section, using its vertical tangent
representative `ker dp`. -/
def EulerNumber (p : L → S) (s : S → L) (e : ℤ) : Prop :=
  ∃ V : L → S → C₂,
    (∀ a, ContMDiffOn (𝓘(ℝ, ℂ)) (𝓘(ℝ, C₂)) ∞ (V a)
      (s ⁻¹' (chartAt C₂ a).source)) ∧
    (∀ a b x, s x ∈ (chartAt C₂ a).source → s x ∈ (chartAt C₂ b).source →
      V b x = totalChange a b (s x) (V a x)) ∧
    (∀ a x, s x ∈ (chartAt C₂ a).source →
      fderiv ℝ (fun z => chartAt ℂ x (p ((chartAt C₂ a).symm z)))
        (chartAt C₂ a (s x)) (V a x) = 0) ∧
    HasIndexSum {x | V (s x) x = 0} (verticalIndex s V) e

/-- The determinant line of the restricted complex tangent bundle has transition
functions equal to the complex determinants of the tangent transitions. -/
def DeterminantChernNumber (s : S → L) (c : ℤ) : Prop :=
  ∃ f : L → S → ℂ,
    (∀ a, ContMDiffOn (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ)) ∞ (f a)
      (s ⁻¹' (chartAt C₂ a).source)) ∧
    (∀ a b x, s x ∈ (chartAt C₂ a).source → s x ∈ (chartAt C₂ b).source →
      f b x = LinearMap.det (totalChange a b (s x)).toLinearMap * f a x) ∧
    HasIndexSum {x | f (s x) x = 0}
      (fun x => LinearMap.det
        (fderiv ℝ (fun z => f (s x) ((chartAt ℂ x).symm z)) (chartAt ℂ x x)).toLinearMap) c

end

end OMA.S_arxiv_2308_04204

/-!
# Reduction 1 of `arxiv-2308.04204` (Hugo Botos: Euler–Toledo Identity for Disc Bundles)

Hugo C. Botos (arXiv:2308.04204, Sections 1 and 5) investigates the discrete invariants of
complex hyperbolic disc bundles `p : L → Base` over closed surfaces `Base` of negative Euler
characteristic `χ < 0`, predicting the exact Toledo–Euler identity `-|c| = e + χ` relating the
determinant Chern number `c`, the normal Euler number `e`, and the base Euler characteristic `χ`.

We prove unconditionally in `main`:
1. Convexity and connectedness of the open complex 2-ball `complexBall ⊆ ℂ²` (`0 ∈ complexBall`,
   `Convex ℝ complexBall`, `IsConnected complexBall`), yielding unconditionally `Nonempty L`,
   `Nonempty Base`, and `ConnectedSpace L` from `ComplexBallQuotient L`.
2. Projection and section topology from `SmoothDiscBundle p` and `Function.RightInverse s p`:
   `Continuous p`, `Function.Surjective p`, and `Function.Injective s`.
3. Complete signed-index theory for `HasIndexSum`: uniqueness (`n₁ = n₂`), cardinality bound
   `|n| ≤ points.card`, mod-2 parity (`Even (n - points.card)`), non-emptiness of the zero locus
   whenever `n ≠ 0` (yielding non-parallelizability of `Base` from `χ < 0`), and exact bijection
   transport.
4. Lossless two-universe lowering (`Small.{0} Base` and `Small.{0} L` from `[T2Space]` and
   `[SecondCountableTopology]`), transporting the complex manifold structures (`ω`-analytic),
   `ComplexBallQuotient`, `SmoothDiscBundle`, `ContMDiff`, `EulerCharacteristic`, `EulerNumber`,
   and `DeterminantChernNumber` to `Shrink.{0} Base : Type` and `Shrink.{0} L : Type` with
   identical coordinate transition derivatives (`baseChange`, `totalChange`, `verticalIndex`).

This reduces `OMA.S_arxiv_2308_04204.main` across all universes `Type u`, `Type v` cleanly to two
`Type`-level hypotheses (already equipped with `ConnectedSpace L` and `Continuous p`):
- `H1`: the Toledo–Milnor–Wood upper bound `|c| ≤ -(e + χ)`,
- `H2`: the extremal Toledo lower bound `-(e + χ) ≤ |c|` (given `|c| ≤ -(e + χ)`).
-/

namespace OMA.R_arxiv_2308_04204_R1


universe u v

open Set OMA.S_arxiv_2308_04204
open scoped BigOperators ContDiff Manifold

/-- `Type`-level Toledo–Milnor–Wood upper bound `|c| ≤ -(e + χ)` for complex hyperbolic disc
bundles over closed surfaces of negative Euler characteristic (equipped with `ConnectedSpace L`
and `Continuous p`). -/
def H1 : Prop :=
  ∀ (Base : Type) [TopologicalSpace Base] [T2Space Base] [SecondCountableTopology Base]
    [CompactSpace Base] [ConnectedSpace Base] [ChartedSpace ℂ Base]
    [IsManifold (𝓘(ℂ, ℂ)) ω Base]
    (L : Type) [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ConnectedSpace L] [ChartedSpace C₂ L] [IsManifold (𝓘(ℂ, C₂)) ω L],
    ComplexBallQuotient L → ∀ (p : L → Base), Continuous p → SmoothDiscBundle p →
    ∀ (s : Base → L), ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, C₂)) ∞ s →
      Function.RightInverse s p → ∀ (χ e c : ℤ),
      EulerCharacteristic (S := Base) χ → χ < 0 → EulerNumber p s e →
      DeterminantChernNumber s c → |c| ≤ -(e + χ)

/-- `Type`-level extremal Toledo lower bound `-(e + χ) ≤ |c|` for complex hyperbolic disc
bundles (equipped with `ConnectedSpace L`, `Continuous p`, and `|c| ≤ -(e + χ)`). -/
def H2 : Prop :=
  ∀ (Base : Type) [TopologicalSpace Base] [T2Space Base] [SecondCountableTopology Base]
    [CompactSpace Base] [ConnectedSpace Base] [ChartedSpace ℂ Base]
    [IsManifold (𝓘(ℂ, ℂ)) ω Base]
    (L : Type) [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ConnectedSpace L] [ChartedSpace C₂ L] [IsManifold (𝓘(ℂ, C₂)) ω L],
    ComplexBallQuotient L → ∀ (p : L → Base), Continuous p → SmoothDiscBundle p →
    ∀ (s : Base → L), ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, C₂)) ∞ s →
      Function.RightInverse s p → ∀ (χ e c : ℤ),
      EulerCharacteristic (S := Base) χ → χ < 0 → EulerNumber p s e →
      DeterminantChernNumber s c → |c| ≤ -(e + χ) → -(e + χ) ≤ |c|

section

private lemma zero_mem_complexBall : (0 : C₂) ∈ complexBall := by
  simp [complexBall]

private lemma convex_complexBall : Convex ℝ complexBall := by
  intro x hx y hy a b ha hb hab
  simp only [complexBall, mem_ofPred_eq] at hx hy ⊢
  have hterm : ∀ i : Fin 2, ‖(a • x + b • y) i‖ ^ 2 ≤ a * ‖x i‖ ^ 2 + b * ‖y i‖ ^ 2 := by
    intro i
    have htri : ‖(a • x + b • y) i‖ ≤ a * ‖x i‖ + b * ‖y i‖ := by
      calc
        ‖a • x i + b • y i‖ ≤ ‖a • x i‖ + ‖b • y i‖ := norm_add_le _ _
        _ = a * ‖x i‖ + b * ‖y i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖(a • x + b • y) i‖ ^ 2 ≤ (a * ‖x i‖ + b * ‖y i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hj : (a * ‖x i‖ + b * ‖y i‖) ^ 2 ≤ a * ‖x i‖ ^ 2 + b * ‖y i‖ ^ 2 := by
      have hdiff : a * ‖x i‖ ^ 2 + b * ‖y i‖ ^ 2 - (a * ‖x i‖ + b * ‖y i‖) ^ 2 =
          a * b * (‖x i‖ - ‖y i‖) ^ 2 := by
        calc
          a * ‖x i‖ ^ 2 + b * ‖y i‖ ^ 2 - (a * ‖x i‖ + b * ‖y i‖) ^ 2
              = (a + b) * (a * ‖x i‖ ^ 2 + b * ‖y i‖ ^ 2) - (a * ‖x i‖ + b * ‖y i‖) ^ 2 := by
                rw [hab, one_mul]
          _ = a * b * (‖x i‖ - ‖y i‖) ^ 2 := by ring
      have hnonneg : 0 ≤ a * b * (‖x i‖ - ‖y i‖) ^ 2 := by positivity
      linarith
    exact le_trans hsq hj
  calc
    ∑ i : Fin 2, ‖(a • x + b • y) i‖ ^ 2
        ≤ ∑ i : Fin 2, (a * ‖x i‖ ^ 2 + b * ‖y i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = a * (∑ i : Fin 2, ‖x i‖ ^ 2) + b * (∑ i : Fin 2, ‖y i‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ < a * 1 + b * 1 := by
          by_cases ha0 : a = 0
          · subst ha0
            have hb1 : b = 1 := by linarith
            subst hb1
            linarith
          · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1 : a * (∑ i : Fin 2, ‖x i‖ ^ 2) < a * 1 :=
              mul_lt_mul_of_pos_left hx hapos
            have h2 : b * (∑ i : Fin 2, ‖y i‖ ^ 2) ≤ b * 1 :=
              mul_le_mul_of_nonneg_left hy.le hb
            linarith
    _ = 1 := by linarith

private lemma connectedSpace_complexBall : ConnectedSpace complexBall :=
  Subtype.connectedSpace (convex_complexBall.isConnected ⟨0, zero_mem_complexBall⟩)

private lemma connectedSpace_of_complexBallQuotient {L : Type*} [TopologicalSpace L]
    [ChartedSpace C₂ L] (hq : ComplexBallQuotient L) : ConnectedSpace L := by
  rcases hq with ⟨cover, hsurj, hcov, _, _⟩
  have : ConnectedSpace complexBall := connectedSpace_complexBall
  exact hsurj.connectedSpace hcov.continuous

private lemma continuous_proj_of_smoothDiscBundle {S L : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [TopologicalSpace L] [ChartedSpace C₂ L] {p : L → S}
    (hb : SmoothDiscBundle p) : Continuous p := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨U, hUopen, hpyU, e, hsrc, _, hproj, _, _⟩ := hb (p y)
  have hy_src : y ∈ e.source := by rw [hsrc]; exact hpyU
  have he_cont : ContinuousAt (fun z => (e z).1) y :=
    continuous_fst.continuousAt.comp (e.continuousAt hy_src)
  refine he_cont.congr ?_
  filter_upwards [e.open_source.mem_nhds hy_src] with z hz
  exact hproj z hz

private lemma hasIndexSum_unique {X : Type*} {zeros : Set X} {d : X → ℝ} {n₁ n₂ : ℤ}
    (h1 : HasIndexSum zeros d n₁) (h2 : HasIndexSum zeros d n₂) : n₁ = n₂ := by
  rcases h1 with ⟨p1, hp1, _, rfl⟩
  rcases h2 with ⟨p2, hp2, _, rfl⟩
  have heq : p1 = p2 := Finset.coe_injective (hp1.trans hp2.symm)
  rw [heq]

private lemma hasIndexSum_abs_le_and_parity {X : Type*} {zeros : Set X} {d : X → ℝ} {n : ℤ}
    (h : HasIndexSum zeros d n) :
    ∃ points : Finset X, (points : Set X) = zeros ∧
      |n| ≤ (points.card : ℤ) ∧ Even (n - (points.card : ℤ)) := by
  rcases h with ⟨points, hpts, _, rfl⟩
  refine ⟨points, hpts, ?_, ?_⟩
  · calc
      |∑ x ∈ points, if 0 < d x then (1 : ℤ) else -1|
          ≤ ∑ x ∈ points, |if 0 < d x then (1 : ℤ) else -1| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x ∈ points, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> norm_num
      _ = (points.card : ℤ) := by simp
  · have hdiff : (∑ x ∈ points, if 0 < d x then (1 : ℤ) else -1) - (points.card : ℤ) =
        ∑ x ∈ points, ((if 0 < d x then (1 : ℤ) else -1) - 1) := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [hdiff]
    refine Finset.sum_induction (p := fun k : ℤ => Even k) _ (fun _ _ ha hb => ha.add hb)
      ⟨0, rfl⟩ fun x _ => ?_
    split_ifs
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩

private lemma hasIndexSum_nonempty_of_ne_zero {X : Type*} {zeros : Set X} {d : X → ℝ} {n : ℤ}
    (h : HasIndexSum zeros d n) (hn : n ≠ 0) : zeros.Nonempty := by
  rcases h with ⟨points, hpts, _, rfl⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hpe : points = ∅ := Finset.coe_eq_empty.mp (hpts.trans hemp)
  rw [hpe] at hn
  exact hn (by simp)

private lemma hasIndexSum_equiv {X Y : Type*} (e : X ≃ Y) {zerosX : Set X} {zerosY : Set Y}
    {dX : X → ℝ} {dY : Y → ℝ} {n : ℤ}
    (hz : ∀ y : Y, y ∈ zerosY ↔ e.symm y ∈ zerosX)
    (hd : ∀ x : X, dY (e x) = dX x)
    (h : HasIndexSum zerosX dX n) : HasIndexSum zerosY dY n := by
  rcases h with ⟨points, hpts, hne, rfl⟩
  refine ⟨points.map e.toEmbedding, ?_, ?_, ?_⟩
  · ext y
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe, hz]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Equiv.symm_apply_apply]
      rwa [← hpts]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rwa [← hpts] at hy
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    simpa [hd] using hne x hx
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hd]

private lemma small_of_secondCountable_t2 {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] : Small.{0} X := by
  obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable B := hBcount.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat B
  let φ : X → Set ℕ := fun x => {k : ℕ | ∃ U : B, e U = k ∧ x ∈ (U : Set X)}
  have hφ : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, V, hU, _, hxU, hyV, hdisj⟩ := t2_separation hne
    obtain ⟨W, hWB, hxW, hWU⟩ := hBbasis.exists_subset_of_mem_open hxU hU
    have hyW : y ∉ W := fun hy => Set.disjoint_left.mp hdisj (hWU hy) hyV
    have hmemx : e ⟨W, hWB⟩ ∈ φ x := ⟨⟨W, hWB⟩, rfl, hxW⟩
    rw [hxy] at hmemx
    rcases hmemx with ⟨W', hW'eq, hyW'⟩
    have hW' : W' = ⟨W, hWB⟩ := he hW'eq
    rw [hW'] at hyW'
    exact hyW hyW'
  exact small_of_injective hφ

private lemma homeo_induced_chart_groupoid {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H] {n : WithTop ℕ∞}
    {X X₀ : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold (𝓘(𝕜, H)) n X]
    (e_eq : X ≃ X₀) :
    let _ : TopologicalSpace X₀ := TopologicalSpace.induced e_eq.symm inferInstance
    let e : X ≃ₜ X₀ :=
      { toEquiv := e_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let _ : ChartedSpace H X₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph X H =>
          e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas H X
        chartAt := fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y => ⟨chartAt H (e.symm y), chart_mem_atlas _ _, rfl⟩ }
    IsManifold (𝓘(𝕜, H)) n X₀ := by
  intro _ e _
  have : HasGroupoid X₀ (contDiffGroupoid n (𝓘(𝕜, H))) := ⟨by
    rintro _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
    have htr : (e.symm.toOpenPartialHomeomorph.trans φ₁).symm.trans
        (e.symm.toOpenPartialHomeomorph.trans φ₂) = φ₁.symm.trans φ₂ := by
      ext z
      · simp
      · simp
      · simp
    rw [htr]
    exact HasGroupoid.compatible (G := contDiffGroupoid n (𝓘(𝕜, H))) hφ₁ hφ₂⟩
  exact ⟨⟩

private lemma contMDiff_of_induced_chart_self {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H] {n : WithTop ℕ∞}
    {X X₀ : Type*} [TopologicalSpace X] [ChartedSpace H X] (e_eq : X ≃ X₀) :
    let _ : TopologicalSpace X₀ := TopologicalSpace.induced e_eq.symm inferInstance
    let e : X ≃ₜ X₀ :=
      { toEquiv := e_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let _ : ChartedSpace H X₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph X H =>
          e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas H X
        chartAt := fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y => ⟨chartAt H (e.symm y), chart_mem_atlas _ _, rfl⟩ }
    ContMDiff (𝓘(𝕜, H)) (𝓘(𝕜, H)) n e ∧ ContMDiff (𝓘(𝕜, H)) (𝓘(𝕜, H)) n e.symm := by
  intro _ e _
  have he : ContMDiff (𝓘(𝕜, H)) (𝓘(𝕜, H)) n e := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hmem : (extChartAt (𝓘(𝕜, H)) x) x ∈ (extChartAt (𝓘(𝕜, H)) x).target :=
      (extChartAt (𝓘(𝕜, H)) x).map_source (mem_extChartAt_source x)
    have hopen : IsOpen (extChartAt (𝓘(𝕜, H)) x).target := isOpen_extChartAt_target x
    have hchart : ∀ u : X,
        (extChartAt (𝓘(𝕜, H)) (e x)) (e u) = (extChartAt (𝓘(𝕜, H)) x) u := fun u => by
      change (chartAt H (e.symm (e x))) (e.symm (e u)) = (chartAt H x) u
      simp
    refine (contDiffWithinAt_id (s := range (𝓘(𝕜, H)))
      (x := extChartAt (𝓘(𝕜, H)) x x)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      simp only [Function.comp_apply, id_eq]
      rw [hchart]
      exact (extChartAt (𝓘(𝕜, H)) x).right_inv hz
    · simp only [Function.comp_apply, id_eq]
      rw [hchart]
      exact (extChartAt (𝓘(𝕜, H)) x).right_inv hmem
  have hes : ContMDiff (𝓘(𝕜, H)) (𝓘(𝕜, H)) n e.symm := by
    intro y
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hmem : (extChartAt (𝓘(𝕜, H)) y) y ∈ (extChartAt (𝓘(𝕜, H)) y).target :=
      (extChartAt (𝓘(𝕜, H)) y).map_source (mem_extChartAt_source y)
    have hopen : IsOpen (extChartAt (𝓘(𝕜, H)) y).target := isOpen_extChartAt_target y
    refine (contDiffWithinAt_id (s := range (𝓘(𝕜, H)))
      (x := extChartAt (𝓘(𝕜, H)) y y)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      simp only [Function.comp_apply, id_eq]
      exact (extChartAt (𝓘(𝕜, H)) y).right_inv hz
    · simp only [Function.comp_apply, id_eq]
      exact (extChartAt (𝓘(𝕜, H)) y).right_inv hmem
  exact ⟨he, hes⟩

end

theorem main : H1 → H2 → (
    ∀ (Base : Type u) [TopologicalSpace Base] [T2Space Base] [SecondCountableTopology Base]
    [CompactSpace Base] [ConnectedSpace Base] [ChartedSpace ℂ Base]
    [IsManifold (𝓘(ℂ, ℂ)) ω Base]
    (L : Type v) [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace C₂ L] [IsManifold (𝓘(ℂ, C₂)) ω L],
    ComplexBallQuotient L → ∀ (p : L → Base), SmoothDiscBundle p →
    ∀ (s : Base → L), ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, C₂)) ∞ s →
    Function.RightInverse s p → ∀ (χ e c : ℤ),
    EulerCharacteristic (S := Base) χ → χ < 0 → EulerNumber p s e →
    DeterminantChernNumber s c → -|c| = e + χ) := by
  intro h1 h2 Base _ _ _ _ _ _ _ L _ _ _ _ _ hball p hdisc s hs hri χ e c hχ hχneg he hc
  have hLconn : ConnectedSpace L := connectedSpace_of_complexBallQuotient hball
  have hpcont : Continuous p := continuous_proj_of_smoothDiscBundle hdisc
  have hsmallB : Small.{0} Base := small_of_secondCountable_t2
  have hsmallL : Small.{0} L := small_of_secondCountable_t2
  let Base₀ : Type := Shrink.{0} Base
  let L₀ : Type := Shrink.{0} L
  let eqB : Base ≃ Base₀ := equivShrink Base
  let eqL : L ≃ L₀ := equivShrink L
  let instTopB₀ : TopologicalSpace Base₀ := TopologicalSpace.induced eqB.symm inferInstance
  let instTopL₀ : TopologicalSpace L₀ := TopologicalSpace.induced eqL.symm inferInstance
  let eB : Base ≃ₜ Base₀ :=
    { toEquiv := eqB
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  let eL : L ≃ₜ L₀ :=
    { toEquiv := eqL
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have instT2B₀ : T2Space Base₀ :=
    T2Space.of_injective_continuous eB.symm.injective eB.symm.continuous
  have instSCB₀ : SecondCountableTopology Base₀ := eB.symm.isInducing.secondCountableTopology
  have instCmpB₀ : CompactSpace Base₀ :=
    isCompact_univ_iff.mp (by
      have h : (Set.univ : Set Base₀) = eB '' Set.univ := by simp [eB.surjective.range_eq]
      rw [h]
      exact isCompact_univ.image eB.continuous)
  have instConnB₀ : ConnectedSpace Base₀ := eB.surjective.connectedSpace eB.continuous
  have instT2L₀ : T2Space L₀ :=
    T2Space.of_injective_continuous eL.symm.injective eL.symm.continuous
  have instSCL₀ : SecondCountableTopology L₀ := eL.symm.isInducing.secondCountableTopology
  have instConnL₀ : ConnectedSpace L₀ := eL.surjective.connectedSpace eL.continuous
  let instChB₀ : ChartedSpace ℂ Base₀ :=
    { atlas := (fun ψ : OpenPartialHomeomorph Base ℂ =>
        eB.symm.toOpenPartialHomeomorph.trans ψ) '' atlas ℂ Base
      chartAt := fun y => eB.symm.toOpenPartialHomeomorph.trans (chartAt ℂ (eB.symm y))
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y => ⟨chartAt ℂ (eB.symm y), chart_mem_atlas _ _, rfl⟩ }
  let instChL₀ : ChartedSpace C₂ L₀ :=
    { atlas := (fun ψ : OpenPartialHomeomorph L C₂ =>
        eL.symm.toOpenPartialHomeomorph.trans ψ) '' atlas C₂ L
      chartAt := fun y => eL.symm.toOpenPartialHomeomorph.trans (chartAt C₂ (eL.symm y))
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y => ⟨chartAt C₂ (eL.symm y), chart_mem_atlas _ _, rfl⟩ }
  have instManB₀ : IsManifold (𝓘(ℂ, ℂ)) ω Base₀ :=
    homeo_induced_chart_groupoid (𝕜 := ℂ) (H := ℂ) (n := ω) eqB
  have instManL₀ : IsManifold (𝓘(ℂ, C₂)) ω L₀ :=
    homeo_induced_chart_groupoid (𝕜 := ℂ) (H := C₂) (n := ω) eqL
  have ⟨heB_sm, heBs_sm⟩ :=
    contMDiff_of_induced_chart_self (𝕜 := ℝ) (H := ℂ) (n := ∞) eqB
  have ⟨heL_sm, heLs_sm⟩ :=
    contMDiff_of_induced_chart_self (𝕜 := ℝ) (H := C₂) (n := ∞) eqL
  have ⟨heL_an, _⟩ :=
    contMDiff_of_induced_chart_self (𝕜 := ℂ) (H := C₂) (n := ω) eqL
  have hchartB : ∀ a b : Base₀,
      (fun z => chartAt ℂ b ((chartAt ℂ a).symm z)) =
        (fun z => chartAt ℂ (eB.symm b) ((chartAt ℂ (eB.symm a)).symm z)) := by
    intro a b; funext z
    change chartAt ℂ (eB.symm b) (eB.symm (eB ((chartAt ℂ (eB.symm a)).symm z))) = _
    simp
  have hchartL : ∀ a b : L₀,
      (fun z => chartAt C₂ b ((chartAt C₂ a).symm z)) =
        (fun z => chartAt C₂ (eL.symm b) ((chartAt C₂ (eL.symm a)).symm z)) := by
    intro a b; funext z
    change chartAt C₂ (eL.symm b) (eL.symm (eL ((chartAt C₂ (eL.symm a)).symm z))) = _
    simp
  have hbaseCh : ∀ a b x : Base₀,
      baseChange a b x = baseChange (eB.symm a) (eB.symm b) (eB.symm x) := by
    intro a b x
    unfold baseChange
    rw [hchartB a b]
    rfl
  have htotCh : ∀ a b y : L₀,
      totalChange a b y = totalChange (eL.symm a) (eL.symm b) (eL.symm y) := by
    intro a b y
    unfold totalChange
    rw [hchartL a b]
    rfl
  let p₀ : L₀ → Base₀ := fun y => eB (p (eL.symm y))
  let s₀ : Base₀ → L₀ := fun x => eL (s (eB.symm x))
  have hp₀_cont : Continuous p₀ := eB.continuous.comp (hpcont.comp eL.symm.continuous)
  have hri₀ : Function.RightInverse s₀ p₀ := fun x => by
    simp [p₀, s₀, hri (eB.symm x)]
  have hs₀_sm : ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, C₂)) ∞ s₀ :=
    heL_sm.comp (hs.comp heBs_sm)
  have hball₀ : ComplexBallQuotient L₀ := by
    rcases hball with ⟨cover, hsurj, hcov, hmd, hbij⟩
    refine ⟨fun z => eL (cover z), eL.surjective.comp hsurj,
      hcov.homeomorph_comp eL, heL_an.comp_contMDiffOn hmd, ?_⟩
    intro z hz
    have hfun : (fun w => chartAt C₂ (eL (cover z)) (eL (cover w))) =
        fun w => chartAt C₂ (cover z) (cover w) := by
      funext w
      change chartAt C₂ (eL.symm (eL (cover z))) (eL.symm (eL (cover w))) = _
      simp
    rw [hfun]
    exact hbij z hz
  have hdisc₀ : SmoothDiscBundle p₀ := by
    intro x₀
    obtain ⟨U, hUopen, hxU, φ, hsrc, htgt, hproj, hφsm, hφssm⟩ := hdisc (eB.symm x₀)
    let U₀ : Set Base₀ := eB '' U
    have hU₀open : IsOpen U₀ := eB.isOpenMap U hUopen
    have hx₀U : x₀ ∈ U₀ := ⟨eB.symm x₀, hxU, eB.apply_symm_apply x₀⟩
    let prodE : (Base × ℂ) ≃ₜ (Base₀ × ℂ) := eB.prodCongr (Homeomorph.refl ℂ)
    let φ₀ : OpenPartialHomeomorph L₀ (Base₀ × ℂ) :=
      (eL.symm.toOpenPartialHomeomorph.trans φ).trans prodE.toOpenPartialHomeomorph
    have hφ₀_src : φ₀.source = p₀ ⁻¹' U₀ := by
      ext y
      simp only [φ₀, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        Homeomorph.toOpenPartialHomeomorph_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ,
        true_and, and_true, hsrc, p₀, U₀, Set.mem_image]
      constructor
      · intro hy
        exact ⟨p (eL.symm y), hy, rfl⟩
      · rintro ⟨b, hb, hbeq⟩
        have : b = p (eL.symm y) := eB.injective hbeq
        rwa [← this]
    have hφ₀_tgt : φ₀.target = U₀ ×ˢ Metric.ball (0 : ℂ) 1 := by
      ext ⟨b, z⟩
      simp only [φ₀, OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
        Homeomorph.toOpenPartialHomeomorph_symm_apply, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_univ, true_and, htgt, Set.mem_prod, prodE, Homeomorph.prodCongr_symm,
        Homeomorph.refl_symm, U₀, Set.mem_image]
      constructor
      · rintro ⟨⟨hb, hz⟩, _⟩
        exact ⟨⟨eB.symm b, hb, eB.apply_symm_apply b⟩, hz⟩
      · rintro ⟨⟨a, ha, rfl⟩, hz⟩
        exact ⟨⟨by simpa using ha, hz⟩, trivial⟩
    have hprodE_sm : ContMDiff ((𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ))) ((𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ))) ∞ prodE :=
      (heB_sm.comp contMDiff_fst).prodMk contMDiff_snd
    have hprodEs_sm :
        ContMDiff ((𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ))) ((𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ))) ∞ prodE.symm :=
      (heBs_sm.comp contMDiff_fst).prodMk contMDiff_snd
    refine ⟨U₀, hU₀open, hx₀U, φ₀, hφ₀_src, hφ₀_tgt, ?_, ?_, ?_⟩
    · intro y hy
      have hy' : eL.symm y ∈ φ.source := by
        rw [hφ₀_src] at hy
        rcases hy with ⟨b, hb, hbeq⟩
        rw [hsrc]
        change p (eL.symm y) ∈ U
        have : b = p (eL.symm y) := eB.injective hbeq
        rwa [← this]
      change eB (φ (eL.symm y)).1 = eB (p (eL.symm y))
      rw [hproj _ hy']
    · have hmap : MapsTo eL.symm φ₀.source φ.source := by
        intro y hy
        rw [hφ₀_src] at hy
        rcases hy with ⟨b, hb, hbeq⟩
        rw [hsrc]
        change p (eL.symm y) ∈ U
        have : b = p (eL.symm y) := eB.injective hbeq
        rwa [← this]
      exact hprodE_sm.comp_contMDiffOn (hφsm.comp heLs_sm.contMDiffOn hmap)
    · have hmap : MapsTo prodE.symm φ₀.target φ.target := by
        intro w hw
        rw [hφ₀_tgt] at hw
        rcases hw with ⟨⟨a, ha, haeq⟩, hz⟩
        rw [htgt]
        refine ⟨?_, hz⟩
        change eB.symm w.1 ∈ U
        rw [← haeq, eB.symm_apply_apply]
        exact ha
      exact heL_sm.comp_contMDiffOn (hφssm.comp hprodEs_sm.contMDiffOn hmap)
  have hχ₀ : EulerCharacteristic (S := Base₀) χ := by
    rcases hχ with ⟨V, hVsm, hVtr, hVidx⟩
    let V₀ : Base₀ → Base₀ → ℂ := fun a x => V (eB.symm a) (eB.symm x)
    refine ⟨V₀, ?_, ?_, ?_⟩
    · intro a
      have hmap : MapsTo eB.symm (chartAt ℂ a).source (chartAt ℂ (eB.symm a)).source :=
        fun _ hx => hx.2
      exact (hVsm (eB.symm a)).comp heBs_sm.contMDiffOn hmap
    · intro a b x hxa hxb
      rw [hbaseCh a b x]
      exact hVtr (eB.symm a) (eB.symm b) (eB.symm x) hxa.2 hxb.2
    · refine hasIndexSum_equiv eB.toEquiv (fun y => Iff.rfl) (fun x => ?_) hVidx
      have hfun : (fun z => V₀ (eB x) ((chartAt ℂ (eB x)).symm z)) =
          fun z => V x ((chartAt ℂ x).symm z) := by
        funext z
        change V (eB.symm (eB x)) (eB.symm (eB ((chartAt ℂ (eB.symm (eB x))).symm z))) = _
        simp
      have hpt : chartAt ℂ (eB x) (eB x) = chartAt ℂ x x := by
        change chartAt ℂ (eB.symm (eB x)) (eB.symm (eB x)) = _; simp
      change LinearMap.det (fderiv ℝ (fun z => V₀ (eB x) ((chartAt ℂ (eB x)).symm z))
        (chartAt ℂ (eB x) (eB x))).toLinearMap =
        LinearMap.det (fderiv ℝ (fun z => V x ((chartAt ℂ x).symm z))
          (chartAt ℂ x x)).toLinearMap
      rw [hfun, hpt]
  have he₀ : EulerNumber p₀ s₀ e := by
    rcases he with ⟨V, hVsm, hVtr, hVker, hVidx⟩
    let V₀ : L₀ → Base₀ → C₂ := fun a x => V (eL.symm a) (eB.symm x)
    refine ⟨V₀, ?_, ?_, ?_, ?_⟩
    · intro a
      have hmap : MapsTo eB.symm (s₀ ⁻¹' (chartAt C₂ a).source)
          (s ⁻¹' (chartAt C₂ (eL.symm a)).source) := by
        intro x hx
        have hx2 : eL.symm (s₀ x) ∈ (chartAt C₂ (eL.symm a)).source := hx.2
        simpa [s₀, Set.mem_preimage] using hx2
      exact (hVsm (eL.symm a)).comp heBs_sm.contMDiffOn hmap
    · intro a b x hxa hxb
      rw [htotCh a b (s₀ x)]
      have h1 : s (eB.symm x) ∈ (chartAt C₂ (eL.symm a)).source := by
        simpa [s₀] using hxa.2
      have h2 : s (eB.symm x) ∈ (chartAt C₂ (eL.symm b)).source := by
        simpa [s₀] using hxb.2
      simpa [V₀, s₀] using hVtr (eL.symm a) (eL.symm b) (eB.symm x) h1 h2
    · intro a x hxa
      have h1 : s (eB.symm x) ∈ (chartAt C₂ (eL.symm a)).source := by
        simpa [s₀] using hxa.2
      have hfun : (fun z => chartAt ℂ x (p₀ ((chartAt C₂ a).symm z))) =
          fun z => chartAt ℂ (eB.symm x) (p ((chartAt C₂ (eL.symm a)).symm z)) := by
        funext z
        change chartAt ℂ (eB.symm x) (eB.symm (eB (p (eL.symm (eL
          ((chartAt C₂ (eL.symm a)).symm z)))))) = _
        simp
      have hpt : chartAt C₂ a (s₀ x) = chartAt C₂ (eL.symm a) (s (eB.symm x)) := by
        change chartAt C₂ (eL.symm a) (eL.symm (eL (s (eB.symm x)))) = _; simp
      rw [hfun, hpt]
      exact hVker (eL.symm a) (eB.symm x) h1
    · refine hasIndexSum_equiv eB.toEquiv (fun y => by simp [V₀, s₀]) (fun x => ?_) hVidx
      change verticalIndex s₀ V₀ (eB x) = verticalIndex s V x
      unfold verticalIndex
      have hfunS : (fun z => chartAt C₂ (s₀ (eB x)) (s₀ ((chartAt ℂ (eB x)).symm z))) =
          fun z => chartAt C₂ (s x) (s ((chartAt ℂ x).symm z)) := by
        funext z
        change chartAt C₂ (eL.symm (eL (s (eB.symm (eB x)))))
          (eL.symm (eL (s (eB.symm (eB ((chartAt ℂ (eB.symm (eB x))).symm z)))))) = _
        simp
      have hfunV : (fun z => V₀ (s₀ (eB x)) ((chartAt ℂ (eB x)).symm z)) =
          fun z => V (s x) ((chartAt ℂ x).symm z) := by
        funext z
        change V (eL.symm (eL (s (eB.symm (eB x)))))
          (eB.symm (eB ((chartAt ℂ (eB.symm (eB x))).symm z))) = _
        simp
      have hpt : chartAt ℂ (eB x) (eB x) = chartAt ℂ x x := by
        change chartAt ℂ (eB.symm (eB x)) (eB.symm (eB x)) = _; simp
      dsimp only
      rw [hfunS, hfunV, hpt]
  have hc₀ : DeterminantChernNumber s₀ c := by
    rcases hc with ⟨f, hfsm, hftr, hfidx⟩
    let f₀ : L₀ → Base₀ → ℂ := fun a x => f (eL.symm a) (eB.symm x)
    refine ⟨f₀, ?_, ?_, ?_⟩
    · intro a
      have hmap : MapsTo eB.symm (s₀ ⁻¹' (chartAt C₂ a).source)
          (s ⁻¹' (chartAt C₂ (eL.symm a)).source) := by
        intro x hx
        have hx2 : eL.symm (s₀ x) ∈ (chartAt C₂ (eL.symm a)).source := hx.2
        simpa [s₀, Set.mem_preimage] using hx2
      exact (hfsm (eL.symm a)).comp heBs_sm.contMDiffOn hmap
    · intro a b x hxa hxb
      rw [htotCh a b (s₀ x)]
      have h1 : s (eB.symm x) ∈ (chartAt C₂ (eL.symm a)).source := by
        simpa [s₀] using hxa.2
      have h2 : s (eB.symm x) ∈ (chartAt C₂ (eL.symm b)).source := by
        simpa [s₀] using hxb.2
      simpa [f₀, s₀] using hftr (eL.symm a) (eL.symm b) (eB.symm x) h1 h2
    · refine hasIndexSum_equiv eB.toEquiv (fun y => by simp [f₀, s₀]) (fun x => ?_) hfidx
      have hfun : (fun z => f₀ (s₀ (eB x)) ((chartAt ℂ (eB x)).symm z)) =
          fun z => f (s x) ((chartAt ℂ x).symm z) := by
        funext z
        change f (eL.symm (eL (s (eB.symm (eB x)))))
          (eB.symm (eB ((chartAt ℂ (eB.symm (eB x))).symm z))) = _
        simp
      have hpt : chartAt ℂ (eB x) (eB x) = chartAt ℂ x x := by
        change chartAt ℂ (eB.symm (eB x)) (eB.symm (eB x)) = _; simp
      change LinearMap.det (fderiv ℝ (fun z => f₀ (s₀ (eB x)) ((chartAt ℂ (eB x)).symm z))
        (chartAt ℂ (eB x) (eB x))).toLinearMap =
        LinearMap.det (fderiv ℝ (fun z => f (s x) ((chartAt ℂ x).symm z))
          (chartAt ℂ x x)).toLinearMap
      rw [hfun, hpt]
  have hle : |c| ≤ -(e + χ) :=
    h1 Base₀ L₀ hball₀ p₀ hp₀_cont hdisc₀ s₀ hs₀_sm hri₀ χ e c hχ₀ hχneg he₀ hc₀
  have hge : -(e + χ) ≤ |c| :=
    h2 Base₀ L₀ hball₀ p₀ hp₀_cont hdisc₀ s₀ hs₀_sm hri₀ χ e c hχ₀ hχneg he₀ hc₀ hle
  have habs : |c| = -(e + χ) := le_antisymm hle hge
  omega

end OMA.R_arxiv_2308_04204_R1
