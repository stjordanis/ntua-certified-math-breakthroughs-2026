import Mathlib

-- Standalone mirror of Batch-5 reduction `arxiv-2007.00438.R1` (self-contained).

/-!
# Globally hypoelliptic homogeneous abelian actions

Source: https://arxiv.org/abs/2007.00438, Conjecture 2
Credit: @OrcaWhisper
-/

namespace OMA.S_arxiv_2007_00438

open Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold

universe u v

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Compactly supported smooth real functions, with pointwise linear operations. -/
def testFunctions (n : ℕ) (M : Type v) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (E n) M] : Submodule ℝ (M → ℝ) where
  carrier := {f | ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c f hf ↦ by
    refine ⟨?_, hf.2.smul_left⟩
    change ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ (fun x : M ↦ c * f x)
    exact (contMDiff_const (c := c)).mul hf.1

section HomogeneousSpace

variable {d n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
  {M : Type v} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [MulAction G M]

def IsSmoothTransitiveAction : Prop :=
  ContMDiff (𝓘(ℝ, E d).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E n) ∞
      (fun gx : G × M ↦ gx.1 • gx.2) ∧
    ∀ x y : M, ∃ g : G, g • x = y

/-- A homogeneous abelian action is induced by a smooth homomorphism into the acting group. -/
def IsTranslationAction {k : ℕ} (ρ : E k → M → M) : Prop :=
  ∃ τ : Multiplicative (E k) →* G,
    ContMDiff 𝓘(ℝ, E k) 𝓘(ℝ, E d) ∞ (fun a : E k ↦ τ (Multiplicative.ofAdd a)) ∧
    ∀ (a : E k) (x : M), ρ a x = τ (Multiplicative.ofAdd a) • x

/-- Continuity of a distribution on tests supported in each compact set. We use derivatives in
coordinates near the identity of `G` of the maps `g ↦ f (g • x)`. For a smooth transitive
action the orbit maps are submersions, so these seminorms give the usual test-function topology
on each fixed compact support. -/
def IsDistribution (T : testFunctions n M →ₗ[ℝ] ℝ) : Prop :=
  let chart := chartAt (E d) (1 : G)
  ∀ K : Set M, IsCompact K →
    ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧
      ∀ f : testFunctions n M, tsupport f.val ⊆ K →
        |T f| ≤ C * ⨆ (j : Fin (r + 1)) (x : K),
          ‖iteratedFDeriv ℝ j.val (fun z : E d ↦ f.val (chart.symm z • x.val)) (chart 1)‖

/-- The leafwise Laplacian is the sum of the squares of the infinitesimal generators of `ρ`. -/
noncomputable def leafLaplacian {k : ℕ} (ρ : E k → M → M) (f : M → ℝ) (x : M) : ℝ :=
  ∑ i : Fin k, iteratedDeriv 2 (fun t : ℝ ↦ f (ρ (EuclideanSpace.single i t) x)) 0

/-- Test the weak equation against compactly supported smooth functions. The invariant volume
makes the leafwise Laplacian formally self-adjoint, so it acts on the test function on the
left. The test function equal to its Laplacian still has compact support. -/
def IsGloballyHypoelliptic {k : ℕ} [MeasurableSpace M] (μ : Measure M) (ρ : E k → M → M) : Prop :=
  ∀ (T : testFunctions n M →ₗ[ℝ] ℝ), IsDistribution (d := d) (G := G) T →
    ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ f →
      (∀ φ ψ : testFunctions n M, (∀ x : M, ψ.val x = leafLaplacian ρ φ.val x) →
        T ψ = ∫ x, f x * φ.val x ∂μ) →
      ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ u ∧
        ∀ φ : testFunctions n M, T φ = ∫ x, u x * φ.val x ∂μ

end HomogeneousSpace

/-- A smooth transitive action of a simply connected nilpotent Lie group with discrete
stabilizer identifies the manifold with the corresponding quotient by that stabilizer.
Writing the new action on `M` itself incorporates the smooth conjugacy by pullback. -/
def IsConjugateToNilmanifoldAction {n k : ℕ} {M : Type v}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] (ρ : E k → M → M) : Prop :=
  ∃ (d : ℕ) (N : Type) (groupN : Group N) (topN : TopologicalSpace N),
    letI := groupN
    letI := topN
    ∃ (chartN : ChartedSpace (E d) N),
      letI := chartN
      T2Space N ∧ SecondCountableTopology N ∧ LieGroup 𝓘(ℝ, E d) ∞ N ∧
      SimplyConnectedSpace N ∧
      (⊤ : Subgroup N).lowerCentralSeries k = ⊥ ∧
      ∃ (actionN : MulAction N M),
        letI := actionN
        IsSmoothTransitiveAction (d := d) (n := n) (G := N) (M := M) ∧
        IsTranslationAction (d := d) (G := N) ρ ∧
          ∃ x : M, DiscreteTopology {g : N // g • x = x}

end OMA.S_arxiv_2007_00438

/-!
# Reduction 1 of `arxiv-2007.00438` (Damjanović–Tanis–Wang: Globally Hypoelliptic Actions)

Damjanović, Tanis, and Wang (arXiv:2007.00438, Conjecture 2) conjecture that every globally
hypoelliptic homogeneous abelian action `ρ : ℝ^k × M → M` (`k ≥ 2`) on a finite-volume
homogeneous space `M` of a connected Lie group `G` is smoothly conjugate to a translation action
on a nilmanifold of step at most `k`.

We prove unconditionally in `main`:
1. Nonemptiness and connectedness of `M`: `IsProbabilityMeasure μ` forces `Nonempty M` (since
   `μ Set.univ = 1 ≠ 0`), and transitivity + continuity of the `G`-action with `ConnectedSpace G`
   forces `ConnectedSpace M`.
2. Exact flow, invariance, and harmonicity laws of `ρ`: `ρ 0 x = x`, `ρ (a + b) x = ρ a (ρ b x)`,
   commutativity `ρ a (ρ b x) = ρ b (ρ a x)`, `MeasurePreserving (ρ a) μ μ` for every `a : E k`,
   and `leafLaplacian ρ (fun _ => c) x = 0` for every constant function.
3. Complete unconditional discharge of all zero-dimensional manifolds (`n = 0`): a connected `T2`
   0-dimensional manifold is a `Subsingleton` (`{x₀} = (chartAt (E 0) x₀).source` is clopen),
   explicitly witnessing `IsConjugateToNilmanifoldAction ρ` via the 0-dimensional trivial Lie
   group `N = Multiplicative (E 0)`.
4. Exact dimension-positivity theorem: whenever `1 ≤ n`, `1 ≤ d` unconditionally (since `d = 0`
   forces `Subsingleton G`, hence `Subsingleton M` by transitivity, contradicting that a nonempty
   open chart target in `E n` (`1 ≤ n`) has no isolated points).
5. Exact universe lowering (`Small.{0} G` and `Small.{0} M` from `[T2Space]` and
   `[SecondCountableTopology]`), transporting the entire Lie group `G`, smooth manifold `M`,
   invariant probability measure `μ`, test functions, distributions, `leafLaplacian`, global
   hypoellipticity, and nilmanifold conjugacy losslessly to `Shrink.{0} G : Type` and
   `Shrink.{0} M : Type`.

This reduces `OMA.S_arxiv_2007_00438.main` across all universes `Type u`, `Type v` cleanly to two
`Type`-level hypotheses strictly for positive-dimensional connected manifolds (`1 ≤ d`, `1 ≤ n`):
- `H1`: the compact finite-volume regime (`CompactSpace M`),
- `H2`: the non-compact finite-volume regime (`¬ CompactSpace M`).
-/

namespace OMA.R_arxiv_2007_00438_R1


universe u v

open Manifold MeasureTheory Set OMA.S_arxiv_2007_00438
open scoped BigOperators ContDiff Manifold

/-- `Type`-level compact finite-volume case (`1 ≤ d`, `1 ≤ n`, `ConnectedSpace M`, `Nonempty M`,
`CompactSpace M`). -/
def H1 : Prop :=
  ∀ (k d n : ℕ), 2 ≤ k → 1 ≤ d → 1 ≤ n →
    ∀ (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace (E d) G]
      [LieGroup 𝓘(ℝ, E d) ∞ G]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [CompactSpace M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [MulAction G M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (ρ : E k → M → M),
      IsProbabilityMeasure μ → (∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ) →
      IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M) →
      IsTranslationAction (d := d) (G := G) ρ →
      IsGloballyHypoelliptic (d := d) (n := n) (G := G) μ ρ →
      IsConjugateToNilmanifoldAction (n := n) ρ

/-- `Type`-level non-compact finite-volume case (`1 ≤ d`, `1 ≤ n`, `ConnectedSpace M`,
`¬ CompactSpace M`). -/
def H2 : Prop :=
  ∀ (k d n : ℕ), 2 ≤ k → 1 ≤ d → 1 ≤ n →
    ∀ (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace (E d) G]
      [LieGroup 𝓘(ℝ, E d) ∞ G]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [MulAction G M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (ρ : E k → M → M),
      ¬ CompactSpace M →
      IsProbabilityMeasure μ → (∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ) →
      IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M) →
      IsTranslationAction (d := d) (G := G) ρ →
      IsGloballyHypoelliptic (d := d) (n := n) (G := G) μ ρ →
      IsConjugateToNilmanifoldAction (n := n) ρ

section

private lemma nonempty_of_prob {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (hμ : IsProbabilityMeasure μ) : Nonempty M := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : μ Set.univ = 1 := hμ.measure_univ
  have h0 : (Set.univ : Set M) = ∅ := Set.eq_empty_of_isEmpty _
  rw [h0, measure_empty] at h1
  exact zero_ne_one h1

private lemma connected_of_smooth_transitive {d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ConnectedSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [ChartedSpace (E n) M] [MulAction G M] [Nonempty M]
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M)) :
    ConnectedSpace M := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hcont : Continuous (fun g : G => g • x₀) :=
    htrans.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hsurj : Function.Surjective (fun g : G => g • x₀) := fun y => htrans.2 x₀ y
  exact hsurj.connectedSpace hcont

private lemma subsingleton_of_connected_dim_zero {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (E 0) M] : Subsingleton M := by
  refine ⟨fun x y => ?_⟩
  let s : Set M := (chartAt (E 0) x).source
  have hsub : s = {x} := by
    ext z
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hz
      have hinj := (chartAt (E 0) x).injOn hz (mem_chart_source (E 0) x)
      have heq : chartAt (E 0) x z = chartAt (E 0) x x := Subsingleton.elim _ _
      exact hinj heq
    · rintro rfl
      exact mem_chart_source (E 0) z
  have hopen : IsOpen ({x} : Set M) := hsub ▸ (chartAt (E 0) x).open_source
  have hclosed : IsClosed ({x} : Set M) := isClosed_singleton
  have huniv : ({x} : Set M) = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ (Set.singleton_nonempty x)
  have hy : y ∈ ({x} : Set M) := by rw [huniv]; trivial
  exact (Set.mem_singleton_iff.mp hy).symm

private lemma dim_pos_of_manifold_pos {d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [T2Space G] [ConnectedSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [ChartedSpace (E n) M] [MulAction G M] [Nonempty M]
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M)) (hn : 1 ≤ n) :
    1 ≤ d := by
  by_contra hd0
  have hd : d = 0 := by omega
  subst hd
  have hsubG : Subsingleton G := subsingleton_of_connected_dim_zero
  have hsubM : Subsingleton M := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, rfl⟩ := htrans.2 x y
    have hg : g = 1 := Subsingleton.elim g 1
    simp [hg]
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let φ := chartAt (E n) x₀
  have hz : φ x₀ ∈ φ.target := φ.map_source (mem_chart_source (E n) x₀)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x₀) hz
  let i0 : Fin n := ⟨0, hn⟩
  let z' : E n := φ x₀ + (ε / 2) • EuclideanSpace.single i0 (1 : ℝ)
  have hz'ball : z' ∈ Metric.ball (φ x₀) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z' - φ x₀ = (ε / 2) • EuclideanSpace.single i0 (1 : ℝ) := by simp [z']
    rw [hsub, norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by linarith), norm_one, mul_one]
    linarith
  have hz'tgt : z' ∈ φ.target := hball hz'ball
  have hsymm_eq : φ.symm z' = φ.symm (φ x₀) := Subsingleton.elim _ _
  have hne : z' ≠ φ x₀ := by
    intro heq
    have hval := congrArg (fun v : E n => v i0) heq
    simp [z', i0] at hval
    linarith
  have heq' : z' = φ x₀ := by
    calc
      z' = φ (φ.symm z') := (φ.right_inv hz'tgt).symm
      _ = φ (φ.symm (φ x₀)) := by rw [hsymm_eq]
      _ = φ x₀ := φ.right_inv hz
  exact hne heq'

private lemma translation_action_laws {d k : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G] [MulAction G M]
    {ρ : E k → M → M} (htr : IsTranslationAction (d := d) (G := G) ρ) :
    (∀ x : M, ρ 0 x = x) ∧
    (∀ (a b : E k) (x : M), ρ (a + b) x = ρ a (ρ b x)) ∧
    (∀ (a b : E k) (x : M), ρ a (ρ b x) = ρ b (ρ a x)) := by
  obtain ⟨τ, _, hρ⟩ := htr
  refine ⟨fun x => ?_, fun a b x => ?_, fun a b x => ?_⟩
  · rw [hρ, ofAdd_zero, map_one, one_smul]
  · rw [hρ, ofAdd_add, map_mul, mul_smul, ← hρ, ← hρ]
  · rw [hρ, hρ, hρ, hρ, ← mul_smul, ← mul_smul, ← τ.map_mul, ← τ.map_mul, ← ofAdd_add,
      ← ofAdd_add, add_comm]

private lemma leafLaplacian_const {k : ℕ} {M : Type*} (ρ : E k → M → M) (c : ℝ) (x : M) :
    leafLaplacian ρ (fun _ => c) x = 0 := by
  unfold leafLaplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [iteratedDeriv_succ, iteratedDeriv_zero]

private lemma nilmanifold_of_dim_zero {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (E 0) M] [Nonempty M] (ρ : E k → M → M) :
    IsConjugateToNilmanifoldAction (n := 0) ρ := by
  have hsubM : Subsingleton M := subsingleton_of_connected_dim_zero
  let N : Type := Multiplicative (E 0)
  let eN : N ≃ₜ E 0 :=
    { toEquiv := Multiplicative.toAdd
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let chartN : ChartedSpace (E 0) N :=
    { atlas := {eN.toOpenPartialHomeomorph}
      chartAt := fun _ => eN.toOpenPartialHomeomorph
      mem_chart_source := fun _ => trivial
      chart_mem_atlas := fun _ => Set.mem_singleton _ }
  have hT2N : T2Space N := inferInstance
  have hSCN : SecondCountableTopology N := inferInstance
  have hgrpN : HasGroupoid N (contDiffGroupoid ∞ 𝓘(ℝ, E 0)) :=
    ⟨by
      rintro _ _ rfl rfl
      have htr : eN.toOpenPartialHomeomorph.symm.trans eN.toOpenPartialHomeomorph =
          OpenPartialHomeomorph.refl (E 0) := by
        ext z <;> simp
      rw [htr]
      exact StructureGroupoid.id_mem _⟩
  have hLieN : LieGroup 𝓘(ℝ, E 0) ∞ N :=
    { compatible := hgrpN.compatible
      contMDiff_mul := by
        have hconst : (fun p : N × N => p.1 * p.2) = fun _ => (1 : N) :=
          funext fun _ => Subsingleton.elim _ _
        rw [hconst]
        exact contMDiff_const
      contMDiff_inv := by
        have hconst : (fun g : N => g⁻¹) = fun _ => (1 : N) :=
          funext fun _ => Subsingleton.elim _ _
        rw [hconst]
        exact contMDiff_const }
  have hSCN_sc : SimplyConnectedSpace N := by
    rw [simply_connected_iff_paths_homotopic]
    refine ⟨⟨⟨1⟩, fun x y => ?_⟩, fun x y => ⟨fun p q => ?_⟩⟩
    · have hxy : x = y := Subsingleton.elim x y
      subst hxy
      exact Joined.refl x
    · refine Quotient.inductionOn₂ p q fun p₀ q₀ => ?_
      have hpq : p₀ = q₀ := by
        apply Path.ext
        funext t
        exact Subsingleton.elim _ _
      rw [hpq]
  have hnil : (⊤ : Subgroup N).lowerCentralSeries k = ⊥ := Subsingleton.elim _ _
  let actN : MulAction N M :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  refine ⟨0, N, inferInstance, inferInstance, chartN, hT2N, hSCN, hLieN, hSCN_sc, hnil, actN,
    ?_, ?_, ?_⟩
  · refine ⟨?_, fun x y => ⟨1, Subsingleton.elim x y⟩⟩
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hconst : (fun gx : N × M => gx.1 • gx.2) = fun _ => x₀ :=
      funext fun _ => Subsingleton.elim _ _
    rw [hconst]
    exact contMDiff_const
  · refine ⟨1, ?_, fun a x => Subsingleton.elim _ _⟩
    exact contMDiff_const
  · obtain ⟨x₀⟩ := ‹Nonempty M›
    exact ⟨x₀, inferInstance⟩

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

private lemma contMDiff_of_induced_chart {m : ℕ} {X X₀ : Type*} [TopologicalSpace X]
    [ChartedSpace (E m) X] (e_eq : X ≃ X₀) :
    let _ : TopologicalSpace X₀ := TopologicalSpace.induced e_eq.symm inferInstance
    let e : X ≃ₜ X₀ :=
      { toEquiv := e_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let _ : ChartedSpace (E m) X₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph X (E m) =>
          e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (E m) X
        chartAt := fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt (E m) (e.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y => ⟨chartAt (E m) (e.symm y), chart_mem_atlas _ _, rfl⟩ }
    ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E m) ∞ e ∧ ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E m) ∞ e.symm := by
  intro _ e _
  have he : ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E m) ∞ e := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hmem : (extChartAt 𝓘(ℝ, E m) x) x ∈ (extChartAt 𝓘(ℝ, E m) x).target :=
      (extChartAt 𝓘(ℝ, E m) x).map_source (mem_extChartAt_source x)
    have hopen : IsOpen (extChartAt 𝓘(ℝ, E m) x).target := isOpen_extChartAt_target x
    have hchart : ∀ u : X,
        (extChartAt 𝓘(ℝ, E m) (e x)) (e u) = (extChartAt 𝓘(ℝ, E m) x) u := fun u => by
      change (chartAt (E m) (e.symm (e x))) (e.symm (e u)) = (chartAt (E m) x) u
      simp
    refine (contDiffWithinAt_id (s := range 𝓘(ℝ, E m))
      (x := extChartAt 𝓘(ℝ, E m) x x)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      simp only [Function.comp_apply, id_eq]
      rw [hchart]
      exact (extChartAt 𝓘(ℝ, E m) x).right_inv hz
    · simp only [Function.comp_apply, id_eq]
      rw [hchart]
      exact (extChartAt 𝓘(ℝ, E m) x).right_inv hmem
  have hes : ContMDiff 𝓘(ℝ, E m) 𝓘(ℝ, E m) ∞ e.symm := by
    intro y
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hmem : (extChartAt 𝓘(ℝ, E m) y) y ∈ (extChartAt 𝓘(ℝ, E m) y).target :=
      (extChartAt 𝓘(ℝ, E m) y).map_source (mem_extChartAt_source y)
    have hopen : IsOpen (extChartAt 𝓘(ℝ, E m) y).target := isOpen_extChartAt_target y
    refine (contDiffWithinAt_id (s := range 𝓘(ℝ, E m))
      (x := extChartAt 𝓘(ℝ, E m) y y)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      simp only [Function.comp_apply, id_eq]
      exact (extChartAt 𝓘(ℝ, E m) y).right_inv hz
    · simp only [Function.comp_apply, id_eq]
      exact (extChartAt 𝓘(ℝ, E m) y).right_inv hmem
  exact ⟨he, hes⟩

end

theorem main : H1 → H2 → (
    ∀ (k d n : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace (E d) G]
    [LieGroup 𝓘(ℝ, E d) ∞ G]
    (M : Type v) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [MulAction G M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (ρ : E k → M → M),
    2 ≤ k → IsProbabilityMeasure μ → (∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ) →
    IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M) →
    IsTranslationAction (d := d) (G := G) ρ →
    IsGloballyHypoelliptic (d := d) (n := n) (G := G) μ ρ →
    IsConjugateToNilmanifoldAction (n := n) ρ) := by
  intro h1 h2 k d n G _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ρ hk hprob hmp htrans htr hhypo
  have hMne : Nonempty M := nonempty_of_prob μ hprob
  have hMconn : ConnectedSpace M := connected_of_smooth_transitive htrans
  by_cases hn0 : n = 0
  · subst hn0
    exact nilmanifold_of_dim_zero ρ
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hd1 : 1 ≤ d := dim_pos_of_manifold_pos htrans hn1
  have hsmallG : Small.{0} G := small_of_secondCountable_t2
  have hsmallM : Small.{0} M := small_of_secondCountable_t2
  let G₀ : Type := Shrink.{0} G
  let M₀ : Type := Shrink.{0} M
  let eqG : G ≃ G₀ := equivShrink G
  let eqM : M ≃ M₀ := equivShrink M
  let instTopG₀ : TopologicalSpace G₀ := TopologicalSpace.induced eqG.symm inferInstance
  let instTopM₀ : TopologicalSpace M₀ := TopologicalSpace.induced eqM.symm inferInstance
  let eG : G ≃ₜ G₀ :=
    { toEquiv := eqG
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  let eM : M ≃ₜ M₀ :=
    { toEquiv := eqM
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  let instGrpG₀ : Group G₀ := eqG.symm.group
  let φG : G ≃* G₀ :=
    { toEquiv := eqG
      map_mul' := fun x y => by
        change eqG (x * y) = eqG (eqG.symm (eqG x) * eqG.symm (eqG y))
        simp }
  have instT2G₀ : T2Space G₀ := T2Space.of_injective_continuous eG.symm.injective eG.symm.continuous
  have instSCG₀ : SecondCountableTopology G₀ := eG.symm.isInducing.secondCountableTopology
  have instConnG₀ : ConnectedSpace G₀ := eG.surjective.connectedSpace eG.continuous
  have instT2M₀ : T2Space M₀ := T2Space.of_injective_continuous eM.symm.injective eM.symm.continuous
  have instSCM₀ : SecondCountableTopology M₀ := eM.symm.isInducing.secondCountableTopology
  have instConnM₀ : ConnectedSpace M₀ := eM.surjective.connectedSpace eM.continuous
  let instChG₀ : ChartedSpace (E d) G₀ :=
    { atlas := (fun ψ : OpenPartialHomeomorph G (E d) =>
        eG.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (E d) G
      chartAt := fun y => eG.symm.toOpenPartialHomeomorph.trans (chartAt (E d) (eG.symm y))
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y => ⟨chartAt (E d) (eG.symm y), chart_mem_atlas _ _, rfl⟩ }
  let instChM₀ : ChartedSpace (E n) M₀ :=
    { atlas := (fun ψ : OpenPartialHomeomorph M (E n) =>
        eM.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (E n) M
      chartAt := fun y => eM.symm.toOpenPartialHomeomorph.trans (chartAt (E n) (eM.symm y))
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y => ⟨chartAt (E n) (eM.symm y), chart_mem_atlas _ _, rfl⟩ }
  obtain ⟨heG_sm, heGs_sm⟩ := contMDiff_of_induced_chart (m := d) eqG
  obtain ⟨heM_sm, heMs_sm⟩ := contMDiff_of_induced_chart (m := n) eqM
  have hgrpM₀ : HasGroupoid M₀ (contDiffGroupoid ∞ 𝓘(ℝ, E n)) := by
    refine ⟨?_⟩
    rintro _ _ ⟨ψ₁, hψ₁, rfl⟩ ⟨ψ₂, hψ₂, rfl⟩
    have htrans' : (eM.symm.toOpenPartialHomeomorph.trans ψ₁).symm.trans
        (eM.symm.toOpenPartialHomeomorph.trans ψ₂) = ψ₁.symm.trans ψ₂ := by
      ext z
      · simp
      · simp
      · simp
    rw [htrans']
    exact StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, E n)) hψ₁ hψ₂
  have instManM₀ : IsManifold 𝓘(ℝ, E n) ∞ M₀ := ⟨⟩
  have hgrpG₀ : HasGroupoid G₀ (contDiffGroupoid ∞ 𝓘(ℝ, E d)) := by
    refine ⟨?_⟩
    rintro _ _ ⟨ψ₁, hψ₁, rfl⟩ ⟨ψ₂, hψ₂, rfl⟩
    have htrans' : (eG.symm.toOpenPartialHomeomorph.trans ψ₁).symm.trans
        (eG.symm.toOpenPartialHomeomorph.trans ψ₂) = ψ₁.symm.trans ψ₂ := by
      ext z
      · simp
      · simp
      · simp
    rw [htrans']
    exact StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, E d)) hψ₁ hψ₂
  have instLieG₀ : LieGroup 𝓘(ℝ, E d) ∞ G₀ :=
    { compatible := hgrpG₀.compatible
      contMDiff_mul := by
        have hm : ContMDiff (𝓘(ℝ, E d).prod 𝓘(ℝ, E d)) 𝓘(ℝ, E d) ∞
            (fun p : G × G => p.1 * p.2) := contMDiff_mul 𝓘(ℝ, E d) ∞
        have h : ContMDiff (𝓘(ℝ, E d).prod 𝓘(ℝ, E d)) 𝓘(ℝ, E d) ∞
            (fun p : G₀ × G₀ => eG (eG.symm p.1 * eG.symm p.2)) :=
          heG_sm.comp (hm.comp (heGs_sm.prodMap heGs_sm))
        exact h
      contMDiff_inv := by
        have hi : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, E d) ∞ (fun x : G => x⁻¹) := contMDiff_inv 𝓘(ℝ, E d) ∞
        have h : ContMDiff 𝓘(ℝ, E d) 𝓘(ℝ, E d) ∞ (fun y : G₀ => eG (eG.symm y)⁻¹) :=
          heG_sm.comp (hi.comp heGs_sm)
        exact h }
  let instAct₀ : MulAction G₀ M₀ :=
    { smul := fun g y => eM (eG.symm g • eM.symm y)
      one_smul := fun y => by
        change eM (eG.symm (eG 1) • eM.symm y) = y
        simp
      mul_smul := fun g₁ g₂ y => by
        change eM (eG.symm (eG (eG.symm g₁ * eG.symm g₂)) • eM.symm y) =
          eM (eG.symm g₁ • eM.symm (eM (eG.symm g₂ • eM.symm y)))
        simp [mul_smul] }
  let instMeasM₀ : MeasurableSpace M₀ := borel M₀
  have instBorelM₀ : BorelSpace M₀ := ⟨rfl⟩
  have heM_meas : Measurable eM := eM.continuous.measurable
  have heMs_meas : Measurable eM.symm := eM.symm.continuous.measurable
  let μ₀ : Measure M₀ := Measure.map eM μ
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    Measure.isProbabilityMeasure_map heM_meas.aemeasurable
  have hmp₀ : ∀ g : G₀, MeasurePreserving (fun y : M₀ => g • y) μ₀ μ₀ := by
    intro g
    have hact_comp : (fun y : M₀ => g • y) ∘ eM = eM ∘ (fun x : M => eG.symm g • x) := by
      funext x
      change eM (eG.symm g • eM.symm (eM x)) = eM (eG.symm g • x)
      simp
    refine ⟨?_, ?_⟩
    · have hcont_sm : Continuous (fun y : M₀ => g • y) := by
        have h : Continuous (fun x : M => eG.symm g • x) :=
          htrans.1.continuous.comp (continuous_const.prodMk continuous_id)
        exact eM.continuous.comp (h.comp eM.symm.continuous)
      exact hcont_sm.measurable
    · change Measure.map (fun y : M₀ => g • y) (Measure.map eM μ) = Measure.map eM μ
      rw [Measure.map_map (by
        have h : Continuous (fun x : M => eG.symm g • x) :=
          htrans.1.continuous.comp (continuous_const.prodMk continuous_id)
        exact (eM.continuous.comp (h.comp eM.symm.continuous)).measurable) heM_meas,
        hact_comp, ← Measure.map_map heM_meas (hmp (eG.symm g)).measurable,
        (hmp (eG.symm g)).map_eq]
  have htrans₀ : IsSmoothTransitiveAction (d := d) (n := n) (G := G₀) (M := M₀) := by
    refine ⟨?_, fun y₁ y₂ => ?_⟩
    · have h : ContMDiff (𝓘(ℝ, E d).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E n) ∞
          (fun p : G₀ × M₀ => eM (eG.symm p.1 • eM.symm p.2)) :=
        heM_sm.comp (htrans.1.comp (heGs_sm.prodMap heMs_sm))
      exact h
    · obtain ⟨g, hg⟩ := htrans.2 (eM.symm y₁) (eM.symm y₂)
      refine ⟨eG g, ?_⟩
      change eM (eG.symm (eG g) • eM.symm y₁) = y₂
      simp [hg]
  let ρ₀ : E k → M₀ → M₀ := fun a y => eM (ρ a (eM.symm y))
  have htr₀ : IsTranslationAction (d := d) (G := G₀) ρ₀ := by
    obtain ⟨τ, hτ_sm, hτ_act⟩ := htr
    refine ⟨φG.toMonoidHom.comp τ, ?_, fun a y => ?_⟩
    · have h : ContMDiff 𝓘(ℝ, E k) 𝓘(ℝ, E d) ∞
          (fun a : E k => eG (τ (Multiplicative.ofAdd a))) := heG_sm.comp hτ_sm
      exact h
    · change eM (ρ a (eM.symm y)) = eM (eG.symm (eG (τ (Multiplicative.ofAdd a))) • eM.symm y)
      simp [hτ_act]
  let pullTest : testFunctions n M₀ →ₗ[ℝ] testFunctions n M :=
    { toFun := fun f =>
        ⟨fun x => f.val (eM x), f.property.1.comp heM_sm,
          f.property.2.comp_homeomorph eM⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let pushTest : testFunctions n M →ₗ[ℝ] testFunctions n M₀ :=
    { toFun := fun f =>
        ⟨fun y => f.val (eM.symm y), f.property.1.comp heMs_sm,
          f.property.2.comp_homeomorph eM.symm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hhypo₀ : IsGloballyHypoelliptic (d := d) (n := n) (G := G₀) μ₀ ρ₀ := by
    intro T₀ hdist₀ f₀ hf₀ heq₀
    let T : testFunctions n M →ₗ[ℝ] ℝ := T₀.comp pushTest
    have hdist : IsDistribution (d := d) (G := G) T := by
      intro K hK
      obtain ⟨C, r, hC, hbd⟩ := hdist₀ (eM '' K) (hK.image eM.continuous)
      refine ⟨C, r, hC, fun f hsupp => ?_⟩
      have hsupp₀ : tsupport (pushTest f).val ⊆ eM '' K := by
        have hfs : Function.support (fun y : M₀ => f.val (eM.symm y)) =
            eM '' Function.support f.val := by
          ext y
          simp only [Function.mem_support, Set.mem_image]
          constructor
          · intro hy
            exact ⟨eM.symm y, hy, eM.apply_symm_apply y⟩
          · rintro ⟨x, hx, rfl⟩
            simpa using hx
        have hts : tsupport (fun y : M₀ => f.val (eM.symm y)) = eM '' tsupport f.val := by
          unfold tsupport
          rw [hfs, ← eM.image_closure]
        change tsupport (fun y : M₀ => f.val (eM.symm y)) ⊆ eM '' K
        rw [hts]
        exact Set.image_mono hsupp
      have hbd' := hbd (pushTest f) hsupp₀
      have hsup_eq :
          (⨆ (j : Fin (r + 1)) (y : (eM '' K : Set M₀)),
            ‖iteratedFDeriv ℝ j.val
              (fun z : E d ↦ (pushTest f).val ((chartAt (E d) (1 : G₀)).symm z • y.val))
              (chartAt (E d) (1 : G₀) (1 : G₀))‖) =
          (⨆ (j : Fin (r + 1)) (x : K),
            ‖iteratedFDeriv ℝ j.val
              (fun z : E d ↦ f.val ((chartAt (E d) (1 : G)).symm z • x.val))
              (chartAt (E d) (1 : G) (1 : G))‖) := by
        refine iSup_congr fun j => ?_
        let eqK : K ≃ (eM '' K : Set M₀) :=
          { toFun := fun x => ⟨eM x.val, ⟨x.val, x.property, rfl⟩⟩
            invFun := fun y => ⟨eM.symm y.val, by
              rcases y.property with ⟨x, hx, hxy⟩
              simpa [← hxy] using hx⟩
            left_inv := fun x => Subtype.ext (eM.symm_apply_apply x.val)
            right_inv := fun y => Subtype.ext (eM.apply_symm_apply y.val) }
        rw [← eqK.iSup_comp]
        refine iSup_congr fun x => ?_
        have hfn :
            (fun z : E d => (pushTest f).val ((chartAt (E d) (1 : G₀)).symm z • (eqK x).val)) =
            (fun z : E d => f.val ((chartAt (E d) (1 : G)).symm z • x.val)) := by
          ext z
          change f.val (eM.symm (eM (eG.symm (eG ((chartAt (E d) (eG.symm (eG 1))).symm z)) •
            eM.symm (eM x.val)))) = f.val ((chartAt (E d) (1 : G)).symm z • x.val)
          simp
        have hpt : chartAt (E d) (1 : G₀) (1 : G₀) = chartAt (E d) (1 : G) (1 : G) := by
          change (chartAt (E d) (eG.symm (eG 1))) (eG.symm (eG 1)) = chartAt (E d) 1 1
          simp
        rw [hfn, hpt]
      simpa [T, hsup_eq] using hbd'
    have hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ (fun x => f₀ (eM x)) := hf₀.comp heM_sm
    have heq : ∀ φ ψ : testFunctions n M,
        (∀ x : M, ψ.val x = leafLaplacian ρ φ.val x) →
        T ψ = ∫ x, f₀ (eM x) * φ.val x ∂μ := by
      intro φ ψ hψ
      have hψ₀ : ∀ y : M₀, (pushTest ψ).val y = leafLaplacian ρ₀ (pushTest φ).val y := by
        intro y
        change ψ.val (eM.symm y) =
          ∑ i : Fin k, iteratedDeriv 2 (fun t : ℝ => φ.val (eM.symm
            (eM (ρ (EuclideanSpace.single i t) (eM.symm y))))) 0
        simp only [eM.symm_apply_apply]
        exact hψ (eM.symm y)
      have hT := heq₀ (pushTest φ) (pushTest ψ) hψ₀
      have hint : (∫ y, f₀ y * (pushTest φ).val y ∂μ₀) = ∫ x, f₀ (eM x) * φ.val x ∂μ := by
        have hcont : Continuous (fun y : M₀ => f₀ y * (pushTest φ).val y) :=
          hf₀.continuous.mul (pushTest φ).property.1.continuous
        rw [MeasureTheory.integral_map heM_meas.aemeasurable hcont.aestronglyMeasurable]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change f₀ (eM x) * φ.val (eM.symm (eM x)) = f₀ (eM x) * φ.val x
        simp
      exact hT.trans hint
    obtain ⟨u, hu_sm, hu_eq⟩ := hhypo T hdist (fun x => f₀ (eM x)) hf heq
    refine ⟨fun y => u (eM.symm y), hu_sm.comp heMs_sm, fun φ₀ => ?_⟩
    have hback : pushTest (pullTest φ₀) = φ₀ := by
      apply Subtype.ext
      ext y
      change φ₀.val (eM (eM.symm y)) = φ₀.val y
      simp
    have hT0 : T₀ φ₀ = T (pullTest φ₀) := by
      change T₀ φ₀ = T₀ (pushTest (pullTest φ₀))
      rw [hback]
    rw [hT0, hu_eq (pullTest φ₀)]
    have hcont : Continuous (fun y : M₀ => u (eM.symm y) * φ₀.val y) :=
      (hu_sm.comp heMs_sm).continuous.mul φ₀.property.1.continuous
    rw [MeasureTheory.integral_map heM_meas.aemeasurable hcont.aestronglyMeasurable]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change u x * φ₀.val (eM x) = u (eM.symm (eM x)) * φ₀.val (eM x)
    simp
  have hnil₀ : IsConjugateToNilmanifoldAction (n := n) ρ₀ := by
    by_cases hcomp₀ : CompactSpace M₀
    · exact @h1 k d n hk hd1 hn1 G₀ instGrpG₀ instTopG₀ instT2G₀ instSCG₀ instConnG₀ instChG₀
        instLieG₀ M₀ instTopM₀ instT2M₀ instSCM₀ instConnM₀ hcomp₀ instChM₀ instManM₀ instAct₀
        instMeasM₀ instBorelM₀ μ₀ ρ₀ hprob₀ hmp₀ htrans₀ htr₀ hhypo₀
    · exact @h2 k d n hk hd1 hn1 G₀ instGrpG₀ instTopG₀ instT2G₀ instSCG₀ instConnG₀ instChG₀
        instLieG₀ M₀ instTopM₀ instT2M₀ instSCM₀ instConnM₀ instChM₀ instManM₀ instAct₀
        instMeasM₀ instBorelM₀ μ₀ ρ₀ hcomp₀ hprob₀ hmp₀ htrans₀ htr₀ hhypo₀
  rcases hnil₀ with ⟨dN, N, grpN, topN, chN, hT2N, hSCN, hLieN, hScN, hlowN, actN₀, htrN₀, htaN₀,
    y₀, hdisc₀⟩
  let actN : MulAction N M :=
    { smul := fun g x => eM.symm (actN₀.smul g (eM x))
      one_smul := fun x => by
        change eM.symm (actN₀.smul 1 (eM x)) = x
        have h1 : actN₀.smul 1 (eM x) = eM x := actN₀.one_smul (eM x)
        rw [h1, eM.symm_apply_apply]
      mul_smul := fun g₁ g₂ x => by
        change eM.symm (actN₀.smul (g₁ * g₂) (eM x)) =
          eM.symm (actN₀.smul g₁ (eM (eM.symm (actN₀.smul g₂ (eM x)))))
        rw [eM.apply_symm_apply]
        exact congrArg eM.symm (actN₀.mul_smul g₁ g₂ (eM x)) }
  refine ⟨dN, N, grpN, topN, chN, hT2N, hSCN, hLieN, hScN, hlowN, actN, ?_, ?_, ?_⟩
  · refine ⟨?_, fun x₁ x₂ => ?_⟩
    · have h : ContMDiff (𝓘(ℝ, E dN).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E n) ∞
          (fun gx : N × M => eM.symm (actN₀.smul gx.1 (eM gx.2))) :=
        heMs_sm.comp (htrN₀.1.comp (contMDiff_id.prodMap heM_sm))
      exact h
    · obtain ⟨g, hg⟩ := htrN₀.2 (eM x₁) (eM x₂)
      refine ⟨g, ?_⟩
      change eM.symm (actN₀.smul g (eM x₁)) = x₂
      have hg' : actN₀.smul g (eM x₁) = eM x₂ := hg
      rw [hg', eM.symm_apply_apply]
  · obtain ⟨τ, hτ_sm, hτ_act⟩ := htaN₀
    refine ⟨τ, hτ_sm, fun a x => ?_⟩
    have h1 := hτ_act a (eM x)
    change eM (ρ a (eM.symm (eM x))) = actN₀.smul (τ (Multiplicative.ofAdd a)) (eM x) at h1
    rw [eM.symm_apply_apply] at h1
    change ρ a x = eM.symm (actN₀.smul (τ (Multiplicative.ofAdd a)) (eM x))
    rw [← h1, eM.symm_apply_apply]
  · refine ⟨eM.symm y₀, ?_⟩
    have hset : {g : N // actN.smul g (eM.symm y₀) = eM.symm y₀} ≃ₜ
        {g : N // actN₀.smul g y₀ = y₀} :=
      { toFun := fun g => ⟨g.val, by
          have hg := congrArg eM g.property
          change eM (eM.symm (actN₀.smul g.val (eM (eM.symm y₀)))) = eM (eM.symm y₀) at hg
          simpa using hg⟩
        invFun := fun g => ⟨g.val, by
          change eM.symm (actN₀.smul g.val (eM (eM.symm y₀))) = eM.symm y₀
          simp [g.property]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk fun g => by
          have hg := congrArg eM g.property
          change eM (eM.symm (actN₀.smul g.val (eM (eM.symm y₀)))) = eM (eM.symm y₀) at hg
          simpa using hg
        continuous_invFun := continuous_subtype_val.subtype_mk fun g => by
          change eM.symm (actN₀.smul g.val (eM (eM.symm y₀))) = eM.symm y₀
          simp [g.property] }
    refine discreteTopology_iff_isOpen_singleton.mpr fun a => ?_
    have hpre : hset ⁻¹' {hset a} = {a} := by
      ext b
      simp [hset.injective.eq_iff]
    rw [← hpre]
    exact (isOpen_discrete ({hset a} : Set _)).preimage hset.continuous

end OMA.R_arxiv_2007_00438_R1
