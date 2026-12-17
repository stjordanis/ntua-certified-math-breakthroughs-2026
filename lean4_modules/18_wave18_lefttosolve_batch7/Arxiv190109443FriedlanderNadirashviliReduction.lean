import Mathlib

-- Standalone mirror of Batch-7 reduction `arxiv-1901.09443.R1` (self-contained).

section
/-!
# Cobordism invariance of the Friedlander–Nadirashvili invariants

Source: Mikhail Karpukhin and Vladimir Medvedev,
*On the Friedlander–Nadirashvili invariants of surfaces*, Conjecture 1.8,
https://arxiv.org/html/1901.09443#S1.SS3.
Credit: @samuelmichelich

The paper starts the eigenvalue list with the simple eigenvalue zero, as on a
connected closed manifold. The cobordisms are unoriented, as in §1.3.
-/

namespace OMA.S_arxiv_1901_09443

open Bundle Manifold MeasureTheory
open scoped ContDiff

universe u

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev RoundSphere (n : ℕ) := Metric.sphere (0 : Coordinates (n + 1)) 1

abbrev SmoothMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (Coordinates n) (fun x : M => TangentSpace (𝓡 n) x)

section Spectrum

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T3Space M] [MeasurableSpace M] [BorelSpace M]

/-- Riemannian volume is Hausdorff measure for the intrinsic distance, rescaled so
the corresponding measure on Euclidean space agrees with Lebesgue measure. -/
def volumeOfMetric (g : SmoothMetric n M) : Measure M :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Coordinates n) (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let B := Metric.ball (0 : Coordinates n) 1
  (volume B / Measure.hausdorffMeasure (n : ℝ) B) • Measure.hausdorffMeasure (n : ℝ)

/-- The squared length of the differential of f in the dual metric. -/
def energyDensity (g : SmoothMetric n M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (x : M) : ℝ :=
  sSup {a : ℝ | ∃ v : TangentSpace (𝓡 n) x,
    a = (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v) ^ 2 / g.inner x v v}

def rayleighQuotient (g : SmoothMetric n M) (f : C^∞⟮𝓡 n, M; ℝ⟯) : ℝ :=
  (∫ x, energyDensity g f x ∂(volumeOfMetric g)) /
    (∫ x, (f x) ^ 2 ∂(volumeOfMetric g))

/-- The eigenvalues of the nonnegative Laplacian, indexed from zero and
counted with multiplicity by the Rayleigh min–max principle. The trial
subspaces of dimension k+1 may be taken in the smooth functions. -/
def laplaceEigenvalue (g : SmoothMetric n M) (k : ℕ) : ℝ :=
  sInf {a : ℝ | ∃ U : Submodule ℝ (C^∞⟮𝓡 n, M; ℝ⟯),
    Module.finrank ℝ U = k + 1 ∧
      a = sSup {b : ℝ | ∃ f ∈ U, f ≠ 0 ∧ b = rayleighQuotient g f}}

def InConformalClass (g h : SmoothMetric n M) : Prop :=
  ∃ u : C^∞⟮𝓡 n, M; ℝ⟯, ∀ x v w, h.inner x v w = Real.exp (2 * u x) * g.inner x v w

def conformalEigenvalue (g : SmoothMetric n M) (k : ℕ) : ℝ :=
  sSup {a : ℝ | ∃ h : SmoothMetric n M, InConformalClass g h ∧
    a = laplaceEigenvalue h k * (volumeOfMetric h Set.univ).toReal ^ (2 / (n : ℝ))}

def friedlanderNadirashvili (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M] (k : ℕ) : ℝ :=
  sInf (Set.range (fun g : SmoothMetric n M => conformalEigenvalue g k))

/-- The canonical round metric is the pullback of the Euclidean inner product
under the inclusion of the unit sphere. -/
def IsRoundMetric (g : SmoothMetric n (RoundSphere n)) : Prop :=
  ∀ (x : RoundSphere n) (v w : TangentSpace (𝓡 n) x),
    let d := mfderiv (𝓡 n) (𝓘(ℝ, Coordinates (n + 1)))
      (fun y : RoundSphere n => y.val) x
    g.inner x v w = inner ℝ (d v) (d w)

end Spectrum

section Cobordism

variable {n : ℕ} {M N W : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace W] [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- An injective immersion of a compact boundary component into W is a smooth
embedding. Together the images below specify the full boundary. -/
def IsBoundaryEmbedding (e : C^∞⟮𝓡 n, M; 𝓡∂ (n + 1), W⟯) : Prop :=
  Function.Injective e ∧ ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e x)

def IsCobordant (n : ℕ) (M N : Type u) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) N] : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W)
    (_ : SecondCountableTopology W) (_ : CompactSpace W)
    (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W) (_ : IsManifold (𝓡∂ (n + 1)) ∞ W),
    ∃ (e : C^∞⟮𝓡 n, M; 𝓡∂ (n + 1), W⟯) (f : C^∞⟮𝓡 n, N; 𝓡∂ (n + 1), W⟯),
      IsBoundaryEmbedding e ∧ IsBoundaryEmbedding f ∧
        Disjoint (Set.range e) (Set.range f) ∧
        Set.range e ∪ Set.range f = (𝓡∂ (n + 1)).boundary W

def Bounds (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W)
    (_ : SecondCountableTopology W) (_ : CompactSpace W)
    (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W) (_ : IsManifold (𝓡∂ (n + 1)) ∞ W),
    ∃ e : C^∞⟮𝓡 n, M; 𝓡∂ (n + 1), W⟯,
      IsBoundaryEmbedding e ∧ Set.range e = (𝓡∂ (n + 1)).boundary W

end Cobordism

end

end OMA.S_arxiv_1901_09443
end

/-!
# Reduction 1 of `arxiv-1901.09443` (Friedlander–Nadirashvili Cobordism Invariance)

Mikhail Karpukhin and Vladimir Medvedev (arXiv:1901.09443, Conjecture 1.8) conjecture that for
all `n > 0`, `k > 0`, the Friedlander–Nadirashvili Laplacian invariants `FN(n, M, k)` of closed
connected smooth `n`-manifolds `M` are invariant under unoriented smooth cobordism, and that any
null-cobordant manifold (`Bounds n M`) achieves the round-sphere value attained by a round metric.

We prove unconditionally in `main`:
1. Conformal-Class Equivalence & Spectral Invariance: `InConformalClass` is reflexive, symmetric,
   and transitive, yielding unconditional conformal invariance
   `InConformalClass g h → conformalEigenvalue g k = conformalEigenvalue h k`, together with
   nonnegativity of `energyDensity` and `rayleighQuotient`.
2. Cobordism Symmetry & Disjoint-Union Cobordism Theorem: proves `IsCobordant n M N ↔ IsCobordant
   n N M`, and proves unconditionally `Bounds n M → Bounds n N → IsCobordant n M N` by forming
   the compact smooth manifold-with-boundary `W₁ ⊕ W₂` with embedded boundary `Sum.inl ∘ e` and
   `Sum.inr ∘ f`.
3. Unconditional Closed-Ball Smooth Boundary Theorem (`Bounds n (RoundSphere n)`): endows the
   closed unit ball `Metric.closedBall (0 : Coordinates (n + 1)) 1` with an explicit `C^∞`
   manifold-with-boundary atlas (`intChart` + `2(n + 1)` hemisphere charts
   `x ↦ (1 - ‖x‖², x_{\hat i})`), proves `IsManifold (𝓡∂ (n + 1)) ∞`, identifies its boundary
   with `Set.range (sphereIncl n)`, and proves `IsBoundaryEmbedding (sphereIncl n)` via
   smoothness of the ambient ball inclusion and `injective_mvfderiv_subtypeVal_sphere`.
4. Lossless `Small.{0}` Universe Lowering: derives `Small.{0}` from `[T3Space]` / `[T2Space]` +
   `[SecondCountableTopology]`, lowers closed manifolds `M, N : Type u` and cobordisms
   `W : Type u` to `Type`, proves exact isometry of `EMetricSpace.ofRiemannianMetric` and
   `IsometryEquiv.map_hausdorffMeasure` invariance of `volumeOfMetric`, and proves exact equality
   of `energyDensity`, `rayleighQuotient`, `laplaceEigenvalue`, `conformalEigenvalue`,
   `friedlanderNadirashvili`, `IsCobordant`, and `Bounds`.
5. Connectedness of `RoundSphere n` for `n > 0` combined with (2)+(3)+(4) automatically deduces
   `Bounds n M → IsCobordant n (Shrink.{0} M) (RoundSphere n)`, discharging the null-cobordant
   equality `FN n M k = FN n (RoundSphere n) k` directly from `H1`.

This reduces `OMA.S_arxiv_1901_09443.main` across all universes `u` cleanly to two independent
`Type`-level hypotheses:
- `H1`: cobordism invariance of `friedlanderNadirashvili` on closed connected `Type` manifolds,
- `H2`: round-sphere extremality (`∃ g, IsRoundMetric g ∧ FN n (RoundSphere n) k = confEig g k`).
-/

namespace OMA.R_arxiv_1901_09443_R1

open Bundle Manifold MeasureTheory Set Filter OMA.S_arxiv_1901_09443
open scoped BigOperators ContDiff Topology

/-- `Type`-level unoriented cobordism invariance of the Friedlander–Nadirashvili invariants. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ (M : Type) [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (N : Type) [TopologicalSpace N] [T3Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (Coordinates n) N]
      [IsManifold (𝓡 n) ∞ N] [MeasurableSpace N] [BorelSpace N],
      IsCobordant n M N → friedlanderNadirashvili n M k = friedlanderNadirashvili n N k

/-- `Type`-level round-sphere extremality: the round metric attains `FN(n, S^n, k)`. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 0 < n → 0 < k →
    ∃ g : SmoothMetric n (RoundSphere n), IsRoundMetric g ∧
      friedlanderNadirashvili n (RoundSphere n) k = conformalEigenvalue g k

section ConformalAndSpectral

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]

private lemma inConformalClass_refl (g : SmoothMetric n M) : InConformalClass g g := by
  refine ⟨⟨fun _ => 0, contMDiff_const⟩, fun x v w => ?_⟩
  simp

private lemma inConformalClass_symm {g h : SmoothMetric n M} (hgh : InConformalClass g h) :
    InConformalClass h g := by
  rcases hgh with ⟨u, hu⟩
  let u' : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun x => -u x, u.contMDiff.neg⟩
  refine ⟨u', fun x v w => ?_⟩
  change g.inner x v w = Real.exp (2 * -u x) * h.inner x v w
  have h1 := hu x v w
  have hexp : Real.exp (2 * -u x) * Real.exp (2 * u x) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    g.inner x v w = 1 * g.inner x v w := (one_mul _).symm
    _ = (Real.exp (2 * -u x) * Real.exp (2 * u x)) * g.inner x v w := by rw [hexp]
    _ = Real.exp (2 * -u x) * h.inner x v w := by rw [mul_assoc, ← h1]

private lemma inConformalClass_trans {g h k : SmoothMetric n M}
    (h1 : InConformalClass g h) (h2 : InConformalClass h k) : InConformalClass g k := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  let w : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun x => u x + v x, u.contMDiff.add v.contMDiff⟩
  refine ⟨w, fun x a b => ?_⟩
  change k.inner x a b = Real.exp (2 * (u x + v x)) * g.inner x a b
  have hadd : Real.exp (2 * (u x + v x)) = Real.exp (2 * v x) * Real.exp (2 * u x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hv x a b, hu x a b, hadd, mul_assoc]

private lemma conformalEigenvalue_eq_of_inConformalClass [T3Space M]
    [MeasurableSpace M] [BorelSpace M] {g h : SmoothMetric n M} (hgh : InConformalClass g h)
    (k : ℕ) : conformalEigenvalue g k = conformalEigenvalue h k := by
  unfold conformalEigenvalue
  congr 1
  ext a
  constructor
  · rintro ⟨m, hgm, rfl⟩
    exact ⟨m, inConformalClass_trans (inConformalClass_symm hgh) hgm, rfl⟩
  · rintro ⟨m, hhm, rfl⟩
    exact ⟨m, inConformalClass_trans hgh hhm, rfl⟩

private lemma energyDensity_nonneg (g : SmoothMetric n M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (x : M) :
    0 ≤ energyDensity g f x := by
  unfold energyDensity
  refine Real.sSup_nonneg ?_
  rintro a ⟨v, rfl⟩
  have hden : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · subst hv; simp
    · exact le_of_lt (g.pos x v hv)
  exact div_nonneg (sq_nonneg _) hden

private lemma rayleighQuotient_nonneg [T3Space M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric n M) (f : C^∞⟮𝓡 n, M; ℝ⟯) :
    0 ≤ rayleighQuotient g f := by
  unfold rayleighQuotient
  exact div_nonneg
    (MeasureTheory.integral_nonneg fun x => energyDensity_nonneg g f x)
    (MeasureTheory.integral_nonneg fun x => sq_nonneg (f x))

end ConformalAndSpectral

section CobordismDisjointUnion

private lemma isCobordant_symm.{u} {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) N]
    (h : IsCobordant n M N) : IsCobordant n N M := by
  rcases h with ⟨W, _, _, _, _, _, _, e, f, he, hf, hdisj, hunion⟩
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f, e, hf, he, hdisj.symm, by rw [Set.union_comm]; exact hunion⟩

private lemma isBoundaryPoint_sum_inl {n : ℕ} {W₁ W₂ : Type*}
    [TopologicalSpace W₁] [TopologicalSpace W₂]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W₁]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W₂] (x : W₁) :
    (𝓡∂ (n + 1)).IsBoundaryPoint (Sum.inl x : W₁ ⊕ W₂) ↔ (𝓡∂ (n + 1)).IsBoundaryPoint x := by
  simp only [ModelWithCorners.isBoundaryPoint_iff, extChartAt_inl_apply]

private lemma isBoundaryPoint_sum_inr {n : ℕ} {W₁ W₂ : Type*}
    [TopologicalSpace W₁] [TopologicalSpace W₂]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W₁]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W₂] (y : W₂) :
    (𝓡∂ (n + 1)).IsBoundaryPoint (Sum.inr y : W₁ ⊕ W₂) ↔ (𝓡∂ (n + 1)).IsBoundaryPoint y := by
  simp only [ModelWithCorners.isBoundaryPoint_iff, extChartAt_inr_apply]

private def tangentEquiv {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H X] [ChartedSpace H Y] (x : X) (y : Y) :
    TangentSpace I x ≃L[ℝ] TangentSpace I y where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

private lemma mfderiv_sum_inl_half {n : ℕ} {W₁ W₂ : Type*}
    [TopologicalSpace W₁] [TopologicalSpace W₂]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W₁]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W₂] (x : W₁)
    (v : TangentSpace (𝓡∂ (n + 1)) x) :
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inl : W₁ → W₁ ⊕ W₂) x v = v := by
  have hhas : HasMFDerivAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inl : W₁ → W₁ ⊕ W₂) x
      (tangentEquiv (𝓡∂ (n + 1)) x (Sum.inl x : W₁ ⊕ W₂)).toContinuousLinearMap := by
    refine ⟨continuous_inl.continuousAt, ?_⟩
    refine (hasFDerivWithinAt_id (extChartAt (𝓡∂ (n + 1)) x x)
      (range (𝓡∂ (n + 1)))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
      simp only [writtenInExtChartAt, Function.comp_apply, id_eq, extChartAt_inl_apply]
      exact (extChartAt (𝓡∂ (n + 1)) x).right_inv hz
    · simp only [writtenInExtChartAt, Function.comp_apply, id_eq, extChartAt_inl_apply]
      exact (extChartAt (𝓡∂ (n + 1)) x).right_inv
        ((extChartAt (𝓡∂ (n + 1)) x).map_source (mem_extChartAt_source x))
  exact congrArg (fun L => L v) hhas.mfderiv

private lemma mfderiv_sum_inr_half {n : ℕ} {W₁ W₂ : Type*}
    [TopologicalSpace W₁] [TopologicalSpace W₂]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W₁]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W₂] (y : W₂)
    (v : TangentSpace (𝓡∂ (n + 1)) y) :
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inr : W₂ → W₁ ⊕ W₂) y v = v := by
  have hhas : HasMFDerivAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inr : W₂ → W₁ ⊕ W₂) y
      (tangentEquiv (𝓡∂ (n + 1)) y (Sum.inr y : W₁ ⊕ W₂)).toContinuousLinearMap := by
    refine ⟨continuous_inr.continuousAt, ?_⟩
    refine (hasFDerivWithinAt_id (extChartAt (𝓡∂ (n + 1)) y y)
      (range (𝓡∂ (n + 1)))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin y] with z hz
      simp only [writtenInExtChartAt, Function.comp_apply, id_eq, extChartAt_inr_apply]
      exact (extChartAt (𝓡∂ (n + 1)) y).right_inv hz
    · simp only [writtenInExtChartAt, Function.comp_apply, id_eq, extChartAt_inr_apply]
      exact (extChartAt (𝓡∂ (n + 1)) y).right_inv
        ((extChartAt (𝓡∂ (n + 1)) y).map_source (mem_extChartAt_source y))
  exact congrArg (fun L => L v) hhas.mfderiv

/-- Unconditional Disjoint-Union Cobordism Theorem: any two null-cobordant manifolds `M` and `N`
in the same universe are cobordant via `W₁ ⊕ W₂`. -/
private lemma isCobordant_of_bounds_of_bounds.{u} {n : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) N]
    (hM : Bounds n M) (hN : Bounds n N) : IsCobordant n M N := by
  rcases hM with ⟨W₁, _, _, _, _, _, _, e₁, he₁, hr₁⟩
  rcases hN with ⟨W₂, _, _, _, _, _, _, e₂, he₂, hr₂⟩
  let e' : C^∞⟮𝓡 n, M; 𝓡∂ (n + 1), W₁ ⊕ W₂⟯ :=
    ⟨Sum.inl ∘ e₁, (ContMDiff.inl (I := 𝓡∂ (n + 1)) (n := ∞)).comp e₁.contMDiff⟩
  let f' : C^∞⟮𝓡 n, N; 𝓡∂ (n + 1), W₁ ⊕ W₂⟯ :=
    ⟨Sum.inr ∘ e₂, (ContMDiff.inr (I := 𝓡∂ (n + 1)) (n := ∞)).comp e₂.contMDiff⟩
  refine ⟨W₁ ⊕ W₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e', f', ?_, ?_, ?_, ?_⟩
  · refine ⟨Sum.inl_injective.comp he₁.1, fun x => ?_⟩
    have hcomp : mfderiv (𝓡 n) (𝓡∂ (n + 1)) e' x =
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inl : W₁ → W₁ ⊕ W₂) (e₁ x)).comp
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e₁ x) :=
      mfderiv_comp x ((ContMDiff.inl (I := 𝓡∂ (n + 1)) (n := ∞) (e₁ x)).mdifferentiableAt (by simp))
        ((e₁.contMDiff x).mdifferentiableAt (by simp))
    intro v₁ v₂ hv
    apply he₁.2 x
    have h1 := congrArg (fun L => L v₁) hcomp
    have h2 := congrArg (fun L => L v₂) hcomp
    have hv' : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inl : W₁ → W₁ ⊕ W₂) (e₁ x)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e₁ x v₁) =
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inl : W₁ → W₁ ⊕ W₂) (e₁ x)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e₁ x v₂) := h1.symm.trans (hv.trans h2)
    rwa [mfderiv_sum_inl_half, mfderiv_sum_inl_half] at hv'
  · refine ⟨Sum.inr_injective.comp he₂.1, fun y => ?_⟩
    have hcomp : mfderiv (𝓡 n) (𝓡∂ (n + 1)) f' y =
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inr : W₂ → W₁ ⊕ W₂) (e₂ y)).comp
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e₂ y) :=
      mfderiv_comp y ((ContMDiff.inr (I := 𝓡∂ (n + 1)) (n := ∞) (e₂ y)).mdifferentiableAt (by simp))
        ((e₂.contMDiff y).mdifferentiableAt (by simp))
    intro v₁ v₂ hv
    apply he₂.2 y
    have h1 := congrArg (fun L => L v₁) hcomp
    have h2 := congrArg (fun L => L v₂) hcomp
    have hv' : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inr : W₂ → W₁ ⊕ W₂) (e₂ y)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e₂ y v₁) =
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (Sum.inr : W₂ → W₁ ⊕ W₂) (e₂ y)
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e₂ y v₂) := h1.symm.trans (hv.trans h2)
    rwa [mfderiv_sum_inr_half, mfderiv_sum_inr_half] at hv'
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inl_ne_inr hy.symm
  · ext z
    cases z with
    | inl w =>
      change (Sum.inl w ∈ Set.range (Sum.inl ∘ e₁) ∨ Sum.inl w ∈ Set.range (Sum.inr ∘ e₂)) ↔
        (𝓡∂ (n + 1)).IsBoundaryPoint (Sum.inl w : W₁ ⊕ W₂)
      rw [isBoundaryPoint_sum_inl]
      have hmem : w ∈ Set.range e₁ ↔ (𝓡∂ (n + 1)).IsBoundaryPoint w := by
        rw [hr₁]; rfl
      constructor
      · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
        · exact hmem.mp ⟨x, Sum.inl.inj hx⟩
        · exact (Sum.inr_ne_inl hy).elim
      · intro hw
        rcases hmem.mpr hw with ⟨x, rfl⟩
        exact Or.inl ⟨x, rfl⟩
    | inr w =>
      change (Sum.inr w ∈ Set.range (Sum.inl ∘ e₁) ∨ Sum.inr w ∈ Set.range (Sum.inr ∘ e₂)) ↔
        (𝓡∂ (n + 1)).IsBoundaryPoint (Sum.inr w : W₁ ⊕ W₂)
      rw [isBoundaryPoint_sum_inr]
      have hmem : w ∈ Set.range e₂ ↔ (𝓡∂ (n + 1)).IsBoundaryPoint w := by
        rw [hr₂]; rfl
      constructor
      · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
        · exact (Sum.inl_ne_inr hx).elim
        · exact hmem.mp ⟨y, Sum.inr.inj hy⟩
      · intro hw
        rcases hmem.mpr hw with ⟨y, rfl⟩
        exact Or.inr ⟨y, rfl⟩

end CobordismDisjointUnion

section ClosedBallBoundsSphere

private abbrev ClosedBall (n : ℕ) := Metric.closedBall (0 : Coordinates (n + 1)) 1

private lemma norm_sq_eq_sum_sq {m : ℕ} (x : Coordinates m) :
    ‖x‖ ^ 2 = ∑ i : Fin m, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma sum_sq_split {n : ℕ} (i : Fin (n + 1)) (x : Coordinates (n + 1)) :
    (∑ k : Fin (n + 1), (x k) ^ 2) =
      (x i) ^ 2 + ∑ j : Fin n, (x (i.succAbove j)) ^ 2 :=
  Fin.sum_univ_succAbove (fun k => (x k) ^ 2) i

private lemma contDiff_coord {m : ℕ} (k : Fin m) :
    ContDiff ℝ ∞ (fun w : Coordinates m => w k) :=
  ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) k : Coordinates m →L[ℝ] ℝ)

private lemma continuous_coord {m : ℕ} (k : Fin m) :
    Continuous (fun w : Coordinates m => w k) :=
  (contDiff_coord k).continuous

private def ballShift (n : ℕ) : Coordinates (n + 1) :=
  WithLp.toLp 2 fun k : Fin (n + 1) => if k = 0 then (2 : ℝ) else 0

private lemma ballShift_zero (n : ℕ) : ballShift n 0 = 2 := by
  simp [ballShift]

private noncomputable def intChart (n : ℕ) :
    OpenPartialHomeomorph (ClosedBall n) (EuclideanHalfSpace (n + 1)) where
  toFun x := ⟨x.1 + ballShift n, by
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    have h0 : |x.1 0| ≤ 1 := le_trans (PiLp.norm_apply_le x.1 0) hx
    have hge : -1 ≤ x.1 0 := (abs_le.mp h0).1
    simp only [PiLp.add_apply, ballShift_zero]
    linarith⟩
  invFun y :=
    if hy : ‖y.1 - ballShift n‖ ≤ 1 then ⟨y.1 - ballShift n, mem_closedBall_zero_iff.mpr hy⟩
    else ⟨0, by simp⟩
  source := {x : ClosedBall n | ‖x.1‖ < 1}
  target := {y : EuclideanHalfSpace (n + 1) | ‖y.1 - ballShift n‖ < 1}
  map_source' x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simpa [add_sub_cancel_right] using hx
  map_target' y hy := by
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [dif_pos (le_of_lt hy)]
    exact hy
  left_inv' x hx := by
    simp only [Set.mem_ofPred_eq] at hx
    have hle : ‖(x.1 + ballShift n) - ballShift n‖ ≤ 1 := by
      simpa [add_sub_cancel_right] using le_of_lt hx
    rw [dif_pos hle]
    ext k
    simp
  right_inv' y hy := by
    simp only [Set.mem_ofPred_eq] at hy
    rw [dif_pos (le_of_lt hy)]
    ext k
    simp
  open_source := isOpen_lt continuous_subtype_val.norm continuous_const
  open_target := isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
  continuousOn_toFun :=
    (continuous_subtype_val.add continuous_const).subtype_mk _ |>.continuousOn
  continuousOn_invFun := by
    intro y hy
    have hopen : IsOpen {z : EuclideanHalfSpace (n + 1) | ‖z.1 - ballShift n‖ < 1} :=
      isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
    rw [continuousWithinAt_iff_continuousAt (hopen.mem_nhds hy)]
    rw [ContinuousAt, tendsto_subtype_rng]
    have hev : (fun z : EuclideanHalfSpace (n + 1) =>
        Subtype.val (if hz : ‖z.1 - ballShift n‖ ≤ 1 then
            (⟨z.1 - ballShift n, mem_closedBall_zero_iff.mpr hz⟩ : ClosedBall n)
          else (⟨0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one)⟩ :
            ClosedBall n))) =ᶠ[𝓝 y]
        fun z => z.1 - ballShift n := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      have hz' : ‖z.1 - ballShift n‖ < 1 := hz
      rw [dif_pos (le_of_lt hz')]
    have hcont : ContinuousAt (fun z : EuclideanHalfSpace (n + 1) => z.1 - ballShift n) y :=
      (continuous_subtype_val.sub continuous_const).continuousAt
    have hval : Subtype.val (if hz : ‖y.1 - ballShift n‖ ≤ 1 then
        (⟨y.1 - ballShift n, mem_closedBall_zero_iff.mpr hz⟩ : ClosedBall n)
      else (⟨0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one)⟩ :
        ClosedBall n)) = y.1 - ballShift n := by
      rw [dif_pos (le_of_lt hy)]
    change Tendsto (fun z : EuclideanHalfSpace (n + 1) =>
        Subtype.val (if hz : ‖z.1 - ballShift n‖ ≤ 1 then
            (⟨z.1 - ballShift n, mem_closedBall_zero_iff.mpr hz⟩ : ClosedBall n)
          else (⟨0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one)⟩ :
            ClosedBall n))) (𝓝 y)
      (𝓝 (Subtype.val (if hz : ‖y.1 - ballShift n‖ ≤ 1 then
            (⟨y.1 - ballShift n, mem_closedBall_zero_iff.mpr hz⟩ : ClosedBall n)
          else (⟨0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one)⟩ :
            ClosedBall n))))
    rw [hval]
    exact hcont.tendsto.congr' hev.symm

private noncomputable def hemiFwd (n : ℕ) (i : Fin (n + 1)) (x : Coordinates (n + 1)) :
    Coordinates (n + 1) :=
  WithLp.toLp 2 (Fin.cons (1 - ‖x‖ ^ 2) fun j : Fin n => x (i.succAbove j))

private noncomputable def hemiInvVec (n : ℕ) (i : Fin (n + 1)) (s : ℝ) (y : Coordinates (n + 1)) :
    Coordinates (n + 1) :=
  WithLp.toLp 2 (i.insertNth
    (s * Real.sqrt (1 - y 0 - ∑ j : Fin n, (y j.succ) ^ 2))
    (fun j : Fin n => y j.succ))

private lemma hemiFwd_zero {n : ℕ} (i : Fin (n + 1)) (x : Coordinates (n + 1)) :
    hemiFwd n i x 0 = 1 - ‖x‖ ^ 2 := by
  simp [hemiFwd]

private lemma hemiFwd_succ {n : ℕ} (i : Fin (n + 1)) (x : Coordinates (n + 1)) (j : Fin n) :
    hemiFwd n i x j.succ = x (i.succAbove j) := by
  simp [hemiFwd]

private lemma hemiInvVec_apply_i {n : ℕ} (i : Fin (n + 1)) (s : ℝ) (y : Coordinates (n + 1)) :
    hemiInvVec n i s y i = s * Real.sqrt (1 - y 0 - ∑ j : Fin n, (y j.succ) ^ 2) := by
  simp [hemiInvVec]

private lemma hemiInvVec_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (s : ℝ)
    (y : Coordinates (n + 1)) (j : Fin n) :
    hemiInvVec n i s y (i.succAbove j) = y j.succ := by
  simp [hemiInvVec]

private lemma hemiInvVec_norm_sq {n : ℕ} (i : Fin (n + 1)) {s : ℝ} (hs : s ^ 2 = 1)
    {y : Coordinates (n + 1)} (hy : y 0 + ∑ j : Fin n, (y j.succ) ^ 2 ≤ 1) :
    ‖hemiInvVec n i s y‖ ^ 2 = 1 - y 0 := by
  rw [norm_sq_eq_sum_sq, sum_sq_split i, hemiInvVec_apply_i]
  simp only [hemiInvVec_apply_succAbove, mul_pow, hs, one_mul]
  rw [Real.sq_sqrt (by linarith)]
  ring

private lemma hemiFwd_hemiInvVec {n : ℕ} (i : Fin (n + 1)) {s : ℝ} (hs : s ^ 2 = 1)
    {y : Coordinates (n + 1)} (hy : y 0 + ∑ j : Fin n, (y j.succ) ^ 2 ≤ 1) :
    hemiFwd n i (hemiInvVec n i s y) = y := by
  ext k
  refine Fin.cases ?_ ?_ k
  · rw [hemiFwd_zero, hemiInvVec_norm_sq i hs hy]
    ring
  · intro j
    rw [hemiFwd_succ, hemiInvVec_apply_succAbove]

private lemma hemiInvVec_hemiFwd {n : ℕ} (i : Fin (n + 1)) {s : ℝ} (hs : s ^ 2 = 1)
    {x : Coordinates (n + 1)} (hpos : 0 < s * x i) :
    hemiInvVec n i s (hemiFwd n i x) = x := by
  have hrad : 1 - hemiFwd n i x 0 - ∑ j : Fin n, (hemiFwd n i x j.succ) ^ 2 = (x i) ^ 2 := by
    rw [hemiFwd_zero, norm_sq_eq_sum_sq, sum_sq_split i]
    simp only [hemiFwd_succ]
    ring
  have hsxi : s * |x i| = x i := by
    have hmul : s * (s * x i) = x i := by
      calc
        s * (s * x i) = s ^ 2 * x i := by ring
        _ = x i := by rw [hs, one_mul]
    have habs : |s * x i| = |x i| := by
      rw [abs_mul]
      have hsabs : |s| = 1 := by
        rw [sq_eq_one_iff] at hs
        rcases hs with rfl | rfl <;> norm_num
      rw [hsabs, one_mul]
    rw [← habs, abs_of_pos hpos, hmul]
  ext k
  refine Fin.succAboveCases i ?_ ?_ k
  · rw [hemiInvVec_apply_i, hrad, Real.sqrt_sq_eq_abs, hsxi]
  · intro j
    rw [hemiInvVec_apply_succAbove, hemiFwd_succ]

private lemma contDiff_hemiFwd (n : ℕ) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (hemiFwd n i) := by
  rw [contDiff_euclidean]
  intro k
  refine Fin.cases ?_ ?_ k
  · simp only [hemiFwd_zero]
    exact contDiff_const.sub (contDiff_id.norm_sq ℝ)
  · intro j
    simp only [hemiFwd_succ]
    exact contDiff_coord (i.succAbove j)

private lemma contDiffOn_hemiInvVec (n : ℕ) (i : Fin (n + 1)) (s : ℝ) :
    ContDiffOn ℝ ∞ (hemiInvVec n i s)
      {y : Coordinates (n + 1) | y 0 + ∑ j : Fin n, (y j.succ) ^ 2 < 1} := by
  rw [contDiffOn_euclidean]
  intro k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp only [hemiInvVec_apply_i]
    have hrad_cd : ContDiff ℝ ∞
        (fun y : Coordinates (n + 1) => 1 - y 0 - ∑ j : Fin n, (y j.succ) ^ 2) := by
      refine (contDiff_const.sub (contDiff_coord (0 : Fin (n + 1)))).sub ?_
      exact ContDiff.sum fun j _ => (contDiff_coord j.succ).pow 2
    refine contDiffOn_const.mul (ContDiffOn.sqrt hrad_cd.contDiffOn ?_)
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    linarith
  · intro j
    simp only [hemiInvVec_apply_succAbove]
    exact (contDiff_coord j.succ).contDiffOn

private noncomputable def hemiChart (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    OpenPartialHomeomorph (ClosedBall n) (EuclideanHalfSpace (n + 1)) :=
  let s : ℝ := if b then 1 else -1
  have hs : s ^ 2 = 1 := by cases b <;> norm_num [s]
  { toFun := fun x => ⟨hemiFwd n i x.1, by
      rw [hemiFwd_zero]
      have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      have hsq : ‖x.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x.1]
      linarith⟩
    invFun := fun y =>
      if hy : y.1 0 + ∑ j : Fin n, (y.1 j.succ) ^ 2 < 1 then
        ⟨hemiInvVec n i s y.1, by
          rw [mem_closedBall_zero_iff]
          have hsq := hemiInvVec_norm_sq i hs (le_of_lt hy)
          have h0 : 0 ≤ y.1 0 := y.2
          have hle : ‖hemiInvVec n i s y.1‖ ^ 2 ≤ 1 := by linarith
          nlinarith [norm_nonneg (hemiInvVec n i s y.1)]⟩
      else ⟨0, by simp⟩
    source := {x : ClosedBall n | 0 < s * x.1 i}
    target := {y : EuclideanHalfSpace (n + 1) | y.1 0 + ∑ j : Fin n, (y.1 j.succ) ^ 2 < 1}
    map_source' := fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hemiFwd_zero, norm_sq_eq_sum_sq, sum_sq_split i]
      simp only [hemiFwd_succ]
      have hxi : x.1 i ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx; exact lt_irrefl 0 hx
      nlinarith [sq_pos_of_ne_zero hxi]
    map_target' := fun y hy => by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [dif_pos hy, hemiInvVec_apply_i]
      have hmul : s * (s * Real.sqrt (1 - y.1 0 - ∑ j : Fin n, (y.1 j.succ) ^ 2)) =
          Real.sqrt (1 - y.1 0 - ∑ j : Fin n, (y.1 j.succ) ^ 2) := by
        calc
          s * (s * Real.sqrt _) = s ^ 2 * Real.sqrt _ := by ring
          _ = Real.sqrt _ := by rw [hs, one_mul]
      rw [hmul]
      exact Real.sqrt_pos.mpr (by linarith)
    left_inv' := fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx
      have ht : hemiFwd n i x.1 0 + ∑ j : Fin n, (hemiFwd n i x.1 j.succ) ^ 2 < 1 := by
        rw [hemiFwd_zero, norm_sq_eq_sum_sq, sum_sq_split i]
        simp only [hemiFwd_succ]
        have hxi : x.1 i ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx; exact lt_irrefl 0 hx
        nlinarith [sq_pos_of_ne_zero hxi]
      rw [dif_pos ht]
      exact Subtype.ext (hemiInvVec_hemiFwd i hs hx)
    right_inv' := fun y hy => by
      simp only [Set.mem_ofPred_eq] at hy
      rw [dif_pos hy]
      exact Subtype.ext (hemiFwd_hemiInvVec i hs (le_of_lt hy))
    open_source := isOpen_lt continuous_const
      (continuous_const.mul ((continuous_coord i).comp continuous_subtype_val))
    open_target := isOpen_lt
      (((continuous_coord (0 : Fin (n + 1))).comp continuous_subtype_val).add
        (continuous_finsetSum _ fun j _ =>
          Continuous.pow (f := fun z : EuclideanHalfSpace (n + 1) => z.1 j.succ)
            ((continuous_coord j.succ).comp continuous_subtype_val) 2))
      continuous_const
    continuousOn_toFun :=
      ((contDiff_hemiFwd n i).continuous.comp continuous_subtype_val).subtype_mk _ |>.continuousOn
    continuousOn_invFun := by
      intro y hy
      have hopen : IsOpen {z : EuclideanHalfSpace (n + 1) |
          z.1 0 + ∑ j : Fin n, (z.1 j.succ) ^ 2 < 1} := isOpen_lt
        (((continuous_coord (0 : Fin (n + 1))).comp continuous_subtype_val).add
          (continuous_finsetSum _ fun j _ =>
            Continuous.pow (f := fun z : EuclideanHalfSpace (n + 1) => z.1 j.succ)
              ((continuous_coord j.succ).comp continuous_subtype_val) 2))
        continuous_const
      rw [continuousWithinAt_iff_continuousAt (hopen.mem_nhds hy), ContinuousAt,
        tendsto_subtype_rng]
      have hev : (fun z : EuclideanHalfSpace (n + 1) =>
          Subtype.val (if hz : z.1 0 + ∑ j : Fin n, (z.1 j.succ) ^ 2 < 1 then
              (⟨hemiInvVec n i s z.1, by
                rw [mem_closedBall_zero_iff]
                have hsq := hemiInvVec_norm_sq i hs (le_of_lt hz)
                have h0 : 0 ≤ z.1 0 := z.2
                nlinarith [norm_nonneg (hemiInvVec n i s z.1)]⟩ : ClosedBall n)
            else (⟨0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one)⟩ :
              ClosedBall n))) =ᶠ[𝓝 y]
          fun z => hemiInvVec n i s z.1 := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        have hz' : z.1 0 + ∑ j : Fin n, (z.1 j.succ) ^ 2 < 1 := hz
        rw [dif_pos hz']
      have hcont : ContinuousAt (fun z : EuclideanHalfSpace (n + 1) => hemiInvVec n i s z.1) y := by
        have hopenE : IsOpen {w : Coordinates (n + 1) |
            w 0 + ∑ j : Fin n, (w j.succ) ^ 2 < 1} := isOpen_lt
          ((continuous_coord (0 : Fin (n + 1))).add
            (continuous_finsetSum _ fun j _ => (continuous_coord j.succ).pow 2))
          continuous_const
        have hca : ContinuousAt (hemiInvVec n i s) y.1 :=
          ((contDiffOn_hemiInvVec n i s).continuousOn y.1 hy).continuousAt (hopenE.mem_nhds hy)
        exact hca.comp continuous_subtype_val.continuousAt
      have hy' : y.1 0 + ∑ j : Fin n, (y.1 j.succ) ^ 2 < 1 := hy
      have hval : Subtype.val (if hz : y.1 0 + ∑ j : Fin n, (y.1 j.succ) ^ 2 < 1 then
          (⟨hemiInvVec n i s y.1, by
            rw [mem_closedBall_zero_iff]
            have hsq := hemiInvVec_norm_sq i hs (le_of_lt hz)
            have h0 : 0 ≤ y.1 0 := y.2
            nlinarith [norm_nonneg (hemiInvVec n i s y.1)]⟩ : ClosedBall n)
          else (⟨0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one)⟩ :
            ClosedBall n)) = hemiInvVec n i s y.1 := by
        rw [dif_pos hy']
      change Tendsto (fun z : EuclideanHalfSpace (n + 1) =>
          Subtype.val (if hz : z.1 0 + ∑ j : Fin n, (z.1 j.succ) ^ 2 < 1 then
              (⟨hemiInvVec n i s z.1, by
                rw [mem_closedBall_zero_iff]
                have hsq := hemiInvVec_norm_sq i hs (le_of_lt hz)
                have h0 : 0 ≤ z.1 0 := z.2
                nlinarith [norm_nonneg (hemiInvVec n i s z.1)]⟩ : ClosedBall n)
            else (⟨0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one)⟩ :
              ClosedBall n))) (𝓝 y)
        (𝓝 (Subtype.val (if hz : y.1 0 + ∑ j : Fin n, (y.1 j.succ) ^ 2 < 1 then
              (⟨hemiInvVec n i s y.1, by
                rw [mem_closedBall_zero_iff]
                have hsq := hemiInvVec_norm_sq i hs (le_of_lt hz)
                have h0 : 0 ≤ y.1 0 := y.2
                nlinarith [norm_nonneg (hemiInvVec n i s y.1)]⟩ : ClosedBall n)
            else (⟨0, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact zero_le_one)⟩ :
              ClosedBall n))))
      rw [hval]
      exact hcont.tendsto.congr' hev.symm }

private lemma exists_nonzero_coord_of_norm_eq_one {n : ℕ} {x : Coordinates (n + 1)}
    (hx : ‖x‖ = 1) : ∃ i : Fin (n + 1), x i ≠ 0 := by
  by_contra hall
  push Not at hall
  have hx0 : x = 0 := by ext i; exact hall i
  rw [hx0, norm_zero] at hx
  norm_num at hx

private noncomputable def closedBallAtlas (n : ℕ) :
    Set (OpenPartialHomeomorph (ClosedBall n) (EuclideanHalfSpace (n + 1))) :=
  insert (intChart n) {ψ | ∃ (i : Fin (n + 1)) (b : Bool), ψ = hemiChart n i b}

private noncomputable def closedBallChartAt (n : ℕ) (x : ClosedBall n) :
    OpenPartialHomeomorph (ClosedBall n) (EuclideanHalfSpace (n + 1)) :=
  if hlt : ‖x.1‖ < 1 then intChart n
  else
    have hnorm : ‖x.1‖ = 1 := by
      have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      linarith
    let i := (exists_nonzero_coord_of_norm_eq_one hnorm).choose
    hemiChart n i (decide (0 < x.1 i))

private lemma closedBallChartAt_mem_source (n : ℕ) (x : ClosedBall n) :
    x ∈ (closedBallChartAt n x).source := by
  unfold closedBallChartAt
  split_ifs with hlt
  · exact hlt
  · have hnorm : ‖x.1‖ = 1 := by
      have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      linarith
    set i := (exists_nonzero_coord_of_norm_eq_one hnorm).choose
    have hne : x.1 i ≠ 0 := (exists_nonzero_coord_of_norm_eq_one hnorm).choose_spec
    change 0 < (if decide (0 < x.1 i) then (1 : ℝ) else -1) * x.1 i
    by_cases hpos : 0 < x.1 i
    · simp [hpos]
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlt0 : x.1 i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
      linarith

private lemma closedBallChartAt_mem_atlas (n : ℕ) (x : ClosedBall n) :
    closedBallChartAt n x ∈ closedBallAtlas n := by
  unfold closedBallChartAt closedBallAtlas
  split_ifs
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨_, _, rfl⟩

private noncomputable abbrev closedBallChartedSpace (n : ℕ) :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (ClosedBall n) where
  atlas := closedBallAtlas n
  chartAt := closedBallChartAt n
  mem_chart_source := closedBallChartAt_mem_source n
  chart_mem_atlas := closedBallChartAt_mem_atlas n

private lemma contDiffOn_closedBall_atlas_inv {n : ℕ}
    {φ : OpenPartialHomeomorph (ClosedBall n) (EuclideanHalfSpace (n + 1))}
    (hφ : φ ∈ closedBallAtlas n) :
    ∃ (F : Coordinates (n + 1) → Coordinates (n + 1)) (U : Set (Coordinates (n + 1))),
      IsOpen U ∧ ContDiffOn ℝ ∞ F U ∧
      (∀ z ∈ (φ.extend (𝓡∂ (n + 1))).target,
        z ∈ U ∧ ((φ.extend (𝓡∂ (n + 1))).symm z).1 = F z) := by
  rcases hφ with rfl | ⟨i, b, rfl⟩
  · refine ⟨fun z => z - ballShift n, {z | ‖z - ballShift n‖ < 1},
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const,
      (contDiff_id.sub contDiff_const).contDiffOn, ?_⟩
    intro z hz
    rcases hz with ⟨hzr, hzt⟩
    have h0 : 0 ≤ z 0 := hzr
    have hzr' : z ∈ range (𝓡∂ (n + 1)) := ⟨⟨z, h0⟩, rfl⟩
    have hinv : ((𝓡∂ (n + 1)).symm z).1 = z := (𝓡∂ (n + 1)).right_inv hzr'
    have hlt : ‖z - ballShift n‖ < 1 := by
      change ‖((𝓡∂ (n + 1)).symm z).1 - ballShift n‖ < 1 at hzt
      rwa [hinv] at hzt
    refine ⟨hlt, ?_⟩
    have hlt' : ‖((𝓡∂ (n + 1)).symm z).1 - ballShift n‖ ≤ 1 := by
      rw [hinv]
      exact le_of_lt hlt
    change ((intChart n).invFun ((𝓡∂ (n + 1)).symm z)).1 = z - ballShift n
    dsimp only [intChart]
    rw [dif_pos hlt']
    exact congrArg (fun w => w - ballShift n) hinv
  · set s : ℝ := if b then 1 else -1
    refine ⟨hemiInvVec n i s, {z : Coordinates (n + 1) | z 0 + ∑ j : Fin n, (z j.succ) ^ 2 < 1},
      isOpen_lt ((continuous_coord (0 : Fin (n + 1))).add
        (continuous_finsetSum _ fun j _ => (continuous_coord j.succ).pow 2))
        continuous_const,
      contDiffOn_hemiInvVec n i s, ?_⟩
    intro z hz
    rcases hz with ⟨hzr, hzt⟩
    have h0 : 0 ≤ z 0 := hzr
    have hzr' : z ∈ range (𝓡∂ (n + 1)) := ⟨⟨z, h0⟩, rfl⟩
    have hinv : ((𝓡∂ (n + 1)).symm z).1 = z := (𝓡∂ (n + 1)).right_inv hzr'
    have hlt : z 0 + ∑ j : Fin n, (z j.succ) ^ 2 < 1 := by
      change ((𝓡∂ (n + 1)).symm z).1 0 + ∑ j : Fin n, (((𝓡∂ (n + 1)).symm z).1 j.succ) ^ 2 < 1
        at hzt
      rwa [hinv] at hzt
    refine ⟨hlt, ?_⟩
    have hlt' : ((𝓡∂ (n + 1)).symm z).1 0 +
        ∑ j : Fin n, (((𝓡∂ (n + 1)).symm z).1 j.succ) ^ 2 < 1 := by
      rw [hinv]
      exact hlt
    change ((hemiChart n i b).invFun ((𝓡∂ (n + 1)).symm z)).1 = hemiInvVec n i s z
    dsimp only [hemiChart]
    rw [dif_pos hlt']
    exact congrArg (hemiInvVec n i s) hinv

private lemma contDiff_closedBall_atlas_fwd {n : ℕ}
    {ψ : OpenPartialHomeomorph (ClosedBall n) (EuclideanHalfSpace (n + 1))}
    (hψ : ψ ∈ closedBallAtlas n) :
    ∃ G : Coordinates (n + 1) → Coordinates (n + 1),
      ContDiff ℝ ∞ G ∧ ∀ x : ClosedBall n, (ψ.extend (𝓡∂ (n + 1))) x = G x.1 := by
  rcases hψ with rfl | ⟨i, b, rfl⟩
  · exact ⟨fun w => w + ballShift n, contDiff_id.add contDiff_const, fun x => rfl⟩
  · exact ⟨hemiFwd n i, contDiff_hemiFwd n i, fun x => rfl⟩

private lemma closedBall_isManifold (n : ℕ) :
    let _ := closedBallChartedSpace n
    IsManifold (𝓡∂ (n + 1)) ∞ (ClosedBall n) := by
  let _ := closedBallChartedSpace n
  have hgrp : HasGroupoid (ClosedBall n) (contDiffGroupoid ∞ (𝓡∂ (n + 1))) := ⟨by
    intro φ ψ hφ hψ
    have haux : ∀ (a b : OpenPartialHomeomorph (ClosedBall n) (EuclideanHalfSpace (n + 1))),
        a ∈ closedBallAtlas n → b ∈ closedBallAtlas n →
        ContDiffOn ℝ ∞ ((𝓡∂ (n + 1)) ∘ (a.symm.trans b) ∘ (𝓡∂ (n + 1)).symm)
          ((𝓡∂ (n + 1)).symm ⁻¹' (a.symm.trans b).source ∩ range (𝓡∂ (n + 1))) := by
      intro a b ha hb
      obtain ⟨F, U, hU, hFcd, hFeq⟩ := contDiffOn_closedBall_atlas_inv ha
      obtain ⟨G, hGcd, hGeq⟩ := contDiff_closedBall_atlas_fwd hb
      have hcomp : ContDiffOn ℝ ∞ (G ∘ F) U := hGcd.comp_contDiffOn hFcd
      have hsub : ((𝓡∂ (n + 1)).symm ⁻¹' (a.symm.trans b).source ∩ range (𝓡∂ (n + 1))) ⊆ U := by
        intro z hz
        rcases hz.2 with ⟨w, rfl⟩
        have hzt : w.1 ∈ (a.extend (𝓡∂ (n + 1))).target := ⟨w.2, hz.1.1⟩
        exact (hFeq _ hzt).1
      refine (hcomp.mono hsub).congr fun z hz => ?_
      rcases hz.2 with ⟨w, rfl⟩
      have hzt : w.1 ∈ (a.extend (𝓡∂ (n + 1))).target := ⟨w.2, hz.1.1⟩
      have hfe := (hFeq _ hzt).2
      change (b.extend (𝓡∂ (n + 1))) ((a.extend (𝓡∂ (n + 1))).symm w.1) = G (F w.1)
      rw [hGeq, hfe]
    refine ⟨haux φ ψ hφ hψ, ?_⟩
    exact haux ψ φ hψ hφ⟩
  exact ⟨⟩

private lemma closedBall_boundary_eq (n : ℕ) :
    let _ := closedBallChartedSpace n
    (𝓡∂ (n + 1)).boundary (ClosedBall n) = {x : ClosedBall n | ‖x.1‖ = 1} := by
  let _ := closedBallChartedSpace n
  ext x
  change (𝓡∂ (n + 1)).IsBoundaryPoint x ↔ ‖x.1‖ = 1
  rw [ModelWithCorners.isBoundaryPoint_iff]
  have hfront : frontier (range (𝓡∂ (n + 1))) = {y : Coordinates (n + 1) | y 0 = 0} := by
    change frontier (range (Subtype.val : EuclideanHalfSpace (n + 1) → _)) = _
    rw [range_euclideanHalfSpace, frontier_halfSpace]
    ext y
    simp only [Set.mem_ofPred_eq, eq_comm]
  rw [hfront]
  change ((closedBallChartAt n x) x).1 0 = 0 ↔ ‖x.1‖ = 1
  unfold closedBallChartAt
  split_ifs with hlt
  · have hx0 : |x.1 0| ≤ 1 :=
      le_trans (PiLp.norm_apply_le x.1 0) (le_of_lt hlt)
    have hge : -1 ≤ x.1 0 := (abs_le.mp hx0).1
    have hpos : (intChart n x).1 0 ≠ 0 := by
      change x.1 0 + ballShift n 0 ≠ 0
      rw [ballShift_zero]
      linarith
    exact ⟨fun h => (hpos h).elim, fun h => by linarith⟩
  · have hnorm : ‖x.1‖ = 1 := by
      have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      linarith
    constructor
    · intro _; exact hnorm
    · intro _
      change hemiFwd n _ x.1 0 = 0
      rw [hemiFwd_zero, hnorm]
      ring

private lemma contMDiff_closedBall_val (n : ℕ) :
    let _ := closedBallChartedSpace n
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, Coordinates (n + 1)) ∞ (fun y : ClosedBall n => y.1) := by
  intro _ y
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  obtain ⟨F, U, hU, hFcd, hFeq⟩ :=
    contDiffOn_closedBall_atlas_inv (closedBallChartAt_mem_atlas n y)
  have hzt : extChartAt (𝓡∂ (n + 1)) y y ∈ (extChartAt (𝓡∂ (n + 1)) y).target :=
    (extChartAt (𝓡∂ (n + 1)) y).map_source (mem_extChartAt_source y)
  have hcdF : ContDiffWithinAt ℝ ∞ F (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) y y) :=
    (hFcd.contDiffAt (hU.mem_nhds (hFeq _ hzt).1)).contDiffWithinAt
  refine hcdF.congr_of_eventuallyEq ?_ (hFeq _ hzt).2
  filter_upwards [extChartAt_target_mem_nhdsWithin y] with z hz
  exact (hFeq z hz).2

private def sphereIncl (n : ℕ) (x : RoundSphere n) : ClosedBall n :=
  ⟨x.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp x.2).le⟩

private lemma bounds_roundSphere (n : ℕ) : Bounds n (RoundSphere n) := by
  let _ : ChartedSpace (EuclideanHalfSpace (n + 1)) (ClosedBall n) := closedBallChartedSpace n
  have _ : IsManifold (𝓡∂ (n + 1)) ∞ (ClosedBall n) := closedBall_isManifold n
  have _ : Fact (Module.finrank ℝ (Coordinates (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hcomp : CompactSpace (ClosedBall n) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hcont : Continuous (sphereIncl n) := continuous_subtype_val.subtype_mk _
  have hsmooth : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (sphereIncl n) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨hcont.continuousAt, ?_⟩
    have hx1 : ‖(sphereIncl n x).1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hnotlt : ¬ ‖(sphereIncl n x).1‖ < 1 := by linarith
    have hchart : closedBallChartAt n (sphereIncl n x) =
        hemiChart n (exists_nonzero_coord_of_norm_eq_one hx1).choose
          (decide (0 < (sphereIncl n x).1 (exists_nonzero_coord_of_norm_eq_one hx1).choose)) := by
      unfold closedBallChartAt
      rw [dif_neg hnotlt]
    set i := (exists_nonzero_coord_of_norm_eq_one hx1).choose
    have hcd_val : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coordinates (n + 1)) ∞
        (fun y : RoundSphere n => y.1) x := contMDiff_coe_sphere x
    have hcd_fwd : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coordinates (n + 1)) ∞
        (fun y : RoundSphere n => hemiFwd n i y.1) x :=
      ((contDiff_hemiFwd n i).contMDiff x.1).comp x hcd_val
    rw [contMDiffAt_iff] at hcd_fwd
    have heq : (extChartAt (𝓡∂ (n + 1)) (sphereIncl n x) ∘ sphereIncl n ∘
        (extChartAt (𝓡 n) x).symm) =ᶠ[𝓝[range (𝓡 n)] extChartAt (𝓡 n) x x]
        (fun y : RoundSphere n => hemiFwd n i y.1) ∘ (extChartAt (𝓡 n) x).symm := by
      filter_upwards with z
      simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe]
      change ((closedBallChartAt n (sphereIncl n x)) _).1 = _
      rw [hchart]
      rfl
    exact hcd_fwd.2.congr_of_eventuallyEq heq (by
      simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe]
      change ((closedBallChartAt n (sphereIncl n x)) _).1 = _
      rw [hchart]
      rfl)
  let e : C^∞⟮𝓡 n, RoundSphere n; 𝓡∂ (n + 1), ClosedBall n⟯ := ⟨sphereIncl n, hsmooth⟩
  refine ⟨ClosedBall n, inferInstance, inferInstance, inferInstance, hcomp, inferInstance,
    inferInstance, e, ?_, ?_⟩
  · refine ⟨fun x y h => Subtype.ext (congrArg (fun p : ClosedBall n => p.1) h), fun x => ?_⟩
    have hball_val : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, Coordinates (n + 1)) ∞
        (fun y : ClosedBall n => y.1) := contMDiff_closedBall_val n
    have hcomp : mfderiv (𝓡 n) 𝓘(ℝ, Coordinates (n + 1))
          (fun y : RoundSphere n => y.1) x =
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Coordinates (n + 1))
          (fun y : ClosedBall n => y.1) (e x)).comp
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e x) :=
      mfderiv_comp x ((hball_val (e x)).mdifferentiableAt (by simp))
        ((e.contMDiff x).mdifferentiableAt (by simp))
    intro v₁ v₂ hv
    apply injective_mvfderiv_subtypeVal_sphere x
    have h1 := congrArg (fun L => L v₁) hcomp
    have h2 := congrArg (fun L => L v₂) hcomp
    have hmf : mfderiv (𝓡 n) 𝓘(ℝ, Coordinates (n + 1)) (fun y : RoundSphere n => y.1) x v₁ =
        mfderiv (𝓡 n) 𝓘(ℝ, Coordinates (n + 1)) (fun y : RoundSphere n => y.1) x v₂ :=
      h1.trans ((congrArg (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Coordinates (n + 1))
        (fun y : ClosedBall n => y.1) (e x)) hv).trans h2.symm)
    change (NormedSpace.fromTangentSpace x.1)
        (mfderiv (𝓡 n) 𝓘(ℝ, Coordinates (n + 1)) (fun y : RoundSphere n => y.1) x v₁) =
      (NormedSpace.fromTangentSpace x.1)
        (mfderiv (𝓡 n) 𝓘(ℝ, Coordinates (n + 1)) (fun y : RoundSphere n => y.1) x v₂)
    rw [hmf]
  · rw [closedBall_boundary_eq n]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_sphere_zero_iff_norm.mp x.2
    · intro hy
      exact ⟨⟨y.1, mem_sphere_zero_iff_norm.mpr hy⟩, rfl⟩

end ClosedBallBoundsSphere

section UniverseLowering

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

private noncomputable abbrev inducedChartedSpace {H X X₀ : Type*}
    [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace X₀]
    [ChartedSpace H X] (e : X ≃ₜ X₀) : ChartedSpace H X₀ where
  atlas := (fun ψ : OpenPartialHomeomorph X H =>
    e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas H X
  chartAt := fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))
  mem_chart_source := fun y => by simp [mem_chart_source]
  chart_mem_atlas := fun y => ⟨chartAt H (e.symm y), chart_mem_atlas _ _, rfl⟩

private lemma homeo_induced_manifold {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    [ChartedSpace H X] [IsManifold I ∞ X] [ChartedSpace H X₀]
    (e : X ≃ₜ X₀)
    (hatlas : atlas H X₀ = (fun ψ : OpenPartialHomeomorph X H =>
      e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas H X) :
    IsManifold I ∞ X₀ := by
  have : HasGroupoid X₀ (contDiffGroupoid ∞ I) := ⟨by
    intro a b ha hb
    rw [hatlas] at ha hb
    rcases ha with ⟨φ₁, hφ₁, rfl⟩
    rcases hb with ⟨φ₂, hφ₂, rfl⟩
    have htr : (e.symm.toOpenPartialHomeomorph.trans φ₁).symm.trans
        (e.symm.toOpenPartialHomeomorph.trans φ₂) = φ₁.symm.trans φ₂ := by
      ext z <;> simp
    rw [htr]
    exact HasGroupoid.compatible (G := contDiffGroupoid ∞ I) hφ₁ hφ₂⟩
  exact ⟨⟩

private lemma extChartAt_homeo_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    [ChartedSpace H X] [ChartedSpace H X₀] (e : X ≃ₜ X₀)
    (hchart : ∀ y : X₀, chartAt H y = e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y)))
    (x u : X) : (extChartAt I (e x)) (e u) = (extChartAt I x) u := by
  change I ((chartAt H (e x)) (e u)) = I ((chartAt H x) u)
  rw [hchart (e x)]
  simp

private lemma extChartAt_homeo_symm_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    [ChartedSpace H X] [ChartedSpace H X₀] (e : X ≃ₜ X₀)
    (hchart : ∀ y : X₀, chartAt H y = e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y)))
    (y v : X₀) : (extChartAt I (e.symm y)) (e.symm v) = (extChartAt I y) v := by
  change I ((chartAt H (e.symm y)) (e.symm v)) = I ((chartAt H y) v)
  rw [hchart y]
  rfl

private lemma homeo_contMDiff_toFun {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    [ChartedSpace H X] [ChartedSpace H X₀] (e : X ≃ₜ X₀)
    (hchart : ∀ y : X₀, chartAt H y = e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))) :
    ContMDiff I I ∞ e := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  refine (contDiffWithinAt_id (s := range I) (x := extChartAt I x x)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    simp only [Function.comp_apply, id_eq]
    rw [extChartAt_homeo_apply I e hchart]
    exact (extChartAt I x).right_inv hz
  · simp only [Function.comp_apply, id_eq]
    rw [extChartAt_homeo_apply I e hchart]
    exact (extChartAt I x).right_inv ((extChartAt I x).map_source (mem_extChartAt_source x))

private lemma homeo_contMDiff_symm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    [ChartedSpace H X] [ChartedSpace H X₀] (e : X ≃ₜ X₀)
    (hchart : ∀ y : X₀, chartAt H y = e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))) :
    ContMDiff I I ∞ e.symm := by
  intro y
  rw [contMDiffAt_iff]
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  refine (contDiffWithinAt_id (s := range I) (x := extChartAt I y y)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin y] with z hz
    simp only [Function.comp_apply, id_eq]
    rw [extChartAt_homeo_symm_apply I e hchart]
    exact (extChartAt I y).right_inv hz
  · simp only [Function.comp_apply, id_eq]
    rw [extChartAt_homeo_symm_apply I e hchart]
    exact (extChartAt I y).right_inv ((extChartAt I y).map_source (mem_extChartAt_source y))

private lemma homeo_mfderiv_toFun {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    [ChartedSpace H X] [ChartedSpace H X₀] (e : X ≃ₜ X₀)
    (hchart : ∀ y : X₀, chartAt H y = e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y)))
    (x : X) (v : TangentSpace I x) : mfderiv I I e x v = v := by
  have hhas : HasMFDerivAt I I e x (tangentEquiv I x (e x)).toContinuousLinearMap := by
    refine ⟨e.continuous.continuousAt, ?_⟩
    refine (hasFDerivWithinAt_id (extChartAt I x x) (range I)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
      simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      rw [extChartAt_homeo_apply I e hchart]
      exact (extChartAt I x).right_inv hz
    · simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      rw [extChartAt_homeo_apply I e hchart]
      exact (extChartAt I x).right_inv ((extChartAt I x).map_source (mem_extChartAt_source x))
  exact congrArg (fun L => L v) hhas.mfderiv

private lemma homeo_mfderiv_symm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    [ChartedSpace H X] [ChartedSpace H X₀] (e : X ≃ₜ X₀)
    (hchart : ∀ y : X₀, chartAt H y = e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y)))
    (y : X₀) (v : TangentSpace I y) : mfderiv I I e.symm y v = v := by
  have hhas : HasMFDerivAt I I e.symm y (tangentEquiv I y (e.symm y)).toContinuousLinearMap := by
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    refine (hasFDerivWithinAt_id (extChartAt I y y) (range I)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin y] with z hz
      simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      rw [extChartAt_homeo_symm_apply I e hchart]
      exact (extChartAt I y).right_inv hz
    · simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      rw [extChartAt_homeo_symm_apply I e hchart]
      exact (extChartAt I y).right_inv ((extChartAt I y).map_source (mem_extChartAt_source y))
  exact congrArg (fun L => L v) hhas.mfderiv

private noncomputable def innerTransport {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates n) X] [ChartedSpace (Coordinates n) Y]
    (x : X) (y : Y)
    (B : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y →L[ℝ] ℝ :=
  ((tangentEquiv (𝓡 n) x y).arrowCongr
    ((tangentEquiv (𝓡 n) x y).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) B

private lemma innerTransport_apply {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates n) X] [ChartedSpace (Coordinates n) Y]
    (x : X) (y : Y)
    (B : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
    (v w : TangentSpace (𝓡 n) y) :
    innerTransport x y B v w =
      B ((tangentEquiv (𝓡 n) x y).symm v) ((tangentEquiv (𝓡 n) x y).symm w) :=
  rfl

private lemma homeo_tangent_clm_apply {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [TopologicalSpace M₀]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) M₀]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (y y' : M₀) (v : Coordinates n) :
    ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) y).continuousLinearMapAt ℝ y') v =
      ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) (e.symm y)).continuousLinearMapAt
        ℝ (e.symm y')) v := by
  have hbase : y' ∈ (trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) y).baseSet ↔
      e.symm y' ∈ (trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) (e.symm y)).baseSet := by
    simp only [TangentBundle.trivializationAt_baseSet, hchart y]
    simp
  by_cases hy' : y' ∈ (trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) y).baseSet
  · rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hy',
      Trivialization.continuousLinearMapAt_apply,
      Trivialization.coe_linearMapAt_of_mem _ (hbase.mp hy')]
    simp only [TangentBundle.trivializationAt_apply]
    have hfun : ((chartAt (Coordinates n) y).extend (𝓡 n) ∘
        ((chartAt (Coordinates n) y').extend (𝓡 n)).symm) =
        ((chartAt (Coordinates n) (e.symm y)).extend (𝓡 n) ∘
        ((chartAt (Coordinates n) (e.symm y')).extend (𝓡 n)).symm) := by
      funext z
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, hchart y, hchart y']
      simp
    have hpt : (chartAt (Coordinates n) y').extend (𝓡 n) y' =
        (chartAt (Coordinates n) (e.symm y')).extend (𝓡 n) (e.symm y') := by
      simp only [OpenPartialHomeomorph.extend_coe, hchart y']
      rfl
    rw [hfun, hpt]
  · rw [Trivialization.continuousLinearMapAt_apply,
      (trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) y).linearMapAt_def_of_notMem hy',
      Trivialization.continuousLinearMapAt_apply,
      (trivializationAt (Coordinates n) (TangentSpace (𝓡 n))
        (e.symm y)).linearMapAt_def_of_notMem (fun h => hy' (hbase.mpr h))]
    rfl

private lemma homeo_tangent_symmL_apply {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [TopologicalSpace M₀]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) M₀]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (y y' : M₀) (v : Coordinates n) :
    ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) y).symmL ℝ y' v : Coordinates n) =
      ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) (e.symm y)).symmL
        ℝ (e.symm y') v : Coordinates n) := by
  set t₁ := trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) y
  set t₂ := trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) (e.symm y)
  have hbase : y' ∈ t₁.baseSet ↔ e.symm y' ∈ t₂.baseSet := by
    simp only [t₁, t₂, TangentBundle.trivializationAt_baseSet, hchart y]
    simp
  by_cases hy' : y' ∈ t₁.baseSet
  · have h1 : (t₁.symmL ℝ y' v : Coordinates n) =
        (t₁.symmL ℝ y' ((t₂.continuousLinearMapAt ℝ (e.symm y')) (t₂.symmL ℝ (e.symm y') v)) :
          Coordinates n) := by
      rw [t₂.continuousLinearMapAt_symmL (hbase.mp hy') v]
    have h2 : (t₁.symmL ℝ y' ((t₂.continuousLinearMapAt ℝ (e.symm y')) (t₂.symmL ℝ (e.symm y') v)) :
          Coordinates n) =
        (t₁.symmL ℝ y' ((t₁.continuousLinearMapAt ℝ y') (t₂.symmL ℝ (e.symm y') v)) :
          Coordinates n) := by
      rw [← homeo_tangent_clm_apply e hchart y y' (t₂.symmL ℝ (e.symm y') v)]
    have h3 : (t₁.symmL ℝ y' ((t₁.continuousLinearMapAt ℝ y') (t₂.symmL ℝ (e.symm y') v)) :
          Coordinates n) = (t₂.symmL ℝ (e.symm y') v : Coordinates n) :=
      t₁.symmL_continuousLinearMapAt hy' (t₂.symmL ℝ (e.symm y') v)
    exact h1.trans (h2.trans h3)
  · rw [t₁.symmL_apply_of_notMem hy' v,
      t₂.symmL_apply_of_notMem (fun h => hy' (hbase.mpr h)) v]
    rfl

private lemma inner_eq_of_eq {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (𝓡 n) ∞ X]
    (B : ∀ x : X, TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
    {x₁ x₂ : X} (hx : x₁ = x₂) (v w : TangentSpace (𝓡 n) x₂) :
    B x₁ (tangentEquiv (𝓡 n) x₂ x₁ v) (tangentEquiv (𝓡 n) x₂ x₁ w) = B x₂ v w := by
  subst hx
  rfl

private lemma homeo_dual_clm_apply {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [TopologicalSpace M₀]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) M₀]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (y y' : M₀)
    (φ₁ : TangentSpace (𝓡 n) y' →L[ℝ] ℝ) (φ₂ : TangentSpace (𝓡 n) (e.symm y') →L[ℝ] ℝ)
    (hφ : ∀ u : Coordinates n, φ₁ u = φ₂ u) (w : Coordinates n) :
    ((trivializationAt (Coordinates n →L[ℝ] ℝ)
        (fun b : M₀ => TangentSpace (𝓡 n) b →L[ℝ] ℝ) y).continuousLinearMapAt ℝ y' φ₁) w =
      ((trivializationAt (Coordinates n →L[ℝ] ℝ)
        (fun b : M => TangentSpace (𝓡 n) b →L[ℝ] ℝ) (e.symm y)).continuousLinearMapAt
          ℝ (e.symm y') φ₂) w := by
  set d₁ := trivializationAt (Coordinates n →L[ℝ] ℝ)
    (fun b : M₀ => TangentSpace (𝓡 n) b →L[ℝ] ℝ) y
  set d₂ := trivializationAt (Coordinates n →L[ℝ] ℝ)
    (fun b : M => TangentSpace (𝓡 n) b →L[ℝ] ℝ) (e.symm y)
  have hbase : y' ∈ d₁.baseSet ↔ e.symm y' ∈ d₂.baseSet := by
    simp only [d₁, d₂, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      hchart y]
    simp
  by_cases hy' : y' ∈ d₁.baseSet
  · rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hy',
      Trivialization.continuousLinearMapAt_apply,
      Trivialization.coe_linearMapAt_of_mem _ (hbase.mp hy')]
    simp only [d₁, d₂, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    have htriv1 : (trivializationAt ℝ (Bundle.Trivial M₀ ℝ) y).continuousLinearMapAt ℝ y' =
        ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro r
      rw [Trivialization.continuousLinearMapAt_apply,
        Trivialization.coe_linearMapAt_of_mem _ (Set.mem_univ y')]
      rfl
    have htriv2 :
        (trivializationAt ℝ (Bundle.Trivial M ℝ) (e.symm y)).continuousLinearMapAt ℝ (e.symm y') =
        ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro r
      rw [Trivialization.continuousLinearMapAt_apply,
        Trivialization.coe_linearMapAt_of_mem _ (Set.mem_univ (e.symm y'))]
      rfl
    rw [htriv1, htriv2, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
    rw [hφ ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) y).symmL ℝ y' w)]
    rw [homeo_tangent_symmL_apply e hchart y y' w]
  · rw [Trivialization.continuousLinearMapAt_apply, d₁.linearMapAt_def_of_notMem hy',
      Trivialization.continuousLinearMapAt_apply,
      d₂.linearMapAt_def_of_notMem (fun h => hy' (hbase.mpr h))]
    rfl

private noncomputable def lowerSmoothMetric {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [TopologicalSpace M₀]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) M₀]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (g : SmoothMetric n M) : SmoothMetric n M₀ where
  inner := fun y => innerTransport (e.symm y) y (g.inner (e.symm y))
  symm := fun y v w => g.symm (e.symm y) v w
  pos := fun y v hv => g.pos (e.symm y) v hv
  isVonNBounded := fun y => g.isVonNBounded (e.symm y)
  contMDiff := by
    intro y
    rw [contMDiffAt_section]
    have hg := (contMDiffAt_section (e.symm y)).mp (g.contMDiff (e.symm y))
    have hcomp := hg.comp y (homeo_contMDiff_symm (𝓡 n) e hchart y)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards with y'
    change (trivializationAt (Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
        (fun b : M₀ => TangentSpace (𝓡 n) b →L[ℝ] TangentSpace (𝓡 n) b →L[ℝ] ℝ) y
        (TotalSpace.mk' (Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) y'
          (innerTransport (e.symm y') y' (g.inner (e.symm y'))))).2 =
      (trivializationAt (Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
        (fun b : M => TangentSpace (𝓡 n) b →L[ℝ] TangentSpace (𝓡 n) b →L[ℝ] ℝ) (e.symm y)
        (TotalSpace.mk' (Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) (e.symm y')
          (g.inner (e.symm y')))).2
    ext v w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    refine homeo_dual_clm_apply e hchart y y' _ _ (fun u => ?_) w
    change g.inner (e.symm y')
        ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) y).symmL ℝ y' v) u =
      g.inner (e.symm y')
        ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) (e.symm y)).symmL ℝ (e.symm y') v)
        u
    rw [homeo_tangent_symmL_apply e hchart y y' v]

private lemma homeo_tangent_symmL_apply_e {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [TopologicalSpace M₀]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) M₀]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (x x' : M) (v : Coordinates n) :
    ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) (e x)).symmL ℝ (e x') v :
        Coordinates n) =
      ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) x).symmL ℝ x' v :
        Coordinates n) := by
  have h := homeo_tangent_symmL_apply e hchart (e x) (e x') v
  have hx : e.symm (e x) = x := e.symm_apply_apply x
  have hx' : e.symm (e x') = x' := e.symm_apply_apply x'
  generalize e.symm (e x) = a at h hx
  generalize e.symm (e x') = b at h hx'
  subst hx
  subst hx'
  exact h

private lemma homeo_dual_clm_apply_e {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [TopologicalSpace M₀]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) M₀]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (x x' : M)
    (φ₁ : TangentSpace (𝓡 n) (e x') →L[ℝ] ℝ) (φ₂ : TangentSpace (𝓡 n) x' →L[ℝ] ℝ)
    (hφ : ∀ u : Coordinates n, φ₁ u = φ₂ u) (w : Coordinates n) :
    ((trivializationAt (Coordinates n →L[ℝ] ℝ)
        (fun b : M₀ => TangentSpace (𝓡 n) b →L[ℝ] ℝ) (e x)).continuousLinearMapAt ℝ (e x') φ₁) w =
      ((trivializationAt (Coordinates n →L[ℝ] ℝ)
        (fun b : M => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x).continuousLinearMapAt ℝ x' φ₂) w := by
  have hx : e.symm (e x) = x := e.symm_apply_apply x
  have hx' : e.symm (e x') = x' := e.symm_apply_apply x'
  let φ₂' : TangentSpace (𝓡 n) (e.symm (e x')) →L[ℝ] ℝ :=
    φ₂.comp (tangentEquiv (𝓡 n) (e.symm (e x')) x').toContinuousLinearMap
  have h := homeo_dual_clm_apply e hchart (e x) (e x') φ₁ φ₂' hφ w
  generalize e.symm (e x) = a at h hx
  generalize e.symm (e x') = b at φ₂' h hx'
  subst hx
  subst hx'
  exact h

private noncomputable def liftSmoothMetric {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [TopologicalSpace M₀]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) M₀]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (g₀ : SmoothMetric n M₀) : SmoothMetric n M where
  inner := fun x => innerTransport (e x) x (g₀.inner (e x))
  symm := fun x v w => g₀.symm (e x) v w
  pos := fun x v hv => g₀.pos (e x) v hv
  isVonNBounded := fun x => g₀.isVonNBounded (e x)
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    have hg := (contMDiffAt_section (e x)).mp (g₀.contMDiff (e x))
    have hcomp := hg.comp x (homeo_contMDiff_toFun (𝓡 n) e hchart x)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards with x'
    change (trivializationAt (Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
        (fun b : M => TangentSpace (𝓡 n) b →L[ℝ] TangentSpace (𝓡 n) b →L[ℝ] ℝ) x
        (TotalSpace.mk' (Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) x'
          (innerTransport (e x') x' (g₀.inner (e x'))))).2 =
      (trivializationAt (Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
        (fun b : M₀ => TangentSpace (𝓡 n) b →L[ℝ] TangentSpace (𝓡 n) b →L[ℝ] ℝ) (e x)
        (TotalSpace.mk' (Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) (e x')
          (g₀.inner (e x')))).2
    ext v w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    refine (homeo_dual_clm_apply_e e hchart x x' _ _ (fun u => ?_) w).symm
    change g₀.inner (e x')
        ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) (e x)).symmL ℝ (e x') v) u =
      g₀.inner (e x')
        ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n)) x).symmL ℝ x' v) u
    rw [homeo_tangent_symmL_apply_e e hchart x x' v]

private lemma lowerSmoothMetric_liftSmoothMetric {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [TopologicalSpace M₀]
    [ChartedSpace (Coordinates n) M] [ChartedSpace (Coordinates n) M₀]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (g₀ : SmoothMetric n M₀) :
    lowerSmoothMetric e hchart (liftSmoothMetric e hchart g₀) = g₀ := by
  cases g₀ with
  | mk inner symm pos isVonN contMDiff =>
    simp only [lowerSmoothMetric, liftSmoothMetric]
    congr
    funext y
    ext v w
    exact inner_eq_of_eq inner (e.apply_symm_apply y) v w

private lemma volumeOfMetric_map_homeo {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [T3Space M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace M₀] [T3Space M₀] [ChartedSpace (Coordinates n) M₀] [IsManifold (𝓡 n) ∞ M₀]
    [MeasurableSpace M₀] [BorelSpace M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (g : SmoothMetric n M) :
    Measure.map e (volumeOfMetric g) = volumeOfMetric (lowerSmoothMetric e hchart g) := by
  have he_sm := homeo_contMDiff_toFun (𝓡 n) e hchart
  have hes_sm := homeo_contMDiff_symm (𝓡 n) e hchart
  have hde := homeo_mfderiv_toFun (𝓡 n) e hchart
  have hdes := homeo_mfderiv_symm (𝓡 n) e hchart
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (Coordinates n) (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let _ : RiemannianBundle (fun y : M₀ => TangentSpace (𝓡 n) y) :=
    ⟨(lowerSmoothMetric e hchart g).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (Coordinates n) (fun y : M₀ => TangentSpace (𝓡 n) y) :=
    ⟨(lowerSmoothMetric e hchart g).inner, (lowerSmoothMetric e hchart g).contMDiff.continuous,
      fun _ _ _ => rfl⟩
  let _ : EMetricSpace M₀ := EMetricSpace.ofRiemannianMetric (𝓡 n) M₀
  have hen : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
      ‖tangentEquiv (𝓡 n) x (e x) v‖ₑ = ‖v‖ₑ := by
    intro x v
    have hnorm : ‖tangentEquiv (𝓡 n) x (e x) v‖ = ‖v‖ := by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
      exact congrArg Real.sqrt (inner_eq_of_eq g.inner (e.symm_apply_apply x) v v)
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
    congr 1
    exact NNReal.eq hnorm
  have hen_symm : ∀ (y : M₀) (v : TangentSpace (𝓡 n) y),
      ‖tangentEquiv (𝓡 n) y (e.symm y) v‖ₑ = ‖v‖ₑ := by
    intro y v
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
    congr 1
  have hedist : ∀ x y : M, @edist M _ x y = @edist M₀ _ (e x) (e y) := by
    intro x y
    change riemannianEDist (𝓡 n) x y = riemannianEDist (𝓡 n) (e x) (e y)
    refine le_antisymm ?_ ?_
    · simp only [riemannianEDist, le_iInf_iff]
      intro γ hγ
      let γ' : Path x y := (γ.map e.symm.continuous).cast (by simp) (by simp)
      have hγ' : ContMDiff (𝓡∂ 1) (𝓡 n) 1 γ' := (hes_sm.of_le (by simp)).comp hγ
      refine (iInf_le_of_le γ' (iInf_le _ hγ')).trans_eq ?_
      congr 1
      ext t
      have hmd : mfderiv (𝓡∂ 1) (𝓡 n) γ' t =
          (mfderiv (𝓡 n) (𝓡 n) e.symm (γ t)).comp (mfderiv (𝓡∂ 1) (𝓡 n) γ t) :=
        mfderiv_comp t ((hes_sm (γ t)).mdifferentiableAt (by simp))
          ((hγ t).mdifferentiableAt (by simp))
      have hv : mfderiv (𝓡∂ 1) (𝓡 n) γ' t 1 =
          tangentEquiv (𝓡 n) (γ t) (e.symm (γ t)) (mfderiv (𝓡∂ 1) (𝓡 n) γ t 1) :=
        (congrArg (fun L => L 1) hmd).trans (hdes (γ t) (mfderiv (𝓡∂ 1) (𝓡 n) γ t 1))
      rw [hv]
      exact hen_symm (γ t) (mfderiv (𝓡∂ 1) (𝓡 n) γ t 1)
    · simp only [riemannianEDist, le_iInf_iff]
      intro γ hγ
      let γ' : Path (e x) (e y) := γ.map e.continuous
      have hγ' : ContMDiff (𝓡∂ 1) (𝓡 n) 1 γ' := (he_sm.of_le (by simp)).comp hγ
      refine (iInf_le_of_le γ' (iInf_le _ hγ')).trans_eq ?_
      congr 1
      ext t
      have hmd : mfderiv (𝓡∂ 1) (𝓡 n) γ' t =
          (mfderiv (𝓡 n) (𝓡 n) e (γ t)).comp (mfderiv (𝓡∂ 1) (𝓡 n) γ t) :=
        mfderiv_comp t ((he_sm (γ t)).mdifferentiableAt (by simp))
          ((hγ t).mdifferentiableAt (by simp))
      have hv : mfderiv (𝓡∂ 1) (𝓡 n) γ' t 1 =
          tangentEquiv (𝓡 n) (γ t) (e (γ t)) (mfderiv (𝓡∂ 1) (𝓡 n) γ t 1) :=
        (congrArg (fun L => L 1) hmd).trans (hde (γ t) (mfderiv (𝓡∂ 1) (𝓡 n) γ t 1))
      rw [hv]
      exact hen (γ t) (mfderiv (𝓡∂ 1) (𝓡 n) γ t 1)
  let eIso : M ≃ᵢ M₀ :=
    { toEquiv := e.toEquiv
      isometry_toFun := fun x y => (hedist x y).symm }
  unfold volumeOfMetric
  rw [Measure.map_smul]
  congr 1
  exact eIso.map_hausdorffMeasure (n : ℝ)

private lemma laplaceEigenvalue_lowerSmoothMetric {n k : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [T3Space M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace M₀] [T3Space M₀] [ChartedSpace (Coordinates n) M₀] [IsManifold (𝓡 n) ∞ M₀]
    [MeasurableSpace M₀] [BorelSpace M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (g : SmoothMetric n M) :
    laplaceEigenvalue (lowerSmoothMetric e hchart g) k = laplaceEigenvalue g k := by
  have he_sm := homeo_contMDiff_toFun (𝓡 n) e hchart
  have hes_sm := homeo_contMDiff_symm (𝓡 n) e hchart
  have hde := homeo_mfderiv_toFun (𝓡 n) e hchart
  let Φ : C^∞⟮𝓡 n, M₀; ℝ⟯ ≃ₗ[ℝ] C^∞⟮𝓡 n, M; ℝ⟯ :=
    { toFun := fun f => ⟨f ∘ e, f.contMDiff.comp he_sm⟩
      invFun := fun f => ⟨f ∘ e.symm, f.contMDiff.comp hes_sm⟩
      left_inv := fun f => by ext y; simp
      right_inv := fun f => by ext x; simp
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  have hray : ∀ f : C^∞⟮𝓡 n, M₀; ℝ⟯,
      rayleighQuotient g (Φ f) = rayleighQuotient (lowerSmoothMetric e hchart g) f := by
    intro f
    have hed : ∀ x : M,
        energyDensity g (Φ f) x = energyDensity (lowerSmoothMetric e hchart g) f (e x) := by
      intro x
      unfold energyDensity
      congr 1
      ext a
      have hmd : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (Φ f) x =
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e x)).comp (mfderiv (𝓡 n) (𝓡 n) e x) :=
        mfderiv_comp x ((f.contMDiff (e x)).mdifferentiableAt (by simp))
          ((he_sm x).mdifferentiableAt (by simp))
      have hval : ∀ v : TangentSpace (𝓡 n) x,
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (Φ f) x v : ℝ) =
            (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e x) (tangentEquiv (𝓡 n) x (e x) v) : ℝ) := by
        intro v
        have h1 := congrArg (fun L => L v) hmd
        rw [ContinuousLinearMap.comp_apply] at h1
        rw [h1, hde x v]
        rfl
      have hgin : ∀ v : TangentSpace (𝓡 n) x,
          (lowerSmoothMetric e hchart g).inner (e x)
            (tangentEquiv (𝓡 n) x (e x) v) (tangentEquiv (𝓡 n) x (e x) v) = g.inner x v v :=
        fun v => inner_eq_of_eq g.inner (e.symm_apply_apply x) v v
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨tangentEquiv (𝓡 n) x (e x) v, by rw [hval v, hgin v]⟩
      · rintro ⟨v, rfl⟩
        refine ⟨(tangentEquiv (𝓡 n) x (e x)).symm v, ?_⟩
        have h1 := hval ((tangentEquiv (𝓡 n) x (e x)).symm v)
        have h2 := hgin ((tangentEquiv (𝓡 n) x (e x)).symm v)
        simp only [ContinuousLinearEquiv.apply_symm_apply] at h1 h2
        rw [h1, h2]
    unfold rayleighQuotient
    rw [← volumeOfMetric_map_homeo e hchart g]
    have hemb : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
    rw [hemb.integral_map, hemb.integral_map]
    congr 1
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => hed x)
  unfold laplaceEigenvalue
  congr 1
  ext a
  constructor
  · rintro ⟨U, hUrank, rfl⟩
    refine ⟨U.map Φ.toLinearMap, ?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq Φ U]
      exact hUrank
    · congr 1
      ext b
      constructor
      · rintro ⟨f, hfU, hf0, rfl⟩
        exact ⟨Φ f, Submodule.mem_map_of_mem hfU, fun h => hf0 (Φ.injective (by simpa using h)),
          (hray f).symm⟩
      · rintro ⟨f', hf', hf'0, rfl⟩
        rcases Submodule.mem_map.mp hf' with ⟨f, hfU, rfl⟩
        exact ⟨f, hfU, fun h => hf'0 (by rw [h, map_zero]), hray f⟩
  · rintro ⟨V, hVrank, rfl⟩
    refine ⟨V.map Φ.symm.toLinearMap, ?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq Φ.symm V]
      exact hVrank
    · congr 1
      ext b
      constructor
      · rintro ⟨f', hf', hf'0, rfl⟩
        refine ⟨Φ.symm f', Submodule.mem_map_of_mem hf',
          fun h => hf'0 (Φ.symm.injective (by simpa using h)), ?_⟩
        have := hray (Φ.symm f')
        simpa using this
      · rintro ⟨f, hf, hf0, rfl⟩
        rcases Submodule.mem_map.mp hf with ⟨f', hf'V, rfl⟩
        refine ⟨f', hf'V, fun h => hf0 (by rw [h, map_zero]), ?_⟩
        have := hray (Φ.symm f')
        simpa using this.symm

private lemma conformalEigenvalue_lowerSmoothMetric {n k : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [T3Space M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace M₀] [T3Space M₀] [ChartedSpace (Coordinates n) M₀] [IsManifold (𝓡 n) ∞ M₀]
    [MeasurableSpace M₀] [BorelSpace M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y)))
    (g : SmoothMetric n M) :
    conformalEigenvalue (lowerSmoothMetric e hchart g) k = conformalEigenvalue g k := by
  have he_sm := homeo_contMDiff_toFun (𝓡 n) e hchart
  have hes_sm := homeo_contMDiff_symm (𝓡 n) e hchart
  unfold conformalEigenvalue
  congr 1
  ext a
  constructor
  · rintro ⟨h₀, ⟨u₀, hu₀⟩, rfl⟩
    let u : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨u₀ ∘ e, u₀.contMDiff.comp he_sm⟩
    refine ⟨liftSmoothMetric e hchart h₀, ⟨u, fun x v w => ?_⟩, ?_⟩
    · have h1 := hu₀ (e x) (tangentEquiv (𝓡 n) x (e x) v) (tangentEquiv (𝓡 n) x (e x) w)
      have h2 := inner_eq_of_eq g.inner (e.symm_apply_apply x) v w
      exact h1.trans (congrArg (fun r => Real.exp (2 * u₀ (e x)) * r) h2)
    · have hv :
          volumeOfMetric (lowerSmoothMetric e hchart (liftSmoothMetric e hchart h₀)) Set.univ =
            volumeOfMetric (liftSmoothMetric e hchart h₀) Set.univ := by
        rw [← volumeOfMetric_map_homeo e hchart (liftSmoothMetric e hchart h₀),
          Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ]
      rw [lowerSmoothMetric_liftSmoothMetric] at hv
      rw [← laplaceEigenvalue_lowerSmoothMetric e hchart (liftSmoothMetric e hchart h₀),
        lowerSmoothMetric_liftSmoothMetric, hv]
  · rintro ⟨h, ⟨u, hu⟩, rfl⟩
    let u₀ : C^∞⟮𝓡 n, M₀; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨u ∘ e.symm, u.contMDiff.comp hes_sm⟩
    refine ⟨lowerSmoothMetric e hchart h, ⟨u₀, fun y v w => ?_⟩, ?_⟩
    · change h.inner (e.symm y) v w = Real.exp (2 * u (e.symm y)) * g.inner (e.symm y) v w
      exact hu (e.symm y) v w
    · have hv : volumeOfMetric (lowerSmoothMetric e hchart h) Set.univ =
          volumeOfMetric h Set.univ := by
        rw [← volumeOfMetric_map_homeo e hchart h,
          Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ]
      rw [laplaceEigenvalue_lowerSmoothMetric e hchart h, hv]

private lemma friedlanderNadirashvili_eq_homeo {n k : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [T3Space M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace M₀] [T3Space M₀] [ChartedSpace (Coordinates n) M₀] [IsManifold (𝓡 n) ∞ M₀]
    [MeasurableSpace M₀] [BorelSpace M₀]
    (e : M ≃ₜ M₀)
    (hchart : ∀ y : M₀, chartAt (Coordinates n) y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm y))) :
    friedlanderNadirashvili n M k = friedlanderNadirashvili n M₀ k := by
  unfold friedlanderNadirashvili
  congr 1
  ext a
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨lowerSmoothMetric e hchart g, conformalEigenvalue_lowerSmoothMetric (k := k) e hchart g⟩
  · rintro ⟨g₀, rfl⟩
    refine ⟨liftSmoothMetric e hchart g₀, ?_⟩
    have h1 :=
      conformalEigenvalue_lowerSmoothMetric (k := k) e hchart (liftSmoothMetric e hchart g₀)
    rw [lowerSmoothMetric_liftSmoothMetric] at h1
    exact h1.symm

private lemma isCobordant_shrink_of_homeo.{u} {n : ℕ}
    {M N : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [TopologicalSpace N] [ChartedSpace (Coordinates n) N]
    {M₀ N₀ : Type} [TopologicalSpace M₀] [ChartedSpace (Coordinates n) M₀]
    [TopologicalSpace N₀] [ChartedSpace (Coordinates n) N₀]
    (eM : M ≃ₜ M₀)
    (hchartM : ∀ y : M₀, chartAt (Coordinates n) y =
      eM.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (eM.symm y)))
    (eN : N ≃ₜ N₀)
    (hchartN : ∀ y : N₀, chartAt (Coordinates n) y =
      eN.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (eN.symm y)))
    (hcob : IsCobordant n M N) : IsCobordant n M₀ N₀ := by
  rcases hcob with ⟨W, _, _, _, _, _, _, e, f, he, hf, hdisj, hunion⟩
  have _ : Small.{0} W := small_of_secondCountable_t2
  let eW_eq : W ≃ Shrink.{0} W := equivShrink W
  let _ : TopologicalSpace (Shrink.{0} W) := TopologicalSpace.induced eW_eq.symm inferInstance
  let eW : W ≃ₜ Shrink.{0} W :=
    { toEquiv := eW_eq
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have _ : T2Space (Shrink.{0} W) := eW.t2Space
  have _ : SecondCountableTopology (Shrink.{0} W) := eW.symm.secondCountableTopology
  have _ : CompactSpace (Shrink.{0} W) := eW.compactSpace
  let _ : ChartedSpace (EuclideanHalfSpace (n + 1)) (Shrink.{0} W) := inducedChartedSpace eW
  have _ : IsManifold (𝓡∂ (n + 1)) ∞ (Shrink.{0} W) := homeo_induced_manifold (𝓡∂ (n + 1)) eW rfl
  have hchartW : ∀ y : Shrink.{0} W, chartAt (EuclideanHalfSpace (n + 1)) y =
      eW.symm.toOpenPartialHomeomorph.trans (chartAt (EuclideanHalfSpace (n + 1)) (eW.symm y)) :=
    fun _ => rfl
  have heMs := homeo_contMDiff_symm (𝓡 n) eM hchartM
  have hdeMs := homeo_mfderiv_symm (𝓡 n) eM hchartM
  have heNs := homeo_contMDiff_symm (𝓡 n) eN hchartN
  have hdeNs := homeo_mfderiv_symm (𝓡 n) eN hchartN
  have heW := homeo_contMDiff_toFun (𝓡∂ (n + 1)) eW hchartW
  have hdeW := homeo_mfderiv_toFun (𝓡∂ (n + 1)) eW hchartW
  let e₀ : C^∞⟮𝓡 n, M₀; 𝓡∂ (n + 1), Shrink.{0} W⟯ :=
    ⟨eW ∘ e ∘ eM.symm, heW.comp (e.contMDiff.comp heMs)⟩
  let f₀ : C^∞⟮𝓡 n, N₀; 𝓡∂ (n + 1), Shrink.{0} W⟯ :=
    ⟨eW ∘ f ∘ eN.symm, heW.comp (f.contMDiff.comp heNs)⟩
  refine ⟨Shrink.{0} W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e₀, f₀, ?_, ?_, ?_, ?_⟩
  · refine ⟨eW.injective.comp (he.1.comp eM.symm.injective), fun y => ?_⟩
    have hc1 : mfderiv (𝓡 n) (𝓡∂ (n + 1)) e₀ y =
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) eW (e (eM.symm y))).comp
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (e ∘ eM.symm) y) :=
      mfderiv_comp y ((heW _).mdifferentiableAt (by simp))
        (((e.contMDiff.comp heMs) y).mdifferentiableAt (by simp))
    have hc2 : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (e ∘ eM.symm) y =
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e (eM.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) eM.symm y) :=
      mfderiv_comp y ((e.contMDiff _).mdifferentiableAt (by simp))
        ((heMs y).mdifferentiableAt (by simp))
    intro v₁ v₂ hv
    have h1 := congrArg (fun L => L v₁) hc1
    have h2 := congrArg (fun L => L v₂) hc1
    have h3 := congrArg (fun L => L v₁) hc2
    have h4 := congrArg (fun L => L v₂) hc2
    simp only [ContinuousLinearMap.comp_apply, hdeW, hdeMs] at h1 h2 h3 h4
    exact he.2 (eM.symm y) (h3.symm.trans (h1.symm.trans (hv.trans (h2.trans h4))))
  · refine ⟨eW.injective.comp (hf.1.comp eN.symm.injective), fun y => ?_⟩
    have hc1 : mfderiv (𝓡 n) (𝓡∂ (n + 1)) f₀ y =
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) eW (f (eN.symm y))).comp
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (f ∘ eN.symm) y) :=
      mfderiv_comp y ((heW _).mdifferentiableAt (by simp))
        (((f.contMDiff.comp heNs) y).mdifferentiableAt (by simp))
    have hc2 : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (f ∘ eN.symm) y =
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f (eN.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) eN.symm y) :=
      mfderiv_comp y ((f.contMDiff _).mdifferentiableAt (by simp))
        ((heNs y).mdifferentiableAt (by simp))
    intro v₁ v₂ hv
    have h1 := congrArg (fun L => L v₁) hc1
    have h2 := congrArg (fun L => L v₂) hc1
    have h3 := congrArg (fun L => L v₁) hc2
    have h4 := congrArg (fun L => L v₂) hc2
    simp only [ContinuousLinearMap.comp_apply, hdeW, hdeNs] at h1 h2 h3 h4
    exact hf.2 (eN.symm y) (h3.symm.trans (h1.symm.trans (hv.trans (h2.trans h4))))
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Set.disjoint_left.mp hdisj ⟨eM.symm x, rfl⟩ ⟨eN.symm y, eW.injective hy⟩
  · ext w₀
    have hbd : (𝓡∂ (n + 1)).IsBoundaryPoint w₀ ↔ (𝓡∂ (n + 1)).IsBoundaryPoint (eW.symm w₀) := by
      simp only [ModelWithCorners.isBoundaryPoint_iff]
      rfl
    have hmem : eW.symm w₀ ∈ Set.range e ∪ Set.range f ↔
        (𝓡∂ (n + 1)).IsBoundaryPoint (eW.symm w₀) := by
      rw [hunion]; rfl
    change (w₀ ∈ Set.range e₀ ∨ w₀ ∈ Set.range f₀) ↔ (𝓡∂ (n + 1)).IsBoundaryPoint w₀
    rw [hbd, ← hmem]
    constructor
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact Or.inl ⟨eM.symm y, by simp [e₀]⟩
      · exact Or.inr ⟨eN.symm y, by simp [f₀]⟩
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
      · exact Or.inl ⟨eM x, by simp [e₀, hx]⟩
      · exact Or.inr ⟨eN x, by simp [f₀, hx]⟩

private lemma bounds_shrink_of_homeo.{u} {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace (Coordinates n) M₀]
    (eM : M ≃ₜ M₀)
    (hchartM : ∀ y : M₀, chartAt (Coordinates n) y =
      eM.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (eM.symm y)))
    (hb : Bounds n M) : Bounds n M₀ := by
  rcases hb with ⟨W, _, _, _, _, _, _, e, he, hunion⟩
  have _ : Small.{0} W := small_of_secondCountable_t2
  let eW_eq : W ≃ Shrink.{0} W := equivShrink W
  let _ : TopologicalSpace (Shrink.{0} W) := TopologicalSpace.induced eW_eq.symm inferInstance
  let eW : W ≃ₜ Shrink.{0} W :=
    { toEquiv := eW_eq
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have _ : T2Space (Shrink.{0} W) := eW.t2Space
  have _ : SecondCountableTopology (Shrink.{0} W) := eW.symm.secondCountableTopology
  have _ : CompactSpace (Shrink.{0} W) := eW.compactSpace
  let _ : ChartedSpace (EuclideanHalfSpace (n + 1)) (Shrink.{0} W) := inducedChartedSpace eW
  have _ : IsManifold (𝓡∂ (n + 1)) ∞ (Shrink.{0} W) := homeo_induced_manifold (𝓡∂ (n + 1)) eW rfl
  have hchartW : ∀ y : Shrink.{0} W, chartAt (EuclideanHalfSpace (n + 1)) y =
      eW.symm.toOpenPartialHomeomorph.trans (chartAt (EuclideanHalfSpace (n + 1)) (eW.symm y)) :=
    fun _ => rfl
  have heMs := homeo_contMDiff_symm (𝓡 n) eM hchartM
  have hdeMs := homeo_mfderiv_symm (𝓡 n) eM hchartM
  have heW := homeo_contMDiff_toFun (𝓡∂ (n + 1)) eW hchartW
  have hdeW := homeo_mfderiv_toFun (𝓡∂ (n + 1)) eW hchartW
  let e₀ : C^∞⟮𝓡 n, M₀; 𝓡∂ (n + 1), Shrink.{0} W⟯ :=
    ⟨eW ∘ e ∘ eM.symm, heW.comp (e.contMDiff.comp heMs)⟩
  refine ⟨Shrink.{0} W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e₀, ?_, ?_⟩
  · refine ⟨eW.injective.comp (he.1.comp eM.symm.injective), fun y => ?_⟩
    have hc1 : mfderiv (𝓡 n) (𝓡∂ (n + 1)) e₀ y =
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) eW (e (eM.symm y))).comp
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (e ∘ eM.symm) y) :=
      mfderiv_comp y ((heW _).mdifferentiableAt (by simp))
        (((e.contMDiff.comp heMs) y).mdifferentiableAt (by simp))
    have hc2 : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (e ∘ eM.symm) y =
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) e (eM.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) eM.symm y) :=
      mfderiv_comp y ((e.contMDiff _).mdifferentiableAt (by simp))
        ((heMs y).mdifferentiableAt (by simp))
    intro v₁ v₂ hv
    have h1 := congrArg (fun L => L v₁) hc1
    have h2 := congrArg (fun L => L v₂) hc1
    have h3 := congrArg (fun L => L v₁) hc2
    have h4 := congrArg (fun L => L v₂) hc2
    simp only [ContinuousLinearMap.comp_apply, hdeW, hdeMs] at h1 h2 h3 h4
    exact he.2 (eM.symm y) (h3.symm.trans (h1.symm.trans (hv.trans (h2.trans h4))))
  · ext w₀
    have hbd : (𝓡∂ (n + 1)).IsBoundaryPoint w₀ ↔ (𝓡∂ (n + 1)).IsBoundaryPoint (eW.symm w₀) := by
      simp only [ModelWithCorners.isBoundaryPoint_iff]
      rfl
    have hmem : eW.symm w₀ ∈ Set.range e ↔ (𝓡∂ (n + 1)).IsBoundaryPoint (eW.symm w₀) := by
      rw [hunion]; rfl
    change w₀ ∈ Set.range e₀ ↔ (𝓡∂ (n + 1)).IsBoundaryPoint w₀
    rw [hbd, ← hmem]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨eM.symm y, by simp [e₀]⟩
    · rintro ⟨x, hx⟩
      exact ⟨eM x, by simp [e₀, hx]⟩

private lemma connectedSpace_roundSphere {n : ℕ} (hn : 0 < n) :
    ConnectedSpace (RoundSphere n) := by
  have hrank : 1 < Module.rank ℝ (Coordinates (n + 1)) := by
    have hfin : Module.finrank ℝ (Coordinates (n + 1)) = n + 1 :=
      finrank_euclideanSpace_fin
    have heq : Module.rank ℝ (Coordinates (n + 1)) = ((n + 1 : ℕ) : Cardinal) :=
      (Module.finrank_eq_rank (R := ℝ) (M := Coordinates (n + 1))).symm.trans
        (congrArg Nat.cast hfin)
    rw [heq]
    exact_mod_cast (show 1 < n + 1 by omega)
  exact Subtype.connectedSpace (isConnected_sphere hrank 0 zero_le_one)

end UniverseLowering

universe u

theorem main : H1 → H2 → (
    ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ (M : Type u) [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M],
    (∀ (N : Type u) [TopologicalSpace N] [T3Space N] [SecondCountableTopology N]
    [CompactSpace N] [ConnectedSpace N] [ChartedSpace (Coordinates n) N]
    [IsManifold (𝓡 n) ∞ N] [MeasurableSpace N] [BorelSpace N],
    IsCobordant n M N → friedlanderNadirashvili n M k = friedlanderNadirashvili n N k) ∧
    (Bounds n M → ∃ g : SmoothMetric n (RoundSphere n), IsRoundMetric g ∧
    friedlanderNadirashvili n M k = friedlanderNadirashvili n (RoundSphere n) k ∧
    friedlanderNadirashvili n (RoundSphere n) k = conformalEigenvalue g k)) := by
  intro h1 h2 n k hn hk M _ _ _ _ _ _ _ _ _
  have _hconf := fun (g h : SmoothMetric n M) (hgh : InConformalClass g h) =>
    conformalEigenvalue_eq_of_inConformalClass hgh k
  have _hray := fun g f => rayleighQuotient_nonneg (n := n) (M := M) g f
  have _hsym := fun (N : Type _) [TopologicalSpace N] [ChartedSpace (Coordinates n) N] =>
    isCobordant_symm (n := n) (M := M) (N := N)
  have _ : Small.{0} M := small_of_secondCountable_t2
  let M₀ : Type := Shrink.{0} M
  let eM_eq : M ≃ M₀ := equivShrink M
  let _ : TopologicalSpace M₀ := TopologicalSpace.induced eM_eq.symm inferInstance
  let eM : M ≃ₜ M₀ :=
    { toEquiv := eM_eq
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have _ : T3Space M₀ := eM.t3Space
  have _ : SecondCountableTopology M₀ := eM.symm.secondCountableTopology
  have _ : CompactSpace M₀ := eM.compactSpace
  have _ : ConnectedSpace M₀ := eM.surjective.connectedSpace eM.continuous
  let _ : ChartedSpace (Coordinates n) M₀ := inducedChartedSpace eM
  have _ : IsManifold (𝓡 n) ∞ M₀ := homeo_induced_manifold (𝓡 n) eM rfl
  let _ : MeasurableSpace M₀ := borel M₀
  have _ : BorelSpace M₀ := ⟨rfl⟩
  have hchartM : ∀ y : M₀, chartAt (Coordinates n) y =
      eM.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (eM.symm y)) :=
    fun _ => rfl
  have hFNM : friedlanderNadirashvili n M k = friedlanderNadirashvili n M₀ k :=
    friedlanderNadirashvili_eq_homeo eM hchartM
  constructor
  · intro N _ _ _ _ _ _ _ _ _ hcob
    have _ : Small.{0} N := small_of_secondCountable_t2
    let N₀ : Type := Shrink.{0} N
    let eN_eq : N ≃ N₀ := equivShrink N
    let _ : TopologicalSpace N₀ := TopologicalSpace.induced eN_eq.symm inferInstance
    let eN : N ≃ₜ N₀ :=
      { toEquiv := eN_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    have _ : T3Space N₀ := eN.t3Space
    have _ : SecondCountableTopology N₀ := eN.symm.secondCountableTopology
    have _ : CompactSpace N₀ := eN.compactSpace
    have _ : ConnectedSpace N₀ := eN.surjective.connectedSpace eN.continuous
    let _ : ChartedSpace (Coordinates n) N₀ := inducedChartedSpace eN
    have _ : IsManifold (𝓡 n) ∞ N₀ := homeo_induced_manifold (𝓡 n) eN rfl
    let _ : MeasurableSpace N₀ := borel N₀
    have _ : BorelSpace N₀ := ⟨rfl⟩
    have hchartN : ∀ y : N₀, chartAt (Coordinates n) y =
        eN.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (eN.symm y)) :=
      fun _ => rfl
    have hFNN : friedlanderNadirashvili n N k = friedlanderNadirashvili n N₀ k :=
      friedlanderNadirashvili_eq_homeo eN hchartN
    have hcob0 : IsCobordant n M₀ N₀ := isCobordant_shrink_of_homeo eM hchartM eN hchartN hcob
    rw [hFNM, hFNN]
    exact h1 n k hn hk M₀ N₀ hcob0
  · intro hbM
    have hbM0 : Bounds n M₀ := bounds_shrink_of_homeo eM hchartM hbM
    have hbS : Bounds n (RoundSphere n) := bounds_roundSphere n
    have hcobS : IsCobordant n M₀ (RoundSphere n) := isCobordant_of_bounds_of_bounds hbM0 hbS
    have _ : ConnectedSpace (RoundSphere n) := connectedSpace_roundSphere hn
    have hFNS : friedlanderNadirashvili n M₀ k = friedlanderNadirashvili n (RoundSphere n) k :=
      h1 n k hn hk M₀ (RoundSphere n) hcobS
    obtain ⟨g, hround, hg⟩ := h2 n k hn hk
    exact ⟨g, hround, by rw [hFNM, hFNS, hg], hg⟩

end OMA.R_arxiv_1901_09443_R1
