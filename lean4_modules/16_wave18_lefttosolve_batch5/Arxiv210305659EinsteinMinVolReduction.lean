import Mathlib

-- Standalone mirror of Batch-5 reduction `arxiv-2103.05659.R1` (self-contained).

/-!
# Gromov minimal volume of closed Einstein 4-manifolds

Antoine Song, *Essential minimal volume of Einstein 4-manifolds*,
§2.8, the conjecture that Theorem 7 holds for `MinVol`.
Source: https://arxiv.org/html/2103.05659
Credit: @samuelmichelich (Codex, gpt-6.2-sol)
-/

namespace OMA.S_arxiv_2103_05659

open Manifold Bundle MeasureTheory Set
open scoped Manifold ContDiff BigOperators

universe u

noncomputable section

abbrev Coordinates := EuclideanSpace ℝ (Fin 4)

abbrev SmoothMetric (M : Type u) [TopologicalSpace M]
    [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ Coordinates (TangentSpace (𝓡 4) (M := M))

abbrev MetricCoefficients := Coordinates → Matrix (Fin 4) (Fin 4) ℝ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Coordinates M]
    [IsManifold (𝓡 4) ∞ M]

/-- Pull the metric back along the inverse chart and evaluate on coordinate vectors. -/
def chartMetric (g : SmoothMetric M) (p : M) : MetricCoefficients :=
  fun z =>
    let inv := (chartAt Coordinates p).symm
    let D := mfderiv (𝓡 4) (𝓡 4) inv z
    fun i j => g.inner (inv z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def coordinateDerivative (i : Fin 4) (f : Coordinates → ℝ) (z : Coordinates) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

/-- Christoffel symbols of the Levi-Civita connection. -/
def christoffel (G : MetricCoefficients) (z : Coordinates) (a i j : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordinateDerivative i (fun y => G y j b) z +
      coordinateDerivative j (fun y => G y i b) z -
      coordinateDerivative b (fun y => G y i j) z)

/-- Component `a` of the curvature vector `R(∂ᵢ, ∂ⱼ) ∂ₖ`. -/
def curvature (G : MetricCoefficients) (z : Coordinates) (a i j k : Fin 4) : ℝ :=
  coordinateDerivative i (fun y => christoffel G y a j k) z -
    coordinateDerivative j (fun y => christoffel G y a i k) z +
    ∑ b, (christoffel G z a i b * christoffel G z b j k -
      christoffel G z a j b * christoffel G z b i k)

def IsEinstein (g : SmoothMetric M) : Prop :=
  ∃ c : ℝ, ∀ p : M,
    let G := chartMetric g p
    let z := chartAt Coordinates p p
    ∀ j k, (∑ a, curvature G z a a j k) = c * G z j k

def metricPairing (G : Matrix (Fin 4) (Fin 4) ℝ) (v w : Coordinates) : ℝ :=
  ∑ i, ∑ j, G i j * v i * w j

/-- All sectional curvatures lie in `[-1, 1]`, expressed before division by
the squared area of the spanning pair. Dependent pairs satisfy the inequality
identically. -/
def HasUnitSectionalBound (g : SmoothMetric M) : Prop :=
  ∀ p : M,
    let G := chartMetric g p
    let z := chartAt Coordinates p p
    ∀ v w : Coordinates,
      |∑ a, ∑ i, ∑ j, ∑ k, ∑ l,
        curvature G z a i j k * G z a l * v i * w j * w k * v l| ≤
      metricPairing (G z) v v * metricPairing (G z) w w - (metricPairing (G z) v w)^2

/-- Curvature with all indices lowered, in the order `i, j, k, l`. -/
def curvatureCovariant (G : MetricCoefficients) (z : Coordinates) (I : Fin 4 → Fin 4) : ℝ :=
  ∑ a, G z a (I 3) * curvature G z a (I 0) (I 1) (I 2)

/-- The full squared covariant tensor norm, contracting all four indices using
the inverse metric. -/
def curvatureNormSq (G : MetricCoefficients) (z : Coordinates) : ℝ :=
  ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
    (∏ k : Fin 4, ((G z)⁻¹) (I k) (J k)) *
      curvatureCovariant G z I * curvatureCovariant G z J

/-- Disjoint pieces of the finite cover in its given order. -/
def chartPiece {n : ℕ} (p : Fin n → M) (i : Fin n) : Set M :=
  (chartAt Coordinates (p i)).source \ ⋃ j ∈ {j : Fin n | j < i},
    (chartAt Coordinates (p j)).source

def integrateMetric {n : ℕ} (p : Fin n → M) (g : SmoothMetric M)
    (density : MetricCoefficients → Coordinates → ℝ) : ℝ :=
  ∑ i : Fin n,
    ∫ z in (chartAt Coordinates (p i)) '' chartPiece p i,
      density (chartMetric g (p i)) z * Real.sqrt (Matrix.det (chartMetric g (p i) z))

/-- Gromov's minimal volume, using all smooth metrics with `|sec| ≤ 1`. -/
def minVol {n : ℕ} (p : Fin n → M) : ℝ :=
  sInf {v : ℝ | ∃ g : SmoothMetric M,
    HasUnitSectionalBound g ∧ v = integrateMetric p g (fun _ _ => 1)}

/-- Euler characteristic on a closed Einstein 4-manifold by Chern–Gauss–Bonnet.
The squared norm of the covariant curvature tensor is four times that of the
curvature operator on two-forms in the normalization of Song's equation (2). -/
def eulerCharacteristic {n : ℕ} (p : Fin n → M) (g : SmoothMetric M) : ℝ :=
  integrateMetric p g curvatureNormSq / (32 * Real.pi^2)

end

end OMA.S_arxiv_2103_05659

/-!
# Reduction 1 of `arxiv-2103.05659` (Song Conjecture: Minimal Volume of Closed Einstein 4-Manifolds)

Antoine Song (arXiv:2103.05659, Section 2.8) conjectures that there exists a universal constant
`C > 0` such that every closed Einstein 4-manifold `(M, g)` satisfies
`C⁻¹ * eulerCharacteristic p g ≤ minVol p ≤ C * eulerCharacteristic p g`.

We prove unconditionally in `main`:
1. Pointwise positive semidefiniteness of `chartMetric g p z` for every smooth Riemannian metric
   `g`, basepoint `p`, and coordinate `z`, deduced from `g.symm` and `g.pos`.
2. Four-tensor Gram-contraction positivity: for every positive-semidefinite `4 × 4` real matrix
   `A` (applied to `(chartMetric g p z)⁻¹` via `Matrix.PosSemidef.inv`), the spectral theorem
   rewrites `∑ I J, (∏ k, A (I k) (J k)) * T I * T J` as a nonnegative eigenvalue-weighted sum of
   squares `∑ α, (∏ k, λ (α k)) * (∑ I, (∏ k, U (I k) (α k)) * T I)^2 ≥ 0`, proving
   unconditionally `0 ≤ curvatureNormSq (chartMetric g p) z` and `0 ≤ eulerCharacteristic p g`.
3. Nonnegativity of volume integrals `0 ≤ integrateMetric p g (fun _ _ => 1)` and `0 ≤ minVol p`.
4. Complete unconditional discharge of empty manifolds / empty covers (`n = 0`), where
   `eulerCharacteristic p g = 0` and `minVol p = sInf {0} = 0`.
5. Exact universe lowering (`Small.{0} M` from `[T2Space M] [SecondCountableTopology M]`),
   transporting the entire smooth 4-manifold, `SmoothMetric`, `chartMetric`, `christoffel`,
   `curvature`, `IsEinstein`, `HasUnitSectionalBound`, `integrateMetric`, `minVol`, and
   `eulerCharacteristic` structure losslessly to `Shrink.{0} M : Type`.

Using `0 ≤ eulerCharacteristic p g` to combine two independent constants via `C = max C₁ C₂`, this
reduces `OMA.S_arxiv_2103_05659.main` across all universes `Type u` cleanly to two `Type`-level
hypotheses strictly for nonempty 4-manifolds with nonempty covers (`1 ≤ n`):
- `H1`: universal Chern–Gauss–Bonnet / Gromov minimal-volume lower bound `C₁⁻¹ * χ ≤ minVol`,
- `H2`: universal Einstein minimal-volume upper bound `minVol ≤ C₂ * χ`.
-/

namespace OMA.R_arxiv_2103_05659_R1


universe u

open Manifold Bundle MeasureTheory Set OMA.S_arxiv_2103_05659
open scoped Manifold ContDiff BigOperators

/-- Universal `Type`-level Gromov minimal-volume lower bound for nonempty closed Einstein
4-manifolds (`1 ≤ n`), equipped with `0 ≤ eulerCharacteristic p g` and `0 ≤ minVol p`. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
      (g : SmoothMetric M) (_ : IsEinstein g) (n : ℕ), 1 ≤ n →
      ∀ (p : Fin n → M) (_ : (⋃ i : Fin n, (chartAt Coordinates (p i)).source) = Set.univ),
        0 ≤ eulerCharacteristic p g → 0 ≤ minVol p →
        C₁⁻¹ * eulerCharacteristic p g ≤ minVol p

/-- Universal `Type`-level Einstein minimal-volume upper bound for nonempty closed Einstein
4-manifolds (`1 ≤ n`), equipped with `0 ≤ eulerCharacteristic p g` and `0 ≤ minVol p`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
      (g : SmoothMetric M) (_ : IsEinstein g) (n : ℕ), 1 ≤ n →
      ∀ (p : Fin n → M) (_ : (⋃ i : Fin n, (chartAt Coordinates (p i)).source) = Set.univ),
        0 ≤ eulerCharacteristic p g → 0 ≤ minVol p →
        minVol p ≤ C₂ * eulerCharacteristic p g

section

private lemma chartMetric_posSemidef {M : Type*} [TopologicalSpace M]
    [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric M) (p : M) (z : Coordinates) :
    (chartMetric g p z).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    exact g.symm _ _ _
  · intro x
    let inv := (chartAt Coordinates p).symm
    let D := mfderiv (𝓡 4) (𝓡 4) inv z
    let v : TangentSpace (𝓡 4) (inv z) := ∑ i : Fin 4, x i • D (EuclideanSpace.single i 1)
    have hquad : star x ⬝ᵥ Matrix.mulVec (chartMetric g p z) x = g.inner (inv z) v v := by
      simp only [v, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, star_trivial,
        Finset.mul_sum, chartMetric]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : g.inner (inv z) (D (EuclideanSpace.single j 1)) (D (EuclideanSpace.single i 1)) =
          g.inner (inv z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1)) :=
        g.symm _ _ _
      rw [hs]
      dsimp only [inv, D]
      ring
    rw [hquad]
    by_cases hv : v = 0
    · simp [hv]
    · exact le_of_lt (g.pos (inv z) v hv)

private lemma tensor4_contraction_nonneg {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.PosSemidef)
    (T : (Fin 4 → Fin 4) → ℝ) :
    0 ≤ ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
      (∏ k : Fin 4, A (I k) (J k)) * T I * T J := by
  have hH : A.IsHermitian := hA.isHermitian
  let U : Matrix (Fin 4) (Fin 4) ℝ := hH.eigenvectorUnitary
  let ev : Fin 4 → ℝ := hH.eigenvalues
  have hA_eq : ∀ i j : Fin 4, A i j = ∑ a : Fin 4, ev a * U i a * U j a := by
    intro i j
    have hspec := congrFun (congrFun hH.spectral_theorem i) j
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, mul_comm, mul_left_comm, mul_assoc] using hspec
  have hprod : ∀ I J : Fin 4 → Fin 4,
      (∏ k : Fin 4, A (I k) (J k)) =
        ∑ α : Fin 4 → Fin 4,
          (∏ k : Fin 4, ev (α k)) * (∏ k : Fin 4, U (I k) (α k)) *
            (∏ k : Fin 4, U (J k) (α k)) := by
    intro I J
    simp_rw [hA_eq, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp_rw [Finset.prod_mul_distrib]
  have hrewrite :
      (∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4, (∏ k : Fin 4, A (I k) (J k)) * T I * T J) =
        ∑ α : Fin 4 → Fin 4,
          (∏ k : Fin 4, ev (α k)) *
            (∑ I : Fin 4 → Fin 4, (∏ k : Fin 4, U (I k) (α k)) * T I) ^ 2 := by
    simp_rw [hprod, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap :
        (∑ J : Fin 4 → Fin 4, ∑ I : Fin 4 → Fin 4, ∑ α : Fin 4 → Fin 4,
          (∏ k : Fin 4, ev (α k)) * (∏ k : Fin 4, U (I k) (α k)) *
            (∏ k : Fin 4, U (J k) (α k)) * T I * T J) =
        ∑ α : Fin 4 → Fin 4, ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
          (∏ k : Fin 4, ev (α k)) * (∏ k : Fin 4, U (I k) (α k)) *
            (∏ k : Fin 4, U (J k) (α k)) * T I * T J := by
      calc
        ∑ J : Fin 4 → Fin 4, ∑ I : Fin 4 → Fin 4, ∑ α : Fin 4 → Fin 4,
            (∏ k : Fin 4, ev (α k)) * (∏ k : Fin 4, U (I k) (α k)) *
              (∏ k : Fin 4, U (J k) (α k)) * T I * T J
            = ∑ J : Fin 4 → Fin 4, ∑ α : Fin 4 → Fin 4, ∑ I : Fin 4 → Fin 4,
                (∏ k : Fin 4, ev (α k)) * (∏ k : Fin 4, U (I k) (α k)) *
                  (∏ k : Fin 4, U (J k) (α k)) * T I * T J := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4, ∑ I : Fin 4 → Fin 4,
              (∏ k : Fin 4, ev (α k)) * (∏ k : Fin 4, U (I k) (α k)) *
                (∏ k : Fin 4, U (J k) (α k)) * T I * T J := Finset.sum_comm
        _ = ∑ α : Fin 4 → Fin 4, ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
              (∏ k : Fin 4, ev (α k)) * (∏ k : Fin 4, U (I k) (α k)) *
                (∏ k : Fin 4, U (J k) (α k)) * T I * T J := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    ring
  rw [hrewrite]
  refine Finset.sum_nonneg fun α _ => mul_nonneg ?_ (sq_nonneg _)
  exact Finset.prod_nonneg fun k _ => hA.eigenvalues_nonneg (α k)

private lemma curvatureNormSq_nonneg {M : Type*} [TopologicalSpace M]
    [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric M) (p : M) (z : Coordinates) :
    0 ≤ curvatureNormSq (chartMetric g p) z :=
  tensor4_contraction_nonneg (chartMetric_posSemidef g p z).inv _

private lemma integrateMetric_nonneg {M : Type*} [TopologicalSpace M]
    [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {n : ℕ} (p : Fin n → M) (g : SmoothMetric M)
    (density : MetricCoefficients → Coordinates → ℝ)
    (hd : ∀ (i : Fin n) (z : Coordinates), 0 ≤ density (chartMetric g (p i)) z) :
    0 ≤ integrateMetric p g density := by
  unfold integrateMetric
  refine Finset.sum_nonneg fun i _ => ?_
  exact MeasureTheory.integral_nonneg fun z => mul_nonneg (hd i z) (Real.sqrt_nonneg _)

private lemma eulerCharacteristic_nonneg {M : Type*} [TopologicalSpace M]
    [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {n : ℕ} (p : Fin n → M) (g : SmoothMetric M) :
    0 ≤ eulerCharacteristic p g := by
  unfold eulerCharacteristic
  refine div_nonneg ?_ (by positivity)
  exact integrateMetric_nonneg p g curvatureNormSq fun i z => curvatureNormSq_nonneg g (p i) z

private lemma minVol_nonneg {M : Type*} [TopologicalSpace M]
    [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {n : ℕ} (p : Fin n → M) :
    0 ≤ minVol p := by
  unfold minVol
  refine Real.sInf_nonneg ?_
  rintro v ⟨g, _, rfl⟩
  exact integrateMetric_nonneg p g (fun _ _ => 1) fun _ _ => zero_le_one

private lemma zero_cover_eq_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric M) (p : Fin 0 → M)
    (hcov : (⋃ i : Fin 0, (chartAt Coordinates (p i)).source) = Set.univ) :
    eulerCharacteristic p g = 0 ∧ minVol p = 0 := by
  have hempty : IsEmpty M := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ (⋃ i : Fin 0, (chartAt Coordinates (p i)).source) := by
      rw [hcov]
      trivial
    simp at hx
  have hchi : eulerCharacteristic p g = 0 := by
    simp [eulerCharacteristic, integrateMetric]
  have hmv : minVol p = 0 := by
    unfold minVol
    have hset : {v : ℝ | ∃ g' : SmoothMetric M,
        HasUnitSectionalBound g' ∧ v = integrateMetric p g' (fun _ _ => 1)} = {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g', _, rfl⟩
        simp [integrateMetric]
      · rintro rfl
        exact ⟨g, fun x => hempty.elim x, by simp [integrateMetric]⟩
    rw [hset, csInf_singleton]
  exact ⟨hchi, hmv⟩

private lemma small_of_secondCountable_t2 {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] : Small.{0} M := by
  obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis M
  have : Countable B := hBcount.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat B
  let φ : M → Set ℕ := fun x => {k : ℕ | ∃ U : B, e U = k ∧ x ∈ (U : Set M)}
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

private lemma contMDiff_of_induced_chart {M M₀ : Type*} [TopologicalSpace M]
    [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    (e_eq : M ≃ M₀) :
    let _ : TopologicalSpace M₀ := TopologicalSpace.induced e_eq.symm inferInstance
    let e : M ≃ₜ M₀ :=
      { toEquiv := e_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let _ : ChartedSpace Coordinates M₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph M Coordinates =>
          e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas Coordinates M
        chartAt := fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y => ⟨chartAt Coordinates (e.symm y), chart_mem_atlas _ _, rfl⟩ }
    IsManifold (𝓡 4) ∞ M₀ ∧
      ContMDiff (𝓡 4) (𝓡 4) ∞ e ∧ ContMDiff (𝓡 4) (𝓡 4) ∞ e.symm := by
  intro _ e _
  have hgrp : HasGroupoid M₀ (contDiffGroupoid ∞ (𝓡 4)) := by
    refine ⟨?_⟩
    rintro _ _ ⟨ψ₁, hψ₁, rfl⟩ ⟨ψ₂, hψ₂, rfl⟩
    have htrans : (e.symm.toOpenPartialHomeomorph.trans ψ₁).symm.trans
        (e.symm.toOpenPartialHomeomorph.trans ψ₂) = ψ₁.symm.trans ψ₂ := by
      ext z
      · simp
      · simp
      · simp
    rw [htrans]
    exact StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 4)) hψ₁ hψ₂
  have hman : IsManifold (𝓡 4) ∞ M₀ := ⟨⟩
  have he : ContMDiff (𝓡 4) (𝓡 4) ∞ e := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hmem : (extChartAt (𝓡 4) x) x ∈ (extChartAt (𝓡 4) x).target :=
      (extChartAt (𝓡 4) x).map_source (mem_extChartAt_source x)
    have hopen : IsOpen (extChartAt (𝓡 4) x).target := isOpen_extChartAt_target x
    have hchart : ∀ u : M, (extChartAt (𝓡 4) (e x)) (e u) = (extChartAt (𝓡 4) x) u := fun u => by
      change (chartAt Coordinates (e.symm (e x))) (e.symm (e u)) = (chartAt Coordinates x) u
      simp
    refine (contDiffWithinAt_id (s := range (𝓡 4))
      (x := extChartAt (𝓡 4) x x)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      simp only [Function.comp_apply, id_eq]
      rw [hchart]
      exact (extChartAt (𝓡 4) x).right_inv hz
    · simp only [Function.comp_apply, id_eq]
      rw [hchart]
      exact (extChartAt (𝓡 4) x).right_inv hmem
  have hes : ContMDiff (𝓡 4) (𝓡 4) ∞ e.symm := by
    intro y
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hmem : (extChartAt (𝓡 4) y) y ∈ (extChartAt (𝓡 4) y).target :=
      (extChartAt (𝓡 4) y).map_source (mem_extChartAt_source y)
    have hopen : IsOpen (extChartAt (𝓡 4) y).target := isOpen_extChartAt_target y
    refine (contDiffWithinAt_id (s := range (𝓡 4))
      (x := extChartAt (𝓡 4) y y)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      simp only [Function.comp_apply, id_eq]
      exact (extChartAt (𝓡 4) y).right_inv hz
    · simp only [Function.comp_apply, id_eq]
      exact (extChartAt (𝓡 4) y).right_inv hmem
  exact ⟨hman, he, hes⟩

private def tangentIdBack
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀]
    (e : M ≃ₜ M₀) (y : M₀) :
    TangentSpace (𝓡 4) y ≃L[ℝ] TangentSpace (𝓡 4) (e.symm y) :=
  { toFun := fun v => v
    invFun := fun v => v
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

private def tangentIdFwd
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀]
    (e : M ≃ₜ M₀) (x : M) :
    TangentSpace (𝓡 4) x ≃L[ℝ] TangentSpace (𝓡 4) (e x) :=
  { toFun := fun v => v
    invFun := fun v => v
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

private noncomputable def pushInner
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀) (gm : SmoothMetric M) (y : M₀) :
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (tangentIdBack e y : _ →L[ℝ] _)).comp
    ((gm.inner (e.symm y)).comp (tangentIdBack e y : _ →L[ℝ] _))

private noncomputable def pullInner
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀) (gm₀ : SmoothMetric M₀) (x : M) :
    TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (tangentIdFwd e x : _ →L[ℝ] _)).comp
    ((gm₀.inner (e x)).comp (tangentIdFwd e x : _ →L[ℝ] _))

private lemma coordChange_transport
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    (y₀ y : M₀) (v : Coordinates) :
    (tangentBundleCore (𝓡 4) M₀).coordChange
        ⟨chartAt Coordinates y₀, chart_mem_atlas _ _⟩
        ⟨chartAt Coordinates y, chart_mem_atlas _ _⟩ y v =
      (tangentBundleCore (𝓡 4) M).coordChange
        ⟨chartAt Coordinates (e.symm y₀), chart_mem_atlas _ _⟩
        ⟨chartAt Coordinates (e.symm y), chart_mem_atlas _ _⟩ (e.symm y) v := by
  change fderivWithin ℝ
      ((chartAt Coordinates y).extend (𝓡 4) ∘ ((chartAt Coordinates y₀).extend (𝓡 4)).symm)
      (range (𝓡 4)) ((chartAt Coordinates y₀).extend (𝓡 4) y) v =
    fderivWithin ℝ
      ((chartAt Coordinates (e.symm y)).extend (𝓡 4) ∘
        ((chartAt Coordinates (e.symm y₀)).extend (𝓡 4)).symm)
      (range (𝓡 4)) ((chartAt Coordinates (e.symm y₀)).extend (𝓡 4) (e.symm y)) v
  have hfun :
      ((chartAt Coordinates y).extend (𝓡 4) ∘ ((chartAt Coordinates y₀).extend (𝓡 4)).symm) =
      ((chartAt Coordinates (e.symm y)).extend (𝓡 4) ∘
        ((chartAt Coordinates (e.symm y₀)).extend (𝓡 4)).symm) := by
    funext z
    simp only [Function.comp_apply, hchartAt y, hchartAt y₀]
    change (chartAt Coordinates (e.symm y))
        (e.symm (e ((chartAt Coordinates (e.symm y₀)).symm z))) =
      (chartAt Coordinates (e.symm y)) ((chartAt Coordinates (e.symm y₀)).symm z)
    rw [e.symm_apply_apply]
  have hpt : (chartAt Coordinates y₀).extend (𝓡 4) y =
      (chartAt Coordinates (e.symm y₀)).extend (𝓡 4) (e.symm y) := by
    rw [hchartAt y₀]
    rfl
  rw [hfun, hpt]

private lemma trivializationAt_symm_back
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    (y₀ y : M₀) (v : Coordinates) (hy : y ∈ (chartAt Coordinates y₀).source) :
    tangentIdBack e y ((trivializationAt Coordinates (TangentSpace (𝓡 4)) y₀).symm y v) =
      (trivializationAt Coordinates (TangentSpace (𝓡 4)) (e.symm y₀)).symm (e.symm y) v := by
  have hy' : e.symm y ∈ (chartAt Coordinates (e.symm y₀)).source := by
    rw [hchartAt y₀] at hy
    exact hy.2
  have h1 : (trivializationAt Coordinates (TangentSpace (𝓡 4)) y₀).symm y v =
      (tangentBundleCore (𝓡 4) M₀).coordChange
        ⟨chartAt Coordinates y₀, chart_mem_atlas _ _⟩
        ⟨chartAt Coordinates y, chart_mem_atlas _ _⟩ y v := by
    have hm : (⟨y, (trivializationAt Coordinates (TangentSpace (𝓡 4)) y₀).symm y v⟩ :
          TotalSpace Coordinates (TangentSpace (𝓡 4))) =
        ⟨y, (tangentBundleCore (𝓡 4) M₀).coordChange
          ⟨chartAt Coordinates y₀, chart_mem_atlas _ _⟩
          ⟨chartAt Coordinates y, chart_mem_atlas _ _⟩ y v⟩ :=
      Trivialization.mk_symm (trivializationAt Coordinates (TangentSpace (𝓡 4)) y₀) hy v
    exact TotalSpace.mk_injective y hm
  have h2 : (trivializationAt Coordinates (TangentSpace (𝓡 4)) (e.symm y₀)).symm (e.symm y) v =
      (tangentBundleCore (𝓡 4) M).coordChange
        ⟨chartAt Coordinates (e.symm y₀), chart_mem_atlas _ _⟩
        ⟨chartAt Coordinates (e.symm y), chart_mem_atlas _ _⟩ (e.symm y) v := by
    have hm : (⟨e.symm y, (trivializationAt Coordinates
          (TangentSpace (𝓡 4)) (e.symm y₀)).symm (e.symm y) v⟩ :
          TotalSpace Coordinates (TangentSpace (𝓡 4))) =
        ⟨e.symm y, (tangentBundleCore (𝓡 4) M).coordChange
          ⟨chartAt Coordinates (e.symm y₀), chart_mem_atlas _ _⟩
          ⟨chartAt Coordinates (e.symm y), chart_mem_atlas _ _⟩ (e.symm y) v⟩ :=
      Trivialization.mk_symm
        (trivializationAt Coordinates (TangentSpace (𝓡 4)) (e.symm y₀)) hy' v
    exact TotalSpace.mk_injective (e.symm y) hm
  change (trivializationAt Coordinates (TangentSpace (𝓡 4)) y₀).symm y v = _
  rw [h1, h2]
  exact coordChange_transport e hchartAt y₀ y v

private lemma trivializationAt_symm_fwd
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    (x₀ x : M) (v : Coordinates) (hx : x ∈ (chartAt Coordinates x₀).source) :
    tangentIdFwd e x ((trivializationAt Coordinates (TangentSpace (𝓡 4)) x₀).symm x v) =
      (trivializationAt Coordinates (TangentSpace (𝓡 4)) (e x₀)).symm (e x) v := by
  have hx' : e x ∈ (chartAt Coordinates (e x₀)).source := by
    rw [hchartAt (e x₀)]
    exact ⟨Set.mem_univ _, by simpa using hx⟩
  have h1 : (trivializationAt Coordinates (TangentSpace (𝓡 4)) x₀).symm x v =
      (tangentBundleCore (𝓡 4) M).coordChange
        ⟨chartAt Coordinates x₀, chart_mem_atlas _ _⟩
        ⟨chartAt Coordinates x, chart_mem_atlas _ _⟩ x v := by
    have hm : (⟨x, (trivializationAt Coordinates (TangentSpace (𝓡 4)) x₀).symm x v⟩ :
          TotalSpace Coordinates (TangentSpace (𝓡 4))) =
        ⟨x, (tangentBundleCore (𝓡 4) M).coordChange
          ⟨chartAt Coordinates x₀, chart_mem_atlas _ _⟩
          ⟨chartAt Coordinates x, chart_mem_atlas _ _⟩ x v⟩ :=
      Trivialization.mk_symm (trivializationAt Coordinates (TangentSpace (𝓡 4)) x₀) hx v
    exact TotalSpace.mk_injective x hm
  have h2 : (trivializationAt Coordinates (TangentSpace (𝓡 4)) (e x₀)).symm (e x) v =
      (tangentBundleCore (𝓡 4) M₀).coordChange
        ⟨chartAt Coordinates (e x₀), chart_mem_atlas _ _⟩
        ⟨chartAt Coordinates (e x), chart_mem_atlas _ _⟩ (e x) v := by
    have hm : (⟨e x, (trivializationAt Coordinates
          (TangentSpace (𝓡 4)) (e x₀)).symm (e x) v⟩ :
          TotalSpace Coordinates (TangentSpace (𝓡 4))) =
        ⟨e x, (tangentBundleCore (𝓡 4) M₀).coordChange
          ⟨chartAt Coordinates (e x₀), chart_mem_atlas _ _⟩
          ⟨chartAt Coordinates (e x), chart_mem_atlas _ _⟩ (e x) v⟩ :=
      Trivialization.mk_symm
        (trivializationAt Coordinates (TangentSpace (𝓡 4)) (e x₀)) hx' v
    exact TotalSpace.mk_injective (e x) hm
  have htriv : (tangentBundleCore (𝓡 4) M₀).coordChange
        ⟨chartAt Coordinates (e x₀), chart_mem_atlas _ _⟩
        ⟨chartAt Coordinates (e x), chart_mem_atlas _ _⟩ (e x) v =
      (tangentBundleCore (𝓡 4) M).coordChange
        ⟨chartAt Coordinates x₀, chart_mem_atlas _ _⟩
        ⟨chartAt Coordinates x, chart_mem_atlas _ _⟩ x v := by
    simpa [e.symm_apply_apply] using coordChange_transport e hchartAt (e x₀) (e x) v
  change (trivializationAt Coordinates (TangentSpace (𝓡 4)) x₀).symm x v = _
  rw [h1, h2, htriv]

private noncomputable def pushSmoothMetric
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀) (hes_sm : ContMDiff (𝓡 4) (𝓡 4) ∞ e.symm)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    (gm : SmoothMetric M) : SmoothMetric M₀ :=
  { inner := pushInner e gm
    symm := fun y v w => gm.symm (e.symm y) (tangentIdBack e y v) (tangentIdBack e y w)
    pos := fun y v hv => gm.pos (e.symm y) (tangentIdBack e y v) hv
    isVonNBounded := fun y => by
      let f : TangentSpace (𝓡 4) (e.symm y) →L[ℝ] TangentSpace (𝓡 4) y :=
        (tangentIdBack e y).symm.toContinuousLinearMap
      have hset : {v : TangentSpace (𝓡 4) y | pushInner e gm y v v < 1} =
          f '' {u : TangentSpace (𝓡 4) (e.symm y) | gm.inner (e.symm y) u u < 1} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hv
          exact ⟨tangentIdBack e y v, hv, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          exact hu
      rw [hset]
      exact (gm.isVonNBounded (e.symm y)).image f
    contMDiff := by
      intro y₀
      rw [contMDiffAt_section]
      have hgm := (contMDiffAt_section (e.symm y₀)).mp (gm.contMDiff (e.symm y₀))
      have hcomp := hgm.comp y₀ (hes_sm y₀)
      refine hcomp.congr_of_eventuallyEq ?_
      have hmem : y₀ ∈ (chartAt Coordinates y₀).source := mem_chart_source _ _
      have hopen : IsOpen (chartAt Coordinates y₀).source := (chartAt Coordinates y₀).open_source
      filter_upwards [hopen.mem_nhds hmem] with y hy
      have hy' : e.symm y ∈ (chartAt Coordinates (e.symm y₀)).source := by
        rw [hchartAt y₀] at hy
        exact hy.2
      ext v w
      simp only [Function.comp_apply, hom_trivializationAt_apply]
      rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _),
        inCoordinates_apply_eq₂ hy' hy' (Set.mem_univ _),
        Trivialization.coe_linearMapAt_of_mem _ (Set.mem_univ _),
        Trivialization.coe_linearMapAt_of_mem _ (Set.mem_univ _)]
      change gm.inner (e.symm y)
          (tangentIdBack e y ((trivializationAt Coordinates (TangentSpace (𝓡 4)) y₀).symm y v))
          (tangentIdBack e y ((trivializationAt Coordinates (TangentSpace (𝓡 4)) y₀).symm y w)) =
        gm.inner (e.symm y)
          ((trivializationAt Coordinates (TangentSpace (𝓡 4)) (e.symm y₀)).symm (e.symm y) v)
          ((trivializationAt Coordinates (TangentSpace (𝓡 4)) (e.symm y₀)).symm (e.symm y) w)
      rw [trivializationAt_symm_back e hchartAt y₀ y v hy,
        trivializationAt_symm_back e hchartAt y₀ y w hy] }

private noncomputable def pullSmoothMetric
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀) (he_sm : ContMDiff (𝓡 4) (𝓡 4) ∞ e)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    (gm₀ : SmoothMetric M₀) : SmoothMetric M :=
  { inner := pullInner e gm₀
    symm := fun x v w => gm₀.symm (e x) (tangentIdFwd e x v) (tangentIdFwd e x w)
    pos := fun x v hv => gm₀.pos (e x) (tangentIdFwd e x v) hv
    isVonNBounded := fun x => by
      let f : TangentSpace (𝓡 4) (e x) →L[ℝ] TangentSpace (𝓡 4) x :=
        (tangentIdFwd e x).symm.toContinuousLinearMap
      have hset : {v : TangentSpace (𝓡 4) x | pullInner e gm₀ x v v < 1} =
          f '' {u : TangentSpace (𝓡 4) (e x) | gm₀.inner (e x) u u < 1} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hv
          exact ⟨tangentIdFwd e x v, hv, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          exact hu
      rw [hset]
      exact (gm₀.isVonNBounded (e x)).image f
    contMDiff := by
      intro x₀
      rw [contMDiffAt_section]
      have hgm := (contMDiffAt_section (e x₀)).mp (gm₀.contMDiff (e x₀))
      have hcomp := hgm.comp x₀ (he_sm x₀)
      refine hcomp.congr_of_eventuallyEq ?_
      have hmem : x₀ ∈ (chartAt Coordinates x₀).source := mem_chart_source _ _
      have hopen : IsOpen (chartAt Coordinates x₀).source := (chartAt Coordinates x₀).open_source
      filter_upwards [hopen.mem_nhds hmem] with x hx
      have hx' : e x ∈ (chartAt Coordinates (e x₀)).source := by
        rw [hchartAt (e x₀)]
        exact ⟨Set.mem_univ _, by simpa using hx⟩
      ext v w
      simp only [Function.comp_apply, hom_trivializationAt_apply]
      rw [inCoordinates_apply_eq₂ hx hx (Set.mem_univ _),
        inCoordinates_apply_eq₂ hx' hx' (Set.mem_univ _),
        Trivialization.coe_linearMapAt_of_mem _ (Set.mem_univ _),
        Trivialization.coe_linearMapAt_of_mem _ (Set.mem_univ _)]
      change gm₀.inner (e x)
          (tangentIdFwd e x ((trivializationAt Coordinates (TangentSpace (𝓡 4)) x₀).symm x v))
          (tangentIdFwd e x ((trivializationAt Coordinates (TangentSpace (𝓡 4)) x₀).symm x w)) =
        gm₀.inner (e x)
          ((trivializationAt Coordinates (TangentSpace (𝓡 4)) (e x₀)).symm (e x) v)
          ((trivializationAt Coordinates (TangentSpace (𝓡 4)) (e x₀)).symm (e x) w)
      rw [trivializationAt_symm_fwd e hchartAt x₀ x v hx,
        trivializationAt_symm_fwd e hchartAt x₀ x w hx] }

private lemma pushSmoothMetric_pull
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀) (he_sm : ContMDiff (𝓡 4) (𝓡 4) ∞ e) (hes_sm : ContMDiff (𝓡 4) (𝓡 4) ∞ e.symm)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    (gm₀ : SmoothMetric M₀) :
    pushSmoothMetric e hes_sm hchartAt (pullSmoothMetric e he_sm hchartAt gm₀) = gm₀ := by
  cases gm₀ with
  | mk inn sy po bv cm =>
    dsimp only [pushSmoothMetric, pullSmoothMetric]
    congr 1
    funext y
    ext (v : Coordinates) (w : Coordinates)
    change inn (e (e.symm y)) v w = inn y v w
    rw [e.apply_symm_apply y]

private lemma hasMFDerivAt_transport
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    (x : M) :
    HasMFDerivAt (𝓡 4) (𝓡 4) e x (tangentIdFwd e x : _ →L[ℝ] _) := by
  refine ⟨e.continuous.continuousAt, ?_⟩
  have hmem := (extChartAt (𝓡 4) x).map_source (mem_extChartAt_source _)
  have hopen : IsOpen (extChartAt (𝓡 4) x).target := isOpen_extChartAt_target _
  have hfid : HasFDerivWithinAt (id : Coordinates → Coordinates)
      (ContinuousLinearMap.id ℝ Coordinates) (range (𝓡 4)) (extChartAt (𝓡 4) x x) :=
    hasFDerivWithinAt_id _ _
  have hext : ∀ u' : M, extChartAt (𝓡 4) (e x) (e u') = extChartAt (𝓡 4) x u' := fun u' => by
    change (chartAt Coordinates (e x)) (e u') = (chartAt Coordinates x) u'
    rw [hchartAt (e x)]
    change (chartAt Coordinates (e.symm (e x))) (e.symm (e u')) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  refine hfid.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with w hw
    simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
    rw [hext]
    exact (extChartAt (𝓡 4) x).right_inv hw
  · simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
    rw [hext]
    exact (extChartAt (𝓡 4) x).right_inv hmem

private lemma chartMetric_pushSmoothMetric
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀) (hes_sm : ContMDiff (𝓡 4) (𝓡 4) ∞ e.symm)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    (gm : SmoothMetric M) (q : M) :
    chartMetric (pushSmoothMetric e hes_sm hchartAt gm) (e q) = chartMetric gm q := by
  ext z i j
  have hinv : (chartAt Coordinates (e q)).symm = e ∘ (chartAt Coordinates q).symm := by
    funext w
    rw [hchartAt (e q)]
    change e ((chartAt Coordinates (e.symm (e q))).symm w) = e ((chartAt Coordinates q).symm w)
    rw [e.symm_apply_apply]
  have hD : ∀ u : Coordinates,
      mfderiv (𝓡 4) (𝓡 4) (chartAt Coordinates (e q)).symm z u =
        tangentIdFwd e ((chartAt Coordinates q).symm z)
          (mfderiv (𝓡 4) (𝓡 4) (chartAt Coordinates q).symm z u) := by
    intro u
    rw [hinv]
    have hhas_e := hasMFDerivAt_transport e hchartAt ((chartAt Coordinates q).symm z)
    by_cases hmd_inv : MDifferentiableAt (𝓡 4) (𝓡 4) (chartAt Coordinates q).symm z
    · rw [mfderiv_comp z hhas_e.mdifferentiableAt hmd_inv, hhas_e.mfderiv]
      rfl
    · have hnot : ¬ MDifferentiableAt (𝓡 4) (𝓡 4) (e ∘ (chartAt Coordinates q).symm) z := by
        intro hcomp
        have hmd_es : MDifferentiableAt (𝓡 4) (𝓡 4) e.symm
            (e ((chartAt Coordinates q).symm z)) := (hes_sm _).mdifferentiableAt (by simp)
        have hback : MDifferentiableAt (𝓡 4) (𝓡 4)
            (e.symm ∘ (e ∘ (chartAt Coordinates q).symm)) z := hmd_es.comp z hcomp
        have hfn : e.symm ∘ (e ∘ (chartAt Coordinates q).symm) =
            (chartAt Coordinates q).symm := by
          funext w
          simp
        rw [hfn] at hback
        exact hmd_inv hback
      rw [mfderiv_zero_of_not_mdifferentiableAt hmd_inv,
        mfderiv_zero_of_not_mdifferentiableAt hnot]
      rfl
  have hinv_z : (chartAt Coordinates (e q)).symm z = e ((chartAt Coordinates q).symm z) :=
    congrFun hinv z
  have hpush_at_e : ∀ (x : M) (u v : Coordinates), pushInner e gm (e x) u v = gm.inner x u v := by
    intro x u v
    change gm.inner (e.symm (e x)) u v = gm.inner x u v
    rw [e.symm_apply_apply x]
  simp only [chartMetric, hD, pushSmoothMetric]
  change pushInner e gm ((chartAt Coordinates (e q)).symm z)
      ((mfderiv (𝓡 4) (𝓡 4) (chartAt Coordinates q).symm z) (EuclideanSpace.single i 1))
      ((mfderiv (𝓡 4) (𝓡 4) (chartAt Coordinates q).symm z) (EuclideanSpace.single j 1)) = _
  rw [hinv_z]
  exact hpush_at_e ((chartAt Coordinates q).symm z) _ _

private lemma chartPiece_transport
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀]
    (e : M ≃ₜ M₀)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    {n : ℕ} (p : Fin n → M) (hcov : (⋃ i : Fin n, (chartAt Coordinates (p i)).source) = Set.univ) :
    ((⋃ i : Fin n, (chartAt Coordinates (e (p i))).source) = Set.univ) ∧
      ∀ i : Fin n,
        (chartAt Coordinates (e (p i))) '' chartPiece (fun j => e (p j)) i =
          (chartAt Coordinates (p i)) '' chartPiece p i := by
  have hsrc_iff : ∀ (i : Fin n) (y : M₀),
      y ∈ (chartAt Coordinates (e (p i))).source ↔
        e.symm y ∈ (chartAt Coordinates (p i)).source := by
    intro i y
    rw [hchartAt (e (p i))]
    change (y ∈ Set.univ ∧ e.symm y ∈ (chartAt Coordinates (e.symm (e (p i)))).source) ↔
      e.symm y ∈ (chartAt Coordinates (p i)).source
    simp
  refine ⟨?_, fun i => ?_⟩
  · ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : e.symm y ∈ (⋃ i : Fin n, (chartAt Coordinates (p i)).source) := by
      rw [hcov]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, (hsrc_iff i y).mpr hi⟩
  · ext z
    simp only [Set.mem_image, chartPiece, Set.mem_sdiff, Set.mem_iUnion]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨e.symm y, ⟨(hsrc_iff i y).mp hy1, ?_⟩, ?_⟩
      · intro hex
        apply hy2
        obtain ⟨j, hj, hmem⟩ := hex
        exact ⟨j, hj, (hsrc_iff j y).mpr hmem⟩
      · rw [hchartAt (e (p i))]
        change (chartAt Coordinates (p i)) (e.symm y) =
          (chartAt Coordinates (e.symm (e (p i)))) (e.symm y)
        simp
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨e x, ⟨(hsrc_iff i (e x)).mpr (by simpa using hx1), ?_⟩, ?_⟩
      · intro hex
        apply hx2
        obtain ⟨j, hj, hmem⟩ := hex
        have hmem' := (hsrc_iff j (e x)).mp hmem
        simp only [e.symm_apply_apply] at hmem'
        exact ⟨j, hj, hmem'⟩
      · rw [hchartAt (e (p i))]
        change (chartAt Coordinates (e.symm (e (p i)))) (e.symm (e x)) =
          (chartAt Coordinates (p i)) x
        simp

private lemma minVol_transport
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀) (he_sm : ContMDiff (𝓡 4) (𝓡 4) ∞ e) (hes_sm : ContMDiff (𝓡 4) (𝓡 4) ∞ e.symm)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    {n : ℕ} (p : Fin n → M)
    (hpiece : ∀ i : Fin n,
      (chartAt Coordinates (e (p i))) '' chartPiece (fun j => e (p j)) i =
        (chartAt Coordinates (p i)) '' chartPiece p i) :
    minVol (fun i => e (p i)) = minVol p := by
  have hint : ∀ gm : SmoothMetric M,
      integrateMetric (fun i => e (p i)) (pushSmoothMetric e hes_sm hchartAt gm) (fun _ _ => 1) =
        integrateMetric p gm (fun _ _ => 1) := by
    intro gm
    unfold integrateMetric
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpiece i, chartMetric_pushSmoothMetric e hes_sm hchartAt gm (p i)]
  unfold minVol
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨gm₀, hsec₀, rfl⟩
    refine ⟨pullSmoothMetric e he_sm hchartAt gm₀, ?_, ?_⟩
    · intro x
      dsimp only
      intro v₁ w₁
      have hch : chartMetric (pullSmoothMetric e he_sm hchartAt gm₀) x = chartMetric gm₀ (e x) := by
        rw [← chartMetric_pushSmoothMetric e hes_sm hchartAt
            (pullSmoothMetric e he_sm hchartAt gm₀) x,
          pushSmoothMetric_pull e he_sm hes_sm hchartAt gm₀]
      have hz : chartAt Coordinates x x = chartAt Coordinates (e x) (e x) := by
        rw [hchartAt (e x)]
        change chartAt Coordinates x x = chartAt Coordinates (e.symm (e x)) (e.symm (e x))
        rw [e.symm_apply_apply]
      rw [hch, hz]
      exact hsec₀ (e x) v₁ w₁
    · rw [← hint (pullSmoothMetric e he_sm hchartAt gm₀),
        pushSmoothMetric_pull e he_sm hes_sm hchartAt gm₀]
  · rintro ⟨gm, hsec, rfl⟩
    refine ⟨pushSmoothMetric e hes_sm hchartAt gm, ?_, (hint gm).symm⟩
    intro y
    dsimp only
    intro v₁ w₁
    have hch : chartMetric (pushSmoothMetric e hes_sm hchartAt gm) y =
        chartMetric gm (e.symm y) := by
      have h := chartMetric_pushSmoothMetric e hes_sm hchartAt gm (e.symm y)
      rw [e.apply_symm_apply] at h
      exact h
    have hz : chartAt Coordinates y y = chartAt Coordinates (e.symm y) (e.symm y) := by
      rw [hchartAt y]
      rfl
    rw [hch, hz]
    exact hsec (e.symm y) v₁ w₁

private lemma transport_einstein_bounds
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [SecondCountableTopology M₀]
    [CompactSpace M₀] [ChartedSpace Coordinates M₀] [IsManifold (𝓡 4) ∞ M₀]
    (e : M ≃ₜ M₀)
    (he_sm : ContMDiff (𝓡 4) (𝓡 4) ∞ e)
    (hes_sm : ContMDiff (𝓡 4) (𝓡 4) ∞ e.symm)
    (hchartAt : ∀ y : M₀, chartAt Coordinates y =
      e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y)))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hlo : ∀ (g₀ : SmoothMetric M₀), IsEinstein g₀ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (p₀ : Fin n → M₀), (⋃ i : Fin n, (chartAt Coordinates (p₀ i)).source) = Set.univ →
        0 ≤ eulerCharacteristic p₀ g₀ → 0 ≤ minVol p₀ →
        C₁⁻¹ * eulerCharacteristic p₀ g₀ ≤ minVol p₀)
    (hhi : ∀ (g₀ : SmoothMetric M₀), IsEinstein g₀ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (p₀ : Fin n → M₀), (⋃ i : Fin n, (chartAt Coordinates (p₀ i)).source) = Set.univ →
        0 ≤ eulerCharacteristic p₀ g₀ → 0 ≤ minVol p₀ →
        minVol p₀ ≤ C₂ * eulerCharacteristic p₀ g₀)
    (g : SmoothMetric M) (hEin : IsEinstein g) (n : ℕ) (hn1 : 1 ≤ n)
    (p : Fin n → M) (hcov : (⋃ i : Fin n, (chartAt Coordinates (p i)).source) = Set.univ) :
    (max C₁ C₂)⁻¹ * eulerCharacteristic p g ≤ minVol p ∧
      minVol p ≤ max C₁ C₂ * eulerCharacteristic p g := by
  let g₀ : SmoothMetric M₀ := pushSmoothMetric e hes_sm hchartAt g
  let p₀ : Fin n → M₀ := fun i => e (p i)
  obtain ⟨hcov₀, hpiece⟩ := chartPiece_transport e hchartAt p hcov
  have hEin₀ : IsEinstein g₀ := by
    obtain ⟨c, hc⟩ := hEin
    refine ⟨c, fun y => ?_⟩
    have hch : chartMetric g₀ y = chartMetric g (e.symm y) := by
      have h := chartMetric_pushSmoothMetric e hes_sm hchartAt g (e.symm y)
      rw [e.apply_symm_apply] at h
      exact h
    have hz : chartAt Coordinates y y = chartAt Coordinates (e.symm y) (e.symm y) := by
      rw [hchartAt y]
      rfl
    rw [hch, hz]
    exact hc (e.symm y)
  have hchi_eq : eulerCharacteristic p₀ g₀ = eulerCharacteristic p g := by
    unfold eulerCharacteristic integrateMetric
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpiece i, chartMetric_pushSmoothMetric e hes_sm hchartAt g (p i)]
  have hmv_eq : minVol p₀ = minVol p := minVol_transport e he_sm hes_sm hchartAt p hpiece
  have hchi0_nn : 0 ≤ eulerCharacteristic p₀ g₀ := eulerCharacteristic_nonneg p₀ g₀
  have hmv0_nn : 0 ≤ minVol p₀ := minVol_nonneg p₀
  have hlo₀ : C₁⁻¹ * eulerCharacteristic p₀ g₀ ≤ minVol p₀ :=
    hlo g₀ hEin₀ n hn1 p₀ hcov₀ hchi0_nn hmv0_nn
  have hhi₀ : minVol p₀ ≤ C₂ * eulerCharacteristic p₀ g₀ :=
    hhi g₀ hEin₀ n hn1 p₀ hcov₀ hchi0_nn hmv0_nn
  rw [← hchi_eq, ← hmv_eq]
  constructor
  · have hinv_le : (max C₁ C₂)⁻¹ ≤ C₁⁻¹ := inv_anti₀ hC₁ (le_max_left C₁ C₂)
    exact le_trans (mul_le_mul_of_nonneg_right hinv_le hchi0_nn) hlo₀
  · exact le_trans hhi₀ (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hchi0_nn)

end

theorem main : H1 → H2 → (
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric M) (_ : IsEinstein g) (n : ℕ) (p : Fin n → M)
    (_ : (⋃ i : Fin n, (chartAt Coordinates (p i)).source) = Set.univ),
    C⁻¹ * eulerCharacteristic p g ≤ minVol p ∧
    minVol p ≤ C * eulerCharacteristic p g) := by
  rintro ⟨C₁, hC₁, hlower⟩ ⟨C₂, hC₂, hupper⟩
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro M _ _ _ _ _ _ g hEin n p hcov
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨hchi0, hmv0⟩ := zero_cover_eq_zero g p hcov
    rw [hchi0, hmv0, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hsmall : Small.{0} M := small_of_secondCountable_t2
  let M₀ : Type := Shrink.{0} M
  let eqM : M ≃ M₀ := equivShrink M
  let instTopM₀ : TopologicalSpace M₀ := TopologicalSpace.induced eqM.symm inferInstance
  let e : M ≃ₜ M₀ :=
    { toEquiv := eqM
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have instT2M₀ : T2Space M₀ := T2Space.of_injective_continuous e.symm.injective e.symm.continuous
  have instSCM₀ : SecondCountableTopology M₀ := e.symm.isInducing.secondCountableTopology
  have instCompM₀ : CompactSpace M₀ := Homeomorph.compactSpace e
  let instChM₀ : ChartedSpace Coordinates M₀ :=
    { atlas := (fun ψ : OpenPartialHomeomorph M Coordinates =>
        e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas Coordinates M
      chartAt := fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt Coordinates (e.symm y))
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y => ⟨chartAt Coordinates (e.symm y), chart_mem_atlas _ _, rfl⟩ }
  obtain ⟨hman₀, he_sm, hes_sm⟩ := contMDiff_of_induced_chart eqM
  have instManM₀ : IsManifold (𝓡 4) ∞ M₀ := hman₀
  exact @transport_einstein_bounds M _ _ _ _ _ _ M₀ instTopM₀ instT2M₀ instSCM₀ instCompM₀
    instChM₀ instManM₀ e he_sm hes_sm (fun _ => rfl) C₁ C₂ hC₁
    (@hlower M₀ instTopM₀ instT2M₀ instSCM₀ instCompM₀ instChM₀ instManM₀)
    (@hupper M₀ instTopM₀ instT2M₀ instSCM₀ instCompM₀ instChM₀ instManM₀)
    g hEin n hn1 p hcov

end OMA.R_arxiv_2103_05659_R1
