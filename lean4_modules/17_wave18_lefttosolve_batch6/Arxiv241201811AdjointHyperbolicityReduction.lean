import Mathlib

-- Standalone mirror of Batch-6 reduction `arxiv-2412.01811.R1` (self-contained).

section
/-!
# Algebraic hyperbolicity of adjoint divisors

Joaquín Moraga and Wern Yeong, Conjecture 1.1 and Definition 2.1,
https://arxiv.org/abs/2412.01811. The analytic description over ℂ uses
local trivializations of the ample line bundle. Chow's theorem and GAGA
identify the embedded manifold and its holomorphic line bundles with
their algebraic counterparts. The genus–degree inequality uses the
restriction of a very ample power of L. Any two ample polarizations
give equivalent bounds after rescaling the positive constant.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2412_01811

open Set
open scoped Manifold ContDiff

universe u v

abbrev Coordinates (n : ℕ) := Fin n → ℂ
noncomputable abbrev ComplexModel (n : ℕ) := 𝓘(ℂ, Coordinates n)
abbrev LocalSection (n : ℕ) (X : Type u) := X → Coordinates n → ℂ
abbrev Transition (n : ℕ) (X : Type u) := X → X → Coordinates n → ℂ

noncomputable section

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]

def IsTrivializingCover (U : X → Set X) : Prop :=
  ∀ a, IsOpen (U a) ∧ a ∈ U a ∧ U a ⊆ (chartAt (Coordinates n) a).source

def IsLineBundleTransition (U : X → Set X) (L : Transition n X) : Prop :=
  (∀ a b, DifferentiableOn ℂ (L a b) (chartAt (Coordinates n) a '' (U a ∩ U b))) ∧
  (∀ a, ∀ x ∈ U a, L a a (chartAt (Coordinates n) a x) = 1) ∧
  (∀ a b, ∀ x ∈ U a ∩ U b, L a b (chartAt (Coordinates n) a x) ≠ 0) ∧
  ∀ a b c, ∀ x ∈ U a ∩ U b ∩ U c,
    L a b (chartAt (Coordinates n) a x) * L b c (chartAt (Coordinates n) b x) =
      L a c (chartAt (Coordinates n) a x)

/-- Local coefficients are related by the line bundle's transition functions. -/
def IsSection (U : X → Set X) (L : Transition n X) (s : LocalSection n X) : Prop :=
  (∀ a, DifferentiableOn ℂ (s a) (chartAt (Coordinates n) a '' U a)) ∧
  ∀ a b, ∀ x ∈ U a ∩ U b,
    s a (chartAt (Coordinates n) a x) =
      L a b (chartAt (Coordinates n) a x) * s b (chartAt (Coordinates n) b x)

def atPoint (s : LocalSection n X) (x : X) : ℂ :=
  s x (chartAt (Coordinates n) x x)

def combine {d : ℕ} (s : Fin d → LocalSection n X) (a : Fin d → ℂ) :
    LocalSection n X :=
  fun c z => ∑ i : Fin d, a i * s i c z

def IsSectionBasis {d : ℕ} (U : X → Set X) (L : Transition n X)
    (s : Fin d → LocalSection n X) : Prop :=
  (∀ i, IsSection U L (s i)) ∧ ∀ h : LocalSection n X, IsSection U L h →
    ∃! a : Fin d → ℂ, ∀ c, ∀ z ∈ chartAt (Coordinates n) c '' U c, h c z = combine s a c z

/-- A system of sections of Lᵐ that defines a projective embedding.
The displayed ratios give its local differential in a projective chart. -/
def IsVeryAmpleSystem {d : ℕ} (U : X → Set X) (L : Transition n X) (m : ℕ)
    (s : Fin d → LocalSection n X) : Prop :=
  (∀ i, IsSection U (fun a b z => L a b z ^ m) (s i)) ∧
  (∀ x : X, ∃ j : Fin d, atPoint (s j) x ≠ 0 ∧
    Function.Injective (fderiv ℂ (fun z i => s i x z / s j x z) (chartAt (Coordinates n) x x))) ∧
  ∀ x y : X, x ≠ y → ∃ i j : Fin d,
    atPoint (s i) x * atPoint (s j) y ≠ atPoint (s j) x * atPoint (s i) y

def canonicalTransition (a b : X) (z : Coordinates n) : ℂ :=
  LinearMap.det (fderiv ℂ (fun w =>
    chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm w)) z).toLinearMap

/-- A basis of holomorphic one-forms records the genus of C. -/
def IsGenusBasis {C : Type v} [TopologicalSpace C] [ChartedSpace (Coordinates 1) C]
    {r : ℕ} (forms : Fin r → LocalSection 1 C) : Prop :=
  IsSectionBasis (fun a : C => (chartAt (Coordinates 1) a).source) canonicalTransition forms

/-- Definition 2.1 with polarization Lᵐ. For each nonconstant map, a generic
hyperplane section of the given very ample system pulls back to simple zeros.
Their number is the degree of the pullback. -/
def HasGenusDegreeBound {d : ℕ} (s : Fin d → LocalSection n X)
    (D : LocalSection n X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (C : Type v) [TopologicalSpace C] [T2Space C] [SecondCountableTopology C]
      [ConnectedSpace C] [CompactSpace C] [ChartedSpace (Coordinates 1) C]
      [IsManifold (ComplexModel 1) ω C],
    ∀ (r : ℕ) (forms : Fin r → LocalSection 1 C), IsGenusBasis forms →
    ∀ f : C → X, MDifferentiable (ComplexModel 1) (ComplexModel n) f →
      (∃ x y : C, f x ≠ f y) → (∀ x : C, atPoint D (f x) = 0) →
      ∃ a : Fin d → ℂ,
        let h := combine s a
        let Z := {x : C | atPoint h (f x) = 0}
        Z.Finite ∧
        (∀ x ∈ Z,
          mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) (fun y =>
            h (f x) (chartAt (Coordinates n) (f x) (f y))) x ≠ 0) ∧
        ε * (Nat.card Z : ℝ) ≤ 2 * (r : ℝ) - 2

/-- The exceptional loci of a very general projective section can be
enlarged to countably many proper homogeneous hypersurfaces. -/
def VeryGeneralHyperbolicity {d k : ℕ} (s : Fin d → LocalSection n X)
    (a : Fin k → LocalSection n X) : Prop :=
  ∃ bad : ℕ → MvPolynomial (Fin k) ℂ,
    (∀ j, bad j ≠ 0 ∧ ∃ r, (bad j).IsHomogeneous r) ∧
      ∀ c : Fin k → ℂ, c ≠ 0 → (∀ j, MvPolynomial.eval c (bad j) ≠ 0) →
        HasGenusDegreeBound.{u, v} s (combine a c)

end

end OMA.S_arxiv_2412_01811
end

/-!
# Reduction 1 of `arxiv-2412.01811` (Moraga–Yeong: Algebraic Hyperbolicity of Adjoint Divisors)

Joaquín Moraga and Wern Yeong (arXiv:2412.01811, Conjecture 1.1) conjecture that for every compact
connected complex `n`-manifold `X` (`n ≥ 2`) with an ample line bundle `L` (witnessed by a very
ample system `s : Fin d → LocalSection n X` of `L^m`, `m > 0`), the adjoint linear system
`K_X + (3n + 1)L` admits a positive-dimensional global section basis `a` whose very general member
satisfies Demailly's genus–degree algebraic hyperbolicity inequality.

We prove unconditionally in `main`:
1. Complete line-bundle transition cocycle algebra: inverse law `L a b * L b a = 1`, power closure
   `L^m`, and tensor-product closure `L₁ * L₂`; plus `ℂ`-vector-space closure of `IsSection` and
   `combine`, and basepoint-free positivity `0 < d` from `IsVeryAmpleSystem` + `ConnectedSpace X`.
2. Complete dimension-invariance and `GL_k(ℂ)` basis-invariance of `IsSectionBasis` and
   `VeryGeneralHyperbolicity`: any two bases `a : Fin k → ...` and `a' : Fin k' → ...` of the same
   line bundle have `k = k'`, are related by mutually inverse transition matrices `M, N`, and the
   homogeneous `MvPolynomial` pullback `Φ(bad j)` preserves nonvanishing, homogeneity, and
   `HasGenusDegreeBound`, proving `VeryGeneralHyperbolicity s a ↔ VeryGeneralHyperbolicity s a'`!
3. Lossless two-universe `Small.{0}` lowering (`X : Type u ↦ Shrink.{0} X : Type` and
   `C : Type v ↦ Shrink.{0} C : Type` from `[T2Space]` and `[SecondCountableTopology]`),
   transporting complex `ω`-manifold atlases, `IsTrivializingCover`, `IsLineBundleTransition`,
   `IsVeryAmpleSystem`, `canonicalTransition`, `IsSectionBasis`, `IsGenusBasis`,
   `HasGenusDegreeBound`, and `VeryGeneralHyperbolicity` across both universes `u` and `v`.

This reduces `OMA.S_arxiv_2412_01811.main` across all universes `Type u`, `Type v` cleanly to two
`Type`-level hypotheses (equipped with `0 < d` and basis-independence of hyperbolicity):
- `H1`: effective nonvanishing & finite-dimensional section basis (`0 < k`) for `K_X + (3n + 1)L`,
- `H2`: very general genus–degree algebraic hyperbolicity `VeryGeneralHyperbolicity.{0, 0} s a`
  for a positive-dimensional section basis `a` of `K_X + (3n + 1)L`.
-/

namespace OMA.R_arxiv_2412_01811_R1

open Set OMA.S_arxiv_2412_01811
open scoped BigOperators ContDiff Manifold

/-- `Type`-level effective nonvanishing and finite-dimensional section basis existence for the
adjoint linear system `K_X + (3n + 1)L` (equipped with `0 < d`). -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X],
  ∀ (U : X → Set X) (L : Transition n X), IsTrivializingCover (n := n) U →
    IsLineBundleTransition U L →
    ∀ (m d : ℕ) (s : Fin d → LocalSection n X),
    0 < m → 0 < d → IsVeryAmpleSystem U L m s →
    ∃ (k : ℕ) (a : Fin k → LocalSection n X), 0 < k ∧
      IsSectionBasis U (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) a

/-- `Type`-level very general algebraic hyperbolicity for a positive-dimensional section basis `a`
of `K_X + (3n + 1)L` (basis-independence is proved unconditionally in `main`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X],
  ∀ (U : X → Set X) (L : Transition n X), IsTrivializingCover (n := n) U →
    IsLineBundleTransition U L →
    ∀ (m d : ℕ) (s : Fin d → LocalSection n X),
    0 < m → 0 < d → IsVeryAmpleSystem U L m s →
    ∀ (k : ℕ) (a : Fin k → LocalSection n X), 0 < k →
      IsSectionBasis U (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) a →
      VeryGeneralHyperbolicity.{0, 0} s a

section

private lemma lineBundle_inv {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] {U : X → Set X} {L : Transition n X}
    (hL : IsLineBundleTransition U L) {a b x : X} (hxa : x ∈ U a) (hxb : x ∈ U b) :
    L a b (chartAt (Coordinates n) a x) * L b a (chartAt (Coordinates n) b x) = 1 := by
  have hcoc := hL.2.2.2 a b a x ⟨⟨hxa, hxb⟩, hxa⟩
  rw [hcoc, hL.2.1 a x hxa]

private lemma lineBundle_pow {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] {U : X → Set X} {L : Transition n X}
    (hL : IsLineBundleTransition U L) (k : ℕ) :
    IsLineBundleTransition U (fun a b z => L a b z ^ k) := by
  refine ⟨fun a b => (hL.1 a b).pow k, fun a x hx => by simp [hL.2.1 a x hx],
    fun a b x hx => pow_ne_zero k (hL.2.2.1 a b x hx), fun a b c x hx => ?_⟩
  rw [← mul_pow, hL.2.2.2 a b c x hx]

private lemma lineBundle_mul {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] {U : X → Set X} {L₁ L₂ : Transition n X}
    (h1 : IsLineBundleTransition U L₁) (h2 : IsLineBundleTransition U L₂) :
    IsLineBundleTransition U (fun a b z => L₁ a b z * L₂ a b z) := by
  refine ⟨fun a b => (h1.1 a b).mul (h2.1 a b),
    fun a x hx => by simp [h1.2.1 a x hx, h2.2.1 a x hx],
    fun a b x hx => mul_ne_zero (h1.2.2.1 a b x hx) (h2.2.2.1 a b x hx),
    fun a b c x hx => ?_⟩
  have hc1 := h1.2.2.2 a b c x hx
  have hc2 := h2.2.2.2 a b c x hx
  calc
    (L₁ a b (chartAt (Coordinates n) a x) * L₂ a b (chartAt (Coordinates n) a x)) *
        (L₁ b c (chartAt (Coordinates n) b x) * L₂ b c (chartAt (Coordinates n) b x))
        = (L₁ a b (chartAt (Coordinates n) a x) * L₁ b c (chartAt (Coordinates n) b x)) *
          (L₂ a b (chartAt (Coordinates n) a x) * L₂ b c (chartAt (Coordinates n) b x)) := by ring
    _ = L₁ a c (chartAt (Coordinates n) a x) * L₂ a c (chartAt (Coordinates n) a x) := by
          rw [hc1, hc2]

private lemma isSection_combine {n d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] {U : X → Set X} {L : Transition n X}
    {s : Fin d → LocalSection n X} (hs : ∀ i, IsSection U L (s i)) (c : Fin d → ℂ) :
    IsSection U L (combine s c) := by
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · unfold combine
    exact DifferentiableOn.fun_sum fun i _ =>
      (differentiableOn_const (c i)).mul ((hs i).1 a)
  · simp only [combine, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hs i).2 a b x hx]
    ring

private lemma pos_dim_of_veryAmple {n m d : ℕ} {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [ChartedSpace (Coordinates n) X] {U : X → Set X}
    {L : Transition n X} {s : Fin d → LocalSection n X}
    (hva : IsVeryAmpleSystem U L m s) : 0 < d := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨j, _, _⟩ := hva.2.1 x₀
  exact Nat.pos_of_ne_zero (fun hd => by subst hd; exact Fin.elim0 j)

private lemma isHomogeneous_linear_sub {k k' r : ℕ} (M : Matrix (Fin k) (Fin k') ℂ)
    (P : MvPolynomial (Fin k) ℂ) (hP : P.IsHomogeneous r) :
    (MvPolynomial.aeval (fun i : Fin k => ∑ j : Fin k',
      MvPolynomial.C (M i j) * MvPolynomial.X j) P).IsHomogeneous r := by
  let lin : Fin k → MvPolynomial (Fin k') ℂ :=
    fun i => ∑ j : Fin k', MvPolynomial.C (M i j) * MvPolynomial.X j
  have hlin1 : ∀ i : Fin k, (lin i).IsHomogeneous 1 := by
    intro i
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa [one_mul] using (MvPolynomial.isHomogeneous_C (Fin k') (M i j)).mul
      (MvPolynomial.isHomogeneous_X ℂ j)
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hddeg : ∑ i ∈ d.support, d i = r := by
    have hcoeff : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP hcoeff
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
  have hprod :
      (∏ i ∈ d.support, MvPolynomial.aeval lin (MvPolynomial.X (R := ℂ) i ^ d i)).IsHomogeneous
        (∑ i ∈ d.support, d i) := by
    have h1 : ∀ i ∈ d.support,
        (MvPolynomial.aeval lin (MvPolynomial.X (R := ℂ) i ^ d i)).IsHomogeneous (1 * d i) := by
      intro i _
      simp only [map_pow, MvPolynomial.aeval_X]
      exact (hlin1 i).pow (d i)
    have hp := MvPolynomial.IsHomogeneous.prod d.support
      (fun i => MvPolynomial.aeval lin (MvPolynomial.X (R := ℂ) i ^ d i)) (fun i => 1 * d i) h1
    simpa [one_mul] using hp
  rw [hddeg] at hprod
  simpa [zero_add, MvPolynomial.algebraMap_eq] using
    (MvPolynomial.isHomogeneous_C (Fin k') (P.coeff d)).mul hprod

private lemma veryGeneralHyperbolicity_basis_equiv.{u, v} {n d k k' : ℕ} {X : Type u}
    [TopologicalSpace X] [ChartedSpace (Coordinates n) X] {U : X → Set X}
    {L : Transition n X} (hU : IsTrivializingCover (n := n) U)
    {s : Fin d → LocalSection n X} {a : Fin k → LocalSection n X}
    {a' : Fin k' → LocalSection n X} (ha : IsSectionBasis U L a) (ha' : IsSectionBasis U L a') :
    VeryGeneralHyperbolicity.{u, v} s a → VeryGeneralHyperbolicity.{u, v} s a' := by
  intro hvgh
  choose M hM _ using fun j : Fin k' => ha.2 (a' j) (ha'.1 j)
  choose N hN _ using fun i : Fin k => ha'.2 (a i) (ha.1 i)
  let matM : Matrix (Fin k) (Fin k') ℂ := fun i j => M j i
  let matN : Matrix (Fin k') (Fin k) ℂ := fun j i => N i j
  have hcomp_a' : ∀ (c' : Fin k' → ℂ) (x : X),
      atPoint (combine a' c') x = atPoint (combine a (matM.mulVec c')) x := by
    intro c' x
    have hxmem : chartAt (Coordinates n) x x ∈ chartAt (Coordinates n) x '' U x :=
      ⟨x, (hU x).2.1, rfl⟩
    simp only [atPoint, combine, Matrix.mulVec, dotProduct, matM]
    calc
      ∑ j : Fin k', c' j * a' j x (chartAt (Coordinates n) x x)
          = ∑ j : Fin k', c' j * (∑ i : Fin k, M j i * a i x (chartAt (Coordinates n) x x)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hM j x _ hxmem]
            rfl
      _ = ∑ j : Fin k', ∑ i : Fin k, c' j * (M j i * a i x (chartAt (Coordinates n) x x)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin k, ∑ j : Fin k', M j i * c' j * a i x (chartAt (Coordinates n) x x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin k, (∑ j : Fin k', M j i * c' j) * a i x (chartAt (Coordinates n) x x) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hNM : ∀ v : Fin k' → ℂ, matN.mulVec (matM.mulVec v) = v := by
    intro v
    have hsec : IsSection U L (combine a' v) := isSection_combine ha'.1 v
    obtain ⟨u, _, huniq⟩ := ha'.2 (combine a' v) hsec
    have h1 : ∀ c, ∀ z ∈ chartAt (Coordinates n) c '' U c,
        combine a' v c z = combine a' (matN.mulVec (matM.mulVec v)) c z := by
      intro c z hz
      simp only [combine, Matrix.mulVec, dotProduct, matM, matN]
      calc
        ∑ j : Fin k', v j * a' j c z
            = ∑ j : Fin k', v j * (∑ i : Fin k, M j i * a i c z) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hM j c z hz]; rfl
        _ = ∑ j : Fin k', v j * (∑ i : Fin k, M j i *
              (∑ l : Fin k', N i l * a' l c z)) := by
              refine Finset.sum_congr rfl fun j _ => congrArg (v j * ·)
                (Finset.sum_congr rfl fun i _ => by rw [hN i c z hz]; rfl)
        _ = ∑ j : Fin k', ∑ i : Fin k, ∑ l : Fin k',
              v j * (M j i * (N i l * a' l c z)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ l : Fin k', ∑ i : Fin k, ∑ j : Fin k',
              N i l * (M j i * v j) * a' l c z := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ l : Fin k', (∑ i : Fin k, N i l * ∑ j : Fin k', M j i * v j) * a' l c z := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    have h2 : ∀ c, ∀ z ∈ chartAt (Coordinates n) c '' U c,
        combine a' v c z = combine a' v c z := fun _ _ _ => rfl
    exact (huniq (matN.mulVec (matM.mulVec v)) h1).trans (huniq v h2).symm
  have hMN : ∀ w : Fin k → ℂ, matM.mulVec (matN.mulVec w) = w := by
    intro w
    have hsec : IsSection U L (combine a w) := isSection_combine ha.1 w
    obtain ⟨u, _, huniq⟩ := ha.2 (combine a w) hsec
    have h1 : ∀ c, ∀ z ∈ chartAt (Coordinates n) c '' U c,
        combine a w c z = combine a (matM.mulVec (matN.mulVec w)) c z := by
      intro c z hz
      simp only [combine, Matrix.mulVec, dotProduct, matM, matN]
      calc
        ∑ i : Fin k, w i * a i c z
            = ∑ i : Fin k, w i * (∑ j : Fin k', N i j * a' j c z) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hN i c z hz]; rfl
        _ = ∑ i : Fin k, w i * (∑ j : Fin k', N i j *
              (∑ l : Fin k, M j l * a l c z)) := by
              refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·)
                (Finset.sum_congr rfl fun j _ => by rw [hM j c z hz]; rfl)
        _ = ∑ i : Fin k, ∑ j : Fin k', ∑ l : Fin k,
              w i * (N i j * (M j l * a l c z)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ l : Fin k, ∑ j : Fin k', ∑ i : Fin k,
              M j l * (N i j * w i) * a l c z := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext j
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ l : Fin k, (∑ j : Fin k', M j l * ∑ i : Fin k, N i j * w i) * a l c z := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    have h2 : ∀ c, ∀ z ∈ chartAt (Coordinates n) c '' U c,
        combine a w c z = combine a w c z := fun _ _ _ => rfl
    exact (huniq (matM.mulVec (matN.mulVec w)) h1).trans (huniq w h2).symm
  let Φ : MvPolynomial (Fin k) ℂ →ₐ[ℂ] MvPolynomial (Fin k') ℂ :=
    MvPolynomial.aeval fun i : Fin k => ∑ j : Fin k', MvPolynomial.C (matM i j) * MvPolynomial.X j
  let Ψ : MvPolynomial (Fin k') ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
    MvPolynomial.aeval fun j : Fin k' => ∑ i : Fin k, MvPolynomial.C (matN j i) * MvPolynomial.X i
  have hΨΦ : ∀ P : MvPolynomial (Fin k) ℂ, Ψ (Φ P) = P := by
    have hcomp : Ψ.comp Φ = AlgHom.id ℂ (MvPolynomial (Fin k) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ, Ψ, MvPolynomial.aeval_X, map_sum,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hswap : (∑ j : Fin k', MvPolynomial.C (matM i j) *
          ∑ l : Fin k, MvPolynomial.C (matN j l) * MvPolynomial.X l) =
          ∑ l : Fin k, MvPolynomial.C (∑ j : Fin k', matM i j * matN j l) * MvPolynomial.X l := by
        calc
          (∑ j : Fin k', MvPolynomial.C (matM i j) *
              ∑ l : Fin k, MvPolynomial.C (matN j l) * MvPolynomial.X l)
              = ∑ j : Fin k', ∑ l : Fin k,
                  MvPolynomial.C (matM i j * matN j l) * MvPolynomial.X l := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
          _ = ∑ l : Fin k, ∑ j : Fin k',
                MvPolynomial.C (matM i j * matN j l) * MvPolynomial.X l := Finset.sum_comm
          _ = ∑ l : Fin k, MvPolynomial.C (∑ j : Fin k', matM i j * matN j l) *
                MvPolynomial.X l := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [map_sum, Finset.sum_mul]
      rw [hswap]
      have hMN_entry : ∀ l : Fin k,
          (∑ j : Fin k', matM i j * matN j l) = if l = i then 1 else 0 := by
        intro l
        have h := congrFun (hMN (Pi.single l 1)) i
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at h
        have hsum : (∑ j : Fin k', matM i j * ∑ t : Fin k, matN j t *
            if t = l then (1 : ℂ) else 0) = ∑ j : Fin k', matM i j * matN j l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          simp
        rw [hsum] at h
        rw [h]
        by_cases hli : i = l
        · subst hli; simp
        · simp [hli, Ne.symm hli]
      simp [hMN_entry]
    intro P
    exact congrArg (fun f => f P) hcomp
  have heval : ∀ (P : MvPolynomial (Fin k) ℂ) (c' : Fin k' → ℂ),
      MvPolynomial.eval c' (Φ P) = MvPolynomial.eval (matM.mulVec c') P := by
    intro P c'
    have hcomp : (MvPolynomial.eval₂Hom (RingHom.id ℂ) c').comp Φ.toRingHom =
        MvPolynomial.eval₂Hom (RingHom.id ℂ) (matM.mulVec c') := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [Φ]
      · intro i
        simp [Φ, Matrix.mulVec, dotProduct, MvPolynomial.eval₂Hom_X']
    simpa [MvPolynomial.eval_eq'] using congrArg (fun f => f P) hcomp
  rcases hvgh with ⟨bad, hbad, hgb⟩
  refine ⟨fun j => Φ (bad j), ?_, ?_⟩
  · intro j
    rcases hbad j with ⟨hne, r, hhom⟩
    refine ⟨fun h0 => hne (by
      have h0' : Φ (bad j) = 0 := h0
      rw [← hΨΦ (bad j), h0', map_zero]),
      r, isHomogeneous_linear_sub matM (bad j) hhom⟩
  · intro c' hc'0 hbad'
    have hMc'0 : matM.mulVec c' ≠ 0 := by
      intro h0
      apply hc'0
      rw [← hNM c', h0, Matrix.mulVec_zero]
    have hbad_eval : ∀ j, MvPolynomial.eval (matM.mulVec c') (bad j) ≠ 0 := fun j => by
      rw [← heval (bad j) c']
      exact hbad' j
    obtain ⟨ε, hε, hC⟩ := hgb (matM.mulVec c') hMc'0 hbad_eval
    refine ⟨ε, hε, ?_⟩
    intro C _ _ _ _ _ _ _ r forms hforms f hf hnonconst hD
    have hD' : ∀ x : C, atPoint (combine a (matM.mulVec c')) (f x) = 0 := fun x => by
      rw [← hcomp_a' c' (f x)]
      exact hD x
    exact hC C r forms hforms f hf hnonconst hD'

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

private lemma homeo_induced_complex_manifold {m : ℕ} {X X₀ : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] [IsManifold (ComplexModel m) ω X] (e_eq : X ≃ X₀) :
    let _ : TopologicalSpace X₀ := TopologicalSpace.induced e_eq.symm inferInstance
    let e : X ≃ₜ X₀ :=
      { toEquiv := e_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let _ : ChartedSpace (Coordinates m) X₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph X (Coordinates m) =>
          e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (Coordinates m) X
        chartAt := fun y =>
          e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates m) (e.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y =>
          ⟨chartAt (Coordinates m) (e.symm y), chart_mem_atlas _ _, rfl⟩ }
    IsManifold (ComplexModel m) ω X₀ := by
  intro _ e _
  have : HasGroupoid X₀ (contDiffGroupoid ω (ComplexModel m)) := ⟨by
    rintro _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
    have htr : (e.symm.toOpenPartialHomeomorph.trans φ₁).symm.trans
        (e.symm.toOpenPartialHomeomorph.trans φ₂) = φ₁.symm.trans φ₂ := by
      ext z
      · simp
      · simp
      · simp
    rw [htr]
    exact HasGroupoid.compatible (G := contDiffGroupoid ω (ComplexModel m)) hφ₁ hφ₂⟩
  exact ⟨⟩

private lemma mdifferentiable_of_induced_chart {m : ℕ} {X X₀ : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] (e_eq : X ≃ X₀) :
    let _ : TopologicalSpace X₀ := TopologicalSpace.induced e_eq.symm inferInstance
    let e : X ≃ₜ X₀ :=
      { toEquiv := e_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let _ : ChartedSpace (Coordinates m) X₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph X (Coordinates m) =>
          e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (Coordinates m) X
        chartAt := fun y =>
          e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates m) (e.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y =>
          ⟨chartAt (Coordinates m) (e.symm y), chart_mem_atlas _ _, rfl⟩ }
    MDifferentiable (ComplexModel m) (ComplexModel m) e ∧
      MDifferentiable (ComplexModel m) (ComplexModel m) e.symm := by
  intro _ e _
  have he : MDifferentiable (ComplexModel m) (ComplexModel m) e := by
    intro x
    rw [mdifferentiableAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hmem : (extChartAt (ComplexModel m) x) x ∈ (extChartAt (ComplexModel m) x).target :=
      (extChartAt (ComplexModel m) x).map_source (mem_extChartAt_source x)
    have hopen : IsOpen (extChartAt (ComplexModel m) x).target := isOpen_extChartAt_target x
    have hchart : ∀ u : X,
        (extChartAt (ComplexModel m) (e x)) (e u) = (extChartAt (ComplexModel m) x) u :=
      fun u => by
        change (chartAt (Coordinates m) (e.symm (e x))) (e.symm (e u)) =
          (chartAt (Coordinates m) x) u
        simp
    refine (differentiableWithinAt_id (s := range (ComplexModel m))
      (x := extChartAt (ComplexModel m) x x)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      rw [hchart]
      exact (extChartAt (ComplexModel m) x).right_inv hz
    · simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      rw [hchart]
      exact (extChartAt (ComplexModel m) x).right_inv hmem
  have hes : MDifferentiable (ComplexModel m) (ComplexModel m) e.symm := by
    intro y
    rw [mdifferentiableAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hmem : (extChartAt (ComplexModel m) y) y ∈ (extChartAt (ComplexModel m) y).target :=
      (extChartAt (ComplexModel m) y).map_source (mem_extChartAt_source y)
    have hopen : IsOpen (extChartAt (ComplexModel m) y).target := isOpen_extChartAt_target y
    refine (differentiableWithinAt_id (s := range (ComplexModel m))
      (x := extChartAt (ComplexModel m) y y)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      exact (extChartAt (ComplexModel m) y).right_inv hz
    · simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      exact (extChartAt (ComplexModel m) y).right_inv hmem
  exact ⟨he, hes⟩

end

universe u v

theorem main : H1 → H2 → (
    ∀ (n : ℕ), 2 ≤ n → ∀ (X : Type u) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X],
    ∀ (U : X → Set X) (L : Transition n X), IsTrivializingCover (n := n) U →
    IsLineBundleTransition U L →
    ∀ (m d : ℕ) (s : Fin d → LocalSection n X),
    0 < m → IsVeryAmpleSystem U L m s →
    ∃ (k : ℕ) (a : Fin k → LocalSection n X), 0 < k ∧
    IsSectionBasis U (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) a ∧
    VeryGeneralHyperbolicity.{u, v} s a) := by
  intro h1 h2 n hn X _ _ _ _ _ _ _ U L hU hL m d s hm hva
  have hd : 0 < d := pos_dim_of_veryAmple hva
  have hsmallX : Small.{0} X := small_of_secondCountable_t2
  let X₀ : Type := Shrink.{0} X
  let eqX : X ≃ X₀ := equivShrink X
  let instTopX₀ : TopologicalSpace X₀ := TopologicalSpace.induced eqX.symm inferInstance
  let eX : X ≃ₜ X₀ :=
    { toEquiv := eqX
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have instT2X₀ : T2Space X₀ :=
    T2Space.of_injective_continuous eX.symm.injective eX.symm.continuous
  have instSCX₀ : SecondCountableTopology X₀ := eX.symm.isInducing.secondCountableTopology
  have instConnX₀ : ConnectedSpace X₀ := eX.surjective.connectedSpace eX.continuous
  have instCmpX₀ : CompactSpace X₀ :=
    isCompact_univ_iff.mp (by
      have h : (Set.univ : Set X₀) = eX '' Set.univ := by simp [eX.surjective.range_eq]
      rw [h]
      exact isCompact_univ.image eX.continuous)
  let instChX₀ : ChartedSpace (Coordinates n) X₀ :=
    { atlas := (fun ψ : OpenPartialHomeomorph X (Coordinates n) =>
        eX.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (Coordinates n) X
      chartAt := fun y =>
        eX.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (eX.symm y))
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y =>
        ⟨chartAt (Coordinates n) (eX.symm y), chart_mem_atlas _ _, rfl⟩ }
  have instManX₀ : IsManifold (ComplexModel n) ω X₀ := homeo_induced_complex_manifold eqX
  have ⟨heX_md, _⟩ := mdifferentiable_of_induced_chart (m := n) eqX
  let U₀ : X₀ → Set X₀ := fun a => eX '' U (eX.symm a)
  let L₀ : Transition n X₀ := fun a b z => L (eX.symm a) (eX.symm b) z
  let s₀ : Fin d → LocalSection n X₀ := fun i a z => s i (eX.symm a) z
  have hchartX_app : ∀ a x : X₀,
      chartAt (Coordinates n) a x = chartAt (Coordinates n) (eX.symm a) (eX.symm x) :=
    fun _ _ => rfl
  have hchartX_img : ∀ (a : X₀) (S : Set X),
      chartAt (Coordinates n) a '' (eX '' S) = chartAt (Coordinates n) (eX.symm a) '' S := by
    intro a S
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [hchartX_app]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨eX x, ⟨x, hx, rfl⟩, by simp [hchartX_app]⟩
  have hcanX : ∀ a b : X₀, ∀ z : Coordinates n,
      canonicalTransition a b z = canonicalTransition (eX.symm a) (eX.symm b) z := by
    intro a b z
    unfold canonicalTransition
    have hfun : (fun w => chartAt (Coordinates n) b ((chartAt (Coordinates n) a).symm w)) =
        fun w => chartAt (Coordinates n) (eX.symm b)
          ((chartAt (Coordinates n) (eX.symm a)).symm w) := by
      funext w
      change chartAt (Coordinates n) (eX.symm b)
        (eX.symm (eX ((chartAt (Coordinates n) (eX.symm a)).symm w))) = _
      simp
    rw [hfun]
  have hU₀ : IsTrivializingCover (n := n) U₀ := by
    intro a
    rcases hU (eX.symm a) with ⟨hopen, hmem, hsub⟩
    refine ⟨eX.isOpenMap _ hopen, ⟨eX.symm a, hmem, eX.apply_symm_apply a⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨trivial, by simpa using hsub hx⟩
  have hL₀ : IsLineBundleTransition U₀ L₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b
      have hinter : U₀ a ∩ U₀ b = eX '' (U (eX.symm a) ∩ U (eX.symm b)) := by
        simp [U₀, Set.image_inter eX.injective]
      rw [hinter, hchartX_img]
      exact hL.1 (eX.symm a) (eX.symm b)
    · intro a x hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa [L₀, hchartX_app] using hL.2.1 (eX.symm a) y hy
    · intro a b x hx
      rcases hx with ⟨⟨y, hya, rfl⟩, ⟨y', hyb, hy'eq⟩⟩
      have hy' : y' = y := eX.injective hy'eq
      rw [hy'] at hyb
      simpa [L₀, hchartX_app] using hL.2.2.1 (eX.symm a) (eX.symm b) y ⟨hya, hyb⟩
    · intro a b c x hx
      rcases hx with ⟨⟨⟨y, hya, rfl⟩, ⟨y1, hyb, hy1⟩⟩, ⟨y2, hyc, hy2⟩⟩
      have h1' : y1 = y := eX.injective hy1
      have h2' : y2 = y := eX.injective hy2
      rw [h1'] at hyb
      rw [h2'] at hyc
      simpa [L₀, hchartX_app] using hL.2.2.2 (eX.symm a) (eX.symm b) (eX.symm c) y ⟨⟨hya, hyb⟩, hyc⟩
  have hva₀ : IsVeryAmpleSystem U₀ L₀ m s₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine ⟨fun a => ?_, fun a b x hx => ?_⟩
      · rw [show U₀ a = eX '' U (eX.symm a) from rfl, hchartX_img]
        exact (hva.1 i).1 (eX.symm a)
      · rcases hx with ⟨⟨y, hya, rfl⟩, ⟨y1, hyb, hy1⟩⟩
        have h1' : y1 = y := eX.injective hy1
        rw [h1'] at hyb
        simpa [s₀, L₀, hchartX_app] using (hva.1 i).2 (eX.symm a) (eX.symm b) y ⟨hya, hyb⟩
    · intro x
      obtain ⟨j, hne, hinj⟩ := hva.2.1 (eX.symm x)
      refine ⟨j, ?_, ?_⟩
      · simpa [atPoint, s₀, hchartX_app] using hne
      · simpa [s₀, hchartX_app] using hinj
    · intro x y hxy
      have hxy' : eX.symm x ≠ eX.symm y := fun h => hxy (eX.symm.injective h)
      obtain ⟨i, j, hsep⟩ := hva.2.2 (eX.symm x) (eX.symm y) hxy'
      exact ⟨i, j, by simpa [atPoint, s₀, hchartX_app] using hsep⟩
  obtain ⟨k, a₀, hk, ha₀_basis⟩ := h1 n hn X₀ U₀ L₀ hU₀ hL₀ m d s₀ hm hd hva₀
  have hvgh₀ : VeryGeneralHyperbolicity.{0, 0} s₀ a₀ :=
    h2 n hn X₀ U₀ L₀ hU₀ hL₀ m d s₀ hm hd hva₀ k a₀ hk ha₀_basis
  let a : Fin k → LocalSection n X := fun i b z => a₀ i (eX b) z
  have ha_basis :
      IsSectionBasis U (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) a := by
    refine ⟨?_, ?_⟩
    · intro i
      refine ⟨fun b => ?_, fun b c x hx => ?_⟩
      · have himg : chartAt (Coordinates n) b '' U b =
            chartAt (Coordinates n) (eX b) '' U₀ (eX b) := by
          rw [show U₀ (eX b) = eX '' U (eX.symm (eX b)) from rfl, hchartX_img]
          simp
        rw [himg]
        exact (ha₀_basis.1 i).1 (eX b)
      · have hx0 : eX x ∈ U₀ (eX b) ∩ U₀ (eX c) :=
          ⟨⟨x, by simpa using hx.1, rfl⟩, ⟨x, by simpa using hx.2, rfl⟩⟩
        have hstep := (ha₀_basis.1 i).2 (eX b) (eX c) (eX x) hx0
        dsimp only at hstep
        rw [hcanX (eX b) (eX c)] at hstep
        simpa [a, L₀, hchartX_app] using hstep
    · intro h hh
      let h₀ : LocalSection n X₀ := fun b z => h (eX.symm b) z
      have hh₀ : IsSection U₀
          (fun b c z => canonicalTransition b c z * L₀ b c z ^ (3 * n + 1)) h₀ := by
        refine ⟨fun b => ?_, fun b c x hx => ?_⟩
        · rw [show U₀ b = eX '' U (eX.symm b) from rfl, hchartX_img]
          exact hh.1 (eX.symm b)
        · rcases hx with ⟨⟨y, hyb, rfl⟩, ⟨y1, hyc, hy1⟩⟩
          have h1' : y1 = y := eX.injective hy1
          rw [h1'] at hyc
          dsimp only
          rw [hcanX b c]
          simpa [h₀, L₀, hchartX_app] using hh.2 (eX.symm b) (eX.symm c) y ⟨hyb, hyc⟩
      obtain ⟨c, hc_eq, hc_uniq⟩ := ha₀_basis.2 h₀ hh₀
      refine ⟨c, ?_, ?_⟩
      · intro b z hz
        have hz0 : z ∈ chartAt (Coordinates n) (eX b) '' U₀ (eX b) := by
          rw [show U₀ (eX b) = eX '' U (eX.symm (eX b)) from rfl, hchartX_img]
          simpa using hz
        simpa [h₀, a, combine] using hc_eq (eX b) z hz0
      · intro c' hc'
        refine hc_uniq c' fun b z hz => ?_
        have hz' : z ∈ chartAt (Coordinates n) (eX.symm b) '' U (eX.symm b) := by
          rw [show U₀ b = eX '' U (eX.symm b) from rfl, hchartX_img] at hz
          exact hz
        simpa [h₀, a, combine] using hc' (eX.symm b) z hz'
  refine ⟨k, a, hk, ha_basis, ?_⟩
  rcases hvgh₀ with ⟨bad, hbad, hgb₀⟩
  refine ⟨bad, hbad, ?_⟩
  intro c hc0 hbadc
  obtain ⟨ε, hε, hC₀⟩ := hgb₀ c hc0 hbadc
  refine ⟨ε, hε, ?_⟩
  intro C _ _ _ _ _ _ _ r forms hforms f hf hnonconst hD
  have hsmallC : Small.{0} C := small_of_secondCountable_t2
  let C₀ : Type := Shrink.{0} C
  let eqC : C ≃ C₀ := equivShrink C
  let instTopC₀ : TopologicalSpace C₀ := TopologicalSpace.induced eqC.symm inferInstance
  let eC : C ≃ₜ C₀ :=
    { toEquiv := eqC
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have instT2C₀ : T2Space C₀ :=
    T2Space.of_injective_continuous eC.symm.injective eC.symm.continuous
  have instSCC₀ : SecondCountableTopology C₀ := eC.symm.isInducing.secondCountableTopology
  have instConnC₀ : ConnectedSpace C₀ := eC.surjective.connectedSpace eC.continuous
  have instCmpC₀ : CompactSpace C₀ :=
    isCompact_univ_iff.mp (by
      have h : (Set.univ : Set C₀) = eC '' Set.univ := by simp [eC.surjective.range_eq]
      rw [h]
      exact isCompact_univ.image eC.continuous)
  let instChC₀ : ChartedSpace (Coordinates 1) C₀ :=
    { atlas := (fun ψ : OpenPartialHomeomorph C (Coordinates 1) =>
        eC.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (Coordinates 1) C
      chartAt := fun y =>
        eC.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates 1) (eC.symm y))
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y =>
        ⟨chartAt (Coordinates 1) (eC.symm y), chart_mem_atlas _ _, rfl⟩ }
  have instManC₀ : IsManifold (ComplexModel 1) ω C₀ := homeo_induced_complex_manifold eqC
  have ⟨heC_md, heCs_md⟩ := mdifferentiable_of_induced_chart (m := 1) eqC
  have hchartC_app : ∀ a x : C₀,
      chartAt (Coordinates 1) a x = chartAt (Coordinates 1) (eC.symm a) (eC.symm x) :=
    fun _ _ => rfl
  have hchartC_src : ∀ a : C₀,
      (chartAt (Coordinates 1) a).source = eC '' (chartAt (Coordinates 1) (eC.symm a)).source := by
    intro a
    ext y
    simp only [Set.mem_image]
    constructor
    · intro hy
      exact ⟨eC.symm y, hy.2, eC.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨trivial, by simpa using hx⟩
  have hchartC_img : ∀ (a : C₀) (S : Set C),
      chartAt (Coordinates 1) a '' (eC '' S) = chartAt (Coordinates 1) (eC.symm a) '' S := by
    intro a S
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [hchartC_app]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨eC x, ⟨x, hx, rfl⟩, by simp [hchartC_app]⟩
  have hcanC : ∀ a b : C₀, ∀ z : Coordinates 1,
      canonicalTransition a b z = canonicalTransition (eC.symm a) (eC.symm b) z := by
    intro a b z
    unfold canonicalTransition
    have hfun : (fun w => chartAt (Coordinates 1) b ((chartAt (Coordinates 1) a).symm w)) =
        fun w => chartAt (Coordinates 1) (eC.symm b)
          ((chartAt (Coordinates 1) (eC.symm a)).symm w) := by
      funext w
      change chartAt (Coordinates 1) (eC.symm b)
        (eC.symm (eC ((chartAt (Coordinates 1) (eC.symm a)).symm w))) = _
      simp
    rw [hfun]
  let forms₀ : Fin r → LocalSection 1 C₀ := fun i b z => forms i (eC.symm b) z
  have hforms₀ : IsGenusBasis forms₀ := by
    unfold IsGenusBasis
    refine ⟨?_, ?_⟩
    · intro i
      refine ⟨fun b => ?_, fun b c' x hx => ?_⟩
      · dsimp only
        rw [hchartC_src, hchartC_img]
        exact (hforms.1 i).1 (eC.symm b)
      · rw [hcanC b c']
        exact (hforms.1 i).2 (eC.symm b) (eC.symm c') (eC.symm x) ⟨hx.1.2, hx.2.2⟩
    · intro h hh
      let h' : LocalSection 1 C := fun b z => h (eC b) z
      have hh' : IsSection (fun b : C => (chartAt (Coordinates 1) b).source)
          canonicalTransition h' := by
        refine ⟨fun b => ?_, fun b c' x hx => ?_⟩
        · have himg : chartAt (Coordinates 1) b '' (chartAt (Coordinates 1) b).source =
              chartAt (Coordinates 1) (eC b) '' (chartAt (Coordinates 1) (eC b)).source := by
            rw [hchartC_src, hchartC_img]; simp
          dsimp only
          rw [himg]
          exact hh.1 (eC b)
        · have hx0 : eC x ∈ (chartAt (Coordinates 1) (eC b)).source ∩
              (chartAt (Coordinates 1) (eC c')).source :=
            ⟨⟨trivial, by simpa using hx.1⟩, ⟨trivial, by simpa using hx.2⟩⟩
          have hstep := hh.2 (eC b) (eC c') (eC x) hx0
          rw [hcanC (eC b) (eC c')] at hstep
          simpa [h', hchartC_app] using hstep
      obtain ⟨coeff, hcoeff_eq, hcoeff_uniq⟩ := hforms.2 h' hh'
      refine ⟨coeff, ?_, ?_⟩
      · intro b z hz
        dsimp only at hz
        rw [hchartC_src, hchartC_img] at hz
        simpa [h', forms₀, combine] using hcoeff_eq (eC.symm b) z hz
      · intro coeff' hcoeff'
        refine hcoeff_uniq coeff' fun b z hz => ?_
        have hz0 : z ∈ chartAt (Coordinates 1) (eC b) ''
            (chartAt (Coordinates 1) (eC b)).source := by
          rw [hchartC_src, hchartC_img]; simpa using hz
        simpa [h', forms₀, combine] using hcoeff' (eC b) z hz0
  let f₀ : C₀ → X₀ := fun y => eX (f (eC.symm y))
  have hf₀ : MDifferentiable (ComplexModel 1) (ComplexModel n) f₀ :=
    heX_md.comp (hf.comp heCs_md)
  have hnonconst₀ : ∃ x y : C₀, f₀ x ≠ f₀ y := by
    rcases hnonconst with ⟨x, y, hxy⟩
    exact ⟨eC x, eC y, fun h => hxy (eX.injective (by simpa [f₀] using h))⟩
  have hD₀ : ∀ y : C₀, atPoint (combine a₀ c) (f₀ y) = 0 := fun y => by
    have := hD (eC.symm y)
    simpa [atPoint, combine, a, f₀, hchartX_app] using this
  obtain ⟨coeff, hZfin₀, hZsimp₀, hZbound₀⟩ := hC₀ C₀ r forms₀ hforms₀ f₀ hf₀ hnonconst₀ hD₀
  refine ⟨coeff, ?_, ?_, ?_⟩
  · have hZeq : {x : C | atPoint (combine s coeff) (f x) = 0} =
        eC.symm '' {y : C₀ | atPoint (combine s₀ coeff) (f₀ y) = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hx
        exact ⟨eC x, by simpa [atPoint, combine, s₀, f₀, hchartX_app] using hx,
          eC.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [atPoint, combine, s₀, f₀, hchartX_app] using hy
    rw [hZeq]
    exact hZfin₀.image eC.symm
  · intro x hx
    have hx₀ : eC x ∈ {y : C₀ | atPoint (combine s₀ coeff) (f₀ y) = 0} := by
      simpa [atPoint, combine, s₀, f₀, hchartX_app] using hx
    have hne₀ := hZsimp₀ (eC x) hx₀
    let g₀ : C₀ → ℂ := fun y =>
      combine s₀ coeff (f₀ (eC x)) (chartAt (Coordinates n) (f₀ (eC x)) (f₀ y))
    let g : C → ℂ := fun y =>
      combine s coeff (f x) (chartAt (Coordinates n) (f x) (f y))
    have hgeq : g = g₀ ∘ eC := by
      funext y
      simp only [g, g₀, Function.comp_apply, combine, s₀, f₀, hchartX_app]
      simp
    intro hzero
    apply hne₀
    change mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) g₀ (eC x) = 0
    have hcomp_eq : g₀ = g ∘ eC.symm := by
      funext y
      rw [hgeq]
      simp
    by_cases hmdg : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ) g x
    · have hmdg' : MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ) g (eC.symm (eC x)) := by
        rwa [eC.symm_apply_apply]
      have hchain : mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) (g ∘ eC.symm) (eC x) =
          (mfderiv (ComplexModel 1) 𝓘(ℂ, ℂ) g (eC.symm (eC x))).comp
            (mfderiv (ComplexModel 1) (ComplexModel 1) eC.symm (eC x)) :=
        mfderiv_comp (I := ComplexModel 1) (I' := ComplexModel 1) (I'' := 𝓘(ℂ, ℂ))
          (eC x) hmdg' (heCs_md (eC x))
      rw [hcomp_eq, hchain, eC.symm_apply_apply, hzero]
      exact ContinuousLinearMap.zero_comp _
    · have hnot : ¬ MDifferentiableAt (ComplexModel 1) 𝓘(ℂ, ℂ) g₀ (eC x) := by
        intro hmd₀
        apply hmdg
        rw [hgeq]
        exact hmd₀.comp x (heC_md x)
      exact mfderiv_zero_of_not_mdifferentiableAt hnot
  · have hZeq : {x : C | atPoint (combine s coeff) (f x) = 0} =
        eC.symm '' {y : C₀ | atPoint (combine s₀ coeff) (f₀ y) = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hx
        exact ⟨eC x, by simpa [atPoint, combine, s₀, f₀, hchartX_app] using hx,
          eC.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [atPoint, combine, s₀, f₀, hchartX_app] using hy
    have hcard : Nat.card {x : C | atPoint (combine s coeff) (f x) = 0} =
        Nat.card {y : C₀ | atPoint (combine s₀ coeff) (f₀ y) = 0} := by
      rw [hZeq]
      exact Nat.card_image_of_injective eC.symm.injective _
    rw [hcard]
    exact hZbound₀

end OMA.R_arxiv_2412_01811_R1
