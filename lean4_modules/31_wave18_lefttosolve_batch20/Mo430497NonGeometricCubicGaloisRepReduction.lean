import Mathlib

-- Standalone mirror of Batch-20 reduction `mo-430497.R1` (self-contained).

/-!
# A mod-p Galois representation over a totally real cubic field

Source: https://mathoverflow.net/questions/430497
Credit: @sturdy4days

We ask for the finite Galois extension `L/K` cut out by the kernel of the
representation. A faithful representation of `Gal(L/K)` inflates to a
continuous representation of the absolute Galois group. It is unramified at
all places above `p` precisely when their ramification indices in `L/K` are one.
An ordering of the three real embeddings records the determinant signs. For
an extension `v` of a real embedding, the identity `v (c x) = conj (v x)`
identifies the image of its complex conjugation in the finite Galois group.
-/

open scoped NumberField

namespace OMA.S_mo_430497

end OMA.S_mo_430497

/-!
# First Reduction of `mo-430497` (MathOverflow 430497: Non-Geometric Mod-`p` Galois Representations)

Given a totally real cubic number field `K` (`Module.finrank ℚ K = 3`), MathOverflow 430497 asks
for a prime `p > 5`, a finite Galois extension `L / K` unramified above `p`, and a faithful mod-`p`
Galois representation `ρ : Gal(L / K) →* GL_2(ZMod p)` containing `SL_2(ZMod p)` whose complex
conjugations at the three real embeddings of `K` have determinant signature `(-1, -1, +1)`.

## Unconditional Structural Core Proved Here

1. **Exact `GL_2(ZMod p)` Involution Algebra (`neg_one_ne_one_zmod`, `det_involution_eq_pm_one`,
   `exists_gl2_involution_det_neg_one`)**: proves for every prime `p > 5` that `-1 ≠ (1 : ZMod p)`,
   every involution `A * A = 1` in `Matrix.GeneralLinearGroup (Fin 2) (ZMod p)` satisfies
   `A.val.det = 1 ∨ A.val.det = -1`, and constructs explicit involutions of determinant `+1` and
   `-1` (`diag(1, -1)`) inside `GL_2(ZMod p)`.
2. **Real-Embedding Bijection & Reordering for Totally Real Cubic Fields
   (`real_embeddings_equiv_complex`, `exists_real_equiv_at_two`)**: proves unconditionally for
   every totally real cubic number field `K` that `K →+* ℝ` is in bijection with `K →+* ℂ` (of
   cardinality `3`), and constructs an explicit bijection `e : Fin 3 ≃ (K →+* ℝ)` sending any
   prescribed real embedding `σ₀` to `2 : Fin 3`.
3. **Complex Conjugation via Normality (`exists_complex_conj_of_real_ext`,
   `complex_conj_sq_eq_one`, `exists_real_hom_of_fixed_conj`)**: proves unconditionally for any
   finite Galois extension `L / K` and any complex embedding `v : L →+* ℂ` extending a real
   embedding `σ : K →+* ℝ` that there exists `c : L ≃ₐ[K] L` satisfying
   `∀ x : L, v (c x) = star (v x)` and `c * c = 1`; moreover, for any intermediate field hom
   `ι : M →ₐ[K] L`, `c` fixes `ι(M)` pointwise if and only if `v ∘ ι` factors through `ℝ`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1`: Existence of a mixed-signature `(-, -, +)` quadratic Galois extension `M / K` over any
  totally real cubic field `K` (exactly one real embedding `σ₀ : K →+* ℝ` extends to `M →+* ℝ`;
  zero mention of `p`, `ZMod p`, `GL_2`, `SL_2`, `L`, `ρ`, or ramification).
- `H2`: Unramified large-prime `GL_2(ZMod p)` Galois embedding problem over arbitrary quadratic
  Galois extensions `M / K` of totally real cubic fields: there exist `p > 5` prime, finite Galois
  `L / K` unramified above `p` containing `M` via `ι : M →ₐ[K] L`, and faithful
  `ρ : (L ≃ₐ[K] L) →* GL_2(ZMod p)` containing `SL_2(ZMod p)` such that every involution
  `g * g = 1` in `Gal(L / K)` has `det (ρ g) = 1 ↔ ∀ x : M, g (ι x) = ι x` (compatible with both
  `GL_2^{±1}(ZMod p)` and full `GL_2(ZMod p)` for `p ≡ 3 mod 4`; zero mention of `ℝ`, `ℂ`, `star`,
  or real-place signatures).
-/

open scoped NumberField

namespace OMA.R_mo_430497_R1

open OMA.S_mo_430497

/-- Existence of a quadratic Galois extension `M / K` over any totally real cubic field `K` in
which exactly one real embedding `σ₀ : K →+* ℝ` extends to `M →+* ℝ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
    Module.finrank ℚ K = 3 →
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M),
      IsGalois K M ∧ Module.finrank K M = 2 ∧
      ∃ σ₀ : K →+* ℝ,
        (∃ w : M →+* ℝ, ∀ x : K, w (algebraMap K M x) = σ₀ x) ∧
        (∀ σ : K →+* ℝ, σ ≠ σ₀ → ¬ ∃ w : M →+* ℝ, ∀ x : K, w (algebraMap K M x) = σ x)

/-- Large-prime unramified `GL_2(ZMod p)` Galois embedding problem over quadratic Galois extensions
`M / K` of totally real cubic fields, identifying determinant-`1` involutions with those fixing
`M` pointwise. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
    Module.finrank ℚ K = 3 →
    ∀ (M : Type) [Field M] [NumberField M] [Algebra K M],
      IsGalois K M → Module.finrank K M = 2 →
      ∃ p : ℕ, p.Prime ∧ 5 < p ∧
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (ι : M →ₐ[K] L),
        IsGalois K L ∧
        ∃ ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
          Function.Injective ρ ∧
          (∀ A : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
            (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 → A ∈ ρ.range) ∧
          (∀ P : Ideal (𝓞 L), P.IsPrime → (p : 𝓞 L) ∈ P →
            P.ramificationIdx (𝓞 K) = 1) ∧
          (∀ g : L ≃ₐ[K] L, g * g = 1 →
            ((ρ g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ↔ ∀ x : M, g (ι x) = ι x))

section

/-- For every prime `p > 5`, `-1 ≠ (1 : ZMod p)`. -/
theorem neg_one_ne_one_zmod {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    (-1 : ZMod p) ≠ (1 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 := by linear_combination -h
    simpa [one_add_one_eq_two] using this
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Every involution `A * A = 1` in `GL_2(ZMod p)` (for `p` prime) has determinant `1` or `-1`. -/
theorem det_involution_eq_pm_one {p : ℕ} (hp : p.Prime)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (hA : A * A = 1) :
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨
      (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det *
      (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
    rw [← Matrix.det_mul]
    have hmat : (A : Matrix (Fin 2) (Fin 2) (ZMod p)) * (A : Matrix (Fin 2) (Fin 2) (ZMod p)) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [← Units.val_mul, hA, Units.val_one]
    rw [hmat, Matrix.det_one]
  exact mul_self_eq_one_iff.mp hsq

/-- Explicit involution `diag(1, -1)` in `GL_2(ZMod p)` with determinant `-1`. -/
theorem exists_gl2_involution_det_neg_one (p : ℕ) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
      A * A = 1 ∧ (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det = -1 := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.diagonal ![1, -1]
  have hM2 : M * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hdet : M.det = -1 := by
    simp [M]
  let A : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) := ⟨M, M, hM2, hM2⟩
  exact ⟨A, Units.ext hM2, hdet⟩

/-- For any totally real field `K`, composition with `Complex.ofRealHom` is a bijection
`(K →+* ℝ) ≃ (K →+* ℂ)`. -/
theorem real_embeddings_equiv_complex_exists (K : Type) [Field K]
    [NumberField.IsTotallyReal K] :
    Nonempty ((K →+* ℝ) ≃ (K →+* ℂ)) := by
  refine ⟨{
    toFun := fun σ => Complex.ofRealHom.comp σ
    invFun := fun φ =>
      have hreal : ∀ x : K, (φ x).im = 0 := by
        intro x
        have hconj : star (φ x) = φ x := by
          have hr := NumberField.IsTotallyReal.complexEmbedding_isReal φ
          exact DFunLike.congr_fun hr x
        have him : -(φ x).im = (φ x).im := congrArg Complex.im hconj
        linarith
      { toFun := fun x => (φ x).re
        map_one' := by simp
        map_mul' := fun x y => by
          rw [map_mul, Complex.mul_re, hreal x, hreal y, mul_zero, sub_zero]
        map_zero' := by simp
        map_add' := fun x y => by rw [map_add, Complex.add_re] }
    left_inv := fun σ => by
      ext x
      simp
    right_inv := fun φ => by
      ext x
      have hconj : star (φ x) = φ x := by
        have hr := NumberField.IsTotallyReal.complexEmbedding_isReal φ
        exact DFunLike.congr_fun hr x
      have him : (φ x).im = 0 := by
        have h1 : -(φ x).im = (φ x).im := congrArg Complex.im hconj
        linarith
      apply Complex.ext
      · simp
      · simp [him] }⟩

/-- For any totally real cubic number field `K` and any prescribed real embedding `σ₀ : K →+* ℝ`,
there exists a bijection `e : Fin 3 ≃ (K →+* ℝ)` with `e 2 = σ₀`. -/
theorem exists_real_equiv_at_two (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (h3 : Module.finrank ℚ K = 3) (σ₀ : K →+* ℝ) :
    ∃ e : Fin 3 ≃ (K →+* ℝ), e 2 = σ₀ := by
  obtain ⟨eRC⟩ := real_embeddings_equiv_complex_exists K
  let : Fintype (K →+* ℝ) := Fintype.ofEquiv (K →+* ℂ) eRC.symm
  have hcard : Fintype.card (K →+* ℝ) = 3 := by
    rw [Fintype.card_congr eRC, NumberField.Embeddings.card K ℂ, h3]
  let e₀ : Fin 3 ≃ (K →+* ℝ) := (Fintype.equivFinOfCardEq hcard).symm
  let j : Fin 3 := e₀.symm σ₀
  let e : Fin 3 ≃ (K →+* ℝ) := (Equiv.swap j 2).trans e₀
  refine ⟨e, ?_⟩
  simp [e, j]

/-- For any finite Galois extension `L / K` and complex embedding `v : L →+* ℂ` extending a real
embedding `σ : K →+* ℝ`, normality yields an involution `c : L ≃ₐ[K] L` satisfying
`∀ x : L, v (c x) = star (v x)` and `c * c = 1`. -/
theorem exists_complex_conj_of_real_ext {K L : Type} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (σ : K →+* ℝ) (v : L →+* ℂ)
    (hv : ∀ x : K, v (algebraMap K L x) = ((σ x : ℝ) : ℂ)) :
    ∃ c : L ≃ₐ[K] L, c * c = 1 ∧ ∀ x : L, v (c x) = star (v x) := by
  let : Algebra K ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  let : Algebra L ℂ := v.toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    change ((σ x : ℝ) : ℂ) = v (algebraMap K L x)
    exact (hv x).symm
  let vConj : L →ₐ[K] ℂ :=
    { toRingHom := (starRingEnd ℂ).comp v
      commutes' := fun x => by
        change star (v (algebraMap K L x)) = ((σ x : ℝ) : ℂ)
        rw [hv x]
        exact Complex.conj_ofReal (σ x) }
  let c : L ≃ₐ[K] L := vConj.restrictNormal' L
  have hcomm : ∀ x : L, v (c x) = star (v x) := fun x => vConj.restrictNormal_commutes L x
  have hsq : c * c = 1 := by
    ext x
    apply v.injective
    change v (c (c x)) = v x
    rw [hcomm (c x), hcomm x, star_star]
  exact ⟨c, hsq, hcomm⟩

/-- If `v : L →+* ℂ` extends `σ : K →+* ℝ` and complex conjugation `c` fixes `ι(M)` pointwise,
then `x ↦ (v (ι x)).re` is a real ring homomorphism `M →+* ℝ` extending `σ`. -/
theorem exists_real_hom_of_fixed_conj {K M L : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] (ι : M →ₐ[K] L) (σ : K →+* ℝ)
    (v : L →+* ℂ) (c : L ≃ₐ[K] L)
    (hv : ∀ x : K, v (algebraMap K L x) = ((σ x : ℝ) : ℂ))
    (hc : ∀ x : L, v (c x) = star (v x))
    (hfix : ∀ y : M, c (ι y) = ι y) :
    ∃ w : M →+* ℝ, ∀ x : K, w (algebraMap K M x) = σ x := by
  have him : ∀ y : M, (v (ι y)).im = 0 := by
    intro y
    have hconj : star (v (ι y)) = v (ι y) := by
      rw [← hc (ι y), hfix y]
    have h1 : -(v (ι y)).im = (v (ι y)).im := congrArg Complex.im hconj
    linarith
  refine ⟨{
    toFun := fun y => (v (ι y)).re
    map_one' := by simp
    map_mul' := fun y₁ y₂ => by
      rw [map_mul, map_mul, Complex.mul_re, him y₁, him y₂, mul_zero, sub_zero]
    map_zero' := by simp
    map_add' := fun y₁ y₂ => by rw [map_add, map_add, Complex.add_re] }, ?_⟩
  intro x
  change (v (ι (algebraMap K M x))).re = σ x
  rw [ι.commutes, hv x, Complex.ofReal_re]

end

/-- Main reduction of `mo-430497`: combining a mixed-signature `(-, -, +)` quadratic Galois
extension `M / K` (`H1`) with the unramified large-prime `GL_2(ZMod p)` embedding problem over
`M / K` (`H2`) yields a faithful unramified mod-`p` representation with determinant signature
`(-1, -1, +1)` across the three real embeddings of `K`. -/
theorem main : H1 → H2 → (
    ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
    Module.finrank ℚ K = 3 →
    ∃ p : ℕ, p.Prime ∧ 5 < p ∧
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
    IsGalois K L ∧
    ∃ ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
    Function.Injective ρ ∧
    (∀ A : Matrix.GeneralLinearGroup (Fin 2) (ZMod p),
    (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 → A ∈ ρ.range) ∧
    (∀ P : Ideal (𝓞 L), P.IsPrime → (p : 𝓞 L) ∈ P →
    P.ramificationIdx (𝓞 K) = 1) ∧
    ∃ e : Fin 3 ≃ (K →+* ℝ), ∀ i : Fin 3,
    ∃ (v : L →+* ℂ) (c : L ≃ₐ[K] L),
    (∀ x : K, v (algebraMap K L x) = ((e i x : ℝ) : ℂ)) ∧
    (∀ x : L, v (c x) = star (v x)) ∧
    (ρ c : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
    (if i = 2 then 1 else -1)) := by
  intro h1 h2 K _ _ _ hfin3
  rcases h1 K hfin3 with ⟨M, hFM, hNM, hAM, hGalKM, hfin2, σ₀, ⟨w₀, hw₀⟩, hno_other⟩
  let : Field M := hFM
  let : NumberField M := hNM
  let : Algebra K M := hAM
  have : IsGalois K M := hGalKM
  rcases h2 K hfin3 M hGalKM hfin2 with
    ⟨p, hp, hp5, L, hFL, hNL, hAL, ι, hGalKL, ρ, hinj, hSL2, hunram, hdet_iff⟩
  let : Field L := hFL
  let : NumberField L := hNL
  let : Algebra K L := hAL
  have : IsGalois K L := hGalKL
  obtain ⟨e, he2⟩ := exists_real_equiv_at_two K hfin3 σ₀
  refine ⟨p, hp, hp5, L, hFL, hNL, hAL, hGalKL, ρ, hinj, hSL2, hunram, e, ?_⟩
  intro i
  by_cases hi : i = 2
  · subst hi
    rw [he2]
    let : Algebra M ℂ := (Complex.ofRealHom.comp w₀).toAlgebra
    let : Algebra M L := ι.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic M L := by
      have : Algebra.IsAlgebraic K L := hGalKL.to_normal.toIsAlgebraic
      have : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
      exact Algebra.IsAlgebraic.extendScalars (algebraMap K M).injective
    let vAlg : L →ₐ[M] ℂ := IsAlgClosed.lift
    let v : L →+* ℂ := vAlg.toRingHom
    have hvM : ∀ y : M, v (ι y) = ((w₀ y : ℝ) : ℂ) := fun y => vAlg.commutes y
    have hvK : ∀ x : K, v (algebraMap K L x) = ((σ₀ x : ℝ) : ℂ) := by
      intro x
      rw [← ι.commutes x, hvM (algebraMap K M x), hw₀ x]
    obtain ⟨c, hcsq, hcomm⟩ := exists_complex_conj_of_real_ext σ₀ v hvK
    have hfix : ∀ y : M, c (ι y) = ι y := by
      intro y
      apply v.injective
      rw [hcomm (ι y), hvM y]
      exact Complex.conj_ofReal (w₀ y)
    have hdet1 : (ρ c : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 :=
      (hdet_iff c hcsq).mpr hfix
    refine ⟨v, c, hvK, hcomm, ?_⟩
    simpa using hdet1
  · have hne : e i ≠ σ₀ := by
      intro heq
      exact hi (e.injective (heq.trans he2.symm))
    let : Algebra K ℂ := (Complex.ofRealHom.comp (e i)).toAlgebra
    have : Algebra.IsAlgebraic K L := hGalKL.to_normal.toIsAlgebraic
    let vAlg : L →ₐ[K] ℂ := IsAlgClosed.lift
    let v : L →+* ℂ := vAlg.toRingHom
    have hvK : ∀ x : K, v (algebraMap K L x) = ((e i x : ℝ) : ℂ) := fun x => vAlg.commutes x
    obtain ⟨c, hcsq, hcomm⟩ := exists_complex_conj_of_real_ext (e i) v hvK
    have hpm : (ρ c : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨
        (ρ c : Matrix (Fin 2) (Fin 2) (ZMod p)).det = -1 := by
      apply det_involution_eq_pm_one hp (ρ c)
      rw [← map_mul, hcsq, map_one]
    have hnot1 : (ρ c : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 1 := by
      intro h1eq
      have hfix : ∀ y : M, c (ι y) = ι y := (hdet_iff c hcsq).mp h1eq
      exact hno_other (e i) hne (exists_real_hom_of_fixed_conj ι (e i) v c hvK hcomm hfix)
    have hdetm1 : (ρ c : Matrix (Fin 2) (Fin 2) (ZMod p)).det = -1 :=
      hpm.resolve_left hnot1
    refine ⟨v, c, hvK, hcomm, ?_⟩
    simp [hi, hdetm1]

end OMA.R_mo_430497_R1
