import Mathlib

-- Standalone mirror of Batch-21 reduction `mo-67057.R1` (self-contained).

/-!
# MathOverflow 67057: Bounding the number of solutions of the Thue equation

Source: https://mathoverflow.net/questions/67057
Credit: Sudharsan Rajendiran

The question quotes the following conjecture of C. L. Stewart (On the number of solutions of
polynomial congruences and Thue equations, J. Amer. Math. Soc. 4 (1991), 793-835): there is an
absolute constant `c₀` such that for every binary form `F ∈ ℤ[x, y]` with non-zero discriminant and
degree at least three there is a number `C`, depending on `F`, such that for every integer
`h > C` the Thue equation `F(x, y) = h` has at most `c₀` solutions in coprime integers `x, y`.

Conventions: a binary form of degree `r` is a homogeneous `F : MvPolynomial (Fin 2) ℤ` of degree
`r` (variable `0` is `x`, variable `1` is `y`). For `r ≥ 2`, a binary form has non-zero
discriminant exactly when it has no repeated linear factor over `ℂ`, which (in characteristic
zero) is equivalent to `F` being squarefree in `ℚ[x, y]`; we use the latter formulation (it also
excludes `F = 0`). Coprime means `IsCoprime x y` in `ℤ`. At most `c₀` solutions is stated as
the solution set being finite with at most `c₀` elements.
-/

namespace OMA.S_mo_67057

/-- The primitive solutions `(x, y)`, `gcd(x, y) = 1`, of the Thue equation `F(x, y) = h`. -/
def primSols (F : MvPolynomial (Fin 2) ℤ) (h : ℤ) : Set (ℤ × ℤ) :=
  {p | IsCoprime p.1 p.2 ∧ MvPolynomial.eval ![p.1, p.2] F = h}

end OMA.S_mo_67057

/-!
# First Reduction of `mo-67057` (C. L. Stewart 1991 Uniform Thue Equation Conjecture)

MathOverflow 67057 asks for C. L. Stewart's 1991 conjecture (J. Amer. Math. Soc. 4, 793-835):
there is an absolute constant `c₀` such that for every homogeneous binary form
`F ∈ ℤ[x, y]` of degree `r ≥ 3` that is squarefree in `ℚ[x, y]`, there exists `C : ℤ`
(depending on `F`) such that for all `h > C`, the Thue equation `F(x, y) = h` has finitely
many primitive solutions `(x, y)` (`IsCoprime x y`) and at most `c₀` of them.

## Unconditional Structural Core Proved Here

1. **Exact Homogeneity Scaling & Sign Involution (`eval_smul_of_isHomogeneous`,
   `eval_neg_of_isHomogeneous`, `primSols_neg_mem_of_even`)**: proves for every homogeneous binary
   form `F` of degree `r` that `F(t*x, t*y) = t^r * F(x, y)`, `F(-x, -y) = (-1)^r * F(x, y)`,
   and when `r` is even, `(x, y) ↦ (-x, -y)` is a fixed-point-free involution on `primSols F h`.
2. **Exact Axis-Solution Bounds (`zero_zero_not_mem_primSols`, `primSols_axis_ncard_le_four`,
   `primSols_axis_ncard_le_two_of_odd`)**: proves unconditionally that `(0, 0) ∉ primSols F h`,
   at most `4` primitive solutions satisfy `x = 0 ∨ y = 0` for any `F, h`, and at most `2` axis
   solutions exist whenever `r` is odd and `0 < h`.
3. **Rational Dehomogenization Identity (`eval_eq_pow_mul_dehomog`)**: proves for every
   homogeneous binary form `F` of degree `r` and every `y ≠ 0` that
   `(F(x, y) : ℚ) = y^r * f_F(x / y)`, where `f_F(t) = F(t, 1) ∈ ℚ[X]`.
4. **Explicit Box Cardinality Bound (`boundedPrimSols_finite_and_card`)**: embeds
   `{p ∈ primSols F h | max |p.1| |p.2| ≤ B}` into `[-B, B] × [-B, B]` to prove finiteness and
   the explicit cardinality bound `(2 * B + 1) ^ 2`.
5. **Classical Cubic Thue Witness (`thueCubicForm_isHomogeneous`,
   `thueCubicForm_explicit_sols`)**: certifies that `F(x, y) = x^3 - 2*y^3` is homogeneous of
   degree `3` with primitive solutions `(1, 0)` for `h = 1` and `(3, 2)` for `h = 11`.

## Reduction Hypotheses (Zero Implication, Pairwise Independent)

- `H1` (Uniform Bounded-Height Thue Cap — Stewart 1991 open regime): there exists an absolute
  constant `c₀ : ℕ` such that for every degree-`r ≥ 3` squarefree homogeneous binary form `F`,
  there exists `C₁ : ℤ` such that for all `h > C₁`, the height-bounded primitive solution set
  `{p ∈ primSols F h | max p.1.natAbs p.2.natAbs ≤ h.natAbs ^ 2}` has cardinality at most `c₀`.
  Alone says nothing about finiteness or solutions with `max(|x|, |y|) > h^2`.
- `H2` (Large-Height Extinction — per-root Roth corollary for squarefree degree-`r ≥ 3` forms):
  for every degree-`r ≥ 3` squarefree homogeneous binary form `F`, there exists `C₂ : ℤ` such
  that for all `h > C₂`, every primitive solution `(x, y) ∈ primSols F h` satisfies
  `max x.natAbs y.natAbs ≤ h.natAbs ^ 2`. Squarefreeness over `ℚ` guarantees `r` distinct
  complex roots (even for reducible squarefree forms such as `(x^2 - 2*y^2)*x`); Roth's theorem
  with `ε = 1/4` at each irrational root and `|q*x - p*y| ≥ 1` at each rational root yields
  `|F(x, y)| ≥ c_F * M^(r - 9/4) ≥ c_F * M^(3/4)` for large `M = max(|x|, |y|) > M₀(F)`,
  contradicting `|F(x, y)| = h < M^(1/2)` once `h > C₂(F)`. Alone gives finiteness and an
  `O(h^4)` bound, with zero uniform constant `c₀`.
-/

namespace OMA.R_mo_67057_R1

open OMA.S_mo_67057

/-- Uniform cap on primitive solutions of `F(x, y) = h` inside the height box
`max(|x|, |y|) ≤ |h|^2` for all sufficiently large `h`. -/
def H1 : Prop :=
  ∃ c₀ : ℕ, ∀ (r : ℕ) (F : MvPolynomial (Fin 2) ℤ), 3 ≤ r → F.IsHomogeneous r →
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∃ C₁ : ℤ, ∀ h : ℤ, C₁ < h →
      ({p ∈ primSols F h | max p.1.natAbs p.2.natAbs ≤ h.natAbs ^ 2} : Set (ℤ × ℤ)).ncard ≤ c₀

/-- Large-height extinction for squarefree binary forms of degree `r ≥ 3`: for all
`h > C₂(F)`, every primitive solution of `F(x, y) = h` satisfies `max(|x|, |y|) ≤ |h|^2`. -/
def H2 : Prop :=
  ∀ (r : ℕ) (F : MvPolynomial (Fin 2) ℤ), 3 ≤ r → F.IsHomogeneous r →
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∃ C₂ : ℤ, ∀ h : ℤ, C₂ < h → ∀ p ∈ primSols F h, max p.1.natAbs p.2.natAbs ≤ h.natAbs ^ 2

section

/-- Exact homogeneity scaling for binary forms `F ∈ ℤ[x, y]`:
`F(t * x, t * y) = t ^ r * F(x, y)`. -/
theorem eval_smul_of_isHomogeneous {r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous r) (t x y : ℤ) :
    MvPolynomial.eval ![t * x, t * y] F = t ^ r * MvPolynomial.eval ![x, y] F := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 = r := by
    have h1 := hF (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h1
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_pow, mul_pow]
  calc
    MvPolynomial.coeff d F * (t ^ d 0 * x ^ d 0 * (t ^ d 1 * y ^ d 1))
        = (t ^ d 0 * t ^ d 1) * (MvPolynomial.coeff d F * (x ^ d 0 * y ^ d 1)) := by ring
    _ = t ^ (d 0 + d 1) * (MvPolynomial.coeff d F * (x ^ d 0 * y ^ d 1)) := by rw [pow_add]
    _ = t ^ r * (MvPolynomial.coeff d F * (x ^ d 0 * y ^ d 1)) := by rw [hdeg]

/-- Exact sign-flip evaluation `F(-x, -y) = (-1)^r * F(x, y)` for homogeneous binary forms. -/
theorem eval_neg_of_isHomogeneous {r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous r) (x y : ℤ) :
    MvPolynomial.eval ![-x, -y] F = (-1 : ℤ) ^ r * MvPolynomial.eval ![x, y] F := by
  have h := eval_smul_of_isHomogeneous hF (-1) x y
  simpa using h

/-- For even degree `r`, the negation map `(x, y) ↦ (-x, -y)` preserves `primSols F h`. -/
theorem primSols_neg_mem_of_even {r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous r) (heven : Even r) (h x y : ℤ) :
    (x, y) ∈ primSols F h ↔ (-x, -y) ∈ primSols F h := by
  have hneg1 : (-1 : ℤ) ^ r = 1 := Even.neg_one_pow heven
  constructor
  · rintro ⟨⟨a, b, hab⟩, hev⟩
    refine ⟨⟨-a, -b, by linarith⟩, ?_⟩
    rw [eval_neg_of_isHomogeneous hF, hneg1, one_mul, hev]
  · rintro ⟨⟨a, b, hab⟩, hev⟩
    refine ⟨⟨-a, -b, by linarith⟩, ?_⟩
    rw [eval_neg_of_isHomogeneous hF, hneg1, one_mul] at hev
    exact hev

/-- `(0, 0)` is never a primitive solution because `0` and `0` are not coprime in `ℤ`. -/
theorem zero_zero_not_mem_primSols (F : MvPolynomial (Fin 2) ℤ) (h : ℤ) :
    (0, 0) ∉ primSols F h := by
  rintro ⟨hcop, -⟩
  have hu : IsUnit (0 : ℤ) := isCoprime_zero_right.mp hcop
  exact not_isUnit_zero hu

/-- Every axis primitive solution (`x = 0 ∨ y = 0`) lies in `{(1, 0), (-1, 0), (0, 1), (0, -1)}`. -/
theorem primSols_axis_subset (F : MvPolynomial (Fin 2) ℤ) (h : ℤ) :
    (primSols F h ∩ {p | p.1 = 0 ∨ p.2 = 0}) ⊆
      (({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  rintro ⟨x, y⟩ ⟨⟨hcop, -⟩, hx | hy⟩
  · subst hx
    have hu : IsUnit y := isCoprime_zero_left.mp hcop
    rcases Int.isUnit_iff.mp hu with rfl | rfl <;> simp
  · subst hy
    have hu : IsUnit x := isCoprime_zero_right.mp hcop
    rcases Int.isUnit_iff.mp hu with rfl | rfl <;> simp

/-- Unconditional finiteness and `≤ 4` bound on axis primitive solutions for any binary form. -/
theorem primSols_axis_ncard_le_four (F : MvPolynomial (Fin 2) ℤ) (h : ℤ) :
    (primSols F h ∩ {p | p.1 = 0 ∨ p.2 = 0}).Finite ∧
      (primSols F h ∩ {p | p.1 = 0 ∨ p.2 = 0}).ncard ≤ 4 := by
  let S : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}
  have hsub : (primSols F h ∩ {p | p.1 = 0 ∨ p.2 = 0}) ⊆ (S : Set (ℤ × ℤ)) :=
    primSols_axis_subset F h
  refine ⟨S.finite_toSet.subset hsub, ?_⟩
  calc
    (primSols F h ∩ {p | p.1 = 0 ∨ p.2 = 0}).ncard ≤ (S : Set (ℤ × ℤ)).ncard :=
      Set.ncard_le_ncard hsub S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ 4 := by decide

/-- For odd degree `r` and `0 < h`, opposite axis points cannot both satisfy `F(p) = h`,
tightening the axis primitive solution bound to at most `2`. -/
theorem primSols_axis_ncard_le_two_of_odd {r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous r) (hodd : Odd r) {h : ℤ} (hh : 0 < h) :
    (primSols F h ∩ {p | p.1 = 0 ∨ p.2 = 0}).ncard ≤ 2 := by
  have hneg1 : (-1 : ℤ) ^ r = -1 := Odd.neg_one_pow hodd
  let A : Set (ℤ × ℤ) := primSols F h ∩ {p | p.1 = 0 ∨ p.2 = 0}
  let Ax : Set (ℤ × ℤ) := A ∩ ({(1, 0), (-1, 0)} : Set (ℤ × ℤ))
  let Ay : Set (ℤ × ℤ) := A ∩ ({(0, 1), (0, -1)} : Set (ℤ × ℤ))
  have hAx_sub : Ax.Subsingleton := by
    rintro p ⟨⟨⟨-, hp⟩, -⟩, hp2⟩ q ⟨⟨⟨-, hq⟩, -⟩, hq2⟩
    rcases hp2 with rfl | rfl <;> rcases hq2 with rfl | rfl
    · rfl
    · have h1 : MvPolynomial.eval ![-1, 0] F = -MvPolynomial.eval ![1, 0] F := by
        simpa [hneg1] using eval_neg_of_isHomogeneous hF 1 0
      dsimp only at hp hq
      omega
    · have h1 : MvPolynomial.eval ![-1, 0] F = -MvPolynomial.eval ![1, 0] F := by
        simpa [hneg1] using eval_neg_of_isHomogeneous hF 1 0
      dsimp only at hp hq
      omega
    · rfl
  have hAy_sub : Ay.Subsingleton := by
    rintro p ⟨⟨⟨-, hp⟩, -⟩, hp2⟩ q ⟨⟨⟨-, hq⟩, -⟩, hq2⟩
    rcases hp2 with rfl | rfl <;> rcases hq2 with rfl | rfl
    · rfl
    · have h1 : MvPolynomial.eval ![0, -1] F = -MvPolynomial.eval ![0, 1] F := by
        simpa [hneg1] using eval_neg_of_isHomogeneous hF 0 1
      dsimp only at hp hq
      omega
    · have h1 : MvPolynomial.eval ![0, -1] F = -MvPolynomial.eval ![0, 1] F := by
        simpa [hneg1] using eval_neg_of_isHomogeneous hF 0 1
      dsimp only at hp hq
      omega
    · rfl
  have hAx_le : Ax.ncard ≤ 1 := by
    rcases hAx_sub.eq_empty_or_singleton with h0 | ⟨x, hx⟩
    · rw [h0]; simp
    · rw [hx]; simp
  have hAy_le : Ay.ncard ≤ 1 := by
    rcases hAy_sub.eq_empty_or_singleton with h0 | ⟨x, hx⟩
    · rw [h0]; simp
    · rw [hx]; simp
  have hcov : A ⊆ Ax ∪ Ay := by
    intro p hp
    have hmem := primSols_axis_subset F h hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hp, Or.inl rfl⟩
    · exact Or.inl ⟨hp, Or.inr rfl⟩
    · exact Or.inr ⟨hp, Or.inl rfl⟩
    · exact Or.inr ⟨hp, Or.inr rfl⟩
  have hfin : (Ax ∪ Ay).Finite := hAx_sub.finite.union hAy_sub.finite
  calc
    A.ncard ≤ (Ax ∪ Ay).ncard := Set.ncard_le_ncard hcov hfin
    _ ≤ Ax.ncard + Ay.ncard := Set.ncard_union_le Ax Ay
    _ ≤ 1 + 1 := Nat.add_le_add hAx_le hAy_le
    _ = 2 := rfl

/-- Exact rational dehomogenization identity: for homogeneous `F` of degree `r` and `y ≠ 0`,
`(F(x, y) : ℚ) = (y : ℚ) ^ r * (F(X, 1)).eval (x / y)`. -/
theorem eval_eq_pow_mul_dehomog {r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous r) (x y : ℤ) (hy : y ≠ 0) :
    ((MvPolynomial.eval ![x, y] F : ℤ) : ℚ) =
      (y : ℚ) ^ r *
        (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1]
          (MvPolynomial.map (Int.castRingHom ℚ) F)).eval ((x : ℚ) / (y : ℚ)) := by
  have hyq : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hhom_eval :
      (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1]
          (MvPolynomial.map (Int.castRingHom ℚ) F)).eval ((x : ℚ) / (y : ℚ)) =
        MvPolynomial.eval ![(x : ℚ) / (y : ℚ), (1 : ℚ)]
          (MvPolynomial.map (Int.castRingHom ℚ) F) := by
    rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
    have hcomp : (Polynomial.evalRingHom ((x : ℚ) / (y : ℚ))).comp Polynomial.C = RingHom.id ℚ := by
      ext q
      simp
    have hfun :
        (fun i : Fin 2 => (Polynomial.evalRingHom ((x : ℚ) / (y : ℚ))) (![Polynomial.X, 1] i)) =
          ![(x : ℚ) / (y : ℚ), (1 : ℚ)] := by
      ext i
      fin_cases i <;> simp
    rw [hcomp, MvPolynomial.eval₂_id, hfun]
  rw [hhom_eval]
  have hcast :
      ∀ G : MvPolynomial (Fin 2) ℤ,
        ((MvPolynomial.eval ![x, y] G : ℤ) : ℚ) =
          MvPolynomial.eval ![(x : ℚ), (y : ℚ)] (MvPolynomial.map (Int.castRingHom ℚ) G) := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, Int.cast_mul, hp]
      fin_cases i <;> simp
  rw [hcast F, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdF : d ∈ F.support := by
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    intro h0
    apply hd
    rw [MvPolynomial.coeff_map, h0, map_zero]
  have hdeg : d 0 + d 1 = r := by
    have h1 := hF (MvPolynomial.mem_support_iff.mp hdF)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h1
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one]
  rw [div_pow, ← hdeg, pow_add]
  field_simp [hyq]

/-- Unconditional finiteness and `(2 * B + 1)^2` cardinality bound for the height-bounded
primitive solution set `{p ∈ primSols F h | max |p.1| |p.2| ≤ B}`. -/
theorem boundedPrimSols_finite_and_card (F : MvPolynomial (Fin 2) ℤ) (h : ℤ) (B : ℕ) :
    ({p ∈ primSols F h | max p.1.natAbs p.2.natAbs ≤ B} : Set (ℤ × ℤ)).Finite ∧
      ({p ∈ primSols F h | max p.1.natAbs p.2.natAbs ≤ B} : Set (ℤ × ℤ)).ncard ≤
        (2 * B + 1) ^ 2 := by
  let I : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let box : Finset (ℤ × ℤ) := I ×ˢ I
  have hsub :
      ({p ∈ primSols F h | max p.1.natAbs p.2.natAbs ≤ B} : Set (ℤ × ℤ)) ⊆
        (box : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ ⟨-, hmax⟩
    have hx : x.natAbs ≤ B := le_trans (le_max_left _ _) hmax
    have hy : y.natAbs ≤ B := le_trans (le_max_right _ _) hmax
    simp only [box, I, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  have hIcard : I.card = 2 * B + 1 := by
    simp only [I, Int.card_Icc]
    omega
  refine ⟨box.finite_toSet.subset hsub, ?_⟩
  calc
    ({p ∈ primSols F h | max p.1.natAbs p.2.natAbs ≤ B} : Set (ℤ × ℤ)).ncard
        ≤ (box : Set (ℤ × ℤ)).ncard := Set.ncard_le_ncard hsub box.finite_toSet
    _ = box.card := Set.ncard_coe_finset box
    _ = I.card * I.card := Finset.card_product I I
    _ = (2 * B + 1) ^ 2 := by rw [hIcard, sq]

/-- Classical cubic Thue binary form `F(x, y) = x^3 - 2 * y^3` is homogeneous of degree `3`
and admits explicit primitive solutions `(1, 0)` (for `h = 1`) and `(3, 2)` (for `h = 11`). -/
theorem thueCubicForm_witness :
    let F : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 ^ 3 - 2 * MvPolynomial.X 1 ^ 3
    F.IsHomogeneous 3 ∧ (1, 0) ∈ primSols F 1 ∧ (3, 2) ∈ primSols F 11 := by
  dsimp only
  let F : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 ^ 3 - 2 * MvPolynomial.X 1 ^ 3
  have hx : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)
  have hy : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2)
  have hx3 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ 3).IsHomogeneous 3 := by
    simpa using hx.pow 3
  have hy3 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ 3).IsHomogeneous 3 := by
    simpa using hy.pow 3
  have h2y3 :
      (2 * (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ 3).IsHomogeneous 3 := by
    have h2 : (MvPolynomial.C (2 : ℤ) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin 2) (2 : ℤ)
    simpa [MvPolynomial.C_eq_coe_nat] using h2.mul hy3
  refine ⟨hx3.sub h2y3, ?_, ?_⟩
  · refine ⟨isCoprime_one_left, ?_⟩
    simp
  · refine ⟨⟨1, -1, by norm_num⟩, ?_⟩
    simp

end

/-- Main reduction of `mo-67057` from `H1` (uniform bounded-height Thue cap) and `H2`
(Roth large-height extinction `max(|x|, |y|) ≤ |h|^2`). -/
theorem main : H1 → H2 → (
    ∃ c₀ : ℕ, ∀ (r : ℕ) (F : MvPolynomial (Fin 2) ℤ), 3 ≤ r → F.IsHomogeneous r →
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∃ C : ℤ, ∀ h : ℤ, C < h → (primSols F h).Finite ∧ (primSols F h).ncard ≤ c₀) := by
  intro h1 h2
  rcases h1 with ⟨c₀, hc₀⟩
  refine ⟨c₀, fun r F hr hF hsq => ?_⟩
  rcases hc₀ r F hr hF hsq with ⟨C₁, hC₁⟩
  rcases h2 r F hr hF hsq with ⟨C₂, hC₂⟩
  refine ⟨max C₁ C₂, fun h hh => ?_⟩
  have hh1 : C₁ < h := lt_of_le_of_lt (le_max_left _ _) hh
  have hh2 : C₂ < h := lt_of_le_of_lt (le_max_right _ _) hh
  have heq :
      primSols F h = {p ∈ primSols F h | max p.1.natAbs p.2.natAbs ≤ h.natAbs ^ 2} := by
    ext p
    exact ⟨fun hp => ⟨hp, hC₂ h hh2 p hp⟩, fun hp => hp.1⟩
  rw [heq]
  exact ⟨(boundedPrimSols_finite_and_card F h (h.natAbs ^ 2)).1, hC₁ h hh1⟩

end OMA.R_mo_67057_R1
