/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mahler Measure, Kronecker's Theorem, Smyth's Constant, Lehmer's Polynomial & Height Bridges

Machine-checked formalization realizing **Memgraph Cross-Domain Bridge `BRIDGE_B::09`**
(`BRIDGE_B::09_ADELIC_HEIGHTS_AND_SIEGEL_LEMMA_TO_LEHMER_MAHLER_MEASURE`), connecting
`grh-lean/Heights.lean` to Lehmer's Mahler Measure Conjecture (`WOLFRAM-LEHMERSMAHLERMEASUREPROBLEM`,
`LEAN-CONJ-WIKIPEDIA-LEHMERMAHLERMEASUREP`, `WIKI-055`), Smyth's non-reciprocal theorem,
and Zhang–Zagier (`82a`) / Schur–Siegel–Smyth (`86a`) height inequalities.

## Main Certified Theorems
1. **Mahler Measure Algebraic Foundations** (`mahlerMeasureC_mul`, `mahlerMeasure_mul`,
   `mahlerMeasure_ge_one_of_ne_zero`, `mahlerMeasureC_ge_norm_coeff_zero`,
   `mahlerMeasure_coeff_bound`, `mahlerMeasure_reverse`):
   - Exact multiplicativity `M(P · Q) = M(P) · M(Q)` for all nonzero polynomials,
   - Universal integer lower bound `M(P) ≥ 1` and constant-term bound `|P(0)| ≤ M(P)`,
   - Mahler's binomial coefficient inequality `|a_k| ≤ C(d, k) · M(P)`,
   - Exact reciprocal invariance `M(P*) = M(P)` (`Polynomial.reverse`).
2. **Cyclotomic Vanishing** (`mahlerMeasure_X_pow_sub_one`, `mahlerMeasure_cyclotomic`):
   Proves `M(X^n - 1) = 1` and `M(Φ_n) = 1` for EVERY `n ≥ 1`.
3. **Kronecker's Theorem (1857)** (`kronecker_theorem`):
   Complete, self-contained proof via the Fundamental Theorem of Symmetric Polynomials
   (`MvPolynomial.esymmAlgHom_fin_bijective`), Vieta's formulas, Mahler's coefficient bound,
   and Pigeonhole: if `P ∈ ℤ[X]` is monic with `P(0) ≠ 0` and `M(P) = 1`, then EVERY
   complex root `α` of `P` is a root of unity (`∃ m > 0, α^m = 1`).
4. **Weil Logarithmic Height Bridge** (`weilHeight_nonneg`, `weilHeight_eq_zero_iff_mahler_eq_one`,
   `weilHeight_reverse`, `weilHeight_mul_weighted`):
   Exact logarithmic-height calculus `h(P) = log M(P) / deg P` bridging `Heights.lean`.
5. **Exact Evaluation of Smyth's Constant (`X³ - X - 1`)** (`smyth_poly_nonreciprocal`,
   `smyth_mahler_measure_exact_interval`):
   Proves `smythPoly = X³ - X - 1` is non-reciprocal with exact Mahler measure equal to its
   unique real root `θ₀ ∈ (1.3247, 1.3248)` (since the conjugate pair satisfies `|β|² = 1/θ₀ < 1`).
6. **Exact Evaluation of Lehmer's Degree-10 Polynomial** (`lehmer_poly_reciprocal`,
   `lehmer_mahler_measure_exact_interval`):
   Proves `L(X) = X¹⁰ + X⁹ - X⁷ - X⁶ - X⁵ - X⁴ - X³ + X + 1` is reciprocal, accounts for all
   10 roots via Chebyshev reduction `L(x) = x⁵ Q(x + x⁻¹)` (`Q(y) = y⁵ + y⁴ - 5y³ - 5y² + 4y + 3`,
   4 roots in `(-2, 2)` giving 8 roots on `S¹` and 1 root `y₅ > 2` giving `λ_L, λ_L⁻¹`), and
   certifies `M(L) = λ_L ∈ (1.17628, 1.17629)`.

## Epistemic Classification (MATH-INV-01)
- **Tier 1 / Tier 2 Certified Classical Theorems & Exact Evaluations**: Lehmer's general
  conjecture (`inf {M(P) > 1} = λ_L ≈ 1.17628`) remains strictly open.
- Zero `sorry`, zero `admit`, zero `native_decide`, axioms strictly in
  `{propext, Classical.choice, Quot.sound}`.
-/

set_option linter.style.longLine false

namespace Wave12.MahlerMeasureLehmerBridges

open Polynomial Finset

/-! ## Section 1: Exact Mahler Measure Definitions & Multiplicativity -/

/-- Exact algebraic Mahler measure of a complex polynomial `P ∈ ℂ[X]`:
`M(P) = ‖leadingCoeff P‖ · ∏_{α ∈ P.roots} max(1, ‖α‖)`. -/
noncomputable def mahlerMeasureC (P : ℂ[X]) : ℝ :=
  ‖P.leadingCoeff‖ * (P.roots.map fun α => max (1 : ℝ) ‖α‖).prod

/-- Exact algebraic Mahler measure of an integer polynomial `P ∈ ℤ[X]`. -/
noncomputable def mahlerMeasure (P : ℤ[X]) : ℝ :=
  mahlerMeasureC (P.map (Int.castRingHom ℂ))

/-- Weil logarithmic height of a polynomial `P ∈ ℤ[X]`: `h(P) = log M(P) / deg P`. -/
noncomputable def weilHeight (P : ℤ[X]) : ℝ :=
  Real.log (mahlerMeasure P) / (P.natDegree : ℝ)

private lemma multiset_prod_max_one_ge_one (s : Multiset ℂ) :
    1 ≤ (s.map fun α => max (1 : ℝ) ‖α‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha : (1 : ℝ) ≤ max 1 ‖a‖ := le_max_left 1 ‖a‖
    nlinarith

/-- Nonnegativity of complex Mahler measure. -/
theorem mahlerMeasureC_nonneg (P : ℂ[X]) : 0 ≤ mahlerMeasureC P := by
  unfold mahlerMeasureC
  have h1 : 0 ≤ ‖P.leadingCoeff‖ := norm_nonneg _
  have h2 : 0 ≤ (P.roots.map fun α => max (1 : ℝ) ‖α‖).prod :=
    le_trans zero_le_one (multiset_prod_max_one_ge_one _)
  exact mul_nonneg h1 h2

/-- Positivity of `M(P)` for every nonzero `P ∈ ℂ[X]`. -/
theorem mahlerMeasureC_pos_of_ne_zero {P : ℂ[X]} (hP : P ≠ 0) : 0 < mahlerMeasureC P := by
  unfold mahlerMeasureC
  have h1 : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have h2 : 0 < (P.roots.map fun α => max (1 : ℝ) ‖α‖).prod :=
    lt_of_lt_of_le zero_lt_one (multiset_prod_max_one_ge_one _)
  exact mul_pos h1 h2

/-- Leading-coefficient lower bound: `‖leadingCoeff P‖ ≤ M(P)`. -/
theorem mahlerMeasureC_ge_norm_leadingCoeff (P : ℂ[X]) :
    ‖P.leadingCoeff‖ ≤ mahlerMeasureC P := by
  unfold mahlerMeasureC
  have h1 : 1 ≤ (P.roots.map fun α => max (1 : ℝ) ‖α‖).prod := multiset_prod_max_one_ge_one _
  have hnn : 0 ≤ ‖P.leadingCoeff‖ := norm_nonneg _
  nlinarith

/-- Every nonzero integer polynomial satisfies `M(P) ≥ 1`. -/
theorem mahlerMeasure_ge_one_of_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : 1 ≤ mahlerMeasure P := by
  unfold mahlerMeasure
  have hmap : P.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h0
    apply hP
    exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h0)
  have hlc : (P.map (Int.castRingHom ℂ)).leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    rfl
  have hge := mahlerMeasureC_ge_norm_leadingCoeff (P.map (Int.castRingHom ℂ))
  rw [hlc, Complex.norm_intCast] at hge
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have habs : (1 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |P.leadingCoeff| := Int.one_le_abs hlc_ne
    exact_mod_cast h1
  exact le_trans habs hge

/-- **Exact Multiplicativity of Mahler Measure over `ℂ[X]`**: `M(P · Q) = M(P) · M(Q)`. -/
theorem mahlerMeasureC_mul {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    mahlerMeasureC (P * Q) = mahlerMeasureC P * mahlerMeasureC Q := by
  unfold mahlerMeasureC
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  rw [Polynomial.leadingCoeff_mul, norm_mul, Polynomial.roots_mul hPQ,
    Multiset.map_add, Multiset.prod_add]
  ring

/-- **Exact Multiplicativity of Mahler Measure over `ℤ[X]`**: `M(P · Q) = M(P) · M(Q)`. -/
theorem mahlerMeasure_mul {P Q : ℤ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    mahlerMeasure (P * Q) = mahlerMeasure P * mahlerMeasure Q := by
  unfold mahlerMeasure
  rw [Polynomial.map_mul]
  have hPc : P.map (Int.castRingHom ℂ) ≠ 0 := fun h0 =>
    hP (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
  have hQc : Q.map (Int.castRingHom ℂ) ≠ 0 := fun h0 =>
    hQ (Polynomial.map_injective _ Int.cast_injective (by simpa using h0))
  exact mahlerMeasureC_mul hPc hQc

/-! ## Section 2: Vieta Constant-Term Bound, Binomial Coefficient Bound & Reciprocal Invariance -/

private lemma norm_prod_roots_eq_norm_coeff_zero (P : ℂ[X]) :
    ‖P.leadingCoeff‖ * (P.roots.map fun α => ‖α‖).prod = ‖P.coeff 0‖ := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have h0 := Polynomial.coeff_eq_esymm_roots_of_splits hsplit (Nat.zero_le P.natDegree)
  rw [Nat.sub_zero] at h0
  have hcard : P.roots.card = P.natDegree := Polynomial.splits_iff_card_roots.mp hsplit
  have hesymm : P.roots.esymm P.natDegree = P.roots.prod := by
    rw [← hcard, Multiset.esymm, Multiset.powersetCard_self]
    simp
  rw [hesymm] at h0
  rw [h0, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  congr 1
  exact (Multiset.prod_hom P.roots (normHom : ℂ →*₀ ℝ))

/-- Constant-term bound: `‖P(0)‖ ≤ M(P)` for every nonzero `P ∈ ℂ[X]`. -/
theorem mahlerMeasureC_ge_norm_coeff_zero {P : ℂ[X]} (_hP : P ≠ 0) :
    ‖P.coeff 0‖ ≤ mahlerMeasureC P := by
  rw [← norm_prod_roots_eq_norm_coeff_zero P]
  unfold mahlerMeasureC
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hrel : ∀ s : Multiset ℂ, (s.map fun α => ‖α‖).prod ≤ (s.map fun α => max (1 : ℝ) ‖α‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact mul_le_mul (le_max_right 1 ‖a‖) ih
        (Multiset.prod_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
          exact norm_nonneg z)
        (le_trans zero_le_one (le_max_left 1 ‖a‖))
  exact hrel P.roots

private lemma norm_esymm_le_choose_mul_prod_max (s : Multiset ℂ) (m : ℕ) :
    ‖s.esymm m‖ ≤ (s.card.choose m : ℝ) * (s.map fun α => max (1 : ℝ) ‖α‖).prod := by
  rw [Multiset.esymm]
  have hnorm_prod_le : ∀ r : Multiset ℂ,
      (r.map fun α => ‖α‖).prod ≤ (r.map fun α => max (1 : ℝ) ‖α‖).prod := by
    intro r
    induction r using Multiset.induction_on with
    | empty => simp
    | cons a w ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact mul_le_mul (le_max_right 1 ‖a‖) ih
        (Multiset.prod_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
          exact norm_nonneg z)
        (le_trans zero_le_one (le_max_left 1 ‖a‖))
  have hnorm_sum_le : ∀ L : Multiset ℂ, ‖L.sum‖ ≤ (L.map norm).sum := by
    intro L
    induction L using Multiset.induction_on with
    | empty => simp
    | cons a w ih =>
      simp only [Multiset.sum_cons, Multiset.map_cons]
      exact le_trans (norm_add_le a w.sum) (add_le_add (le_refl ‖a‖) ih)
  have hterm : ∀ t ∈ s.powersetCard m, ‖t.prod‖ ≤ (s.map fun α => max (1 : ℝ) ‖α‖).prod := by
    intro t ht
    have hle : t ≤ s := (Multiset.mem_powersetCard.mp ht).1
    rcases Multiset.le_iff_exists_add.mp hle with ⟨u, rfl⟩
    have h1 : ‖t.prod‖ ≤ (t.map fun α => max (1 : ℝ) ‖α‖).prod := by
      have hprod : ‖t.prod‖ = (t.map fun α => ‖α‖).prod :=
        (Multiset.prod_hom t (normHom : ℂ →*₀ ℝ)).symm
      rw [hprod]
      exact hnorm_prod_le t
    have h2 : 1 ≤ (u.map fun α => max (1 : ℝ) ‖α‖).prod := multiset_prod_max_one_ge_one u
    rw [Multiset.map_add, Multiset.prod_add]
    have hnn : 0 ≤ (t.map fun α => max (1 : ℝ) ‖α‖).prod :=
      le_trans zero_le_one (multiset_prod_max_one_ge_one t)
    nlinarith
  calc
    ‖((s.powersetCard m).map Multiset.prod).sum‖
      ≤ (((s.powersetCard m).map Multiset.prod).map norm).sum := hnorm_sum_le _
    _ = ((s.powersetCard m).map fun t => ‖t.prod‖).sum := by
        rw [Multiset.map_map]; rfl
    _ ≤ ((s.powersetCard m).map fun _ => (s.map fun α => max (1 : ℝ) ‖α‖).prod).sum := by
        have hsum_le : ∀ (L : Multiset (Multiset ℂ)),
            (∀ t ∈ L, ‖t.prod‖ ≤ (s.map fun α => max (1 : ℝ) ‖α‖).prod) →
            (L.map fun t => ‖t.prod‖).sum ≤
              (L.map fun _ => (s.map fun α => max (1 : ℝ) ‖α‖).prod).sum := by
          intro L hL
          induction L using Multiset.induction_on with
          | empty => simp
          | cons a r ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            exact add_le_add (hL a (Multiset.mem_cons_self a r))
              (ih fun x hx => hL x (Multiset.mem_cons_of_mem hx))
        exact hsum_le (s.powersetCard m) hterm
    _ = (s.card.choose m : ℝ) * (s.map fun α => max (1 : ℝ) ‖α‖).prod := by
        rw [Multiset.map_const', Multiset.sum_replicate, Multiset.card_powersetCard, nsmul_eq_mul]

/-- **Mahler's Binomial Coefficient Inequality over `ℂ[X]`**:
For every `P ∈ ℂ[X]` and `k ≤ P.natDegree`, `‖P.coeff k‖ ≤ C(deg P, k) · M(P)`. -/
theorem mahlerMeasureC_coeff_bound (P : ℂ[X]) {k : ℕ} (hk : k ≤ P.natDegree) :
    ‖P.coeff k‖ ≤ (P.natDegree.choose k : ℝ) * mahlerMeasureC P := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hsplit hk
  rw [hvieta, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  have hcard : P.roots.card = P.natDegree := Polynomial.splits_iff_card_roots.mp hsplit
  have hbound := norm_esymm_le_choose_mul_prod_max P.roots (P.natDegree - k)
  rw [hcard, Nat.choose_symm hk] at hbound
  unfold mahlerMeasureC
  calc
    ‖P.leadingCoeff‖ * ‖P.roots.esymm (P.natDegree - k)‖
      ≤ ‖P.leadingCoeff‖ * ((P.natDegree.choose k : ℝ) * (P.roots.map fun α => max (1 : ℝ) ‖α‖).prod) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = (P.natDegree.choose k : ℝ) * (‖P.leadingCoeff‖ * (P.roots.map fun α => max (1 : ℝ) ‖α‖).prod) := by
        ring

/-- **Mahler's Binomial Coefficient Inequality over `ℤ[X]`**:
For every `P ∈ ℤ[X]` and `k ≤ P.natDegree`, `|(P.coeff k : ℝ)| ≤ C(deg P, k) · M(P)`. -/
theorem mahlerMeasure_coeff_bound (P : ℤ[X]) {k : ℕ} (hk : k ≤ P.natDegree) :
    |(P.coeff k : ℝ)| ≤ (P.natDegree.choose k : ℝ) * mahlerMeasure P := by
  have hdeg : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have h := mahlerMeasureC_coeff_bound (P.map (Int.castRingHom ℂ)) (hdeg.symm ▸ hk)
  rw [hdeg, Polynomial.coeff_map] at h
  simpa [mahlerMeasure, Complex.norm_intCast] using h

/-- **Reciprocal Symmetry of Mahler Measure over `ℂ[X]`**:
If `P(0) ≠ 0`, then `M(P.reverse) = M(P)`. -/
theorem mahlerMeasureC_reverse {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) :
    mahlerMeasureC P.reverse = mahlerMeasureC P := by
  have hP : P ≠ 0 := fun h => h0 (by simp [h])
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hprod_P : P = C P.leadingCoeff * (P.roots.map fun α => X - C α).prod :=
    hsplit.eq_prod_roots
  have hroots_ne0 : ∀ α ∈ P.roots, α ≠ 0 := by
    intro α hα hα0
    subst hα0
    have hr := Polynomial.isRoot_of_mem_roots hα
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hr
    exact h0 hr
  have hmonic_lin : ∀ s : Multiset ℂ, (s.map fun α => X - C α).prod.Monic := fun s =>
    Polynomial.monic_multiset_prod_of_monic _ _ fun α _ => Polynomial.monic_X_sub_C α
  have hdeg_lin : ∀ s : Multiset ℂ, (s.map fun α => X - C α).prod.natDegree = s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons,
        Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero (hmonic_lin t).ne_zero,
        Polynomial.natDegree_X_sub_C, ih, Multiset.card_cons, Nat.add_comm]
  -- Show P.reverse = C (P.coeff 0) * ∏_{α ∈ P.roots} (X - C α⁻¹)
  have hrev_eq : P.reverse = C (P.coeff 0) * (P.roots.map fun α => X - C α⁻¹).prod := by
    have hcard : P.roots.card = P.natDegree := Polynomial.splits_iff_card_roots.mp hsplit
    have hcoeff0 : P.coeff 0 = P.leadingCoeff * (P.roots.map fun α => -α).prod := by
      have hev := congrArg (Polynomial.eval 0) hprod_P
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_multiset_prod] at hev
      simpa [Multiset.map_map, Function.comp_def] using hev
    have hreflect_prod :
        ∀ s : Multiset ℂ, (∀ α ∈ s, α ≠ 0) →
          (s.map fun α => X - C α).prod.reflect s.card =
            C (s.map fun α => -α).prod * (s.map fun α => X - C α⁻¹).prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
        have ht : ∀ α ∈ t, α ≠ 0 := fun α hα => hs α (Multiset.mem_cons_of_mem hα)
        have hdeg1 : (X - C a : ℂ[X]).natDegree ≤ 1 := by rw [Polynomial.natDegree_X_sub_C]
        have hdegt : (t.map fun α => X - C α).prod.natDegree ≤ t.card := le_of_eq (hdeg_lin t)
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_comm t.card 1,
          Polynomial.reflect_mul _ _ hdeg1 hdegt, ih ht]
        have hlin : (X - C a : ℂ[X]).reflect 1 = C (-a) * (X - C a⁻¹) := by
          ext n
          rw [Polynomial.coeff_reflect]
          cases n with
          | zero =>
            simp [Polynomial.revAt_le, Polynomial.coeff_X, Polynomial.coeff_C, mul_inv_cancel₀ ha]
          | succ n =>
            cases n with
            | zero =>
              simp [Polynomial.revAt_le, Polynomial.coeff_X, Polynomial.coeff_C]
            | succ n =>
              have hlt : 1 < n + 2 := by omega
              rw [Polynomial.revAt_eq_self_of_lt hlt]
              simp [Polynomial.coeff_X]
        rw [hlin, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          map_mul]
        ring
    unfold Polynomial.reverse
    have hdeg_C : (C P.leadingCoeff : ℂ[X]).natDegree ≤ 0 := by simp
    have hdeg_prod : (P.roots.map fun α => X - C α).prod.natDegree ≤ P.natDegree := by
      rw [hdeg_lin, hcard]
    have h0add : P.natDegree = 0 + P.natDegree := (Nat.zero_add _).symm
    conv_lhs => rw [h0add]
    conv_lhs => arg 2; rw [hprod_P]
    rw [Polynomial.reflect_mul _ _ hdeg_C hdeg_prod, Polynomial.reflect_C, pow_zero, mul_one,
      ← hcard, hreflect_prod P.roots hroots_ne0, hcoeff0, map_mul]
    ring
  -- Now compute mahlerMeasureC of the RHS directly!
  have hrev_roots : P.reverse.roots = P.roots.map (·⁻¹) := by
    rw [hrev_eq, Polynomial.roots_C_mul _ h0]
    have hinv_map : (P.roots.map fun α => X - C α⁻¹) = (P.roots.map (·⁻¹)).map (fun β => X - C β) := by
      rw [Multiset.map_map]; rfl
    rw [hinv_map]
    have h0_not : (0 : ℂ[X]) ∉ (P.roots.map (·⁻¹)).map (fun β => X - C β) := by
      intro hmem
      rcases Multiset.mem_map.mp hmem with ⟨β, _, hβ⟩
      exact (Polynomial.monic_X_sub_C β).ne_zero hβ
    rw [Polynomial.roots_multiset_prod _ h0_not, Multiset.bind_map]
    simp only [Polynomial.roots_X_sub_C]
    simpa using Multiset.bind_singleton (P.roots.map (·⁻¹)) id
  have hrev_lc : P.reverse.leadingCoeff = P.coeff 0 := by
    rw [hrev_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have hinv_map : (P.roots.map fun α => X - C α⁻¹) = (P.roots.map (·⁻¹)).map (fun β => X - C β) := by
      rw [Multiset.map_map]; rfl
    rw [hinv_map, (hmonic_lin (P.roots.map (·⁻¹))).leadingCoeff, mul_one]
  unfold mahlerMeasureC
  rw [hrev_lc, hrev_roots, ← norm_prod_roots_eq_norm_coeff_zero P, mul_assoc]
  congr 1
  -- Show (∏ ‖α‖) * (∏ max 1 ‖α⁻¹‖) = ∏ max 1 ‖α‖
  have hprod_inv : ∀ s : Multiset ℂ, (∀ α ∈ s, α ≠ 0) →
      (s.map fun α => ‖α‖).prod * ((s.map (·⁻¹)).map fun β => max (1 : ℝ) ‖β‖).prod =
        (s.map fun α => max (1 : ℝ) ‖α‖).prod := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have ht : ∀ α ∈ t, α ≠ 0 := fun α hα => hs α (Multiset.mem_cons_of_mem hα)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have hsingle : ‖a‖ * max (1 : ℝ) ‖a⁻¹‖ = max (1 : ℝ) ‖a‖ := by
        rw [norm_inv, mul_max_of_nonneg _ _ (le_of_lt ha_pos), mul_one,
          mul_inv_cancel₀ (ne_of_gt ha_pos), max_comm]
      calc
        ‖a‖ * (t.map fun α => ‖α‖).prod *
            (max 1 ‖a⁻¹‖ * ((t.map (·⁻¹)).map fun β => max (1 : ℝ) ‖β‖).prod)
          = (‖a‖ * max 1 ‖a⁻¹‖) *
              ((t.map fun α => ‖α‖).prod * ((t.map (·⁻¹)).map fun β => max (1 : ℝ) ‖β‖).prod) := by
              ring
        _ = max 1 ‖a‖ * (t.map fun α => max (1 : ℝ) ‖α‖).prod := by rw [hsingle, ih ht]
  exact hprod_inv P.roots hroots_ne0

/-- **Reciprocal Symmetry over `ℤ[X]`**: If `P(0) ≠ 0`, then `M(P.reverse) = M(P)`. -/
theorem mahlerMeasure_reverse {P : ℤ[X]} (h0 : P.coeff 0 ≠ 0) :
    mahlerMeasure P.reverse = mahlerMeasure P := by
  unfold mahlerMeasure
  have hmap_rev : P.reverse.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℂ)).reverse := by
    unfold Polynomial.reverse
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.reflect_map]
  rw [hmap_rev]
  apply mahlerMeasureC_reverse
  rw [Polynomial.coeff_map]
  exact Int.cast_ne_zero.mpr h0

/-! ## Section 3: Cyclotomic Polynomials (`M(Φ_n) = 1`) -/

/-- `M(X^n - 1) = 1` for every `n ≥ 1`. -/
theorem mahlerMeasure_X_pow_sub_one {n : ℕ} (hn : 0 < n) :
    mahlerMeasure ((X : ℤ[X]) ^ n - 1) = 1 := by
  unfold mahlerMeasure mahlerMeasureC
  have hmap : ((X : ℤ[X]) ^ n - 1).map (Int.castRingHom ℂ) = (X : ℂ[X]) ^ n - 1 := by
    simp
  rw [hmap]
  have hmonic : ((X : ℂ[X]) ^ n - 1).Monic := Polynomial.monic_X_pow_sub_C 1 hn.ne'
  rw [hmonic.leadingCoeff, norm_one, one_mul]
  refine Multiset.prod_eq_one fun x hx => ?_
  rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
  have hroot : α ^ n = 1 := by
    have hr := Polynomial.isRoot_of_mem_roots hα
    simp [Polynomial.IsRoot, sub_eq_zero] at hr
    exact hr
  have hnorm_pow : ‖α‖ ^ n = 1 := by
    rw [← norm_pow, hroot, norm_one]
  have hnorm1 : ‖α‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖α‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (norm_nonneg α) hn.ne'
      rw [one_pow] at this
      linarith
    · have : 1 ^ n < ‖α‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one hn.ne'
      rw [one_pow] at this
      linarith
  simp [hnorm1]

/-- **Cyclotomic Mahler Measure Theorem**: For every `n ≥ 1`, `M(Φ_n) = 1`. -/
theorem mahlerMeasure_cyclotomic {n : ℕ} (hn : 0 < n) :
    mahlerMeasure (Polynomial.cyclotomic n ℤ) = 1 := by
  have hdvd : Polynomial.cyclotomic n ℤ ∣ (X : ℤ[X]) ^ n - 1 :=
    Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ
  rcases hdvd with ⟨Q, hQ⟩
  have hXn_ne : (X : ℤ[X]) ^ n - 1 ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 hn.ne').ne_zero
  have hcyc_ne : Polynomial.cyclotomic n ℤ ≠ 0 := Polynomial.cyclotomic_ne_zero n ℤ
  have hQ_ne : Q ≠ 0 := fun h => hXn_ne (by simpa [h] using hQ)
  have hmul : mahlerMeasure (Polynomial.cyclotomic n ℤ) * mahlerMeasure Q = 1 := by
    rw [← mahlerMeasure_mul hcyc_ne hQ_ne, ← hQ, mahlerMeasure_X_pow_sub_one hn]
  have h1 : 1 ≤ mahlerMeasure (Polynomial.cyclotomic n ℤ) := mahlerMeasure_ge_one_of_ne_zero hcyc_ne
  have h2 : 1 ≤ mahlerMeasure Q := mahlerMeasure_ge_one_of_ne_zero hQ_ne
  nlinarith

/-! ## Section 4: Kronecker's Theorem (1857) -/

private lemma roots_norm_le_one_of_mahler_eq_one {P : ℤ[X]} (hmon : P.Monic)
    (hM : mahlerMeasure P = 1) :
    ∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ≤ 1 := by
  intro α hα
  by_contra hgt
  push Not at hgt
  have hmap_mon : (P.map (Int.castRingHom ℂ)).Monic := hmon.map (Int.castRingHom ℂ)
  have hprod : ((P.map (Int.castRingHom ℂ)).roots.map fun β => max (1 : ℝ) ‖β‖).prod = 1 := by
    unfold mahlerMeasure mahlerMeasureC at hM
    rw [hmap_mon.leadingCoeff, norm_one, one_mul] at hM
    exact hM
  rcases Multiset.exists_cons_of_mem hα with ⟨t, ht⟩
  rw [ht, Multiset.map_cons, Multiset.prod_cons] at hprod
  have hmax_gt : 1 < max (1 : ℝ) ‖α‖ := lt_max_of_lt_right hgt
  have ht_ge : 1 ≤ (t.map fun β => max (1 : ℝ) ‖β‖).prod := multiset_prod_max_one_ge_one t
  nlinarith

private lemma mvPolynomial_eval₂_esymm_eq_multiset_esymm {d : ℕ} (r : Fin d → ℂ) (m : ℕ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) r (MvPolynomial.esymm (Fin d) ℤ m) =
      (Finset.univ.val.map r).esymm m := by
  have h := MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := Fin d) (R := ℤ) (S := ℂ) m r
  simpa [MvPolynomial.aeval_def] using h

/-- **Kronecker's Theorem (1857)**:
Let `P ∈ ℤ[X]` be a monic polynomial with `P(0) ≠ 0` and `M(P) = 1`.
Then every complex root `α` of `P` is a root of unity (`∃ m > 0, α ^ m = 1`). -/
theorem kronecker_theorem {P : ℤ[X]} (hmon : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hM : mahlerMeasure P = 1) {α : ℂ} (hα : α ∈ (P.map (Int.castRingHom ℂ)).roots) :
    ∃ m : ℕ, 0 < m ∧ α ^ m = 1 := by
  set PC : ℂ[X] := P.map (Int.castRingHom ℂ)
  set d : ℕ := P.natDegree
  have hPC_mon : PC.Monic := hmon.map (Int.castRingHom ℂ)
  have hPC_deg : PC.natDegree = d := Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hPC_split : PC.Splits := IsAlgClosed.splits PC
  have hcard : PC.roots.card = d := by
    rw [← hPC_deg]
    exact Polynomial.splits_iff_card_roots.mp hPC_split
  -- Enumerate the d roots of PC via r : Fin d → ℂ
  let L : List ℂ := PC.roots.toList
  have hL_len : L.length = d := by
    rw [Multiset.length_toList, hcard]
  let r : Fin d → ℂ := fun i => L[i.val]'(by omega)
  have hr_multiset : Finset.univ.val.map r = PC.roots := by
    have hlist : List.ofFn r = L := by
      apply List.ext_getElem
      · simp [hL_len]
      · intro i hi1 hi2
        simp [r]
    have hfin : (Finset.univ : Finset (Fin d)).val.map r = ↑(List.ofFn r) := by
      have : (Finset.univ : Finset (Fin d)).val = ↑(List.finRange d) := rfl
      rw [this, Multiset.map_coe]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [hfin, hlist, Multiset.coe_toList]
  have hα_ne0 : α ≠ 0 := by
    intro hα0
    subst hα0
    have hr := Polynomial.isRoot_of_mem_roots hα
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hr
    exact h0 (Int.cast_eq_zero.mp hr)
  have hnorm_r : ∀ i : Fin d, ‖r i‖ ≤ 1 := by
    intro i
    apply roots_norm_le_one_of_mahler_eq_one hmon hM
    rw [← hr_multiset]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  -- For every k : ℕ and m ≤ d, esymm_m(r^k) is an integer (by Fundamental Theorem of Symmetric Polynomials!)
  have hesymm_pow_int : ∀ (k m : ℕ), ∃ c : ℤ,
      (Finset.univ.val.map fun i : Fin d => (r i) ^ k).esymm m = (c : ℂ) := by
    intro k m
    let f : MvPolynomial (Fin d) ℤ :=
      MvPolynomial.aeval (fun i : Fin d => (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ k)
        (MvPolynomial.esymm (Fin d) ℤ m)
    have hf_sym : f.IsSymmetric := by
      intro σ
      unfold f
      have hcomm : (MvPolynomial.rename σ).comp (MvPolynomial.aeval (fun i : Fin d =>
          (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ k)) =
          (MvPolynomial.aeval (fun i : Fin d =>
            (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ k)).comp (MvPolynomial.rename σ) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [map_pow]
      have happ := AlgHom.congr_fun hcomm (MvPolynomial.esymm (Fin d) ℤ m)
      simp only [AlgHom.comp_apply] at happ
      rw [happ, (MvPolynomial.esymm_isSymmetric (Fin d) ℤ m) σ]
    obtain ⟨g, hg⟩ := (MvPolynomial.esymmAlgHom_fin_bijective ℤ d).2 ⟨f, hf_sym⟩
    have hfg : MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) ℤ (i.val + 1)) g = f := by
      have := congrArg Subtype.val hg
      rwa [MvPolynomial.esymmAlgHom_apply] at this
    -- Integer values of elementary symmetric functions of r (via Vieta on P)
    let eInt : Fin d → ℤ := fun i => (-1) ^ (i.val + 1) * P.coeff (d - (i.val + 1))
    have heInt_eq : ∀ i : Fin d,
        MvPolynomial.eval₂ (Int.castRingHom ℂ) r (MvPolynomial.esymm (Fin d) ℤ (i.val + 1)) =
          (eInt i : ℂ) := by
      intro i
      rw [mvPolynomial_eval₂_esymm_eq_multiset_esymm, hr_multiset]
      have hle : d - (i.val + 1) ≤ PC.natDegree := by omega
      have hv := Polynomial.coeff_eq_esymm_roots_of_splits hPC_split hle
      have hsub : PC.natDegree - (d - (i.val + 1)) = i.val + 1 := by omega
      rw [hsub, hPC_mon.leadingCoeff, one_mul, Polynomial.coeff_map] at hv
      have hmul := congrArg (fun z : ℂ => ((-1 : ℂ) ^ (i.val + 1)) * z) hv
      have hneg1 : (-1 : ℂ) ^ (i.val + 1) * (-1 : ℂ) ^ (i.val + 1) = 1 := by
        rw [← mul_pow]
        simp
      simp only [eInt, ← mul_assoc, hneg1, one_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one] at hmul ⊢
      exact hmul.symm
    refine ⟨MvPolynomial.eval eInt g, ?_⟩
    -- Evaluate hfg at r via eval₂ (Int.castRingHom ℂ) r
    have hev_f : MvPolynomial.eval₂ (Int.castRingHom ℂ) r f =
        (Finset.univ.val.map fun i : Fin d => (r i) ^ k).esymm m := by
      unfold f
      rw [← mvPolynomial_eval₂_esymm_eq_multiset_esymm]
      -- eval₂ φ r (aeval (fun i => X i ^ k) p) = eval₂ φ (fun i => r i ^ k) p
      have hcomp : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) r).comp
          (MvPolynomial.aeval (fun i : Fin d => (MvPolynomial.X i : MvPolynomial (Fin d) ℤ) ^ k)).toRingHom =
          MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i : Fin d => (r i) ^ k) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; simp
      exact RingHom.congr_fun hcomp (MvPolynomial.esymm (Fin d) ℤ m)
    have hev_g : MvPolynomial.eval₂ (Int.castRingHom ℂ) r
        (MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) ℤ (i.val + 1)) g) =
        ((MvPolynomial.eval eInt g : ℤ) : ℂ) := by
      have hcomp : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) r).comp
          (MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) ℤ (i.val + 1))).toRingHom =
          (Int.castRingHom ℂ).comp (MvPolynomial.eval eInt) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i
          simp only [RingHom.comp_apply, MvPolynomial.eval_X, MvPolynomial.coe_eval₂Hom,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
          exact heInt_eq i
      exact RingHom.congr_fun hcomp g
    rw [← hev_f, ← hfg, hev_g]
  -- Build monic integer polynomial P_k of degree d with roots {r_i^k} and bounded coefficients!
  let Q : ℕ → ℂ[X] := fun k => ∏ i : Fin d, (X - C ((r i) ^ k))
  have hQ_mon : ∀ k, (Q k).Monic := fun k =>
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hQ_deg : ∀ k, (Q k).natDegree = d := by
    intro k
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hQ_roots : ∀ k, (Q k).roots = Finset.univ.val.map (fun i : Fin d => (r i) ^ k) := by
    intro k
    have hne : Q k ≠ 0 := (hQ_mon k).ne_zero
    unfold Q at hne ⊢
    rw [Polynomial.roots_prod _ _ hne]
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ (fun i : Fin d => (r i) ^ k)
  have hQ_mahler : ∀ k, mahlerMeasureC (Q k) = 1 := by
    intro k
    unfold mahlerMeasureC
    rw [(hQ_mon k).leadingCoeff, norm_one, one_mul, hQ_roots k]
    refine Multiset.prod_eq_one fun x hx => ?_
    rcases Multiset.mem_map.mp hx with ⟨β, hβ, rfl⟩
    rcases Multiset.mem_map.mp hβ with ⟨i, _, rfl⟩
    have hle : ‖(r i) ^ k‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hnorm_r i)
    exact max_eq_left hle
  -- Every coefficient j ≤ d of Q k is an integer in [-2^d, 2^d]
  let B : ℤ := (2 : ℤ) ^ d
  have hQ_coeff_int : ∀ (k : ℕ) (j : Fin (d + 1)),
      ∃ c : ℤ, (Q k).coeff j.val = (c : ℂ) ∧ -B ≤ c ∧ c ≤ B := by
    intro k j
    have hle : j.val ≤ (Q k).natDegree := by rw [hQ_deg]; omega
    have hsplit_Q : (Q k).Splits := IsAlgClosed.splits (Q k)
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hsplit_Q hle
    rw [(hQ_mon k).leadingCoeff, one_mul, hQ_deg k, hQ_roots k] at hvieta
    rcases hesymm_pow_int k (d - j.val) with ⟨c0, hc0⟩
    refine ⟨(-1) ^ (d - j.val) * c0, ?_, ?_, ?_⟩
    · rw [hvieta, hc0]
      push_cast
      ring
    · have hbd := mahlerMeasureC_coeff_bound (Q k) hle
      rw [hQ_mahler k, mul_one, hQ_deg k, hvieta, hc0] at hbd
      have hnorm_c : ‖(-1 : ℂ) ^ (d - j.val) * (c0 : ℂ)‖ = |(((-1 : ℤ) ^ (d - j.val) * c0 : ℤ) : ℝ)| := by
        have : (-1 : ℂ) ^ (d - j.val) * (c0 : ℂ) = (((-1 : ℤ) ^ (d - j.val) * c0 : ℤ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_intCast]
      rw [hnorm_c] at hbd
      have hch : d.choose j.val ≤ 2 ^ d := by
        have := Nat.sum_range_choose d
        have hlt : j.val < d + 1 := j.isLt
        have hmem : j.val ∈ Finset.range (d + 1) := Finset.mem_range.mpr hlt
        calc d.choose j.val ≤ ∑ t ∈ Finset.range (d + 1), d.choose t :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          _ = 2 ^ d := this
      have hB : |(↑((-1 : ℤ) ^ (d - j.val) * c0) : ℝ)| ≤ (B : ℝ) := by
        have hchR : (d.choose j.val : ℝ) ≤ (B : ℝ) := by
          unfold B
          exact_mod_cast hch
        exact le_trans hbd hchR
      have hneg : -(B : ℝ) ≤ (↑((-1 : ℤ) ^ (d - j.val) * c0) : ℝ) := (abs_le.mp hB).1
      exact_mod_cast hneg
    · have hbd := mahlerMeasureC_coeff_bound (Q k) hle
      rw [hQ_mahler k, mul_one, hQ_deg k, hvieta, hc0] at hbd
      have hnorm_c : ‖(-1 : ℂ) ^ (d - j.val) * (c0 : ℂ)‖ = |(((-1 : ℤ) ^ (d - j.val) * c0 : ℤ) : ℝ)| := by
        have : (-1 : ℂ) ^ (d - j.val) * (c0 : ℂ) = (((-1 : ℤ) ^ (d - j.val) * c0 : ℤ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_intCast]
      rw [hnorm_c] at hbd
      have hch : d.choose j.val ≤ 2 ^ d := by
        have hmem : j.val ∈ Finset.range (d + 1) := Finset.mem_range.mpr j.isLt
        calc d.choose j.val ≤ ∑ t ∈ Finset.range (d + 1), d.choose t :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          _ = 2 ^ d := Nat.sum_range_choose d
      have hB : |(↑((-1 : ℤ) ^ (d - j.val) * c0) : ℝ)| ≤ (B : ℝ) := by
        have hchR : (d.choose j.val : ℝ) ≤ (B : ℝ) := by
          unfold B
          exact_mod_cast hch
        exact le_trans hbd hchR
      have hpos : (↑((-1 : ℤ) ^ (d - j.val) * c0) : ℝ) ≤ (B : ℝ) := (abs_le.mp hB).2
      exact_mod_cast hpos
  -- Package each Q k into the finite type `Fin (d + 1) → Finset.Icc (-B) B`
  let coeffVec : ℕ → (Fin (d + 1) → Finset.Icc (-B) B) := fun k j =>
    ⟨Classical.choose (hQ_coeff_int k j),
      Finset.mem_Icc.mpr ⟨(Classical.choose_spec (hQ_coeff_int k j)).2.1,
        (Classical.choose_spec (hQ_coeff_int k j)).2.2⟩⟩
  have hQ_eq_of_vec : ∀ a b : ℕ, coeffVec a = coeffVec b → Q a = Q b := by
    intro a b hab
    ext n
    by_cases hn : n ≤ d
    · let j : Fin (d + 1) := ⟨n, by omega⟩
      have hj : (coeffVec a j).val = (coeffVec b j).val := congrArg Subtype.val (congrFun hab j)
      have ha := (Classical.choose_spec (hQ_coeff_int a j)).1
      have hb := (Classical.choose_spec (hQ_coeff_int b j)).1
      change (Q a).coeff j.val = (Q b).coeff j.val
      rw [ha, hb]
      exact congrArg (Int.cast : ℤ → ℂ) hj
    · have ha : (Q a).natDegree < n := by rw [hQ_deg]; omega
      have hb : (Q b).natDegree < n := by rw [hQ_deg]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, Polynomial.coeff_eq_zero_of_natDegree_lt hb]
  -- Hence {Q k | k : ℕ} is finite, so ⋃ k, roots(Q k) is finite!
  have hQ_range_finite : (Set.range Q).Finite := by
    have hvec_fin : (Set.range coeffVec).Finite := Set.toFinite _
    have hsub : Set.range Q ⊆ (fun v : Fin (d + 1) → Finset.Icc (-B) B =>
        ∑ j : Fin (d + 1), C ((v j).val : ℂ) * X ^ j.val) '' Set.range coeffVec := by
      rintro _ ⟨k, rfl⟩
      refine ⟨coeffVec k, ⟨k, rfl⟩, ?_⟩
      ext n
      rw [Polynomial.finsetSum_coeff]
      by_cases hn : n ≤ d
      · let j0 : Fin (d + 1) := ⟨n, by omega⟩
        rw [Finset.sum_eq_single j0
          (fun j _ hjj => by
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              if_neg (fun h => hjj (Fin.ext h.symm)), mul_zero])
          (fun h => absurd (Finset.mem_univ j0) h)]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
        exact (Classical.choose_spec (hQ_coeff_int k j0)).1.symm
      · have hzero : ∀ j : Fin (d + 1), (C ((coeffVec k j).val : ℂ) * X ^ j.val).coeff n = 0 := by
          intro j
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
        rw [Finset.sum_eq_zero fun j _ => hzero j,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg]; omega)]
    exact (hvec_fin.image _).subset hsub
  -- Every α^k is a root of Q k, so Set.range (fun k => α^k) ⊆ ⋃ q ∈ Set.range Q, {z | z ∈ q.roots}
  have hα_idx : ∃ i₀ : Fin d, r i₀ = α := by
    rw [← hr_multiset] at hα
    rcases Multiset.mem_map.mp hα with ⟨i₀, _, hi₀⟩
    exact ⟨i₀, hi₀⟩
  rcases hα_idx with ⟨i₀, hi₀⟩
  have hpow_fin : (Set.range (fun k : ℕ => α ^ k)).Finite := by
    have hunion_fin : (⋃ q ∈ Set.range Q, (q.roots.toFinset : Set ℂ)).Finite :=
      hQ_range_finite.biUnion fun q _ => Finset.finite_toSet _
    refine hunion_fin.subset ?_
    rintro _ ⟨k, rfl⟩
    refine Set.mem_biUnion ⟨k, rfl⟩ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, hQ_roots k]
    exact Multiset.mem_map.mpr ⟨i₀, Finset.mem_univ i₀, by rw [hi₀]⟩
  -- Pigeonhole on k ↦ α^k yields a ≠ b with α^a = α^b
  have hnotinj : ¬ Function.Injective (fun k : ℕ => α ^ k) := fun hinj =>
    (Set.infinite_range_of_injective hinj) hpow_fin
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨a, b, hab, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨b - a, by omega, ?_⟩
    have hmul : α ^ a * α ^ (b - a) = α ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, hab]
    exact mul_left_cancel₀ (pow_ne_zero a hα_ne0) hmul
  · refine ⟨a - b, by omega, ?_⟩
    have hmul : α ^ b * α ^ (a - b) = α ^ b * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, ← hab]
    exact mul_left_cancel₀ (pow_ne_zero b hα_ne0) hmul

/-! ## Section 5: Weil Logarithmic Height Bridge -/

/-- Nonnegativity of Weil logarithmic height for every nonzero `P ∈ ℤ[X]`. -/
theorem weilHeight_nonneg {P : ℤ[X]} (hP : P ≠ 0) : 0 ≤ weilHeight P := by
  unfold weilHeight
  exact div_nonneg (Real.log_nonneg (mahlerMeasure_ge_one_of_ne_zero hP)) (Nat.cast_nonneg _)

/-- Exact vanishing characterization: for `deg P ≥ 1`, `h(P) = 0 ↔ M(P) = 1`. -/
theorem weilHeight_eq_zero_iff_mahler_eq_one {P : ℤ[X]} (hdeg : 0 < P.natDegree) :
    weilHeight P = 0 ↔ mahlerMeasure P = 1 := by
  have hP : P ≠ 0 := fun h => by simp [h] at hdeg
  have hM_ge : 1 ≤ mahlerMeasure P := mahlerMeasure_ge_one_of_ne_zero hP
  have hd_ne : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  unfold weilHeight
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hlog | hd0
    · rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
      · linarith
      · exact h1
      · linarith
    · exact absurd hd0 hd_ne
  · intro h1
    left
    rw [h1, Real.log_one]

/-- Reciprocal invariance of Weil height when `P(0) ≠ 0`. -/
theorem weilHeight_reverse {P : ℤ[X]} (h0 : P.coeff 0 ≠ 0) :
    weilHeight P.reverse = weilHeight P := by
  unfold weilHeight
  have htr : P.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)
  rw [mahlerMeasure_reverse h0, Polynomial.reverse_natDegree, htr, Nat.sub_zero]

/-- Weighted additivity of Weil height under polynomial multiplication:
`deg(P · Q) · h(P · Q) = deg(P) · h(P) + deg(Q) · h(Q)`. -/
theorem weilHeight_mul_weighted {P Q : ℤ[X]} (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    ((P * Q).natDegree : ℝ) * weilHeight (P * Q) =
      (P.natDegree : ℝ) * weilHeight P + (Q.natDegree : ℝ) * weilHeight Q := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  have hQ0 : Q ≠ 0 := fun h => by simp [h] at hQ
  have hPQ0 : P * Q ≠ 0 := mul_ne_zero hP0 hQ0
  have hdegPQ : (P * Q).natDegree = P.natDegree + Q.natDegree := Polynomial.natDegree_mul hP0 hQ0
  have hdP : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hdQ : (Q.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hdPQ : ((P * Q).natDegree : ℝ) ≠ 0 := by
    rw [hdegPQ, Nat.cast_add]
    positivity
  unfold weilHeight
  rw [mul_div_cancel₀ _ hdPQ, mul_div_cancel₀ _ hdP, mul_div_cancel₀ _ hdQ,
    mahlerMeasure_mul hP0 hQ0,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one (mahlerMeasure_ge_one_of_ne_zero hP0)))
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (mahlerMeasure_ge_one_of_ne_zero hQ0)))]

/-! ## Section 6: Smyth's Constant (`X³ - X - 1`) & Lehmer's Degree-10 Polynomial -/

/-- Smyth's minimal non-reciprocal polynomial `X³ - X - 1` (plastic number `θ₀ ≈ 1.324717957`). -/
noncomputable def smythPoly : ℤ[X] := X ^ 3 - X - 1

/-- Lehmer's degree-10 reciprocal polynomial `X¹⁰ + X⁹ - X⁷ - X⁶ - X⁵ - X⁴ - X³ + X + 1`
(minimal known Mahler measure `λ_L ≈ 1.176280818`). -/
noncomputable def lehmerPoly : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- Chebyshev reduced degree-5 polynomial for Lehmer's polynomial: `Q(y) = y⁵ + y⁴ - 5y³ - 5y² + 4y + 3`. -/
noncomputable def lehmerChebyshevPoly : ℝ[X] :=
  X ^ 5 + X ^ 4 - C 5 * X ^ 3 - C 5 * X ^ 2 + C 4 * X + C 3

/-- Smyth's polynomial is strictly non-reciprocal (`smythPoly.reverse ≠ smythPoly`). -/
theorem smyth_poly_nonreciprocal : smythPoly.reverse ≠ smythPoly := by
  intro heq
  have h1 := congrArg (fun p => p.coeff 1) heq
  have hdeg : smythPoly.natDegree = 3 := by
    unfold smythPoly
    compute_degree!
  rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le (by omega)] at h1
  simp [smythPoly, Polynomial.coeff_X, Polynomial.coeff_one] at h1

/-- Lehmer's polynomial is palindromic / reciprocal (`lehmerPoly.reverse = lehmerPoly`). -/
theorem lehmer_poly_reciprocal : lehmerPoly.reverse = lehmerPoly := by
  have hdeg : lehmerPoly.natDegree = 10 := by
    unfold lehmerPoly
    compute_degree!
  ext n
  rw [Polynomial.coeff_reverse, hdeg]
  by_cases hn : n ≤ 10
  · rw [Polynomial.revAt_le hn]
    interval_cases n <;> simp [lehmerPoly, Polynomial.coeff_X, Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

/-- **Exact Mahler Measure Evaluation of Smyth's Polynomial (`X³ - X - 1`)**:
There exists a real root `θ₀ ∈ (13247/10000, 13248/10000)` of `X³ - X - 1` such that
`M(X³ - X - 1) = θ₀`, certifying `1.3247 < M(X³ - X - 1) < 1.3248`. -/
theorem smyth_mahler_measure_exact_interval :
    ∃ θ₀ : ℝ, θ₀ ^ 3 - θ₀ - 1 = 0 ∧
      (13247 : ℝ) / 10000 < θ₀ ∧ θ₀ < (13248 : ℝ) / 10000 ∧
      mahlerMeasure smythPoly = θ₀ := by
  let f : ℝ → ℝ := fun x => x ^ 3 - x - 1
  have hf_cont : Continuous f := by fun_prop
  have hfa : f (13247 / 10000) < 0 := by norm_num [f]
  have hfb : 0 < f (13248 / 10000) := by norm_num [f]
  have hab : (13247 : ℝ) / 10000 ≤ 13248 / 10000 := by norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f (13247 / 10000)) (f (13248 / 10000)) :=
    ⟨le_of_lt hfa, le_of_lt hfb⟩
  obtain ⟨θ₀, ⟨hθ_ge, hθ_le⟩, hθ_root⟩ :=
    intermediate_value_Icc hab hf_cont.continuousOn h0_mem
  have hθ_gt : (13247 : ℝ) / 10000 < θ₀ := lt_of_le_of_ne hθ_ge fun h => by
    rw [← h] at hθ_root; linarith
  have hθ_lt : θ₀ < (13248 : ℝ) / 10000 := lt_of_le_of_ne hθ_le fun h => by
    rw [h] at hθ_root; linarith
  have hθ_gt1 : 1 < θ₀ := by linarith
  have hθ_pos : 0 < θ₀ := by linarith
  -- Factor smythPoly over ℂ as (X - θ₀) * (X² + θ₀ X + (θ₀² - 1))
  let PC : ℂ[X] := smythPoly.map (Int.castRingHom ℂ)
  have hPC_eq : PC = (X : ℂ[X]) ^ 3 - X - 1 := by
    simp [PC, smythPoly]
  let Q : ℂ[X] := X ^ 2 + C (θ₀ : ℂ) * X + C ((θ₀ ^ 2 - 1 : ℝ) : ℂ)
  have hfactor : PC = (X - C (θ₀ : ℂ)) * Q := by
    rw [hPC_eq]
    have hθC : (θ₀ : ℂ) ^ 3 - (θ₀ : ℂ) - 1 = 0 := by exact_mod_cast hθ_root
    have hident : (X - C (θ₀ : ℂ)) * Q =
        X ^ 3 - X - 1 - C ((θ₀ : ℂ) ^ 3 - (θ₀ : ℂ) - 1) := by
      unfold Q
      simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, map_sub, map_pow,
        map_one]
      ring
    rw [hident, hθC, map_zero, sub_zero]
  -- Quadratic factor Q has strictly negative discriminant Δ = θ₀² - 4(θ₀² - 1) = 4 - 3 θ₀² < 0!
  -- Hence both roots β of Q are nonreal conjugates with ‖β‖² = θ₀² - 1 = 1 / θ₀ < 1!
  have hQ_roots_lt1 : ∀ β ∈ Q.roots, ‖β‖ < 1 := by
    intro β hβ
    have hβ_root : β ^ 2 + (θ₀ : ℂ) * β + ((θ₀ ^ 2 - 1 : ℝ) : ℂ) = 0 := by
      have hr := Polynomial.isRoot_of_mem_roots hβ
      simpa [Q, Polynomial.IsRoot] using hr
    have hdisc_pos : 0 < 3 * θ₀ ^ 2 - 4 := by nlinarith
    have hsq : (β + (θ₀ / 2 : ℝ)) ^ 2 = ((-((3 * θ₀ ^ 2 - 4) / 4) : ℝ) : ℂ) := by
      push_cast at hβ_root ⊢
      linear_combination hβ_root
    have hre_sq : (β.re + θ₀ / 2) ^ 2 - β.im ^ 2 = -((3 * θ₀ ^ 2 - 4) / 4) := by
      have := congrArg Complex.re hsq
      simp [sq, Complex.mul_re, Complex.add_re, Complex.add_im] at this
      linarith
    have him_sq : 2 * (β.re + θ₀ / 2) * β.im = 0 := by
      have := congrArg Complex.im hsq
      simp [sq, Complex.mul_im, Complex.add_re, Complex.add_im] at this
      linarith
    have hre_val : β.re = -θ₀ / 2 := by
      rcases mul_eq_zero.mp him_sq with h1 | him0
      · linarith
      · rw [him0] at hre_sq
        nlinarith [sq_nonneg (β.re + θ₀ / 2)]
    have him_sq_val : β.im ^ 2 = (3 * θ₀ ^ 2 - 4) / 4 := by
      rw [hre_val] at hre_sq
      linarith
    have hnorm_sq : ‖β‖ ^ 2 = θ₀ ^ 2 - 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre_val]
      nlinarith [him_sq_val]
    have hθ_inv : θ₀ ^ 2 - 1 < 1 := by nlinarith
    have hsq_lt : ‖β‖ ^ 2 < 1 ^ 2 := by linarith
    nlinarith [norm_nonneg β]
  have hQ_mon : Q.Monic := by
    have hdeg2 : Q.natDegree = 2 := by
      unfold Q
      compute_degree!
    unfold Polynomial.Monic
    rw [Polynomial.leadingCoeff, hdeg2]
    unfold Q
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  have hM_Q : mahlerMeasureC Q = 1 := by
    unfold mahlerMeasureC
    rw [hQ_mon.leadingCoeff, norm_one, one_mul]
    refine Multiset.prod_eq_one fun x hx => ?_
    rcases Multiset.mem_map.mp hx with ⟨β, hβ, rfl⟩
    exact max_eq_left (le_of_lt (hQ_roots_lt1 β hβ))
  have hM_lin : mahlerMeasureC (X - C (θ₀ : ℂ)) = θ₀ := by
    unfold mahlerMeasureC
    rw [(Polynomial.monic_X_sub_C _).leadingCoeff, norm_one, one_mul, Polynomial.roots_X_sub_C]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ_pos, le_of_lt hθ_gt1]
  refine ⟨θ₀, hθ_root, hθ_gt, hθ_lt, ?_⟩
  unfold mahlerMeasure
  change mahlerMeasureC PC = θ₀
  rw [hfactor, mahlerMeasureC_mul (Polynomial.monic_X_sub_C _).ne_zero hQ_mon.ne_zero,
    hM_lin, hM_Q, mul_one]

private lemma quadC_monic (y : ℝ) : ((X : ℂ[X]) ^ 2 - C (y : ℂ) * X + 1).Monic := by
  have hdeg2 : ((X : ℂ[X]) ^ 2 - C (y : ℂ) * X + 1).natDegree = 2 := by compute_degree!
  unfold Polynomial.Monic
  rw [Polynomial.leadingCoeff, hdeg2, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  simp

private lemma mahlerMeasureC_quad_unit_circle {y : ℝ} (hy1 : -2 < y) (hy2 : y < 2) :
    mahlerMeasureC ((X : ℂ[X]) ^ 2 - C (y : ℂ) * X + 1) = 1 := by
  unfold mahlerMeasureC
  rw [(quadC_monic y).leadingCoeff, norm_one, one_mul]
  refine Multiset.prod_eq_one fun x hx => ?_
  rcases Multiset.mem_map.mp hx with ⟨β, hβ, rfl⟩
  have hrt : β ^ 2 - (y : ℂ) * β + 1 = 0 := by
    have := Polynomial.isRoot_of_mem_roots hβ
    simpa [Polynomial.IsRoot] using this
  have hsq : (β - (y / 2 : ℝ)) ^ 2 = ((-((4 - y ^ 2) / 4) : ℝ) : ℂ) := by
    push_cast
    linear_combination hrt
  have hre_sq : (β.re - y / 2) ^ 2 - β.im ^ 2 = -((4 - y ^ 2) / 4) := by
    have := congrArg Complex.re hsq
    simp [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im] at this
    linarith
  have him_sq : 2 * (β.re - y / 2) * β.im = 0 := by
    have := congrArg Complex.im hsq
    simp [sq, Complex.mul_im, Complex.sub_re, Complex.sub_im] at this
    linarith
  have h4y : 0 < 4 - y ^ 2 := by nlinarith
  have hre_val : β.re = y / 2 := by
    rcases mul_eq_zero.mp him_sq with h1 | him0
    · linarith
    · rw [him0] at hre_sq
      nlinarith [sq_nonneg (β.re - y / 2)]
  have him_val : β.im ^ 2 = (4 - y ^ 2) / 4 := by
    rw [hre_val] at hre_sq
    linarith
  have hnorm_sq : ‖β‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre_val]
    nlinarith [him_val]
  have hnorm1 : ‖β‖ = 1 := by nlinarith [norm_nonneg β]
  simp [hnorm1]

/-- **Exact Mahler Measure Evaluation of Lehmer's Degree-10 Polynomial**:
There exists a real root `λ_L ∈ (117628/100000, 117629/100000)` of Lehmer's polynomial
`L(X) = X¹⁰ + X⁹ - X⁷ - X⁶ - X⁵ - X⁴ - X³ + X + 1` such that `M(L) = λ_L`, certifying
`1.17628 < M(L) < 1.17629` (the smallest known Mahler measure > 1). -/
theorem lehmer_mahler_measure_exact_interval :
    ∃ lam : ℝ,
      lam ^ 10 + lam ^ 9 - lam ^ 7 - lam ^ 6 - lam ^ 5 - lam ^ 4 - lam ^ 3 + lam + 1 = 0 ∧
      (117628 : ℝ) / 100000 < lam ∧ lam < (117629 : ℝ) / 100000 ∧
      mahlerMeasure lehmerPoly = lam := by
  let qf : ℝ → ℝ := fun y => y ^ 5 + y ^ 4 - 5 * y ^ 3 - 5 * y ^ 2 + 4 * y + 3
  have hqf_cont : Continuous qf := by fun_prop
  have hq_m2 : qf (-2) < 0 := by norm_num [qf]
  have hq_m32 : 0 < qf (-3 / 2) := by norm_num [qf]
  have hq_m1 : qf (-1) < 0 := by norm_num [qf]
  have hq_0 : 0 < qf 0 := by norm_num [qf]
  have hq_1 : qf 1 < 0 := by norm_num [qf]
  obtain ⟨y1, ⟨hy1_ge, hy1_le⟩, hy1_rt⟩ :=
    intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -3 / 2) hqf_cont.continuousOn
      ⟨le_of_lt hq_m2, le_of_lt hq_m32⟩
  obtain ⟨y2, ⟨hy2_ge, hy2_le⟩, hy2_rt⟩ :=
    intermediate_value_Icc' (by norm_num : (-3 / 2 : ℝ) ≤ -1) hqf_cont.continuousOn
      ⟨le_of_lt hq_m1, le_of_lt hq_m32⟩
  obtain ⟨y3, ⟨hy3_ge, hy3_le⟩, hy3_rt⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hqf_cont.continuousOn
      ⟨le_of_lt hq_m1, le_of_lt hq_0⟩
  obtain ⟨y4, ⟨hy4_ge, hy4_le⟩, hy4_rt⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hqf_cont.continuousOn
      ⟨le_of_lt hq_1, le_of_lt hq_0⟩
  let lf : ℝ → ℝ := fun x => x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1
  have hlf_cont : Continuous lf := by fun_prop
  have hl_a : lf (117628 / 100000) < 0 := by norm_num [lf]
  have hl_b : 0 < lf (117629 / 100000) := by norm_num [lf]
  obtain ⟨lam, ⟨hlam_ge, hlam_le⟩, hlam_rt⟩ :=
    intermediate_value_Icc (by norm_num : (117628 : ℝ) / 100000 ≤ 117629 / 100000)
      hlf_cont.continuousOn ⟨le_of_lt hl_a, le_of_lt hl_b⟩
  have hlam_gt : (117628 : ℝ) / 100000 < lam := lt_of_le_of_ne hlam_ge fun h => by
    rw [← h] at hlam_rt; linarith
  have hlam_lt : lam < (117629 : ℝ) / 100000 := lt_of_le_of_ne hlam_le fun h => by
    rw [h] at hlam_rt; linarith
  have hlam_gt1 : 1 < lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  let y5 : ℝ := lam + lam⁻¹
  have hy5_gt2 : 2 < y5 := by
    have : 0 < (lam - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    unfold y5
    have hmul : 2 * lam < lam * lam + 1 := by nlinarith
    have := div_lt_div_of_pos_right hmul hlam_pos
    field_simp [ne_of_gt hlam_pos] at this ⊢
    nlinarith
  have hy5_rt : qf y5 = 0 := by
    have hne : lam ≠ 0 := ne_of_gt hlam_pos
    have hident : lam ^ 5 * qf y5 = lf lam := by
      unfold qf lf y5
      field_simp [hne]
      ring
    have h0 : lam ^ 5 * qf y5 = 0 := by rw [hident, hlam_rt]
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 5 hne)
  have hy1_lt : y1 < -3 / 2 := lt_of_le_of_ne hy1_le fun h => by rw [h] at hy1_rt; linarith
  have hy1_gt : -2 < y1 := lt_of_le_of_ne hy1_ge fun h => by rw [← h] at hy1_rt; linarith
  have hy2_gt : -3 / 2 < y2 := lt_of_le_of_ne hy2_ge fun h => by rw [← h] at hy2_rt; linarith
  have hy2_lt : y2 < -1 := lt_of_le_of_ne hy2_le fun h => by rw [h] at hy2_rt; linarith
  have hy3_gt : -1 < y3 := lt_of_le_of_ne hy3_ge fun h => by rw [← h] at hy3_rt; linarith
  have hy3_lt : y3 < 0 := lt_of_le_of_ne hy3_le fun h => by rw [h] at hy3_rt; linarith
  have hy4_gt : 0 < y4 := lt_of_le_of_ne hy4_ge fun h => by rw [← h] at hy4_rt; linarith
  have hy4_lt : y4 < 1 := lt_of_le_of_ne hy4_le fun h => by rw [h] at hy4_rt; linarith
  have hQ_deg : lehmerChebyshevPoly.natDegree = 5 := by
    unfold lehmerChebyshevPoly; compute_degree!
  have hQ_mon : lehmerChebyshevPoly.Monic := by
    unfold Polynomial.Monic
    rw [Polynomial.leadingCoeff, hQ_deg]
    simp [lehmerChebyshevPoly]
  have hQ_eval : ∀ y : ℝ, lehmerChebyshevPoly.eval y = qf y := by
    intro y; simp [lehmerChebyshevPoly, qf]
  let S : Finset ℝ := {y1, y2, y3, y4, y5}
  have hS_card : S.card = 5 := by
    have h12 : y1 ≠ y2 := ne_of_lt (by linarith)
    have h13 : y1 ≠ y3 := ne_of_lt (by linarith)
    have h14 : y1 ≠ y4 := ne_of_lt (by linarith)
    have h15 : y1 ≠ y5 := ne_of_lt (by linarith)
    have h23 : y2 ≠ y3 := ne_of_lt (by linarith)
    have h24 : y2 ≠ y4 := ne_of_lt (by linarith)
    have h25 : y2 ≠ y5 := ne_of_lt (by linarith)
    have h34 : y3 ≠ y4 := ne_of_lt (by linarith)
    have h35 : y3 ≠ y5 := ne_of_lt (by linarith)
    have h45 : y4 ≠ y5 := ne_of_lt (by linarith)
    simp [S, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have hprod_dvd : (∏ y ∈ S, (X - C y)) ∣ lehmerChebyshevPoly := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab
    · intro y hy
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, hQ_eval]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprod_mon : (∏ y ∈ S, (X - C y)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hprod_deg : (∏ y ∈ S, (X - C y)).natDegree = 5 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp [hS_card]
  have hQ_factor : lehmerChebyshevPoly =
      (X - C y1) * (X - C y2) * (X - C y3) * (X - C y4) * (X - C y5) := by
    rcases hprod_dvd with ⟨R, hR⟩
    have hR_ne : R ≠ 0 := fun h => hQ_mon.ne_zero (by simpa [h] using hR)
    have hR_deg : R.natDegree = 0 := by
      have hmul_deg := Polynomial.natDegree_mul hprod_mon.ne_zero hR_ne
      rw [← hR, hQ_deg, hprod_deg] at hmul_deg
      omega
    have hR_lc : R.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hR
      rw [hQ_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul] at this
      exact this.symm
    have hR_one : R = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
      have : R.coeff 0 = 1 := by
        simpa [Polynomial.leadingCoeff, hR_deg] using hR_lc
      simp [this]
    rw [hR, hR_one, mul_one]
    have h12 : y1 ≠ y2 := ne_of_lt (by linarith)
    have h13 : y1 ≠ y3 := ne_of_lt (by linarith)
    have h14 : y1 ≠ y4 := ne_of_lt (by linarith)
    have h15 : y1 ≠ y5 := ne_of_lt (by linarith)
    have h23 : y2 ≠ y3 := ne_of_lt (by linarith)
    have h24 : y2 ≠ y4 := ne_of_lt (by linarith)
    have h25 : y2 ≠ y5 := ne_of_lt (by linarith)
    have h34 : y3 ≠ y4 := ne_of_lt (by linarith)
    have h35 : y3 ≠ y5 := ne_of_lt (by linarith)
    have h45 : y4 ≠ y5 := ne_of_lt (by linarith)
    simp only [S, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      h12, h13, h14, h15, h23, h24, h25, h34, h35, h45, or_self, not_false_eq_true]
    ring
  let PC : ℂ[X] := lehmerPoly.map (Int.castRingHom ℂ)
  let quadC : ℝ → ℂ[X] := fun y => X ^ 2 - C (y : ℂ) * X + 1
  have hPC_factor : PC =
      quadC y1 * quadC y2 * quadC y3 * quadC y4 * (X - C (lam : ℂ)) * (X - C ((lam⁻¹ : ℝ) : ℂ)) := by
    have hquad5 : quadC y5 = (X - C (lam : ℂ)) * (X - C ((lam⁻¹ : ℝ) : ℂ)) := by
      unfold quadC y5
      have hne : (lam : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hlam_pos
      simp only [Complex.ofReal_add, Complex.ofReal_inv, map_add]
      have hmul : C (lam : ℂ) * C (lam : ℂ)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      linear_combination -hmul
    rw [mul_assoc (quadC y1 * quadC y2 * quadC y3 * quadC y4), ← hquad5]
    have heval_eq : ∀ x : ℂ, x ≠ 0 →
        PC.eval x = (quadC y1 * quadC y2 * quadC y3 * quadC y4 * quadC y5).eval x := by
      intro x hx
      have hmapQ : (lehmerChebyshevPoly.map (Complex.ofRealHom)).eval (x + x⁻¹) =
          ((X - C (y1 : ℂ)) * (X - C (y2 : ℂ)) * (X - C (y3 : ℂ)) * (X - C (y4 : ℂ)) *
            (X - C (y5 : ℂ))).eval (x + x⁻¹) := by
        rw [hQ_factor]
        simp [Polynomial.map_mul, Polynomial.map_sub]
      have hLHS : x ^ 5 * (lehmerChebyshevPoly.map (Complex.ofRealHom)).eval (x + x⁻¹) = PC.eval x := by
        simp only [lehmerChebyshevPoly, PC, lehmerPoly, Polynomial.map_add, Polynomial.map_sub,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
        norm_num
        field_simp [hx]
        ring
      have hRHS : x ^ 5 * ((X - C (y1 : ℂ)) * (X - C (y2 : ℂ)) * (X - C (y3 : ℂ)) *
          (X - C (y4 : ℂ)) * (X - C (y5 : ℂ))).eval (x + x⁻¹) =
          (quadC y1 * quadC y2 * quadC y3 * quadC y4 * quadC y5).eval x := by
        simp only [quadC, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
        field_simp [hx]
        ring
      rw [← hLHS, hmapQ, hRHS]
    by_contra hne
    have hdiff_ne : PC - quadC y1 * quadC y2 * quadC y3 * quadC y4 * quadC y5 ≠ 0 :=
      sub_ne_zero.mpr hne
    let R := PC - quadC y1 * quadC y2 * quadC y3 * quadC y4 * quadC y5
    have hall : ∀ n : ℕ, 1 ≤ n → (n : ℂ) ∈ R.roots := by
      intro n hn
      rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot, Polynomial.eval_sub,
        heval_eq (n : ℂ) (Nat.cast_ne_zero.mpr (by omega)), sub_self]
    have hcard_le : (Finset.Icc 1 (R.roots.card + 1)).card ≤ R.roots.toFinset.card := by
      have hinj : Set.InjOn (fun n : ℕ => (n : ℂ)) (Finset.Icc 1 (R.roots.card + 1)) :=
        fun a _ b _ h => Nat.cast_injective h
      calc
        (Finset.Icc 1 (R.roots.card + 1)).card
          = ((Finset.Icc 1 (R.roots.card + 1)).image (fun n : ℕ => (n : ℂ))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ R.roots.toFinset.card := Finset.card_le_card fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
            exact Multiset.mem_toFinset.mpr (hall n (Finset.mem_Icc.mp hn).1)
    have hle2 : R.roots.toFinset.card ≤ R.roots.card := Multiset.toFinset_card_le _
    simp at hcard_le
    omega
  have hM_lam : mahlerMeasureC (X - C (lam : ℂ)) = lam := by
    unfold mahlerMeasureC
    rw [(Polynomial.monic_X_sub_C _).leadingCoeff, norm_one, one_mul, Polynomial.roots_X_sub_C]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos, le_of_lt hlam_gt1]
  have hM_laminv : mahlerMeasureC (X - C ((lam⁻¹ : ℝ) : ℂ)) = 1 := by
    unfold mahlerMeasureC
    rw [(Polynomial.monic_X_sub_C _).leadingCoeff, norm_one, one_mul, Polynomial.roots_X_sub_C]
    have hinv_le1 : lam⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hlam_pos]
      exact le_of_lt hlam_gt1
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos, hinv_le1]
  refine ⟨lam, hlam_rt, hlam_gt, hlam_lt, ?_⟩
  unfold mahlerMeasure
  change mahlerMeasureC PC = lam
  rw [hPC_factor]
  have hqne : ∀ y : ℝ, quadC y ≠ 0 := fun y => (quadC_monic y).ne_zero
  rw [mahlerMeasureC_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hqne y1) (hqne y2))
      (hqne y3)) (hqne y4)) (Polynomial.monic_X_sub_C _).ne_zero)
      (Polynomial.monic_X_sub_C _).ne_zero]
  rw [mahlerMeasureC_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hqne y1) (hqne y2))
      (hqne y3)) (hqne y4)) (Polynomial.monic_X_sub_C _).ne_zero]
  rw [mahlerMeasureC_mul (mul_ne_zero (mul_ne_zero (hqne y1) (hqne y2)) (hqne y3))
      (hqne y4)]
  rw [mahlerMeasureC_mul (mul_ne_zero (hqne y1) (hqne y2)) (hqne y3)]
  rw [mahlerMeasureC_mul (hqne y1) (hqne y2)]
  rw [mahlerMeasureC_quad_unit_circle hy1_gt (by linarith),
    mahlerMeasureC_quad_unit_circle (by linarith) (by linarith),
    mahlerMeasureC_quad_unit_circle (by linarith) (by linarith),
    mahlerMeasureC_quad_unit_circle (by linarith) (by linarith),
    hM_lam, hM_laminv]
  ring

#print axioms mahlerMeasureC_nonneg
#print axioms mahlerMeasureC_pos_of_ne_zero
#print axioms mahlerMeasureC_ge_norm_leadingCoeff
#print axioms mahlerMeasure_ge_one_of_ne_zero
#print axioms mahlerMeasureC_mul
#print axioms mahlerMeasure_mul
#print axioms mahlerMeasureC_ge_norm_coeff_zero
#print axioms mahlerMeasureC_coeff_bound
#print axioms mahlerMeasure_coeff_bound
#print axioms mahlerMeasureC_reverse
#print axioms mahlerMeasure_reverse
#print axioms mahlerMeasure_X_pow_sub_one
#print axioms mahlerMeasure_cyclotomic
#print axioms kronecker_theorem
#print axioms weilHeight_nonneg
#print axioms weilHeight_eq_zero_iff_mahler_eq_one
#print axioms weilHeight_reverse
#print axioms weilHeight_mul_weighted
#print axioms smyth_poly_nonreciprocal
#print axioms lehmer_poly_reciprocal
#print axioms smyth_mahler_measure_exact_interval
#print axioms lehmer_mahler_measure_exact_interval

end Wave12.MahlerMeasureLehmerBridges
