/-
Wave-18F OpenCode Pure-Math Discovery — Module #140
Conjecture: Sendov's Conjecture (1958; open for degree n ≥ 9; teorth/optimizationproblems C_69a).
Epistemic Tier: Tier 2 (Certified Structural Lemmas, Universal Gauss–Lucas & Origin Bound).
Drafted with OpenCode Go (`opencode-go/claude-haiku-5-5`) and verified by Lean 4.33.1.
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Wave18OpenCode.SendovCriticalPointBounds

open Polynomial

/-- Every complex root of `P` lies in the closed unit disk `{z : ℂ | ‖z‖ ≤ 1}`. -/
def RootsInUnitDisk (P : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, P.IsRoot z → ‖z‖ ≤ 1

/-- `P` satisfies Sendov's conjecture: every root `z` has a critical point `w` within
distance `1`. -/
def SatisfiesSendov (P : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, P.IsRoot z → ∃ w : ℂ, (Polynomial.derivative P).IsRoot w ∧ ‖w - z‖ ≤ 1

theorem mid_dist_le (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(a + b) / 2 - a‖ ≤ 1 := by
  have e : (a + b) / 2 - a = (b - a) / 2 := by ring
  rw [e, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by norm_num : (0 : ℝ) < 2)]
  linarith [norm_sub_le b a]

/-- Exact Sendov theorem for all degree-2 polynomials with roots in the unit disk. -/
theorem sendov_degree_two (z₁ z₂ : ℂ) (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1) :
    SatisfiesSendov ((X - C z₁) * (X - C z₂)) := by
  have hroot : (derivative ((X - C z₁) * (X - C z₂))).IsRoot ((z₁ + z₂) / 2) := by
    simp only [Polynomial.IsRoot.def, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, mul_one, eval_add, eval_sub, eval_X, eval_C]
    ring
  have hdist : ‖(z₁ + z₂) / 2 - z₁‖ ≤ 1 := mid_dist_le z₁ z₂ h₁ h₂
  have hdist2 : ‖(z₁ + z₂) / 2 - z₂‖ ≤ 1 := by
    have := mid_dist_le z₂ z₁ h₂ h₁
    rwa [add_comm] at this
  intro z hz
  have hz' : z = z₁ ∨ z = z₂ := by
    simpa [Polynomial.IsRoot.def, sub_eq_zero] using hz
  rcases hz' with h | h
  · exact ⟨(z₁ + z₂) / 2, hroot, by rw [h]; exact hdist⟩
  · exact ⟨(z₁ + z₂) / 2, hroot, by rw [h]; exact hdist2⟩

/-- Sharpness of Sendov's radius `1`: for every `n ≥ 2`, `X ^ n - 1` has all roots on the
unit circle, unique critical point `0`, and exact distance `1` from every root to `0`. -/
theorem sendov_extremal_xn_sub_one (n : ℕ) (hn : 2 ≤ n) :
    (∀ z : ℂ, (Polynomial.X ^ n - 1 : Polynomial ℂ).IsRoot z → ‖z‖ = 1) ∧
    (∀ w : ℂ, (derivative (Polynomial.X ^ n - 1 : Polynomial ℂ)).IsRoot w ↔ w = 0) ∧
    (∀ z : ℂ, (Polynomial.X ^ n - 1 : Polynomial ℂ).IsRoot z → ‖z - 0‖ = 1) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hroots : ∀ z : ℂ, (Polynomial.X ^ n - 1 : Polynomial ℂ).IsRoot z → ‖z‖ = 1 := by
    intro z hz
    have h : z ^ n = 1 := by
      simpa [Polynomial.IsRoot.def, sub_eq_zero] using hz
    have hnorm : ‖z‖ ^ n = 1 := by
      rw [← norm_pow, h, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hnorm
  refine ⟨hroots, ?_, ?_⟩
  · intro w
    simp only [Polynomial.IsRoot.def, derivative_sub, derivative_X_pow, derivative_one,
      sub_zero, eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hn0
      · exact (pow_eq_zero_iff (by omega)).1 h
    · rintro rfl
      exact Or.inr (zero_pow (by omega))
  · intro z hz
    rw [sub_zero]
    exact hroots z hz

/-- Logarithmic derivative identity for a finite product of linear factors. -/
theorem eval_derivative_prod_linear {ι : Type*} (s : Finset ι)
    (r : ι → ℂ) (w : ℂ) (hne : ∀ i ∈ s, w - r i ≠ 0) :
    eval w (derivative (∏ i ∈ s, (X - C (r i)))) =
      (∏ i ∈ s, (w - r i)) * ∑ i ∈ s, (w - r i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne_a : w - r a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hne_s : ∀ i ∈ s, w - r i ≠ 0 := fun i hi => hne i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, ih hne_s,
      Finset.prod_insert ha, Finset.sum_insert ha]
    have hprod_eval : eval w (∏ i ∈ s, (X - C (r i))) = ∏ i ∈ s, (w - r i) := by
      simp [eval_prod]
    rw [hprod_eval]
    field_simp [hne_a]

/-- Universal Gauss–Lucas theorem on the closed unit disk: if a nonconstant split complex
polynomial `P = C c * ∏ i ∈ s, (X - C (r i))` (`c ≠ 0`, `s.Nonempty`) has all roots in the
unit disk `‖r i‖ ≤ 1`, then EVERY critical point `w` of `derivative P` satisfies `‖w‖ ≤ 1`. -/
theorem gauss_lucas_unit_disk {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c : ℂ) (hc : c ≠ 0) (r : ι → ℂ) (hr : ∀ i ∈ s, ‖r i‖ ≤ 1) (w : ℂ)
    (hw : (derivative (C c * ∏ i ∈ s, (X - C (r i)))).IsRoot w) : ‖w‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hgt
  have hne : ∀ i ∈ s, w - r i ≠ 0 := by
    intro i hi hzero
    have heq : w = r i := sub_eq_zero.1 hzero
    have := hr i hi
    rw [← heq] at this
    linarith
  have hderiv : eval w (derivative (C c * ∏ i ∈ s, (X - C (r i)))) = 0 := hw
  rw [derivative_C_mul, eval_mul, eval_C, eval_derivative_prod_linear s r w hne] at hderiv
  have hprod_ne : (∏ i ∈ s, (w - r i)) ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  have hsum_zero : (∑ i ∈ s, (w - r i)⁻¹) = 0 := by
    have h1 : (∏ i ∈ s, (w - r i)) * ∑ i ∈ s, (w - r i)⁻¹ = 0 :=
      (mul_eq_zero.1 hderiv).resolve_left hc
    exact (mul_eq_zero.1 h1).resolve_left hprod_ne
  have hre_zero : (w * ∑ i ∈ s, (w - r i)⁻¹).re = 0 := by
    rw [hsum_zero, mul_zero, Complex.zero_re]
  have hre_sum : (w * ∑ i ∈ s, (w - r i)⁻¹).re = ∑ i ∈ s, (w * (w - r i)⁻¹).re := by
    rw [Finset.mul_sum, Complex.re_sum]
  have hterm_pos : ∀ i ∈ s, 0 < (w * (w - r i)⁻¹).re := by
    intro i hi
    have hwi : w - r i ≠ 0 := hne i hi
    have hnsq : 0 < Complex.normSq (w - r i) := Complex.normSq_pos.2 hwi
    have hinv : (w - r i)⁻¹ = starRingEnd ℂ (w - r i) * ((Complex.normSq (w - r i))⁻¹ : ℝ) := by
      rw [Complex.inv_def]
    rw [hinv, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hnum_pos : 0 < (w * starRingEnd ℂ (w - r i)).re := by
      rw [map_sub, mul_sub, Complex.sub_re, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re]
      have hcs : (w * starRingEnd ℂ (r i)).re ≤ ‖w‖ * ‖r i‖ := by
        calc (w * starRingEnd ℂ (r i)).re ≤ ‖w * starRingEnd ℂ (r i)‖ := Complex.re_le_norm _
          _ = ‖w‖ * ‖starRingEnd ℂ (r i)‖ := norm_mul _ _
          _ = ‖w‖ * ‖r i‖ := by rw [Complex.norm_conj]
      have hri : ‖r i‖ ≤ 1 := hr i hi
      have hmul : ‖w‖ * ‖r i‖ ≤ ‖w‖ := by nlinarith
      have hsq : ‖w‖ < ‖w‖ ^ 2 := by nlinarith
      linarith
    exact mul_pos hnum_pos (inv_pos.2 hnsq)
  have hsum_pos : 0 < ∑ i ∈ s, (w * (w - r i)⁻¹).re := Finset.sum_pos hterm_pos hs
  linarith

/-- Universal trivial Sendov bound `2` (matching `teorth/optimizationproblems` `C_69a` UB = 2):
for any nonconstant split polynomial with all roots in the unit disk, every root `z` and
every critical point `w` satisfy `‖w - z‖ ≤ 2`. -/
theorem sendov_trivial_bound_two {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c : ℂ) (hc : c ≠ 0) (r : ι → ℂ) (hr : ∀ i ∈ s, ‖r i‖ ≤ 1)
    (z w : ℂ) (hz : (C c * ∏ i ∈ s, (X - C (r i))).IsRoot z)
    (hw : (derivative (C c * ∏ i ∈ s, (X - C (r i)))).IsRoot w) : ‖w - z‖ ≤ 2 := by
  have hw_le : ‖w‖ ≤ 1 := gauss_lucas_unit_disk s hs c hc r hr w hw
  have hz_le : ‖z‖ ≤ 1 := by
    have hev : c * ∏ i ∈ s, (z - r i) = 0 := by
      simpa [Polynomial.IsRoot.def, eval_mul, eval_C, eval_prod] using hz
    have hprod : (∏ i ∈ s, (z - r i)) = 0 := (mul_eq_zero.1 hev).resolve_left hc
    obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.1 hprod
    have hzeq : z = r i := sub_eq_zero.1 hzi
    rw [hzeq]
    exact hr i hi
  linarith [norm_sub_le w z]

/-- Universal Sendov theorem at the origin for ALL degrees `m + 1 ≥ 2`:
if `P = X * ∏ i ∈ Finset.range m, (X - C (r i))` with `m ≥ 1` and `∀ i < m, ‖r i‖ ≤ 1`,
then `derivative P` has a complex root `w` with `‖w‖ ≤ 1` (proved via Vieta product of
critical points: `(m + 1) * ∏ |w_j| = ∏ |r_i| ≤ 1`). -/
theorem sendov_origin_root (m : ℕ) (hm : 1 ≤ m) (r : ℕ → ℂ)
    (hr : ∀ i ∈ Finset.range m, ‖r i‖ ≤ 1) :
    let P : Polynomial ℂ := X * ∏ i ∈ Finset.range m, (X - C (r i))
    ∃ w : ℂ, (derivative P).IsRoot w ∧ ‖w‖ ≤ 1 := by
  dsimp only
  set Q : Polynomial ℂ := ∏ i ∈ Finset.range m, (X - C (r i))
  set P : Polynomial ℂ := X * Q
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))
  have hQ_deg : Q.natDegree = m := by
    dsimp only [Q]
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))]
    simp
  have hP_monic : P.Monic := monic_X.mul hQ_monic
  have hP_deg : P.natDegree = m + 1 := by
    dsimp only [P]
    rw [natDegree_X_mul hQ_monic.ne_zero, hQ_deg]
  have hdp_coeff_m : (derivative P).coeff m = (m + 1 : ℂ) := by
    rw [coeff_derivative, ← hP_deg, hP_monic.coeff_natDegree, one_mul]
  have hm1_ne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hdp_deg : (derivative P).natDegree = m := by
    have hle : (derivative P).natDegree ≤ m := by
      have := natDegree_derivative_le P
      omega
    have hge : m ≤ (derivative P).natDegree :=
      le_natDegree_of_ne_zero (by rw [hdp_coeff_m]; exact hm1_ne)
    omega
  have hdp_lc : (derivative P).leadingCoeff = (m + 1 : ℂ) := by
    rw [leadingCoeff, hdp_deg, hdp_coeff_m]
  have hdp_ne : derivative P ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hdp_lc
    exact hm1_ne hdp_lc.symm
  have hsplit : (derivative P).Splits := IsAlgClosed.splits (derivative P)
  have hfac : derivative P =
      C (derivative P).leadingCoeff * ((derivative P).roots.map (fun w => X - C w)).prod :=
    hsplit.eq_prod_roots
  have hroots_card : (derivative P).roots.card = m := by
    rw [hsplit.natDegree_eq_card_roots.symm, hdp_deg]
  -- Evaluate both sides of `hfac` at `0`:
  have hev0_lhs : eval 0 (derivative P) = ∏ i ∈ Finset.range m, (-r i) := by
    dsimp only [P, Q]
    rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul,
      add_zero, eval_prod]
    simp
  have hev0_rhs : eval 0 (derivative P) =
      (m + 1 : ℂ) * ((derivative P).roots.map (fun w => -w)).prod := by
    conv_lhs => rw [hfac]
    rw [hdp_lc, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    ext w
    simp
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]
  have hprod_norm : ((m + 1 : ℝ)) * ((derivative P).roots.map (fun w => ‖w‖)).prod =
      ∏ i ∈ Finset.range m, ‖r i‖ := by
    have heq := congrArg norm (hev0_rhs.symm.trans hev0_lhs)
    rw [norm_mul, hnorm_mprod, Multiset.map_map, norm_prod] at heq
    have hm_norm : ‖(m + 1 : ℂ)‖ = (m + 1 : ℝ) := by
      have : (m + 1 : ℂ) = ((m + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hm_norm] at heq
    have hmap1 : (fun w : ℂ => ‖-w‖) = (fun w : ℂ => ‖w‖) := by ext w; exact norm_neg w
    have hmap2 : ∀ i ∈ Finset.range m, ‖-r i‖ = ‖r i‖ := fun i _ => norm_neg (r i)
    rw [show (norm ∘ fun w : ℂ => -w) = (fun w : ℂ => ‖w‖) from hmap1] at heq
    rw [Finset.prod_congr rfl hmap2] at heq
    exact heq
  have hrhs_le : (∏ i ∈ Finset.range m, ‖r i‖) ≤ 1 :=
    Finset.prod_le_one (fun i _ => norm_nonneg (r i)) hr
  -- If every root `w` of `derivative P` had `‖w‖ > 1`, then product > 1, contradiction!
  by_contra hnone
  push Not at hnone
  have hall_gt : ∀ w ∈ (derivative P).roots, (1 : ℝ) < ‖w‖ := by
    intro w hw
    exact hnone w ((mem_roots hdp_ne).1 hw)
  have hprod_ge : (1 : ℝ) ≤ ((derivative P).roots.map (fun w => ‖w‖)).prod := by
    have : ∀ s : Multiset ℂ, (∀ w ∈ s, (1 : ℝ) ≤ ‖w‖) → (1 : ℝ) ≤ (s.map (fun w => ‖w‖)).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro h
        rw [Multiset.map_cons, Multiset.prod_cons]
        have ha1 : (1 : ℝ) ≤ ‖a‖ := h a (Multiset.mem_cons_self a s)
        have hs1 : (1 : ℝ) ≤ (s.map (fun w => ‖w‖)).prod :=
          ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
        nlinarith
    exact this _ (fun w hw => le_of_lt (hall_gt w hw))
  have hm2 : (2 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
  nlinarith

/-- Universal Rolle interior-critical-point theorem for real-rooted polynomials:
between any two distinct real roots `a < b` of `P : Polynomial ℝ`, `derivative P` has a
real root `c ∈ (a, b)`. -/
theorem sendov_real_roots_rolle (P : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    (ha : P.IsRoot a) (hb : P.IsRoot b) :
    ∃ c ∈ Set.Ioo a b, (derivative P).IsRoot c := by
  have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) := P.continuous.continuousOn
  have heq : P.eval a = P.eval b := by
    rw [Polynomial.IsRoot.def.1 ha, Polynomial.IsRoot.def.1 hb]
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hab hcont heq
  refine ⟨c, hc, ?_⟩
  rw [Polynomial.IsRoot.def, ← Polynomial.deriv]
  exact hderiv

#print axioms sendov_degree_two
#print axioms sendov_extremal_xn_sub_one
#print axioms eval_derivative_prod_linear
#print axioms gauss_lucas_unit_disk
#print axioms sendov_trivial_bound_two
#print axioms sendov_origin_root
#print axioms sendov_real_roots_rolle

end Wave18OpenCode.SendovCriticalPointBounds
