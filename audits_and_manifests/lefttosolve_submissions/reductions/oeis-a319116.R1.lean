import OMAStatements.S_oeis_a319116
import Mathlib

namespace OMA.R_oeis_a319116_R1

private lemma log_pi_div_two_pos : 0 < Real.log (Real.pi / 2) := by
  apply Real.log_pos
  linarith [Real.pi_gt_three]

private lemma log_pi_div_two_lt_pi : Real.log (Real.pi / 2) < Real.pi := by
  have hpos : 0 < Real.pi / 2 := by positivity
  have hle : Real.log (Real.pi / 2) ≤ Real.pi / 2 - 1 := Real.log_le_sub_one_of_pos hpos
  linarith [Real.pi_gt_three]

private lemma theta_bounds :
    Real.pi / 4 < Real.arctan (Real.pi / Real.log (Real.pi / 2)) ∧
      Real.arctan (Real.pi / Real.log (Real.pi / 2)) < Real.pi / 2 := by
  refine ⟨?_, Real.arctan_lt_pi_div_two _⟩
  have h1 : (1 : ℝ) < Real.pi / Real.log (Real.pi / 2) :=
    (one_lt_div log_pi_div_two_pos).mpr log_pi_div_two_lt_pi
  have hmono := Real.arctan_strictMono h1
  rwa [Real.arctan_one] at hmono

private lemma constantCoeff_den :
    PowerSeries.constantCoeff (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2)) =
      1 + Real.pi / 2 := by
  simp [PowerSeries.constantCoeff_exp]

private lemma constantCoeff_den_pos :
    0 < PowerSeries.constantCoeff (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2)) := by
  rw [constantCoeff_den]
  linarith [Real.pi_gt_three]

private lemma coeff_zero_inv_pos :
    0 < PowerSeries.coeff 0 (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2))⁻¹ := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv]
  exact inv_pos.mpr constantCoeff_den_pos

private lemma coeff_one_inv_neg :
    PowerSeries.coeff 1 (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2))⁻¹ < 0 := by
  set φ : PowerSeries ℝ := PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2)
  have hne : PowerSeries.constantCoeff φ ≠ 0 := constantCoeff_den_pos.ne'
  have hmul : φ * φ⁻¹ = 1 := PowerSeries.mul_inv_cancel φ hne
  have hc1 : PowerSeries.coeff 1 (φ * φ⁻¹) = 0 := by
    rw [hmul, PowerSeries.coeff_one]
    simp
  have hanti : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [PowerSeries.coeff_mul, hanti, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))] at hc1
  have hφ0 : PowerSeries.coeff 0 φ = 1 + Real.pi / 2 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact constantCoeff_den
  have hφ1 : PowerSeries.coeff 1 φ = 1 := by
    simp [φ, PowerSeries.coeff_exp]
  have hS0 : PowerSeries.coeff 0 φ⁻¹ = (1 + Real.pi / 2)⁻¹ := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv, constantCoeff_den]
  rw [hφ0, hφ1, hS0] at hc1
  have hd : 0 < 1 + Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hinv_pos : 0 < (1 + Real.pi / 2)⁻¹ := inv_pos.mpr hd
  nlinarith

/-- Sign preservation under dominant approximation: if `|a - c * b| ≤ c * d` with `c > 0`,
`0 ≤ d`, and `d < |b|`, then `Real.sign a = Real.sign b`. -/
theorem sign_eq_of_dominant {a b c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (herr : |a - c * b| ≤ c * d) (hdom : d < |b|) :
    Real.sign a = Real.sign b := by
  rcases lt_trichotomy b 0 with hbneg | rfl | hbpos
  · have hbd : d < -b := by simpa [abs_of_neg hbneg] using hdom
    have ha_le : a - c * b ≤ c * d := (abs_sub_le_iff.mp herr).1
    have ha_neg : a < 0 := by nlinarith
    rw [Real.sign_of_neg ha_neg, Real.sign_of_neg hbneg]
  · exfalso
    simp only [abs_zero] at hdom
    linarith
  · have hbd : d < b := by simpa [abs_of_pos hbpos] using hdom
    have ha_ge : -(c * d) ≤ a - c * b := by
      have h := (abs_sub_le_iff.mp herr).2
      linarith
    have ha_pos : 0 < a := by nlinarith
    rw [Real.sign_of_pos ha_pos, Real.sign_of_pos hbpos]

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    |PowerSeries.coeff n (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2))⁻¹ -
      (4 / Real.pi) / (Real.sqrt (Real.log (Real.pi / 2) ^ 2 + Real.pi ^ 2)) ^ (n + 1) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.arctan (Real.pi / Real.log (Real.pi / 2)))| ≤
      (4 / Real.pi) / (Real.sqrt (Real.log (Real.pi / 2) ^ 2 + Real.pi ^ 2)) ^ (n + 1) *
        (1 / 2 : ℝ) ^ n

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (1 / 2 : ℝ) ^ n <
      |Real.cos (((n + 1 : ℕ) : ℝ) * Real.arctan (Real.pi / Real.log (Real.pi / 2)))|

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319116.main := by
  intro h1 h2
  refine ⟨(PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2))⁻¹,
    PowerSeries.mul_inv_cancel _ constantCoeff_den_pos.ne', ?_⟩
  intro n
  rcases theta_bounds with ⟨hth_lo, hth_hi⟩
  match n with
  | 0 =>
    have hcos_pos : 0 < Real.cos (((0 + 1 : ℕ) : ℝ) *
        Real.arctan (Real.pi / Real.log (Real.pi / 2))) := by
      simp only [Nat.zero_add, Nat.cast_one, one_mul]
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [Real.pi_pos]
    rw [Real.sign_of_pos coeff_zero_inv_pos, Real.sign_of_pos hcos_pos]
  | 1 =>
    have hcos_neg : Real.cos (((1 + 1 : ℕ) : ℝ) *
        Real.arctan (Real.pi / Real.log (Real.pi / 2))) < 0 := by
      apply Real.cos_neg_of_pi_div_two_lt_of_lt
      · push_cast; linarith
      · push_cast; linarith [Real.pi_pos]
    rw [Real.sign_of_neg coeff_one_inv_neg, Real.sign_of_neg hcos_neg]
  | n + 2 =>
    have hn : 2 ≤ n + 2 := by omega
    have hr_pos : 0 < Real.sqrt (Real.log (Real.pi / 2) ^ 2 + Real.pi ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hc_pos :
        0 < (4 / Real.pi) /
          (Real.sqrt (Real.log (Real.pi / 2) ^ 2 + Real.pi ^ 2)) ^ (n + 2 + 1) := by
      positivity
    exact sign_eq_of_dominant hc_pos (by positivity) (h1 (n + 2) hn) (h2 (n + 2) hn)

end OMA.R_oeis_a319116_R1
