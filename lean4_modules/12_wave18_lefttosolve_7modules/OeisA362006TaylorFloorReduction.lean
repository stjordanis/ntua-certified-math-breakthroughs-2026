import Mathlib

namespace Wave18LeftToSolve.OeisA362006

open scoped BigOperators

/-- Finite-range hypothesis for `oeis-a362006`: holds for `1 ≤ n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 →
    ∃ m : ℕ, m ≤ 3 * n ∧
      ⌊Real.exp (n : ℝ)⌋ =
        ⌊∑ k ∈ Finset.range (m + 1), (n : ℝ) ^ k / (Nat.factorial k : ℝ)⌋

/-- Diophantine fractional-part lower bound for `e^n` (`n > 100`). -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * n) ≤ Int.fract (Real.exp (n : ℝ))

private lemma exp_tail_term_le (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    (n : ℝ) ^ (3 * n + 1 + j) / ((3 * n + 1 + j).factorial : ℝ) ≤
      ((n : ℝ) ^ (3 * n + 1) / ((3 * n + 1).factorial : ℝ)) * (1 / 3 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hden_pos : (0 : ℝ) < ((3 * n + 1 + j + 1 : ℕ) : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < ((3 * n + 1 + j).factorial : ℝ) := by positivity
    have hratio : (n : ℝ) / ((3 * n + 1 + j + 1 : ℕ) : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
      push_cast
      linarith
    have hstep :
        (n : ℝ) ^ (3 * n + 1 + (j + 1)) / ((3 * n + 1 + (j + 1)).factorial : ℝ) =
        ((n : ℝ) ^ (3 * n + 1 + j) / ((3 * n + 1 + j).factorial : ℝ)) *
          ((n : ℝ) / ((3 * n + 1 + j + 1 : ℕ) : ℝ)) := by
      have hidx : 3 * n + 1 + (j + 1) = (3 * n + 1 + j) + 1 := by omega
      rw [hidx, pow_succ, Nat.factorial_succ]
      push_cast
      field_simp [hden_pos.ne', hfac_pos.ne']
    rw [hstep, pow_succ]
    calc ((n : ℝ) ^ (3 * n + 1 + j) / ((3 * n + 1 + j).factorial : ℝ)) *
            ((n : ℝ) / ((3 * n + 1 + j + 1 : ℕ) : ℝ))
        ≤ (((n : ℝ) ^ (3 * n + 1) / ((3 * n + 1).factorial : ℝ)) * (1 / 3 : ℝ) ^ j) *
            (1 / 3 : ℝ) :=
          mul_le_mul ih hratio (by positivity) (by positivity)
      _ = ((n : ℝ) ^ (3 * n + 1) / ((3 * n + 1).factorial : ℝ)) *
            ((1 / 3 : ℝ) ^ j * (1 / 3 : ℝ)) := by ring

private lemma pow_div_factorial_le_exp_div_three (n : ℕ) :
    (n : ℝ) ^ (3 * n) / ((3 * n).factorial : ℝ) ≤ (Real.exp 1 / 3) ^ (3 * n) := by
  have h1 : ((3 * n : ℕ) : ℝ) ^ (3 * n) / ((3 * n).factorial : ℝ) ≤ Real.exp ((3 * n : ℕ) : ℝ) := by
    have hsum :=
      Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ ((3 * n : ℕ) : ℝ) by positivity) (3 * n + 1)
    have hmem : 3 * n ∈ Finset.range (3 * n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hsingle : ((3 * n : ℕ) : ℝ) ^ (3 * n) / ((3 * n).factorial : ℝ) ≤
        ∑ k ∈ Finset.range (3 * n + 1), ((3 * n : ℕ) : ℝ) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k => ((3 * n : ℕ) : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) hmem
    exact hsingle.trans hsum
  have hexp_pow : Real.exp ((3 * n : ℕ) : ℝ) = (Real.exp 1) ^ (3 * n) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at h1
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (3 * n) := by positivity
  rw [div_pow, le_div_iff₀ h3pos]
  calc (n : ℝ) ^ (3 * n) / ((3 * n).factorial : ℝ) * (3 : ℝ) ^ (3 * n)
      = ((3 : ℝ) * (n : ℝ)) ^ (3 * n) / ((3 * n).factorial : ℝ) := by
        rw [mul_pow]; ring
    _ = ((3 * n : ℕ) : ℝ) ^ (3 * n) / ((3 * n).factorial : ℝ) := by
        push_cast; rfl
    _ ≤ (Real.exp 1) ^ (3 * n) := h1

/-- Sharp exponential Taylor tail bound at truncation `m = 3 * n`:
    `Real.exp n - ∑_{k=0}^{3n} n^k / k! ≤ (1 / 2) * (e / 3)^{3n}`. -/
theorem exp_sub_taylor_3n_le (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (n : ℝ) - ∑ k ∈ Finset.range (3 * n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) ≤
      (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * n) := by
  have hhas : HasSum (fun k : ℕ => (n : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp (n : ℝ)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (n : ℝ)
    simpa [Real.exp_eq_exp_ℝ] using h
  have hsumm : Summable (fun k : ℕ => (n : ℝ) ^ k / (k.factorial : ℝ)) := hhas.summable
  have hsplit := hsumm.sum_add_tsum_nat_add (3 * n + 1)
  rw [hhas.tsum_eq] at hsplit
  have hdiff :
      Real.exp (n : ℝ) - ∑ k ∈ Finset.range (3 * n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) =
      ∑' j : ℕ, (n : ℝ) ^ (3 * n + 1 + j) / ((3 * n + 1 + j).factorial : ℝ) := by
    have hcomm : ∀ j : ℕ, j + (3 * n + 1) = 3 * n + 1 + j := fun j => Nat.add_comm j (3 * n + 1)
    simp_rw [hcomm] at hsplit
    linarith
  rw [hdiff]
  have htail_summ :
      Summable (fun j : ℕ => (n : ℝ) ^ (3 * n + 1 + j) / ((3 * n + 1 + j).factorial : ℝ)) := by
    have h1 := (summable_nat_add_iff (3 * n + 1)).mpr hsumm
    simpa [Nat.add_comm] using h1
  have hgeom_summ :
      Summable (fun j : ℕ =>
        ((n : ℝ) ^ (3 * n + 1) / ((3 * n + 1).factorial : ℝ)) * (1 / 3 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_le :
      (∑' j : ℕ, (n : ℝ) ^ (3 * n + 1 + j) / ((3 * n + 1 + j).factorial : ℝ)) ≤
      ∑' j : ℕ, ((n : ℝ) ^ (3 * n + 1) / ((3 * n + 1).factorial : ℝ)) * (1 / 3 : ℝ) ^ j :=
    htail_summ.tsum_le_tsum (exp_tail_term_le n hn) hgeom_summ
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum_le
  have h32 : (1 - (1 / 3 : ℝ))⁻¹ = 3 / 2 := by norm_num
  rw [h32] at htsum_le
  have hlead :
      (n : ℝ) ^ (3 * n + 1) / ((3 * n + 1).factorial : ℝ) ≤
      (1 / 3 : ℝ) * ((n : ℝ) ^ (3 * n) / ((3 * n).factorial : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hden : (0 : ℝ) < (3 * (n : ℝ) + 1) := by positivity
    have hfrac : (n : ℝ) / (3 * (n : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hfac3 : (0 : ℝ) < ((3 * n).factorial : ℝ) := by positivity
    have heq : (n : ℝ) ^ (3 * n) * (n : ℝ) / ((3 * (n : ℝ) + 1) * ((3 * n).factorial : ℝ)) =
        ((n : ℝ) / (3 * (n : ℝ) + 1)) * ((n : ℝ) ^ (3 * n) / ((3 * n).factorial : ℝ)) := by
      field_simp [hden.ne', hfac3.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hfrac (by positivity)
  calc (∑' j : ℕ, (n : ℝ) ^ (3 * n + 1 + j) / ((3 * n + 1 + j).factorial : ℝ))
      ≤ ((n : ℝ) ^ (3 * n + 1) / ((3 * n + 1).factorial : ℝ)) * (3 / 2 : ℝ) := htsum_le
    _ ≤ ((1 / 3 : ℝ) * ((n : ℝ) ^ (3 * n) / ((3 * n).factorial : ℝ))) * (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hlead (by norm_num)
    _ = (1 / 2 : ℝ) * ((n : ℝ) ^ (3 * n) / ((3 * n).factorial : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * n) :=
        mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp_div_three n) (by norm_num)

/-- Complete `lefttosolve.com` reduction `oeis-a362006.R1`:
    `H1 → H2 → OMA.S_oeis_a362006.main`. -/
theorem main : H1 → H2 →
    ∀ n : ℕ, ∃ m : ℕ, m ≤ 3 * n ∧
      ⌊Real.exp (n : ℝ)⌋ =
        ⌊∑ k ∈ Finset.range (m + 1), (n : ℝ) ^ k / (Nat.factorial k : ℝ)⌋ := by
  intro h1 h2 n
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, by omega, ?_⟩
    simp
  · by_cases hn100 : n ≤ 100
    · exact h1 n (Nat.pos_of_ne_zero hn0) hn100
    · have hgt : 100 < n := Nat.lt_of_not_ge hn100
      have hpos : 1 ≤ n := by omega
      refine ⟨3 * n, le_rfl, ?_⟩
      set S : ℝ := ∑ k ∈ Finset.range (3 * n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)
      have hS_le : S ≤ Real.exp (n : ℝ) :=
        Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (3 * n + 1)
      have htail : Real.exp (n : ℝ) - S ≤ (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * n) :=
        exp_sub_taylor_3n_le n hpos
      have hfract : (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * n) ≤ Int.fract (Real.exp (n : ℝ)) :=
        h2 n hgt
      have hfract_def :
          Int.fract (Real.exp (n : ℝ)) = Real.exp (n : ℝ) - (⌊Real.exp (n : ℝ)⌋ : ℝ) :=
        rfl
      have hfloor_le : (⌊Real.exp (n : ℝ)⌋ : ℝ) ≤ S := by linarith
      have hS_lt : S < (⌊Real.exp (n : ℝ)⌋ : ℝ) + 1 :=
        lt_of_le_of_lt hS_le (Int.lt_floor_add_one (Real.exp (n : ℝ)))
      exact (Int.floor_eq_iff.mpr ⟨hfloor_le, hS_lt⟩).symm

#print axioms main

end Wave18LeftToSolve.OeisA362006
