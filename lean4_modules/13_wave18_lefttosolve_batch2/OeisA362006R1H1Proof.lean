import Mathlib

namespace Wave18LeftToSolve.OeisA362006R1H1

open scoped BigOperators

private def eNum : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * eNum k + 1

private lemma eNum_div_fac (m : ℕ) :
    (eNum m : ℝ) / (m.factorial : ℝ) =
      ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / (k.factorial : ℝ) := by
  induction m with
  | zero => simp [eNum]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, eNum, Nat.factorial_succ]
    push_cast
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hm1, hfac]

private def B : ℕ := 1532495540865888858358347027150309183618739122183602176
private def lo1 : ℕ := 4165754780930261844988533633767299155890712659115608909
private def hi1 : ℕ := 4165754780930261844988533633767299155890712659115608910
private def r3Hi : ℕ := 1140036880395639482663268257015642088903369287906328966

private lemma hB_pos_nat : 0 < B := by decide
private lemma hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos_nat

private lemma hlo1_nat : lo1 * Nat.factorial 46 ≤ eNum 46 * B := by decide
private lemma hhi1_nat : (eNum 46 + 1) * B ≤ hi1 * Nat.factorial 46 := by decide
private lemma hr3Hi_nat : hi1 ^ 3 ≤ r3Hi * (27 * B ^ 2) := by decide
private lemma hB_even : 2 * (B / 2) = B := by decide

private lemma lo1_le_exp_one : (lo1 : ℝ) / (B : ℝ) ≤ Real.exp 1 := by
  have hsum : ∑ k ∈ Finset.range 47, (1 : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 47
  have h1 : (eNum 46 : ℝ) / (Nat.factorial 46 : ℝ) ≤ Real.exp 1 := by
    rw [eNum_div_fac 46]
    simpa using hsum
  have hfac : (0 : ℝ) < (Nat.factorial 46 : ℝ) := by positivity
  have hnat : (lo1 : ℝ) * (Nat.factorial 46 : ℝ) ≤ (eNum 46 : ℝ) * (B : ℝ) := by
    exact_mod_cast hlo1_nat
  have hdiv : (lo1 : ℝ) / (B : ℝ) ≤ (eNum 46 : ℝ) / (Nat.factorial 46 : ℝ) := by
    rw [div_le_div_iff₀ hB_pos hfac]
    exact hnat
  exact hdiv.trans h1

private lemma exp_one_le_hi1 : Real.exp 1 ≤ (hi1 : ℝ) / (B : ℝ) := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 47) (by norm_num)
  have habs : Real.exp 1 - ∑ k ∈ Finset.range 47, (1 : ℝ) ^ k / (k.factorial : ℝ) ≤
      |(1 : ℝ)| ^ 47 * ((Nat.succ 47 : ℝ) / ((Nat.factorial 47 : ℝ) * 47)) :=
    (abs_sub_le_iff.mp hb).1
  have htail : |(1 : ℝ)| ^ 47 * ((Nat.succ 47 : ℝ) / ((Nat.factorial 47 : ℝ) * 47)) ≤
      1 / (Nat.factorial 46 : ℝ) := by
    rw [abs_one, one_pow, one_mul, Nat.factorial_succ]
    push_cast
    have hfac : (0 : ℝ) < (Nat.factorial 46 : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hfac]
    nlinarith
  have hsum_eq : ∑ k ∈ Finset.range 47, (1 : ℝ) ^ k / (k.factorial : ℝ) =
      (eNum 46 : ℝ) / (Nat.factorial 46 : ℝ) := by
    rw [eNum_div_fac 46]
    simp
  have hupper : Real.exp 1 ≤ ((eNum 46 + 1 : ℕ) : ℝ) / (Nat.factorial 46 : ℝ) := by
    rw [hsum_eq] at habs
    push_cast
    rw [add_div]
    linarith
  have hfac : (0 : ℝ) < (Nat.factorial 46 : ℝ) := by positivity
  have hnat : ((eNum 46 + 1 : ℕ) : ℝ) * (B : ℝ) ≤ (hi1 : ℝ) * (Nat.factorial 46 : ℝ) := by
    exact_mod_cast hhi1_nat
  have hdiv : ((eNum 46 + 1 : ℕ) : ℝ) / (Nat.factorial 46 : ℝ) ≤ (hi1 : ℝ) / (B : ℝ) := by
    rw [div_le_div_iff₀ hfac hB_pos]
    exact hnat
  exact hupper.trans hdiv

private lemma exp_div_three_cube_le : (Real.exp 1 / 3) ^ 3 ≤ (r3Hi : ℝ) / (B : ℝ) := by
  have h1 : Real.exp 1 / 3 ≤ (hi1 : ℝ) / (3 * (B : ℝ)) := by
    have h := exp_one_le_hi1
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (mul_pos (by norm_num) hB_pos)]
    have h' : Real.exp 1 * (B : ℝ) ≤ (hi1 : ℝ) := (le_div_iff₀ hB_pos).mp h
    linarith
  have h2 : (Real.exp 1 / 3) ^ 3 ≤ ((hi1 : ℝ) / (3 * (B : ℝ))) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have h3 : ((hi1 : ℝ) / (3 * (B : ℝ))) ^ 3 = (hi1 : ℝ) ^ 3 / (27 * (B : ℝ) ^ 3) := by
    ring
  have hnat : (hi1 : ℝ) ^ 3 ≤ (r3Hi : ℝ) * (27 * (B : ℝ) ^ 2) := by
    exact_mod_cast hr3Hi_nat
  have h4 : (hi1 : ℝ) ^ 3 / (27 * (B : ℝ) ^ 3) ≤ (r3Hi : ℝ) / (B : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hB_pos 3)) hB_pos]
    nlinarith [hB_pos]
  exact h2.trans (h3.le.trans h4)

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

private theorem exp_sub_taylor_3n_le (n : ℕ) (hn : 1 ≤ n) :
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

private lemma nat_div_le_real_div (a : ℕ) : ((a / B : ℕ) : ℝ) ≤ (a : ℝ) / (B : ℝ) := by
  rw [le_div_iff₀ hB_pos]
  exact_mod_cast Nat.div_mul_le_self a B

private lemma real_div_lt_nat_div_add_one (a : ℕ) :
    (a : ℝ) / (B : ℝ) < ((a / B : ℕ) : ℝ) + 1 := by
  rw [div_lt_iff₀ hB_pos]
  have hlt : a < (a / B) * B + B := by
    have := Nat.lt_div_mul_add hB_pos_nat (a := a)
    linarith
  have hltR : (a : ℝ) < ((a / B : ℕ) : ℝ) * (B : ℝ) + (B : ℝ) := by exact_mod_cast hlt
  linarith

private lemma step_lo_le (n lo : ℕ) (hlo : (lo : ℝ) / (B : ℝ) ≤ Real.exp (n : ℝ)) :
    (((lo * lo1) / B : ℕ) : ℝ) / (B : ℝ) ≤ Real.exp ((n + 1 : ℕ) : ℝ) := by
  have h1 : (((lo * lo1) / B : ℕ) : ℝ) / (B : ℝ) ≤
      ((lo : ℝ) / (B : ℝ)) * ((lo1 : ℝ) / (B : ℝ)) := by
    have hmul : (((lo * lo1) / B : ℕ) : ℝ) ≤ ((lo : ℝ) * (lo1 : ℝ)) / (B : ℝ) := by
      simpa [Nat.cast_mul] using nat_div_le_real_div (lo * lo1)
    calc (((lo * lo1) / B : ℕ) : ℝ) / (B : ℝ)
        ≤ (((lo : ℝ) * (lo1 : ℝ)) / (B : ℝ)) / (B : ℝ) :=
          div_le_div_of_nonneg_right hmul hB_pos.le
      _ = ((lo : ℝ) / (B : ℝ)) * ((lo1 : ℝ) / (B : ℝ)) := by ring
  have h2 : ((lo : ℝ) / (B : ℝ)) * ((lo1 : ℝ) / (B : ℝ)) ≤ Real.exp (n : ℝ) * Real.exp 1 :=
    mul_le_mul hlo lo1_le_exp_one (by positivity) (Real.exp_pos _).le
  have hexp : Real.exp (n : ℝ) * Real.exp 1 = Real.exp ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.exp_add]
    push_cast
    rfl
  exact h1.trans (h2.trans hexp.le)

private lemma step_hi_ge (n hi : ℕ) (hhi : Real.exp (n : ℝ) ≤ (hi : ℝ) / (B : ℝ)) :
    Real.exp ((n + 1 : ℕ) : ℝ) ≤ (((hi * hi1) / B + 1 : ℕ) : ℝ) / (B : ℝ) := by
  have hexp : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp (n : ℝ) * Real.exp 1 := by
    rw [← Real.exp_add]
    push_cast
    rfl
  have h1 : Real.exp (n : ℝ) * Real.exp 1 ≤ ((hi : ℝ) / (B : ℝ)) * ((hi1 : ℝ) / (B : ℝ)) :=
    mul_le_mul hhi exp_one_le_hi1 (Real.exp_pos _).le (by positivity)
  have h2 : ((hi : ℝ) / (B : ℝ)) * ((hi1 : ℝ) / (B : ℝ)) ≤
      (((hi * hi1) / B + 1 : ℕ) : ℝ) / (B : ℝ) := by
    have hlt := real_div_lt_nat_div_add_one (hi * hi1)
    have hle : ((hi : ℝ) * (hi1 : ℝ)) / (B : ℝ) ≤ (((hi * hi1) / B + 1 : ℕ) : ℝ) := by
      push_cast at hlt ⊢
      linarith
    calc ((hi : ℝ) / (B : ℝ)) * ((hi1 : ℝ) / (B : ℝ))
        = (((hi : ℝ) * (hi1 : ℝ)) / (B : ℝ)) / (B : ℝ) := by ring
      _ ≤ (((hi * hi1) / B + 1 : ℕ) : ℝ) / (B : ℝ) :=
        div_le_div_of_nonneg_right hle hB_pos.le
  exact hexp.le.trans (h1.trans h2)

private lemma step_bnd_ge (n b : ℕ)
    (hb : (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * n) ≤ (b : ℝ) / (B : ℝ)) :
    (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * (n + 1)) ≤ (((b * r3Hi) / B + 1 : ℕ) : ℝ) / (B : ℝ) := by
  have hpow : (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * (n + 1)) =
      ((1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * n)) * (Real.exp 1 / 3) ^ 3 := by
    rw [show 3 * (n + 1) = 3 * n + 3 by omega, pow_add]
    ring
  have h1 : ((1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * n)) * (Real.exp 1 / 3) ^ 3 ≤
      ((b : ℝ) / (B : ℝ)) * ((r3Hi : ℝ) / (B : ℝ)) :=
    mul_le_mul hb exp_div_three_cube_le (by positivity) (by positivity)
  have h2 : ((b : ℝ) / (B : ℝ)) * ((r3Hi : ℝ) / (B : ℝ)) ≤
      (((b * r3Hi) / B + 1 : ℕ) : ℝ) / (B : ℝ) := by
    have hlt := real_div_lt_nat_div_add_one (b * r3Hi)
    have hle : ((b : ℝ) * (r3Hi : ℝ)) / (B : ℝ) ≤ (((b * r3Hi) / B + 1 : ℕ) : ℝ) := by
      push_cast at hlt ⊢
      linarith
    calc ((b : ℝ) / (B : ℝ)) * ((r3Hi : ℝ) / (B : ℝ))
        = (((b : ℝ) * (r3Hi : ℝ)) / (B : ℝ)) / (B : ℝ) := by ring
      _ ≤ (((b * r3Hi) / B + 1 : ℕ) : ℝ) / (B : ℝ) :=
        div_le_div_of_nonneg_right hle hB_pos.le
  exact hpow.le.trans (h1.trans h2)

private lemma taylor_3_ge_20 :
    (20 : ℝ) ≤ ∑ k ∈ Finset.range 10, (3 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

private def checkLoop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k + 1, n, lo, hi, b =>
    let qLo := lo / B
    let qHi := hi / B
    let ok :=
      if n == 0 then true
      else if n == 3 then qLo == 20 && qHi == 20
      else qLo == qHi && qLo * B + b ≤ lo
    ok && checkLoop k (n + 1) ((lo * lo1) / B) ((hi * hi1) / B + 1) ((b * r3Hi) / B + 1)

private lemma checkLoop_101 : checkLoop 101 0 B B (B / 2) = true := by decide

private lemma checkLoop_sound :
    ∀ (k n lo hi b : ℕ),
      checkLoop k n lo hi b = true →
      (lo : ℝ) / (B : ℝ) ≤ Real.exp (n : ℝ) →
      Real.exp (n : ℝ) ≤ (hi : ℝ) / (B : ℝ) →
      (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * n) ≤ (b : ℝ) / (B : ℝ) →
      ∀ m : ℕ, n ≤ m → m < n + k → 1 ≤ m →
        ∃ t : ℕ, t ≤ 3 * m ∧
          ⌊Real.exp (m : ℝ)⌋ =
            ⌊∑ j ∈ Finset.range (t + 1), (m : ℝ) ^ j / (Nat.factorial j : ℝ)⌋ := by
  intro k
  induction k with
  | zero =>
    intro n lo hi b _ _ _ _ m hnm hlt _
    omega
  | succ k ih =>
    intro n lo hi b hchk hlo hhi hb m hnm hlt hm1
    simp only [checkLoop, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrest⟩
    by_cases hmn : m = n
    · subst hmn
      have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
      simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hm3 : m = 3
      · subst hm3
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
        rcases hok with ⟨hqLo, hqHi⟩
        have hge20 : (20 : ℝ) ≤ Real.exp (3 : ℝ) := by
          have h := nat_div_le_real_div lo
          rw [hqLo] at h
          exact_mod_cast h.trans hlo
        have hlt21 : Real.exp (3 : ℝ) < (20 : ℝ) + 1 := by
          have h := real_div_lt_nat_div_add_one hi
          rw [hqHi] at h
          exact_mod_cast hhi.trans_lt h
        have hflE : ⌊Real.exp (3 : ℝ)⌋ = 20 := by
          rw [Int.floor_eq_iff]
          exact ⟨by exact_mod_cast hge20, by exact_mod_cast hlt21⟩
        refine ⟨9, by omega, ?_⟩
        set S : ℝ := ∑ j ∈ Finset.range 10, ((3 : ℕ) : ℝ) ^ j / (Nat.factorial j : ℝ)
        have hS_le : S ≤ Real.exp ((3 : ℕ) : ℝ) :=
          Real.sum_le_exp_of_nonneg (by positivity) 10
        have hS_ge : (20 : ℝ) ≤ S := by
          simpa [S] using taylor_3_ge_20
        have hflS : ⌊S⌋ = 20 := by
          rw [Int.floor_eq_iff]
          exact ⟨by exact_mod_cast hS_ge, by exact_mod_cast hS_le.trans_lt hlt21⟩
        push_cast
        rw [hflE, hflS]
      · have hm3b : (m == 3) = false := beq_false_of_ne hm3
        simp only [hm3b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hok
        rcases hok with ⟨hqeq, hmargin⟩
        set q : ℕ := lo / B
        have hq_le : (q : ℝ) ≤ Real.exp (m : ℝ) := (nat_div_le_real_div lo).trans hlo
        have hexp_lt : Real.exp (m : ℝ) < (q : ℝ) + 1 := by
          have h := real_div_lt_nat_div_add_one hi
          rw [← hqeq] at h
          exact hhi.trans_lt h
        have hflE : ⌊Real.exp (m : ℝ)⌋ = (q : ℤ) := by
          rw [Int.floor_eq_iff]
          exact ⟨by exact_mod_cast hq_le, by exact_mod_cast hexp_lt⟩
        refine ⟨3 * m, le_rfl, ?_⟩
        set S : ℝ := ∑ j ∈ Finset.range (3 * m + 1), (m : ℝ) ^ j / (Nat.factorial j : ℝ)
        have hS_le : S ≤ Real.exp (m : ℝ) :=
          Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (3 * m + 1)
        have htail : Real.exp (m : ℝ) - S ≤ (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * m) :=
          exp_sub_taylor_3n_le m hm1
        have hmarR : (q : ℝ) * (B : ℝ) + (b : ℝ) ≤ (lo : ℝ) := by
          exact_mod_cast hmargin
        have hmarDiv : (q : ℝ) + (b : ℝ) / (B : ℝ) ≤ (lo : ℝ) / (B : ℝ) := by
          rw [add_div_eq_mul_add_div _ _ hB_pos.ne']
          exact div_le_div_of_nonneg_right hmarR hB_pos.le
        have hS_ge : (q : ℝ) ≤ S := by linarith
        have hS_lt : S < (q : ℝ) + 1 := hS_le.trans_lt hexp_lt
        have hflS : ⌊S⌋ = (q : ℤ) := by
          rw [Int.floor_eq_iff]
          exact ⟨by exact_mod_cast hS_ge, by exact_mod_cast hS_lt⟩
        rw [hflE, hflS]
    · exact ih (n + 1) ((lo * lo1) / B) ((hi * hi1) / B + 1) ((b * r3Hi) / B + 1) hrest
        (step_lo_le n lo hlo) (step_hi_ge n hi hhi) (step_bnd_ge n b hb) m
        (by omega) (by omega) hm1

theorem main_H1 :
    ∀ n : ℕ, 1 ≤ n → n ≤ 100 →
      ∃ m : ℕ, m ≤ 3 * n ∧
        ⌊Real.exp (n : ℝ)⌋ =
          ⌊∑ k ∈ Finset.range (m + 1), (n : ℝ) ^ k / (Nat.factorial k : ℝ)⌋ := by
  intro n hn1 hn100
  have hlo0 : (B : ℝ) / (B : ℝ) ≤ Real.exp ((0 : ℕ) : ℝ) := by
    rw [div_self hB_pos.ne']; simp
  have hhi0 : Real.exp ((0 : ℕ) : ℝ) ≤ (B : ℝ) / (B : ℝ) := by
    rw [div_self hB_pos.ne']; simp
  have hb0 : (1 / 2 : ℝ) * (Real.exp 1 / 3) ^ (3 * 0) ≤ ((B / 2 : ℕ) : ℝ) / (B : ℝ) := by
    have hev : (2 : ℝ) * ((B / 2 : ℕ) : ℝ) = (B : ℝ) := by exact_mod_cast hB_even
    simp only [mul_zero, pow_zero, mul_one]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hB_pos]
    linarith
  exact checkLoop_sound 101 0 B B (B / 2) checkLoop_101 hlo0 hhi0 hb0 n
    (Nat.zero_le n) (by omega) hn1

#print axioms main_H1

end Wave18LeftToSolve.OeisA362006R1H1
