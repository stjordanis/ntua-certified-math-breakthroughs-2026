import Mathlib

/-!
# Reduction 1 of `oeis-a379446` (binary popcount of `10^(10^n)`)

OEIS A379446 defines `a(n) = (Nat.digits 2 (10 ^ (10 ^ n))).count 1` and conjectures
`a(n) / 10^n → log 5 / log 4` as `n → ∞`.

Since `10^m = 2^m * 5^m` and multiplying a positive integer by `2^m` appends `m` trailing
zeros in base `2` without altering the number of `1` bits, we prove unconditionally:
1. Exact shift invariance: `a n = (Nat.digits 2 (5 ^ (10 ^ n))).count 1`.
2. Exact bit-length sandwich: `2 ^ (L n - 1) ≤ 5 ^ (10 ^ n) < 2 ^ (L n)` where
   `L n = (Nat.digits 2 (5 ^ (10 ^ n))).length`, yielding the exact asymptotic bit-length limit
   `(L n : ℝ) / (10 : ℝ) ^ n → Real.log 5 / Real.log 2`.
3. Since `Real.log 5 / Real.log 4 = (1 / 2) * (Real.log 5 / Real.log 2)`, the conjecture
   reduces cleanly to the two one-sided asymptotic binary-1 density bounds `H1` and `H2`
   solely on the odd powers `5 ^ (10 ^ n)`.
-/

namespace Wave18LeftToSolve.OeisA379446

/-- A379446(n): the number of ones in the binary expansion of `10^(10^n)`. -/
def a (n : ℕ) : ℕ :=
  (Nat.digits 2 (10 ^ (10 ^ n))).count 1

open Filter Topology

/-- Lower asymptotic binary-1 density bound for `5^(10^n)`: the proportion of `1` bits is
eventually at least `1/2 - ε`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (1 / 2 - ε) * ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) ≤
      ((Nat.digits 2 (5 ^ (10 ^ n))).count 1 : ℝ)

/-- Upper asymptotic binary-1 density bound for `5^(10^n)`: the proportion of `1` bits is
eventually at most `1/2 + ε`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((Nat.digits 2 (5 ^ (10 ^ n))).count 1 : ℝ) ≤
      (1 / 2 + ε) * ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ)

section

private lemma digits_two_mul_two (m : ℕ) (hm : m ≠ 0) :
    Nat.digits 2 (2 * m) = 0 :: Nat.digits 2 m := by
  rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * m)]
  have hmod : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
  have hdiv : (2 * m) / 2 = m := Nat.mul_div_cancel_left m (by decide : 0 < 2)
  rw [hmod, hdiv]

private lemma digits_two_pow_two_mul (k m : ℕ) (hm : m ≠ 0) :
    Nat.digits 2 (2 ^ k * m) = List.replicate k 0 ++ Nat.digits 2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    have hne : 2 ^ k * m ≠ 0 := mul_ne_zero (pow_ne_zero k (by decide)) hm
    rw [hmul, digits_two_mul_two _ hne, ih, List.replicate_succ, List.cons_append]

private lemma a_eq_count_five (n : ℕ) :
    a n = (Nat.digits 2 (5 ^ (10 ^ n))).count 1 := by
  unfold a
  have h10 : 10 ^ (10 ^ n) = 2 ^ (10 ^ n) * 5 ^ (10 ^ n) := by
    rw [← mul_pow]; rfl
  rw [h10, digits_two_pow_two_mul (10 ^ n) (5 ^ (10 ^ n)) (pow_ne_zero _ (by decide))]
  rw [List.count_append]
  have hzero : (List.replicate (10 ^ n) 0).count 1 = 0 := by
    rw [List.count_eq_zero]
    intro hx
    rw [List.mem_replicate] at hx
    omega
  omega

private lemma bitlen_pos_five (n : ℕ) :
    0 < (Nat.digits 2 (5 ^ (10 ^ n))).length := by
  rw [Nat.length_digits 2 (5 ^ (10 ^ n)) (by decide) (pow_ne_zero _ (by decide))]
  exact Nat.succ_pos _

private lemma bitlen_bounds_real (n : ℕ) :
    ((10 : ℝ) ^ n * (Real.log 5 / Real.log 2)) <
      ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) ∧
    ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) ≤
      ((10 : ℝ) ^ n * (Real.log 5 / Real.log 2)) + 1 := by
  set m : ℕ := 10 ^ n
  set N : ℕ := 5 ^ m
  set L : ℕ := (Nat.digits 2 N).length
  have hN_ne : N ≠ 0 := pow_ne_zero m (by decide)
  have hL_eq : L = Nat.log 2 N + 1 := Nat.length_digits 2 N (by decide) hN_ne
  have hlo_nat : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN_ne
  have hhi_nat : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo_real : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ (5 : ℝ) ^ m := by
    exact_mod_cast hlo_nat
  have hhi_real : ((5 : ℝ) ^ m) < (2 : ℝ) ^ L := by
    rw [hL_eq]
    exact_mod_cast hhi_nat
  have hlog_lo : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log ((5 : ℝ) ^ m) :=
    Real.log_le_log (by positivity) hlo_real
  have hlog_hi : Real.log ((5 : ℝ) ^ m) < Real.log ((2 : ℝ) ^ L) :=
    Real.log_lt_log (by positivity) hhi_real
  rw [Real.log_pow, Real.log_pow] at hlog_lo hlog_hi
  have hm_cast : (m : ℝ) = (10 : ℝ) ^ n := by
    dsimp [m]
    push_cast
    rfl
  rw [hm_cast] at hlog_lo hlog_hi
  have h1 : (10 : ℝ) ^ n * (Real.log 5 / Real.log 2) < (L : ℝ) := by
    rw [mul_div_assoc', div_lt_iff₀ hlog2_pos]
    linarith
  have h2 : (L : ℝ) ≤ (10 : ℝ) ^ n * (Real.log 5 / Real.log 2) + 1 := by
    have hL_real : (L : ℝ) = (Nat.log 2 N : ℝ) + 1 := by
      rw [hL_eq]
      push_cast
      rfl
    have hlog_div : (Nat.log 2 N : ℝ) ≤ (10 : ℝ) ^ n * (Real.log 5 / Real.log 2) := by
      rw [mul_div_assoc', le_div_iff₀ hlog2_pos]
      linarith
    linarith
  exact ⟨h1, h2⟩

private lemma tendsto_bitlen_div :
    Tendsto (fun n : ℕ => ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) / (10 : ℝ) ^ n)
      atTop (𝓝 (Real.log 5 / Real.log 2)) := by
  have h_lower : ∀ n : ℕ,
      Real.log 5 / Real.log 2 ≤
        ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) / (10 : ℝ) ^ n := by
    intro n
    have hpos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ hpos]
    have hlt := (bitlen_bounds_real n).1
    linarith
  have h_upper : ∀ n : ℕ,
      ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) / (10 : ℝ) ^ n ≤
        Real.log 5 / Real.log 2 + ((1 / 10 : ℝ) ^ n) := by
    intro n
    have hpos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ hpos]
    have hle := (bitlen_bounds_real n).2
    have hpow : (1 / 10 : ℝ) ^ n * (10 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    linarith
  have h_top : Tendsto (fun n : ℕ => Real.log 5 / Real.log 2 + (1 / 10 : ℝ) ^ n)
      atTop (𝓝 (Real.log 5 / Real.log 2)) := by
    have hgeom : Tendsto (fun n : ℕ => (1 / 10 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.add hgeom
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_top h_lower h_upper

private lemma tendsto_density (h1 : H1) (h2 : H2) :
    Tendsto (fun n : ℕ =>
      ((Nat.digits 2 (5 ^ (10 ^ n))).count 1 : ℝ) /
        ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (h1 (ε / 2) hε2)
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (h2 (ε / 2) hε2)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hLpos : (0 : ℝ) < ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) := by
    exact_mod_cast bitlen_pos_five n
  have hlo := hN1 n (le_of_max_le_left hn)
  have hhi := hN2 n (le_of_max_le_right hn)
  have hlo' : 1 / 2 - ε / 2 ≤
      ((Nat.digits 2 (5 ^ (10 ^ n))).count 1 : ℝ) /
        ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) :=
    (le_div_iff₀ hLpos).mpr hlo
  have hhi' :
      ((Nat.digits 2 (5 ^ (10 ^ n))).count 1 : ℝ) /
        ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) ≤ 1 / 2 + ε / 2 :=
    (div_le_iff₀ hLpos).mpr hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma log5_div_log4_eq :
    (1 / 2 : ℝ) * (Real.log 5 / Real.log 2) = Real.log 5 / Real.log 4 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  push_cast
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

end

theorem main : H1 → H2 → (Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ n) Filter.atTop
      (nhds (Real.log 5 / Real.log 4))) := by
  intro h1 h2
  have hprod :
      Tendsto (fun n : ℕ =>
        (((Nat.digits 2 (5 ^ (10 ^ n))).count 1 : ℝ) /
          ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ)) *
        (((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) / (10 : ℝ) ^ n))
        atTop (𝓝 ((1 / 2 : ℝ) * (Real.log 5 / Real.log 2))) :=
    (tendsto_density h1 h2).mul tendsto_bitlen_div
  rw [log5_div_log4_eq] at hprod
  refine hprod.congr fun n => ?_
  have hLne : ((Nat.digits 2 (5 ^ (10 ^ n))).length : ℝ) ≠ 0 := by
    exact_mod_cast (bitlen_pos_five n).ne'
  rw [a_eq_count_five n]
  field_simp [hLne]

end Wave18LeftToSolve.OeisA379446
