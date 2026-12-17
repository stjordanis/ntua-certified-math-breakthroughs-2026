import Mathlib

namespace Wave18LeftToSolve.OeisA397445

open Polynomial Finset

/-- Verbatim `OMA.S_oeis_a397445.krawtchouk`: the `n × n` Krawtchouk matrix over `ℤ`. -/
def krawtchouk (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  ∑ k ∈ Finset.range (min i.val j.val + 1),
    (-1 : ℤ) ^ k * (Nat.choose j.val k : ℤ) *
      (Nat.choose (n - 1 - j.val) (i.val - k) : ℤ)

private lemma coeff_one_add_X_pow (a m : ℕ) :
    ((1 + X : ℤ[X]) ^ a).coeff m = (Nat.choose a m : ℤ) := by
  rw [add_comm, coeff_X_add_one_pow]

private lemma coeff_one_sub_X_pow (b m : ℕ) :
    ((1 - X : ℤ[X]) ^ b).coeff m = (-1 : ℤ) ^ m * (Nat.choose b m : ℤ) := by
  have h : (1 - X : ℤ[X]) = C (1 : ℤ) + C (-1 : ℤ) * X := by
    simp [sub_eq_add_neg]
  rw [h, add_comm]
  have h2 : (C (-1 : ℤ) * X + C (1 : ℤ)) ^ b =
      ∑ k ∈ Finset.range (b + 1), C ((-1 : ℤ) ^ k * (Nat.choose b k : ℤ)) * X ^ k := by
    rw [add_pow]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_one, one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, map_mul]
    ring
  rw [h2, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow]
  by_cases hmb : m ≤ b
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [Ne.symm hkm]
    · intro hm
      exfalso
      exact hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hmb))
  · have hch : Nat.choose b m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmb)
    rw [hch, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hkm : k ≠ m := by
      have := Finset.mem_range.mp hk
      omega
    simp [Ne.symm hkm]

private lemma krawtchouk_eq_coeff (n : ℕ) (i j : Fin n) :
    krawtchouk n i j = ((1 + X : ℤ[X]) ^ (n - 1 - j.val) * (1 - X : ℤ[X]) ^ j.val).coeff i.val := by
  unfold krawtchouk
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hswap :
      (∑ k ∈ Finset.range (i.val + 1),
        ((1 + X : ℤ[X]) ^ (n - 1 - j.val)).coeff k *
        ((1 - X : ℤ[X]) ^ j.val).coeff (i.val - k)) =
      ∑ k ∈ Finset.range (i.val + 1),
        ((1 + X : ℤ[X]) ^ (n - 1 - j.val)).coeff (i.val - k) *
        ((1 - X : ℤ[X]) ^ j.val).coeff k := by
    rw [← Finset.sum_range_reflect (fun k =>
      ((1 + X : ℤ[X]) ^ (n - 1 - j.val)).coeff k *
      ((1 - X : ℤ[X]) ^ j.val).coeff (i.val - k)) (i.val + 1)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hki : k ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : i.val + 1 - 1 - k = i.val - k := by omega
    have h2 : i.val - (i.val - k) = k := by omega
    rw [h1, h2]
  rw [hswap]
  simp_rw [coeff_one_add_X_pow, coeff_one_sub_X_pow]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left i.val j.val)))]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  · intro k hk hnot
    have hki : k ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkj : j.val < k := by
      have : ¬ k < min i.val j.val + 1 := fun h => hnot (Finset.mem_range.mpr h)
      omega
    rw [Nat.choose_eq_zero_of_lt hkj]
    simp

/-- Palindromic / anti-palindromic symmetry predicate for a polynomial of degree bound `d`. -/
private def IsPalindromic (P : ℤ[X]) (d : ℕ) (s : ℤ) : Prop :=
  (∀ m, d < m → P.coeff m = 0) ∧ (∀ m, m ≤ d → P.coeff (d - m) = s * P.coeff m)

private lemma palindromic_one : IsPalindromic (1 : ℤ[X]) 0 1 := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [coeff_one]; simp [Nat.ne_of_gt hm]
  · have hm0 : m = 0 := by omega
    subst hm0; simp

private lemma palindromic_mul_one_add_X {P : ℤ[X]} {d : ℕ} {s : ℤ}
    (hP : IsPalindromic P d s) :
    IsPalindromic (P * (1 + X)) (d + 1) s := by
  have hmul : ∀ m : ℕ, (P * (1 + X)).coeff m =
      P.coeff m + if m = 0 then 0 else P.coeff (m - 1) := by
    intro m
    rw [mul_add, mul_one, coeff_add]
    cases m with
    | zero => simp
    | succ m => simp [coeff_mul_X]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [hmul]
    have h1 : P.coeff m = 0 := hP.1 m (by omega)
    have h2 : P.coeff (m - 1) = 0 := hP.1 (m - 1) (by omega)
    have hm0 : m ≠ 0 := by omega
    simp [h1, h2, hm0]
  · rw [hmul (d + 1 - m), hmul m]
    by_cases hm0 : m = 0
    · subst hm0
      have hgt : P.coeff (d + 1) = 0 := hP.1 (d + 1) (by omega)
      have h0 : P.coeff d = s * P.coeff 0 := by simpa using hP.2 0 (Nat.zero_le d)
      simp [hgt, h0]
    · by_cases hmd : m = d + 1
      · subst hmd
        have hgt : P.coeff (d + 1) = 0 := hP.1 (d + 1) (by omega)
        have hsym : P.coeff 0 = s * P.coeff d := by simpa using hP.2 d le_rfl
        simp [hgt, hsym]
      · have hne : d + 1 - m ≠ 0 := by omega
        have hle1 : m ≤ d := by omega
        have hle2 : m - 1 ≤ d := by omega
        have heq1 : d + 1 - m - 1 = d - m := by omega
        have heq2 : d + 1 - m = d - (m - 1) := by omega
        simp only [hne, hm0, ↓reduceIte, heq1]
        rw [heq2, hP.2 (m - 1) hle2, hP.2 m hle1]
        ring

private lemma palindromic_mul_one_sub_X {P : ℤ[X]} {d : ℕ} {s : ℤ}
    (hP : IsPalindromic P d s) :
    IsPalindromic (P * (1 - X)) (d + 1) (-s) := by
  have hmul : ∀ m : ℕ, (P * (1 - X)).coeff m =
      P.coeff m - if m = 0 then 0 else P.coeff (m - 1) := by
    intro m
    rw [mul_sub, mul_one, coeff_sub]
    cases m with
    | zero => simp
    | succ m => simp [coeff_mul_X]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rw [hmul]
    have h1 : P.coeff m = 0 := hP.1 m (by omega)
    have h2 : P.coeff (m - 1) = 0 := hP.1 (m - 1) (by omega)
    have hm0 : m ≠ 0 := by omega
    simp [h1, h2, hm0]
  · rw [hmul (d + 1 - m), hmul m]
    by_cases hm0 : m = 0
    · subst hm0
      have hgt : P.coeff (d + 1) = 0 := hP.1 (d + 1) (by omega)
      have h0 : P.coeff d = s * P.coeff 0 := by simpa using hP.2 0 (Nat.zero_le d)
      simp [hgt, h0]
    · by_cases hmd : m = d + 1
      · subst hmd
        have hgt : P.coeff (d + 1) = 0 := hP.1 (d + 1) (by omega)
        have hsym : P.coeff 0 = s * P.coeff d := by simpa using hP.2 d le_rfl
        simp only [tsub_self, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          add_tsub_cancel_right, hgt, zero_sub]
        linarith
      · have hne : d + 1 - m ≠ 0 := by omega
        have hle1 : m ≤ d := by omega
        have hle2 : m - 1 ≤ d := by omega
        have heq1 : d + 1 - m - 1 = d - m := by omega
        have heq2 : d + 1 - m = d - (m - 1) := by omega
        simp only [hne, hm0, ↓reduceIte, heq1]
        rw [heq2, hP.2 (m - 1) hle2, hP.2 m hle1]
        ring

private lemma palindromic_krawtchouk_poly (a b : ℕ) :
    IsPalindromic ((1 + X : ℤ[X]) ^ a * (1 - X : ℤ[X]) ^ b) (a + b) ((-1 : ℤ) ^ b) := by
  induction b with
  | zero =>
    simp only [pow_zero, mul_one, add_zero]
    induction a with
    | zero => simpa using palindromic_one
    | succ a ih =>
      rw [pow_succ]
      exact palindromic_mul_one_add_X ih
  | succ b ih =>
    have h : (1 + X : ℤ[X]) ^ a * (1 - X : ℤ[X]) ^ (b + 1) =
        ((1 + X : ℤ[X]) ^ a * (1 - X : ℤ[X]) ^ b) * (1 - X : ℤ[X]) := by
      rw [pow_succ, mul_assoc]
    rw [h, show a + (b + 1) = (a + b) + 1 by omega, pow_succ', neg_one_mul]
    exact palindromic_mul_one_sub_X ih

/-- Exact Krawtchouk row-reflection symmetry: `K(n - 1 - i, j) = (-1)^j * K(i, j)`. -/
theorem krawtchouk_rev_row (n : ℕ) (i j : Fin n) :
    krawtchouk n i.rev j = (-1 : ℤ) ^ j.val * krawtchouk n i j := by
  rw [krawtchouk_eq_coeff, krawtchouk_eq_coeff]
  have hj : j.val ≤ n - 1 := by omega
  have hsum : (n - 1 - j.val) + j.val = n - 1 := Nat.sub_add_cancel hj
  have hpal := palindromic_krawtchouk_poly (n - 1 - j.val) j.val
  rw [hsum] at hpal
  have hirev : i.rev.val = n - 1 - i.val := by
    simp [Fin.val_rev]; omega
  rw [hirev]
  exact hpal.2 i.val (by omega)

/-- Exact permanent sign-flip identity: `perm(K_n) = (-1)^(n*(n-1)/2) * perm(K_n)`. -/
theorem krawtchouk_permanent_reflection (n : ℕ) :
    (krawtchouk n).permanent =
      (-1 : ℤ) ^ (∑ j : Fin n, j.val) * (krawtchouk n).permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  let revPerm : Equiv.Perm (Fin n) := Fin.revPerm
  refine Equiv.sum_comp (Equiv.mulLeft revPerm) (fun σ : Equiv.Perm (Fin n) =>
    ∏ j : Fin n, krawtchouk n (σ j) j) |>.symm.trans ?_
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hterm : (∏ j : Fin n, krawtchouk n ((revPerm * σ) j) j) =
      ∏ j : Fin n, ((-1 : ℤ) ^ j.val * krawtchouk n (σ j) j) := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact krawtchouk_rev_row n (σ j) j
  change (∏ j : Fin n, krawtchouk n ((revPerm * σ) j) j) =
      ((-1 : ℤ) ^ (∑ j : Fin n, j.val)) * ∏ i : Fin n, krawtchouk n (σ i) i
  rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma sum_fin_val_odd (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    Odd (∑ j : Fin n, j.val) := by
  have hsum : ∑ j : Fin n, j.val = n * (n - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k) n]
    exact Finset.sum_range_id n
  rw [hsum]
  rcases hn with h2 | h3
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
    have hsub : 4 * q + 2 - 1 = 4 * q + 1 := by omega
    rw [hsub]
    have hcalc : (4 * q + 2) * (4 * q + 1) / 2 = 2 * (4 * q ^ 2 + 3 * q) + 1 :=
      Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    rw [hcalc]
    exact ⟨4 * q ^ 2 + 3 * q, by ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    have hsub : 4 * q + 3 - 1 = 4 * q + 2 := by omega
    rw [hsub]
    have hcalc : (4 * q + 3) * (4 * q + 2) / 2 = 2 * (4 * q ^ 2 + 5 * q + 1) + 1 :=
      Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    rw [hcalc]
    exact ⟨4 * q ^ 2 + 5 * q + 1, by ring⟩

/-- Complete `←` direction of `OMA.S_oeis_a397445.main`:
    for EVERY `n` with `n ≡ 2` or `3 (mod 4)`, the `n × n` Krawtchouk permanent vanishes! -/
theorem krawtchouk_permanent_eq_zero_of_mod_four (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    (krawtchouk n).permanent = 0 := by
  have href := krawtchouk_permanent_reflection n
  have hodd := sum_fin_val_odd n hn
  rw [hodd.neg_one_pow] at href
  omega

/-- Certified nonvanishing witnesses for `n = 0, 1, 4` (`n % 4 ∈ {0, 1}`). -/
theorem krawtchouk_permanent_small_nonzero :
    (krawtchouk 0).permanent = 1 ∧
    (krawtchouk 1).permanent = 1 ∧
    (krawtchouk 4).permanent = 24 := by
  decide

#print axioms krawtchouk_permanent_eq_zero_of_mod_four
#print axioms krawtchouk_permanent_small_nonzero

end Wave18LeftToSolve.OeisA397445
