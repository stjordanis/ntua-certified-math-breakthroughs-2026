import Mathlib

namespace Wave18LeftToSolve.Mo103196

open Polynomial

/-- Verbatim `OMA.S_mo_103196.weight`: Hamming weight of a polynomial over `F_2`. -/
def weight (q : (ZMod 2)[X]) : ℕ := q.support.card

/-- Verbatim `OMA.S_mo_103196.f`: `X^N + X^3 + X^2 + X + 1` over `F_2`. -/
noncomputable def f (N : ℕ) : (ZMod 2)[X] := X ^ N + X ^ 3 + X ^ 2 + X + 1

/-- Verbatim `OMA.S_mo_103196.g`: `X^N + X^4 + X^3 + X^2 + X + 1` over `F_2`. -/
noncomputable def g (N : ℕ) : (ZMod 2)[X] := X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1

private lemma x_add_one_ne_zero : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
  simp at h0

private lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from rfl, h, map_zero]

private lemma f_mul_x_add_one (N : ℕ) :
    f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + 1 := by
  unfold f
  have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly
  have hexp :
      (X ^ N + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) * (X + 1) =
      X ^ (N + 1) + X ^ N + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1 := by
    ring
  rw [hexp, h2]
  ring

private lemma g_mul_x_add_one (N : ℕ) :
    g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + 1 := by
  unfold g
  have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly
  have hexp :
      (X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) * (X + 1) =
      X ^ (N + 1) + X ^ N + X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1 := by
    ring
  rw [hexp, h2]
  ring

private lemma coeff_f (N k : ℕ) (hN : 6 ≤ N) :
    (f N).coeff k ≠ 0 ↔ k ∈ ({N, 3, 2, 1, 0} : Finset ℕ) := by
  unfold f
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one, Finset.mem_insert, Finset.mem_singleton]
  by_cases hkn : k = N
  · subst hkn
    have h3 : k ≠ 3 := by omega
    have h2 : k ≠ 2 := by omega
    have h1 : (1 : ℕ) ≠ k := by omega
    have h0 : k ≠ 0 := by omega
    simp [h3, h2, h1, h0]
  · by_cases hk4 : k < 4
    · interval_cases k
      · have h0N : (0 : ℕ) ≠ N := by omega
        simp [h0N]
      · have h1N : (1 : ℕ) ≠ N := by omega
        simp [h1N]
      · have h2N : (2 : ℕ) ≠ N := by omega
        simp [h2N]
      · have h3N : (3 : ℕ) ≠ N := by omega
        simp [h3N]
    · have h3 : k ≠ 3 := by omega
      have h2 : k ≠ 2 := by omega
      have h1 : k ≠ 1 := by omega
      have h1' : (1 : ℕ) ≠ k := by omega
      have h0 : k ≠ 0 := by omega
      simp [hkn, h3, h2, h1, h1', h0]

private lemma coeff_g (N k : ℕ) (hN : 6 ≤ N) :
    (g N).coeff k ≠ 0 ↔ k ∈ ({N, 4, 3, 2, 1, 0} : Finset ℕ) := by
  unfold g
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one, Finset.mem_insert, Finset.mem_singleton]
  by_cases hkn : k = N
  · subst hkn
    have h4 : k ≠ 4 := by omega
    have h3 : k ≠ 3 := by omega
    have h2 : k ≠ 2 := by omega
    have h1 : (1 : ℕ) ≠ k := by omega
    have h0 : k ≠ 0 := by omega
    simp [h4, h3, h2, h1, h0]
  · by_cases hk5 : k < 5
    · interval_cases k
      · have h0N : (0 : ℕ) ≠ N := by omega
        simp [h0N]
      · have h1N : (1 : ℕ) ≠ N := by omega
        simp [h1N]
      · have h2N : (2 : ℕ) ≠ N := by omega
        simp [h2N]
      · have h3N : (3 : ℕ) ≠ N := by omega
        simp [h3N]
      · have h4N : (4 : ℕ) ≠ N := by omega
        simp [h4N]
    · have h4 : k ≠ 4 := by omega
      have h3 : k ≠ 3 := by omega
      have h2 : k ≠ 2 := by omega
      have h1 : k ≠ 1 := by omega
      have h1' : (1 : ℕ) ≠ k := by omega
      have h0 : k ≠ 0 := by omega
      simp [hkn, h4, h3, h2, h1, h1', h0]

private lemma weight_f (N : ℕ) (hN : 6 ≤ N) : weight (f N) = 5 := by
  unfold weight
  have hsupp : (f N).support = {N, 3, 2, 1, 0} := by
    ext k
    rw [mem_support_iff, coeff_f N k hN]
  rw [hsupp]
  repeat rw [Finset.card_insert_of_notMem (by simp; omega)]
  simp

private lemma weight_g (N : ℕ) (hN : 6 ≤ N) : weight (g N) = 6 := by
  unfold weight
  have hsupp : (g N).support = {N, 4, 3, 2, 1, 0} := by
    ext k
    rw [mem_support_iff, coeff_g N k hN]
  rw [hsupp]
  repeat rw [Finset.card_insert_of_notMem (by simp; omega)]
  simp

private lemma weight_f_mul_le (N : ℕ) : weight (f N * (X + 1)) ≤ 4 := by
  unfold weight
  rw [f_mul_x_add_one]
  have hsub : (X ^ (N + 1) + X ^ N + X ^ 4 + 1 : (ZMod 2)[X]).support ⊆ {N + 1, N, 4, 0} := by
    intro k hk
    rw [mem_support_iff] at hk
    simp only [coeff_add, coeff_X_pow, coeff_one] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    simp [h1, h2, h3, h4] at hk
  exact (Finset.card_le_card hsub).trans (by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp))))))

private lemma weight_g_mul_le (N : ℕ) : weight (g N * (X + 1)) ≤ 4 := by
  unfold weight
  rw [g_mul_x_add_one]
  have hsub : (X ^ (N + 1) + X ^ N + X ^ 5 + 1 : (ZMod 2)[X]).support ⊆ {N + 1, N, 5, 0} := by
    intro k hk
    rw [mem_support_iff] at hk
    simp only [coeff_add, coeff_X_pow, coeff_one] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    simp [h1, h2, h3, h4] at hk
  exact (Finset.card_le_card hsub).trans (by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp))))))

/-- Exact verbatim theorem `OMA.S_mo_103196.main` (MathOverflow 103196 scoped claim). -/
theorem main : ∀ N : ℕ, 6 ≤ N →
    (X + 1 : (ZMod 2)[X]) ≠ 0 ∧
    weight (f N * (X + 1)) + weight (g N * (X + 1)) < weight (f N) + weight (g N) := by
  intro N hN
  refine ⟨x_add_one_ne_zero, ?_⟩
  have hf := weight_f N hN
  have hg := weight_g N hN
  have hfm := weight_f_mul_le N
  have hgm := weight_g_mul_le N
  omega

#print axioms main

end Wave18LeftToSolve.Mo103196
