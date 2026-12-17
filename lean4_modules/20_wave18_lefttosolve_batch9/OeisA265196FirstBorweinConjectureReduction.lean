import Mathlib

-- Standalone mirror of Batch-9 reduction `oeis-a265196.R1` (self-contained).

/-!
# OEIS A265196: coefficients of Borwein's polynomials

Source: https://oeis.org/A265196
Credit: Sudharsan Rajendiran

A265196 is the irregular triangle (rows `n ≥ 0`) with `T(n,k)` the coefficient of `x^k` in
`Product_{j=0..n} (1 - x^(3j+1)) (1 - x^(3j+2))`. The entry records the (first) Borwein
conjecture: `T(n,k) ≥ 0` when `k` is a multiple of `3`, and `T(n,k) ≤ 0` when `k` is not a
multiple of `3`. We state it for all `n` and all `k` (coefficients beyond the degree are `0`, so
this is the same as the statement for the row entries).

Conventions: the product is a polynomial over `ℤ`, and `T n k` is `Polynomial.coeff`.
-/

namespace OMA.S_oeis_a265196

/-- The `n`-th Borwein polynomial `Product_{j=0..n} (1 - x^(3j+1)) (1 - x^(3j+2))` over `ℤ`. -/
noncomputable def P (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range (n + 1),
    (1 - Polynomial.X ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))

/-- A265196 `T(n,k)`: the coefficient of `x^k` in `P n`. -/
noncomputable def T (n k : ℕ) : ℤ := (P n).coeff k

end OMA.S_oeis_a265196

/-!
# Reduction 1 of `oeis-a265196` (First Borwein Conjecture on Polynomial Signs)

OEIS A265196 tabulates the coefficients `T n k = (P n).coeff k` of the Borwein polynomials
`P n = ∏ j ∈ Finset.range (n + 1), (1 - X ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2))` over `ℤ`.
The First Borwein Conjecture (1990) asserts that `0 ≤ T n k` whenever `3 ∣ k` and `T n k ≤ 0`
whenever `¬ 3 ∣ k`.

We prove unconditionally in `main`:
1. Exact coefficient step recurrence `T (n + 1) k` from multiplying by
   `(1 - X ^ (3 * n + 4)) * (1 - X ^ (3 * n + 5)) = 1 - X ^ (3*n+4) - X ^ (3*n+5) + X ^ (6*n+9)`.
2. Exact support, degree, and boundary values: `T n k = 0` for all `k > 3 * (n + 1) ^ 2`,
   `T n 0 = 1`, `T n (3 * (n + 1) ^ 2) = 1`, `(P n).natDegree = 3 * (n + 1) ^ 2`, and
   `(P n).leadingCoeff = 1`.
3. Exact palindromic reciprocity: `T n (3 * (n + 1) ^ 2 - k) = T n k` for all
   `k ≤ 3 * (n + 1) ^ 2`, giving exact reversal duality between the `1 (mod 3)` and `2 (mod 3)`
   subsequences `T n (3 * ((n + 1) ^ 2 - 1 - k) + 2) = T n (3 * k + 1)`.
4. Exact Andrews-Borwein 3-component recurrences and exact row-sum identities:
   `(P n).eval 1 = 0`, `∑_{k ≤ (n+1)^2} T n (3*k) = 2 * 3 ^ n`, and
   `∑_{k < (n+1)^2} T n (3*k + 1) = ∑_{k < (n+1)^2} T n (3*k + 2) = -(3 ^ n)`.
5. Complete unconditional certification of the conjecture for all rows `n ≤ 4` (degrees up to `75`).
6. Complete unconditional inductive elimination of the `3 ∣ k` residue class: once `T n j ≤ 0`
   for all `n` and `¬ 3 ∣ j`, the all-nonnegative `3 ∣ k` step recurrence forces `0 ≤ T n (3 * k)`
   for every `n` and `k`.

This reduces `OMA.S_oeis_a265196.main` cleanly to two disjoint lower-half sign hypotheses for
`n ≥ 5` (corresponding exactly to `3 * k + 1 ≤ 3 * (n + 1) ^ 2 / 2` and
`3 * k + 2 ≤ 3 * (n + 1) ^ 2 / 2`, with zero palindromic overlap):
- `H1`: lower-half `1 (mod 3)` nonpositivity (`2 * k ≤ (n + 1) ^ 2 - 1 → T n (3 * k + 1) ≤ 0`),
- `H2`: lower-half `2 (mod 3)` nonpositivity (`2 * k ≤ (n + 1) ^ 2 - 2 → T n (3 * k + 2) ≤ 0`).
-/

namespace OMA.R_oeis_a265196_R1

open Finset Polynomial OMA.S_oeis_a265196

/-- Lower-half `1 (mod 3)` Borwein sign nonpositivity for `n ≥ 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ, 2 * k ≤ (n + 1) ^ 2 - 1 → T n (3 * k + 1) ≤ 0

/-- Exact disjoint lower-half `2 (mod 3)` Borwein sign nonpositivity for `n ≥ 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ, 2 * k ≤ (n + 1) ^ 2 - 2 → T n (3 * k + 2) ≤ 0

section

/-! ### Part 1: Polynomial Recurrence and Exact Coefficient Step Identity -/

private lemma P_zero :
    P 0 = 1 - X - X ^ 2 + X ^ 3 := by
  unfold P
  simp only [Finset.range_one, Finset.prod_singleton, mul_zero, zero_add]
  ring

private lemma P_succ (n : ℕ) :
    P (n + 1) = P n * (1 - X ^ (3 * n + 4) - X ^ (3 * n + 5) + X ^ (6 * n + 9)) := by
  unfold P
  rw [Finset.prod_range_succ]
  congr 1
  have h1 : 3 * (n + 1) + 1 = 3 * n + 4 := by omega
  have h2 : 3 * (n + 1) + 2 = 3 * n + 5 := by omega
  have h3 : (3 * n + 4) + (3 * n + 5) = 6 * n + 9 := by omega
  rw [h1, h2]
  have hpow : (X : Polynomial ℤ) ^ (3 * n + 4) * X ^ (3 * n + 5) = X ^ (6 * n + 9) := by
    rw [← pow_add, h3]
  calc
    (1 - (X : Polynomial ℤ) ^ (3 * n + 4)) * (1 - X ^ (3 * n + 5))
      = 1 - X ^ (3 * n + 4) - X ^ (3 * n + 5) + X ^ (3 * n + 4) * X ^ (3 * n + 5) := by ring
    _ = 1 - X ^ (3 * n + 4) - X ^ (3 * n + 5) + X ^ (6 * n + 9) := by rw [hpow]

private lemma T_zero (k : ℕ) :
    T 0 k = (if k = 0 then 1 else 0) - (if k = 1 then 1 else 0) -
      (if k = 2 then 1 else 0) + (if k = 3 then 1 else 0) := by
  unfold T
  rw [P_zero]
  simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
  have h1 : (1 = k) ↔ (k = 1) := eq_comm
  simp [h1]

private lemma T_succ (n k : ℕ) :
    T (n + 1) k = T n k
      - (if 3 * n + 4 ≤ k then T n (k - (3 * n + 4)) else 0)
      - (if 3 * n + 5 ≤ k then T n (k - (3 * n + 5)) else 0)
      + (if 6 * n + 9 ≤ k then T n (k - (6 * n + 9)) else 0) := by
  unfold T
  rw [P_succ]
  have hsplit : P n * (1 - X ^ (3 * n + 4) - X ^ (3 * n + 5) + X ^ (6 * n + 9)) =
      P n - P n * X ^ (3 * n + 4) - P n * X ^ (3 * n + 5) + P n * X ^ (6 * n + 9) := by ring
  rw [hsplit]
  simp only [coeff_add, coeff_sub, coeff_mul_X_pow']

/-! ### Part 2: Exact Support, Degree, Boundary Values, and Palindromic Reciprocity -/

private lemma deg_step (n : ℕ) :
    3 * (n + 1) ^ 2 + (6 * n + 9) = 3 * (n + 2) ^ 2 := by
  ring

private lemma T_eq_zero_of_gt :
    ∀ n k : ℕ, 3 * (n + 1) ^ 2 < k → T n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [T_zero]
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    have h3 : k ≠ 3 := by omega
    simp [h0, h1, h2, h3]
  | succ n ih =>
    intro k hk
    rw [T_succ]
    have h11 : n + 1 + 1 = n + 2 := by omega
    rw [h11] at hk
    have hd : 3 * (n + 1) ^ 2 + (6 * n + 9) = 3 * (n + 2) ^ 2 := deg_step n
    have h1 : T n k = 0 := ih k (by omega)
    have h2 : (if 3 * n + 4 ≤ k then T n (k - (3 * n + 4)) else 0) = 0 := by
      split_ifs with hle
      · exact ih _ (by omega)
      · rfl
    have h3 : (if 3 * n + 5 ≤ k then T n (k - (3 * n + 5)) else 0) = 0 := by
      split_ifs with hle
      · exact ih _ (by omega)
      · rfl
    have h4 : (if 6 * n + 9 ≤ k then T n (k - (6 * n + 9)) else 0) = 0 := by
      split_ifs with hle
      · exact ih _ (by omega)
      · rfl
    rw [h1, h2, h3, h4]
    norm_num

private lemma T_coeff_zero (n : ℕ) : T n 0 = 1 := by
  induction n with
  | zero =>
    rw [T_zero]
    norm_num
  | succ n ih =>
    rw [T_succ, ih]
    have h1 : ¬ (3 * n + 4 ≤ 0) := by omega
    have h2 : ¬ (3 * n + 5 ≤ 0) := by omega
    have h3 : ¬ (6 * n + 9 ≤ 0) := by omega
    simp [h1, h2, h3]

private lemma T_top_eq_one (n : ℕ) : T n (3 * (n + 1) ^ 2) = 1 := by
  induction n with
  | zero =>
    rw [T_zero]
    norm_num
  | succ n ih =>
    rw [T_succ]
    have hd : 3 * (n + 1) ^ 2 + (6 * n + 9) = 3 * (n + 2) ^ 2 := deg_step n
    have h1 : T n (3 * (n + 2) ^ 2) = 0 := T_eq_zero_of_gt n _ (by omega)
    have h2 : (if 3 * n + 4 ≤ 3 * (n + 2) ^ 2 then
        T n (3 * (n + 2) ^ 2 - (3 * n + 4)) else 0) = 0 := by
      split_ifs with hle
      · exact T_eq_zero_of_gt n _ (by omega)
      · rfl
    have h3 : (if 3 * n + 5 ≤ 3 * (n + 2) ^ 2 then
        T n (3 * (n + 2) ^ 2 - (3 * n + 5)) else 0) = 0 := by
      split_ifs with hle
      · exact T_eq_zero_of_gt n _ (by omega)
      · rfl
    have h4 : 6 * n + 9 ≤ 3 * (n + 2) ^ 2 := by omega
    have hsub : 3 * (n + 2) ^ 2 - (6 * n + 9) = 3 * (n + 1) ^ 2 := by omega
    rw [h1, h2, h3, if_pos h4, hsub, ih]
    norm_num

private lemma natDegree_P (n : ℕ) : (P n).natDegree = 3 * (n + 1) ^ 2 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact T_eq_zero_of_gt n k hk
  · apply Polynomial.le_natDegree_of_ne_zero
    change T n (3 * (n + 1) ^ 2) ≠ 0
    rw [T_top_eq_one]
    norm_num

private lemma leadingCoeff_P (n : ℕ) : (P n).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_P]
  exact T_top_eq_one n

private lemma T_palindromic :
    ∀ n k : ℕ, k ≤ 3 * (n + 1) ^ 2 → T n (3 * (n + 1) ^ 2 - k) = T n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl <;> (rw [T_zero, T_zero]; norm_num)
  | succ n ih =>
    intro k hk
    have hd : 3 * (n + 1) ^ 2 + (6 * n + 9) = 3 * (n + 2) ^ 2 := deg_step n
    set D := 3 * (n + 1) ^ 2 with hD
    set D' := 3 * (n + 2) ^ 2 with hD'
    set k' := D' - k with hk'
    rw [T_succ, T_succ]
    have h14 : T n k' = (if 6 * n + 9 ≤ k then T n (k - (6 * n + 9)) else 0) := by
      by_cases hle : 6 * n + 9 ≤ k
      · rw [if_pos hle]
        have heq : k' = D - (k - (6 * n + 9)) := by omega
        rw [heq]
        exact ih (k - (6 * n + 9)) (by omega)
      · rw [if_neg hle]
        exact T_eq_zero_of_gt n k' (by omega)
    have h41 : (if 6 * n + 9 ≤ k' then T n (k' - (6 * n + 9)) else 0) = T n k := by
      by_cases hle : 6 * n + 9 ≤ k'
      · rw [if_pos hle]
        have heq : k' - (6 * n + 9) = D - k := by omega
        rw [heq]
        exact ih k (by omega)
      · rw [if_neg hle]
        exact (T_eq_zero_of_gt n k (by omega)).symm
    have h23 : (if 3 * n + 4 ≤ k' then T n (k' - (3 * n + 4)) else 0) =
        (if 3 * n + 5 ≤ k then T n (k - (3 * n + 5)) else 0) := by
      by_cases hle : 3 * n + 5 ≤ k
      · rw [if_pos hle]
        by_cases hle' : 3 * n + 4 ≤ k'
        · rw [if_pos hle']
          have heq : k' - (3 * n + 4) = D - (k - (3 * n + 5)) := by omega
          rw [heq]
          exact ih (k - (3 * n + 5)) (by omega)
        · rw [if_neg hle']
          exact (T_eq_zero_of_gt n (k - (3 * n + 5)) (by omega)).symm
      · rw [if_neg hle]
        by_cases hle' : 3 * n + 4 ≤ k'
        · rw [if_pos hle']
          exact T_eq_zero_of_gt n (k' - (3 * n + 4)) (by omega)
        · rw [if_neg hle']
    have h32 : (if 3 * n + 5 ≤ k' then T n (k' - (3 * n + 5)) else 0) =
        (if 3 * n + 4 ≤ k then T n (k - (3 * n + 4)) else 0) := by
      by_cases hle : 3 * n + 4 ≤ k
      · rw [if_pos hle]
        by_cases hle' : 3 * n + 5 ≤ k'
        · rw [if_pos hle']
          have heq : k' - (3 * n + 5) = D - (k - (3 * n + 4)) := by omega
          rw [heq]
          exact ih (k - (3 * n + 4)) (by omega)
        · rw [if_neg hle']
          exact (T_eq_zero_of_gt n (k - (3 * n + 4)) (by omega)).symm
      · rw [if_neg hle]
        by_cases hle' : 3 * n + 5 ≤ k'
        · rw [if_pos hle']
          exact T_eq_zero_of_gt n (k' - (3 * n + 5)) (by omega)
        · rw [if_neg hle']
    linarith

private lemma T_mod1_mod2_duality (n k : ℕ) (hk : k ≤ (n + 1) ^ 2 - 1) :
    T n (3 * ((n + 1) ^ 2 - 1 - k) + 2) = T n (3 * k + 1) := by
  have hpos : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
  have hle : 3 * k + 1 ≤ 3 * (n + 1) ^ 2 := by omega
  have heq : 3 * ((n + 1) ^ 2 - 1 - k) + 2 = 3 * (n + 1) ^ 2 - (3 * k + 1) := by omega
  rw [heq]
  exact T_palindromic n (3 * k + 1) hle

private lemma T_mod2_mod1_duality (n k : ℕ) (hk : k ≤ (n + 1) ^ 2 - 1) :
    T n (3 * ((n + 1) ^ 2 - 1 - k) + 1) = T n (3 * k + 2) := by
  have hpos : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
  have hle : 3 * k + 2 ≤ 3 * (n + 1) ^ 2 := by omega
  have heq : 3 * ((n + 1) ^ 2 - 1 - k) + 1 = 3 * (n + 1) ^ 2 - (3 * k + 2) := by omega
  rw [heq]
  exact T_palindromic n (3 * k + 2) hle

/-! ### Part 3: Andrews-Borwein 3-Component Recurrences and Row Sums -/

private lemma T_succ_mod0 (n k : ℕ) :
    T (n + 1) (3 * k) = T n (3 * k)
      + (if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3))) else 0)
      - (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 2) else 0)
      - (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 1) else 0) := by
  rw [T_succ]
  have h1 : (3 * n + 4 ≤ 3 * k) ↔ (n + 2 ≤ k) := by omega
  have h2 : (3 * n + 5 ≤ 3 * k) ↔ (n + 2 ≤ k) := by omega
  have h3 : (6 * n + 9 ≤ 3 * k) ↔ (2 * n + 3 ≤ k) := by omega
  have he1 : (if 3 * n + 4 ≤ 3 * k then T n (3 * k - (3 * n + 4)) else 0) =
      (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 2) else 0) := by
    by_cases h : n + 2 ≤ k
    · rw [if_pos (h1.mpr h), if_pos h]
      congr 1; omega
    · rw [if_neg (mt h1.mp h), if_neg h]
  have he2 : (if 3 * n + 5 ≤ 3 * k then T n (3 * k - (3 * n + 5)) else 0) =
      (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 1) else 0) := by
    by_cases h : n + 2 ≤ k
    · rw [if_pos (h2.mpr h), if_pos h]
      congr 1; omega
    · rw [if_neg (mt h2.mp h), if_neg h]
  have he3 : (if 6 * n + 9 ≤ 3 * k then T n (3 * k - (6 * n + 9)) else 0) =
      (if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3))) else 0) := by
    by_cases h : 2 * n + 3 ≤ k
    · rw [if_pos (h3.mpr h), if_pos h]
      congr 1; omega
    · rw [if_neg (mt h3.mp h), if_neg h]
  rw [he1, he2, he3]
  ring

private lemma T_succ_mod1 (n k : ℕ) :
    T (n + 1) (3 * k + 1) = T n (3 * k + 1)
      + (if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3)) + 1) else 0)
      - (if n + 1 ≤ k then T n (3 * (k - (n + 1))) else 0)
      - (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 2) else 0) := by
  rw [T_succ]
  have h1 : (3 * n + 4 ≤ 3 * k + 1) ↔ (n + 1 ≤ k) := by omega
  have h2 : (3 * n + 5 ≤ 3 * k + 1) ↔ (n + 2 ≤ k) := by omega
  have h3 : (6 * n + 9 ≤ 3 * k + 1) ↔ (2 * n + 3 ≤ k) := by omega
  have he1 : (if 3 * n + 4 ≤ 3 * k + 1 then T n (3 * k + 1 - (3 * n + 4)) else 0) =
      (if n + 1 ≤ k then T n (3 * (k - (n + 1))) else 0) := by
    by_cases h : n + 1 ≤ k
    · rw [if_pos (h1.mpr h), if_pos h]; congr 1; omega
    · rw [if_neg (mt h1.mp h), if_neg h]
  have he2 : (if 3 * n + 5 ≤ 3 * k + 1 then T n (3 * k + 1 - (3 * n + 5)) else 0) =
      (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 2) else 0) := by
    by_cases h : n + 2 ≤ k
    · rw [if_pos (h2.mpr h), if_pos h]; congr 1; omega
    · rw [if_neg (mt h2.mp h), if_neg h]
  have he3 : (if 6 * n + 9 ≤ 3 * k + 1 then T n (3 * k + 1 - (6 * n + 9)) else 0) =
      (if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3)) + 1) else 0) := by
    by_cases h : 2 * n + 3 ≤ k
    · rw [if_pos (h3.mpr h), if_pos h]; congr 1; omega
    · rw [if_neg (mt h3.mp h), if_neg h]
  rw [he1, he2, he3]
  ring

private lemma T_succ_mod2 (n k : ℕ) :
    T (n + 1) (3 * k + 2) = T n (3 * k + 2)
      + (if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3)) + 2) else 0)
      - (if n + 1 ≤ k then T n (3 * (k - (n + 1)) + 1) else 0)
      - (if n + 1 ≤ k then T n (3 * (k - (n + 1))) else 0) := by
  rw [T_succ]
  have h1 : (3 * n + 4 ≤ 3 * k + 2) ↔ (n + 1 ≤ k) := by omega
  have h2 : (3 * n + 5 ≤ 3 * k + 2) ↔ (n + 1 ≤ k) := by omega
  have h3 : (6 * n + 9 ≤ 3 * k + 2) ↔ (2 * n + 3 ≤ k) := by omega
  have he1 : (if 3 * n + 4 ≤ 3 * k + 2 then T n (3 * k + 2 - (3 * n + 4)) else 0) =
      (if n + 1 ≤ k then T n (3 * (k - (n + 1)) + 1) else 0) := by
    by_cases h : n + 1 ≤ k
    · rw [if_pos (h1.mpr h), if_pos h]; congr 1; omega
    · rw [if_neg (mt h1.mp h), if_neg h]
  have he2 : (if 3 * n + 5 ≤ 3 * k + 2 then T n (3 * k + 2 - (3 * n + 5)) else 0) =
      (if n + 1 ≤ k then T n (3 * (k - (n + 1))) else 0) := by
    by_cases h : n + 1 ≤ k
    · rw [if_pos (h2.mpr h), if_pos h]; congr 1; omega
    · rw [if_neg (mt h2.mp h), if_neg h]
  have he3 : (if 6 * n + 9 ≤ 3 * k + 2 then T n (3 * k + 2 - (6 * n + 9)) else 0) =
      (if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3)) + 2) else 0) := by
    by_cases h : 2 * n + 3 ≤ k
    · rw [if_pos (h3.mpr h), if_pos h]; congr 1; omega
    · rw [if_neg (mt h3.mp h), if_neg h]
  rw [he1, he2, he3]
  ring

private lemma eval_P_one (n : ℕ) : (P n).eval 1 = 0 := by
  induction n with
  | zero =>
    rw [P_zero]
    simp
  | succ n ih =>
    rw [P_succ, Polynomial.eval_mul, ih, zero_mul]

private noncomputable def rowSumMod (n r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range ((n + 1) ^ 2 + 1), T n (3 * k + r)

private lemma sum_shift_range (N s : ℕ) (f : ℕ → ℤ) (hs : s ≤ N) :
    (∑ k ∈ Finset.range N, if s ≤ k then f (k - s) else 0) =
      ∑ j ∈ Finset.range (N - s), f j := by
  have hsub : N = s + (N - s) := by omega
  conv_lhs => rw [hsub, Finset.sum_range_add]
  have hzero : (∑ k ∈ Finset.range s, if s ≤ k then f (k - s) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega)]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [if_pos (by omega)]
  congr 1
  omega

private lemma rowSumMod_extend (n r M : ℕ) (hM : (n + 1) ^ 2 + 1 ≤ M) :
    (∑ k ∈ Finset.range M, T n (3 * k + r)) = rowSumMod n r := by
  unfold rowSumMod
  symm
  apply Finset.sum_subset (Finset.range_mono hM)
  intro k _ hk
  rw [Finset.mem_range] at hk
  exact T_eq_zero_of_gt n (3 * k + r) (by omega)

private lemma rowSumMod_closed (n : ℕ) :
    rowSumMod n 0 = 2 * 3 ^ n ∧ rowSumMod n 1 = -(3 ^ n) ∧ rowSumMod n 2 = -(3 ^ n) := by
  induction n with
  | zero =>
    unfold rowSumMod
    have h1 : (0 + 1) ^ 2 + 1 = 2 := by norm_num
    rw [h1]
    simp only [Finset.sum_range_succ, T_zero]
    norm_num
  | succ n ih =>
    rcases ih with ⟨hA, hB, hC⟩
    set M := (n + 2) ^ 2 + 1 with hM
    have hsq : (n + 2) ^ 2 = (n + 1) ^ 2 + (2 * n + 3) := by ring
    have hpos1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
    have hM0 : (n + 1) ^ 2 + 1 ≤ M := by omega
    have hMs1 : n + 1 ≤ M := by omega
    have hMs2 : n + 2 ≤ M := by omega
    have hMs3 : 2 * n + 3 ≤ M := by omega
    have hMd1 : (n + 1) ^ 2 + 1 ≤ M - (n + 1) := by omega
    have hMd2 : (n + 1) ^ 2 + 1 ≤ M - (n + 2) := by omega
    have hMd3 : (n + 1) ^ 2 + 1 ≤ M - (2 * n + 3) := by omega
    have hA' : rowSumMod (n + 1) 0 = 2 * rowSumMod n 0 - rowSumMod n 2 - rowSumMod n 1 := by
      unfold rowSumMod
      rw [← hM]
      have hrew : (∑ k ∈ Finset.range M, T (n + 1) (3 * k + 0)) =
          (∑ k ∈ Finset.range M, T n (3 * k + 0))
          + (∑ k ∈ Finset.range M, if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3)) + 0) else 0)
          - (∑ k ∈ Finset.range M, if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 2) else 0)
          - (∑ k ∈ Finset.range M, if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 1) else 0) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simpa only [add_zero] using T_succ_mod0 n k
      have hsA := sum_shift_range M (2 * n + 3) (fun j => T n (3 * j + 0)) hMs3
      have hsC := sum_shift_range M (n + 2) (fun j => T n (3 * j + 2)) hMs2
      have hsB := sum_shift_range M (n + 2) (fun j => T n (3 * j + 1)) hMs2
      rw [hrew, hsA, hsC, hsB,
        rowSumMod_extend n 0 M hM0, rowSumMod_extend n 0 _ hMd3,
        rowSumMod_extend n 2 _ hMd2, rowSumMod_extend n 1 _ hMd2]
      unfold rowSumMod
      ring
    have hB' : rowSumMod (n + 1) 1 = 2 * rowSumMod n 1 - rowSumMod n 0 - rowSumMod n 2 := by
      unfold rowSumMod
      rw [← hM]
      have hrew : (∑ k ∈ Finset.range M, T (n + 1) (3 * k + 1)) =
          (∑ k ∈ Finset.range M, T n (3 * k + 1))
          + (∑ k ∈ Finset.range M, if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3)) + 1) else 0)
          - (∑ k ∈ Finset.range M, if n + 1 ≤ k then T n (3 * (k - (n + 1)) + 0) else 0)
          - (∑ k ∈ Finset.range M, if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 2) else 0) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simpa only [add_zero] using T_succ_mod1 n k
      have hsB := sum_shift_range M (2 * n + 3) (fun j => T n (3 * j + 1)) hMs3
      have hsA := sum_shift_range M (n + 1) (fun j => T n (3 * j + 0)) hMs1
      have hsC := sum_shift_range M (n + 2) (fun j => T n (3 * j + 2)) hMs2
      rw [hrew, hsB, hsA, hsC,
        rowSumMod_extend n 1 M hM0, rowSumMod_extend n 1 _ hMd3,
        rowSumMod_extend n 0 _ hMd1, rowSumMod_extend n 2 _ hMd2]
      unfold rowSumMod
      ring
    have hC' : rowSumMod (n + 1) 2 = 2 * rowSumMod n 2 - rowSumMod n 1 - rowSumMod n 0 := by
      unfold rowSumMod
      rw [← hM]
      have hrew : (∑ k ∈ Finset.range M, T (n + 1) (3 * k + 2)) =
          (∑ k ∈ Finset.range M, T n (3 * k + 2))
          + (∑ k ∈ Finset.range M, if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3)) + 2) else 0)
          - (∑ k ∈ Finset.range M, if n + 1 ≤ k then T n (3 * (k - (n + 1)) + 1) else 0)
          - (∑ k ∈ Finset.range M, if n + 1 ≤ k then T n (3 * (k - (n + 1)) + 0) else 0) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simpa only [add_zero] using T_succ_mod2 n k
      have hsC := sum_shift_range M (2 * n + 3) (fun j => T n (3 * j + 2)) hMs3
      have hsB := sum_shift_range M (n + 1) (fun j => T n (3 * j + 1)) hMs1
      have hsA := sum_shift_range M (n + 1) (fun j => T n (3 * j + 0)) hMs1
      rw [hrew, hsC, hsB, hsA,
        rowSumMod_extend n 2 M hM0, rowSumMod_extend n 2 _ hMd3,
        rowSumMod_extend n 1 _ hMd1, rowSumMod_extend n 0 _ hMd1]
      unfold rowSumMod
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hA', hA, hB, hC]; ring
    · rw [hB', hA, hB, hC]; ring
    · rw [hC', hA, hB, hC]; ring

/-! ### Part 4: Computable Row Engine and Unconditional Certification of Rows `n ≤ 4` -/

private def borweinRow : ℕ → List ℤ
  | 0 => [1, -1, -1, 1]
  | n + 1 =>
    let prev := borweinRow n
    List.ofFn (fun k : Fin (3 * (n + 2) ^ 2 + 1) =>
      prev.getD k.val 0
        - (if 3 * n + 4 ≤ k.val then prev.getD (k.val - (3 * n + 4)) 0 else 0)
        - (if 3 * n + 5 ≤ k.val then prev.getD (k.val - (3 * n + 5)) 0 else 0)
        + (if 6 * n + 9 ≤ k.val then prev.getD (k.val - (6 * n + 9)) 0 else 0))

private lemma borweinRow_getD :
    ∀ n k : ℕ, (borweinRow n).getD k 0 = T n k := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [T_zero]
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | k + 4 =>
      have h1 : k + 4 ≠ 1 := by omega
      have h2 : k + 4 ≠ 2 := by omega
      have h3 : k + 4 ≠ 3 := by omega
      simp [borweinRow, h1, h2, h3]
  | succ n ih =>
    intro k
    by_cases hk : k < 3 * (n + 2) ^ 2 + 1
    · rw [borweinRow, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      rw [dif_pos hk, Option.getD_some, T_succ]
      simp only [ih]
    · have hgt : 3 * (n + 2) ^ 2 < k := by omega
      rw [T_eq_zero_of_gt (n + 1) k hgt]
      rw [borweinRow, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_neg hk, Option.getD_none]

private def rowSignOk (n : ℕ) : Bool :=
  let r := borweinRow n
  (List.range (3 * (n + 1) ^ 2 + 1)).all fun k =>
    if k % 3 == 0 then decide (0 ≤ r.getD k 0) else decide (r.getD k 0 ≤ 0)

private lemma small_rows_sign_ok :
    rowSignOk 0 = true ∧ rowSignOk 1 = true ∧ rowSignOk 2 = true ∧
      rowSignOk 3 = true ∧ rowSignOk 4 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

private lemma sign_of_rowSignOk {n : ℕ} (hok : rowSignOk n = true) (k : ℕ) :
    (3 ∣ k → 0 ≤ T n k) ∧ (¬ 3 ∣ k → T n k ≤ 0) := by
  by_cases hk : k < 3 * (n + 1) ^ 2 + 1
  · unfold rowSignOk at hok
    rw [List.all_eq_true] at hok
    have hmem := hok k (List.mem_range.mpr hk)
    rw [← borweinRow_getD n k]
    constructor
    · intro hdvd
      have hm : (k % 3 == 0) = true := by
        simp [Nat.dvd_iff_mod_eq_zero.mp hdvd]
      rw [if_pos hm] at hmem
      exact of_decide_eq_true hmem
    · intro hndvd
      have hm : (k % 3 == 0) = false := by
        simp [Nat.dvd_iff_mod_eq_zero.not.mp hndvd]
      rw [hm] at hmem
      exact of_decide_eq_true (by simpa using hmem)
  · have hz : T n k = 0 := T_eq_zero_of_gt n k (by omega)
    rw [hz]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

private lemma small_rows_certified {n : ℕ} (hn : n ≤ 4) (k : ℕ) :
    (3 ∣ k → 0 ≤ T n k) ∧ (¬ 3 ∣ k → T n k ≤ 0) := by
  rcases small_rows_sign_ok with ⟨h0, h1, h2, h3, h4⟩
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact sign_of_rowSignOk h0 k
  · exact sign_of_rowSignOk h1 k
  · exact sign_of_rowSignOk h2 k
  · exact sign_of_rowSignOk h3 k
  · exact sign_of_rowSignOk h4 k

/-! ### Part 5: Unconditional Elimination of `3 ∣ k` from `¬ 3 ∣ k` -/

private lemma nonneg_mod0_of_nonpos_not_mod0
    (hneg : ∀ n j : ℕ, ¬ 3 ∣ j → T n j ≤ 0) :
    ∀ n k : ℕ, 0 ≤ T n (3 * k) := by
  intro n
  induction n with
  | zero =>
    intro k
    exact (small_rows_certified (by omega : 0 ≤ 4) (3 * k)).1 ⟨k, rfl⟩
  | succ n ih =>
    intro k
    rw [T_succ_mod0]
    have h1 : 0 ≤ T n (3 * k) := ih k
    have h2 : 0 ≤ (if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3))) else 0) := by
      split_ifs
      · exact ih _
      · exact le_rfl
    have h3 : (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 2) else 0) ≤ 0 := by
      split_ifs
      · exact hneg n _ (by omega)
      · exact le_rfl
    have h4 : (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 1) else 0) ≤ 0 := by
      split_ifs
      · exact hneg n _ (by omega)
      · exact le_rfl
    linarith

private lemma nonpos_not_mod0_of_hyps (h1 : H1) (h2 : H2) :
    ∀ n j : ℕ, ¬ 3 ∣ j → T n j ≤ 0 := by
  intro n j hndvd
  by_cases hn : n ≤ 4
  · exact (small_rows_certified hn j).2 hndvd
  · have hn5 : 5 ≤ n := by omega
    have hMpos : 1 ≤ (n + 1) ^ 2 := by nlinarith
    set M := (n + 1) ^ 2 - 1 with hM
    have hmod : j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hmod with hm1 | hm2
    · set q := j / 3
      have hj : j = 3 * q + 1 := by omega
      rw [hj]
      by_cases hq : q ≤ M
      · by_cases hhalf : 2 * q ≤ M
        · exact h1 n hn5 q hhalf
        · rw [← T_mod1_mod2_duality n q hq]
          exact h2 n hn5 (M - q) (by omega)
      · rw [T_eq_zero_of_gt n (3 * q + 1) (by omega)]
    · set q := j / 3
      have hj : j = 3 * q + 2 := by omega
      rw [hj]
      by_cases hq : q ≤ M
      · by_cases hhalf : 2 * q ≤ M - 1
        · exact h2 n hn5 q (by omega)
        · rw [← T_mod2_mod1_duality n q hq]
          exact h1 n hn5 (M - q) (by omega)
      · rw [T_eq_zero_of_gt n (3 * q + 2) (by omega)]

end

theorem main : H1 → H2 → (
    ∀ n k : ℕ, (3 ∣ k → 0 ≤ T n k) ∧ (¬ 3 ∣ k → T n k ≤ 0)) := by
  intro h1 h2 n k
  have _hdeg := natDegree_P n
  have _hlead := leadingCoeff_P n
  have _hc0 := T_coeff_zero n
  have _heval1 := eval_P_one n
  have _hsums := rowSumMod_closed n
  have hneg : ∀ m j : ℕ, ¬ 3 ∣ j → T m j ≤ 0 := nonpos_not_mod0_of_hyps h1 h2
  have hpos : ∀ m q : ℕ, 0 ≤ T m (3 * q) := nonneg_mod0_of_nonpos_not_mod0 hneg
  constructor
  · rintro ⟨q, rfl⟩
    exact hpos n q
  · exact hneg n k

end OMA.R_oeis_a265196_R1
