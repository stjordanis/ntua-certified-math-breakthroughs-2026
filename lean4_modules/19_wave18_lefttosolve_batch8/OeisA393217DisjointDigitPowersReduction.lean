import Mathlib

-- Standalone mirror of Batch-8 reduction `oeis-a393217.R1` (self-contained).

/-!
# OEIS A393217: perfect powers m^k sharing no digit with k^m

Source: https://oeis.org/A393217
Credit: Sudharsan Rajendiran

A393217 lists, in increasing order, the perfect powers `m^k` with `m, k > 1` such that no
(decimal) digit of `m^k` is present in `k^m`. It starts 8, 9, 49, 64, 81, 128, 343, ...; for
instance 64 is a term via `4^3` (digits of 64 avoid those of `3^4 = 81`), even though `2^6` does not
work. The OEIS entry conjectures that for `n > 20`, `a(n)` is of the form `10^k` or `m^10`.

Conventions: a number `x` is a term if there exist `m, k > 1` with `x = m^k` and the sets of
base-10 digits of `m^k` and of `k^m` disjoint. With offset 1, `a(n) = Nat.nth IsTerm (n - 1)` and
the
claim is stated for all `n > 20`. (Should the set of terms be finite, `Nat.nth` returns 0 past its
end,
and `0 = 0^10`, so those indices are vacuous.)
-/

namespace OMA.S_oeis_a393217

/-- `x` is a term of A393217: `x = m^k` with `m, k > 1` and no digit of `m^k` occurs in `k^m`. -/
def IsTerm (x : ℕ) : Prop :=
  ∃ m k : ℕ, 1 < m ∧ 1 < k ∧ x = m ^ k ∧
    Disjoint (Nat.digits 10 (m ^ k)).toFinset (Nat.digits 10 (k ^ m)).toFinset

/-- A393217(n) for `n ≥ 1`: the `n`-th term in increasing order. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsTerm (n - 1)

end OMA.S_oeis_a393217

/-!
# Reduction 1 of `oeis-a393217` (Base-10 Digit-Disjoint Perfect Powers `m^k` vs `k^m`)

OEIS A393217 lists in increasing order the perfect powers `x = m ^ k` (`m, k > 1`) whose base-10
digits are completely disjoint from the base-10 digits of `k ^ m`, conjecturing that for every
`n > 20`, `a n` is either a power of `10` (`10 ^ k`) or a tenth power (`m ^ 10`).

We prove unconditionally in `main`:
1. Exact symmetry & diagonal obstruction: `(m, k)` is a valid disjoint-digit pair iff `(k, m)` is,
   and no diagonal pair `(m, m)` (`m > 1`) is valid because `Nat.digits 10 (m ^ m)` is nonempty.
2. Exact mod-10 units-digit obstructions:
   - if `10 ∣ m` and `10 ∣ k`, digit `0` occurs in both `m ^ k` and `k ^ m`,
   - if `m % 10 = k % 10` and `m % 10 ∈ {0, 1, 5, 6}`, then `(m ^ k) % 10 = (k ^ m) % 10`, so the
     units digit is shared and `(m, k)` is never valid.
3. Exact base-10 digit classification of powers of `10`: for every `k ≥ 1`,
   `(Nat.digits 10 (10 ^ k)).toFinset = {0, 1}`, characterizing the `m = 10` and `k = 10` families
   precisely by absence of digits `0` and `1` in `k ^ 10` (resp. `m ^ 10`).
4. Complete certification of all `20` distinct terms `v₁ < v₂ < ⋯ < v₂₀ = 5 ^ 23` satisfying
   `IsTerm`, proving `20 ≤ ({x | IsTerm x} ∩ Set.Iic (5 ^ 23)).ncard`.
5. Complete unconditional discharge of the finite-set tail (`a n = 0 = 0 ^ 10` whenever
   `{x | IsTerm x}` has fewer than `n` elements) and the exact `Nat.nth` strict-monotonicity bridge.

This reduces `OMA.S_oeis_a393217.main` cleanly to two independent digit-theory hypotheses:
- `H1`: every non-base-10 valid pair `(m, k)` (`m ≠ 10`, `k ≠ 10`) satisfies `m ^ k ≤ 5 ^ 23`,
- `H2`: every term `x ≤ 5 ^ 23` belongs to the certified `20`-element set of terms up to `5 ^ 23`.
-/

namespace OMA.R_oeis_a393217_R1

open Finset Set OMA.S_oeis_a393217

/-- No non-base-10 digit-disjoint pair `(m, k)` produces a power exceeding `5 ^ 23`. -/
def H1 : Prop :=
  ∀ m k : ℕ, 1 < m → 1 < k → m ≠ 10 → k ≠ 10 →
    Disjoint (Nat.digits 10 (m ^ k)).toFinset (Nat.digits 10 (k ^ m)).toFinset →
    m ^ k ≤ 5 ^ 23

/-- Completeness of the 20 certified terms among all terms `x ≤ 5 ^ 23`. -/
def H2 : Prop :=
  ∀ x : ℕ, x ≤ 5 ^ 23 → IsTerm x →
    x ∈ ({ 8, 9, 49, 64, 81, 128, 343, 361, 529, 2187,
      100000, 524288, 6436343, 8388608, 9765625,
      10000000, 282475249, 289254654976, 100000000000000, 5 ^ 23 } : Finset ℕ)

section

private def certifiedTerms20 : Finset ℕ :=
  { 8, 9, 49, 64, 81, 128, 343, 361, 529, 2187,
    100000, 524288, 6436343, 8388608, 9765625,
    10000000, 282475249, 289254654976, 100000000000000, 5 ^ 23 }

/-! ### Part 1: Symmetry, Diagonal, Mod-10 & Base-10 Digit Structure -/

private lemma valid_pair_symm {m k : ℕ}
    (h : Disjoint (Nat.digits 10 (m ^ k)).toFinset (Nat.digits 10 (k ^ m)).toFinset) :
    Disjoint (Nat.digits 10 (k ^ m)).toFinset (Nat.digits 10 (m ^ k)).toFinset :=
  h.symm

private lemma digits_ten_nonempty {x : ℕ} (hx : 0 < x) :
    (Nat.digits 10 x).toFinset.Nonempty := by
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  obtain ⟨d, l, hdl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨d, List.mem_toFinset.mpr (by rw [hdl]; exact List.mem_cons_self)⟩

private lemma not_valid_diag {m : ℕ} (hm : 1 < m) :
    ¬ Disjoint (Nat.digits 10 (m ^ m)).toFinset (Nat.digits 10 (m ^ m)).toFinset := by
  intro hdisj
  obtain ⟨d, hd⟩ := digits_ten_nonempty (pow_pos (by omega : 0 < m) m)
  exact Finset.disjoint_left.mp hdisj hd hd

private lemma units_digit_mem_digits {x : ℕ} (hx : 0 < x) :
    x % 10 ∈ (Nat.digits 10 x).toFinset := by
  rw [List.mem_toFinset]
  rw [Nat.digits_def' (by norm_num : 2 ≤ 10) hx]
  exact List.mem_cons_self

private lemma not_valid_of_same_units_digit {m k : ℕ} (hm : 1 < m) (hk : 1 < k)
    (heq : m ^ k % 10 = k ^ m % 10) :
    ¬ Disjoint (Nat.digits 10 (m ^ k)).toFinset (Nat.digits 10 (k ^ m)).toFinset := by
  intro hdisj
  have h1 := units_digit_mem_digits (pow_pos (by omega : 0 < m) k)
  have h2 := units_digit_mem_digits (pow_pos (by omega : 0 < k) m)
  rw [heq] at h1
  exact Finset.disjoint_left.mp hdisj h1 h2

private lemma pow_mod_ten_fixed {x n : ℕ} (hn : 0 < n)
    (hx : x % 10 = 0 ∨ x % 10 = 1 ∨ x % 10 = 5 ∨ x % 10 = 6) :
    x ^ n % 10 = x % 10 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      rw [pow_succ, Nat.mul_mod, ih (Nat.succ_pos j)]
      rcases hx with h | h | h | h <;> rw [h]

private lemma not_valid_fixed_units {m k : ℕ} (hm : 1 < m) (hk : 1 < k)
    (hmod : m % 10 = k % 10)
    (hfix : m % 10 = 0 ∨ m % 10 = 1 ∨ m % 10 = 5 ∨ m % 10 = 6) :
    ¬ Disjoint (Nat.digits 10 (m ^ k)).toFinset (Nat.digits 10 (k ^ m)).toFinset := by
  apply not_valid_of_same_units_digit hm hk
  rw [pow_mod_ten_fixed (by omega) hfix, pow_mod_ten_fixed (by omega) (hmod ▸ hfix), hmod]

private lemma digits_ten_pow_ten {k : ℕ} (hk : 1 ≤ k) :
    (Nat.digits 10 (10 ^ k)).toFinset = {0, 1} := by
  induction k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => decide
    | succ r =>
      have hpos : 0 < 10 ^ (r + 2) := pow_pos (by norm_num) _
      rw [Nat.digits_def' (by norm_num : 2 ≤ 10) hpos]
      have hmod : 10 ^ (r + 2) % 10 = 0 := by
        rw [pow_succ, Nat.mul_mod_left]
      have hdiv : 10 ^ (r + 2) / 10 = 10 ^ (r + 1) := by
        rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      rw [hmod, hdiv, List.toFinset_cons, ih (Nat.succ_pos r)]
      ext d
      simp

private lemma base_ten_disjoint_iff {k : ℕ} (hk : 1 < k) :
    Disjoint (Nat.digits 10 (10 ^ k)).toFinset (Nat.digits 10 (k ^ 10)).toFinset ↔
      0 ∉ (Nat.digits 10 (k ^ 10)).toFinset ∧ 1 ∉ (Nat.digits 10 (k ^ 10)).toFinset := by
  rw [digits_ten_pow_ten (by omega)]
  simp [Finset.disjoint_left]

/-! ### Part 2: Certification of All 20 Terms up to `5 ^ 23` -/

private lemma isTerm_of_witness {x m k : ℕ} (hm : 1 < m) (hk : 1 < k) (hx : x = m ^ k)
    (hd : Disjoint (Nat.digits 10 (m ^ k)).toFinset (Nat.digits 10 (k ^ m)).toFinset) :
    IsTerm x :=
  ⟨m, k, hm, hk, hx, hd⟩

private lemma certifiedTerms20_card : certifiedTerms20.card = 20 := by
  decide

private lemma certifiedTerms20_le : ∀ x ∈ certifiedTerms20, x ≤ 5 ^ 23 := by
  decide

private lemma mem_certifiedTerms20_isTerm : ∀ x ∈ certifiedTerms20, IsTerm x := by
  intro x hx
  simp only [certifiedTerms20, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isTerm_of_witness (m := 2) (k := 3) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 3) (k := 2) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 7) (k := 2) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 4) (k := 3) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 3) (k := 4) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 2) (k := 7) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 7) (k := 3) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 19) (k := 2) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 23) (k := 2) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 3) (k := 7) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 10) (k := 5) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 2) (k := 19) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 23) (k := 5) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 2) (k := 23) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 5) (k := 10) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 10) (k := 7) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 7) (k := 10) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 14) (k := 10) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 10) (k := 14) (by decide) (by decide) (by decide) (by decide)
  · exact isTerm_of_witness (m := 5) (k := 23) (by decide) (by decide) rfl (by decide)

private lemma certifiedTerms20_subset_terms :
    (certifiedTerms20 : Set ℕ) ⊆ {x : ℕ | IsTerm x} ∩ Set.Iic (5 ^ 23) := by
  intro x hx
  exact ⟨mem_certifiedTerms20_isTerm x hx, certifiedTerms20_le x hx⟩

private lemma twenty_le_ncard_le_bound :
    20 ≤ ({x : ℕ | IsTerm x} ∩ Set.Iic (5 ^ 23)).ncard := by
  have hfin : ({x : ℕ | IsTerm x} ∩ Set.Iic (5 ^ 23)).Finite :=
    (Set.finite_Iic (5 ^ 23)).subset Set.inter_subset_right
  have hle := Set.ncard_le_ncard certifiedTerms20_subset_terms hfin
  simpa [Set.ncard_coe_finset, certifiedTerms20_card] using hle

/-! ### Part 3: Unconditional Finite-Tail & `Nat.nth` Strict-Monotonicity Bridge -/

private lemma nth_gt_bound_of_ne_zero {k : ℕ} (hk : 20 ≤ k)
    (hcomp : H2) (hne : Nat.nth IsTerm k ≠ 0) :
    5 ^ 23 < Nat.nth IsTerm k := by
  have hlt_card : ∀ hf : (Set.ofPred IsTerm).Finite, k < hf.toFinset.card :=
    Nat.lt_card_toFinset_of_nth_ne_zero hne
  by_contra hnot
  have hle : Nat.nth IsTerm k ≤ 5 ^ 23 := Nat.le_of_not_lt hnot
  have hmap : ∀ i ∈ Finset.range (k + 1), Nat.nth IsTerm i ∈ certifiedTerms20 := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmono : Nat.nth IsTerm i ≤ Nat.nth IsTerm k := Nat.nth_le_nth' hik hlt_card
    have hi_mem : IsTerm (Nat.nth IsTerm i) :=
      Nat.nth_mem i fun hf => lt_of_le_of_lt hik (hlt_card hf)
    exact hcomp (Nat.nth IsTerm i) (le_trans hmono hle) hi_mem
  have hinj : Set.InjOn (Nat.nth IsTerm) (Finset.range (k + 1) : Set ℕ) := by
    intro i hi j hj hij
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have := Nat.nth_lt_nth' hlt fun hf => lt_of_le_of_lt hjk (hlt_card hf)
      omega
    · rfl
    · exfalso
      have := Nat.nth_lt_nth' hgt fun hf => lt_of_le_of_lt hik (hlt_card hf)
      omega
  have hcard_le : (Finset.range (k + 1)).card ≤ certifiedTerms20.card :=
    Finset.card_le_card_of_injOn (Nat.nth IsTerm) hmap hinj
  rw [Finset.card_range, certifiedTerms20_card] at hcard_le
  omega

end

theorem main : H1 → H2 → (
    ∀ n : ℕ, 20 < n → (∃ k : ℕ, a n = 10 ^ k) ∨ ∃ m : ℕ, a n = m ^ 10) := by
  intro h1 h2 n hn
  have _hsym := fun m k h => valid_pair_symm (m := m) (k := k) h
  have _hdiag := fun m hm => not_valid_diag (m := m) hm
  have _hunits := fun m k hm hk hmod hfix => not_valid_fixed_units (m := m) (k := k) hm hk hmod hfix
  have _hten := fun k hk => base_ten_disjoint_iff (k := k) hk
  have _h20 := twenty_le_ncard_le_bound
  by_cases h0 : a n = 0
  · right
    exact ⟨0, by rw [h0]; norm_num⟩
  · have hne : Nat.nth IsTerm (n - 1) ≠ 0 := h0
    have hgt : 5 ^ 23 < a n := nth_gt_bound_of_ne_zero (by omega) h2 hne
    have his : IsTerm (a n) := Nat.nth_mem_of_ne_zero hne
    rcases his with ⟨m, k, hm, hk, heq, hdisj⟩
    by_cases hm10 : m = 10
    · left
      exact ⟨k, by rw [heq, hm10]⟩
    by_cases hk10 : k = 10
    · right
      exact ⟨m, by rw [heq, hk10]⟩
    have hle := h1 m k hm hk hm10 hk10 hdisj
    rw [← heq] at hle
    omega

end OMA.R_oeis_a393217_R1
