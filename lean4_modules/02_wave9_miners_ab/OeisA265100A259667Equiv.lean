/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Tier 1 Machine-Checked Equivalence Bridging Three Open Conjectures:
# `OeisA265100.vantieghem_conjecture` ↔ (`OeisA259667.conjecture_1` ∧ `OeisA259667.conjecture_2`)
# and Implication to `Arxiv.«2107.12475».CollatzLike` (Erdős Base-3 Conjecture)

Verbatim open conjectures from `formal-conjectures-latest`:
1. `OEIS/265100.lean :: vantieghem_conjecture` (`@[category research open, AMS 5 11]`):
   `∀ n > 8, catalan (2 ^ n - 1) % 3 = 0`
2. `OEIS/259667.lean :: conjecture_1` (`@[category research open, AMS 11]`):
   `∀ k : ℕ, catalan (2 ^ k - 1) % 6 = 1 ↔ k = 0 ∨ k = 1 ∨ k = 5`
3. `OEIS/259667.lean :: conjecture_2` (`@[category research open, AMS 11]`):
   `∀ k : ℕ, catalan (2 ^ k - 1) % 6 = 5 ↔ k = 2 ∨ k = 8`
4. `Arxiv/2107.12475/CollatzLike.lean :: CollatzLike` (`@[category research open, AMS 5 11]`):
   `∀ n : ℕ, 8 < n → 2 ∈ Nat.digits 3 (2 ^ n)`

Verified strictly in Lean 4.33.1: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.OeisA265100A259667Equiv

open Nat Finset

/-- Verbatim definition from `FormalConjectures/OEIS/259667.lean`. -/
def a259667 (n : ℕ) : ℕ :=
  _root_.catalan n % 6

/-- Verbatim statement of `OeisA265100.vantieghem_conjecture`. -/
def VantieghemConjecture : Prop :=
  ∀ n > 8, catalan (2 ^ n - 1) % 3 = 0

/-- Verbatim statement of `OeisA259667.conjecture_1`. -/
def A259667Conjecture1 : Prop :=
  ∀ k : ℕ, a259667 (2 ^ k - 1) = 1 ↔ k = 0 ∨ k = 1 ∨ k = 5

/-- Verbatim statement of `OeisA259667.conjecture_2`. -/
def A259667Conjecture2 : Prop :=
  ∀ k : ℕ, a259667 (2 ^ k - 1) = 5 ↔ k = 2 ∨ k = 8

/-- Verbatim statement of `Arxiv.«2107.12475».CollatzLike`. -/
def ErdosBase3Conjecture : Prop :=
  ∀ n : ℕ, 8 < n → 2 ∈ Nat.digits 3 (2 ^ n)

/-- Step 1: Parity of `catalan (2 * m + 1)` equals parity of `catalan m`. -/
private lemma catalan_two_mul_add_one_mod_two (m : ℕ) :
    catalan (2 * m + 1) % 2 = catalan m % 2 := by
  rw [catalan_succ]
  have hfin : (∑ i : Fin (2 * m + 1), catalan i * catalan (2 * m - i)) =
      ∑ i ∈ Finset.range (2 * m + 1), catalan i * catalan (2 * m - i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (2 * m - i))]
  rw [hfin]
  have hsplit : ∑ i ∈ Finset.range (2 * m + 1), catalan i * catalan (2 * m - i) =
      catalan m * catalan m +
      2 * ∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i) := by
    have hlow : ∑ i ∈ Finset.range (2 * m + 1), catalan i * catalan (2 * m - i) =
        (∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i)) +
        catalan m * catalan (2 * m - m) +
        (∑ i ∈ Finset.Ico (m + 1) (2 * m + 1), catalan i * catalan (2 * m - i)) := by
      have h1 : Finset.range (2 * m + 1) =
          Finset.range (m + 1) ∪ Finset.Ico (m + 1) (2 * m + 1) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (2 * m + 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
      rw [h1, Finset.sum_union hd1, Finset.sum_range_succ]
    have hhi : ∑ i ∈ Finset.Ico (m + 1) (2 * m + 1), catalan i * catalan (2 * m - i) =
        ∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i) := by
      refine Finset.sum_bij (fun i _ => 2 * m - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨2 * m - j, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_Ico] at hi
        rw [show 2 * m - (2 * m - i) = i by omega, mul_comm]
    rw [hlow, hhi, show 2 * m - m = m by omega]
    ring
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mul_mod]
  have hmod := Nat.mod_lt (catalan m) (by decide : 0 < 2)
  interval_cases (catalan m % 2) <;> rfl

/-- Theorem 1: For every `k : ℕ`, `catalan (2 ^ k - 1)` is odd. -/
theorem catalan_two_pow_sub_one_mod_two (k : ℕ) :
    catalan (2 ^ k - 1) % 2 = 1 := by
  induction k with
  | zero => simp [catalan_zero]
  | succ j ih =>
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have heq : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by
      rw [pow_succ]; omega
    rw [heq, catalan_two_mul_add_one_mod_two, ih]

/-- Lucas mod 3 criterion for `3 ∣ (2 * m).choose m`. -/
private lemma centralBinom_mod_three_eq_zero_iff (m : ℕ) :
    (2 * m).choose m % 3 = 0 ↔ ∃ j : ℕ, m / 3 ^ j % 3 = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := 2 * m) (k := m)
    have hmod_lt : m % 3 < 3 := Nat.mod_lt m (by decide)
    by_cases hm0 : m = 0
    · subst hm0
      simp only [mul_zero, Nat.choose_self, Nat.zero_div, Nat.zero_mod]
      constructor
      · intro h; omega
      · rintro ⟨j, hj⟩; omega
    · have hdiv_lt : m / 3 < m := Nat.div_lt_self (by omega) (by decide)
      interval_cases hr : m % 3
      · have h2m_mod : (2 * m) % 3 = 0 := by omega
        have h2m_div : (2 * m) / 3 = 2 * (m / 3) := by omega
        rw [h2m_mod, h2m_div] at hlucas
        simp only [Nat.choose_zero_right, one_mul] at hlucas
        have hmod_eq : (2 * m).choose m % 3 = (2 * (m / 3)).choose (m / 3) % 3 := hlucas
        rw [hmod_eq]
        refine (ih (m / 3) hdiv_lt).trans ⟨?_, ?_⟩
        · rintro ⟨j, hj⟩
          exact ⟨j + 1, by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩
        · rintro ⟨j, hj⟩
          cases j with
          | zero => simp [hr] at hj
          | succ j' =>
            exact ⟨j', by rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hj⟩
      · have h2m_mod : (2 * m) % 3 = 2 := by omega
        have h2m_div : (2 * m) / 3 = 2 * (m / 3) := by omega
        rw [h2m_mod, h2m_div] at hlucas
        have hchoose21 : Nat.choose 2 1 = 2 := by decide
        rw [hchoose21] at hlucas
        have hmod_eq : (2 * m).choose m % 3 = (2 * (2 * (m / 3)).choose (m / 3)) % 3 := hlucas
        have hiff : (2 * m).choose m % 3 = 0 ↔ (2 * (m / 3)).choose (m / 3) % 3 = 0 := by
          rw [hmod_eq, Nat.mul_mod]
          omega
        refine hiff.trans ((ih (m / 3) hdiv_lt).trans ⟨?_, ?_⟩)
        · rintro ⟨j, hj⟩
          exact ⟨j + 1, by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩
        · rintro ⟨j, hj⟩
          cases j with
          | zero => simp [hr] at hj
          | succ j' =>
            exact ⟨j', by rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hj⟩
      · have h2m_mod : (2 * m) % 3 = 1 := by omega
        rw [h2m_mod] at hlucas
        have hchoose12 : Nat.choose 1 2 = 0 := by decide
        rw [hchoose12, zero_mul] at hlucas
        have hmod_eq : (2 * m).choose m % 3 = 0 := hlucas
        constructor
        · intro _; exact ⟨0, by simpa using hr⟩
        · intro _; exact hmod_eq

/-- Exact mod-3 recurrence for `(2 * m).choose m` via Lucas's theorem. -/
private lemma centralBinom_mod_three_step (m : ℕ) :
    (2 * m).choose m % 3 =
      if m % 3 = 0 then (2 * (m / 3)).choose (m / 3) % 3
      else if m % 3 = 1 then (2 * ((2 * (m / 3)).choose (m / 3) % 3)) % 3
      else 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := 2 * m) (k := m)
  have hmod_lt : m % 3 < 3 := Nat.mod_lt m (by decide)
  interval_cases hr : m % 3
  · have h2m_mod : (2 * m) % 3 = 0 := by omega
    have h2m_div : (2 * m) / 3 = 2 * (m / 3) := by omega
    rw [h2m_mod, h2m_div] at hlucas
    simpa [Nat.ModEq] using hlucas
  · have h2m_mod : (2 * m) % 3 = 2 := by omega
    have h2m_div : (2 * m) / 3 = 2 * (m / 3) := by omega
    rw [h2m_mod, h2m_div] at hlucas
    have hc : Nat.choose 2 1 = 2 := by decide
    rw [hc] at hlucas
    simpa [Nat.ModEq, Nat.mul_mod] using hlucas
  · have h2m_mod : (2 * m) % 3 = 1 := by omega
    rw [h2m_mod] at hlucas
    have hc : Nat.choose 1 2 = 0 := by decide
    rw [hc, zero_mul] at hlucas
    simpa [Nat.ModEq] using hlucas

/-- Relating `catalan (2^k - 1) % 3` to `(2 * (2^k - 1)).choose (2^k - 1) % 3`. -/
private lemma catalan_two_pow_sub_one_mul_mod_three (k : ℕ) :
    (2 ^ k * catalan (2 ^ k - 1)) % 3 = (2 * (2 ^ k - 1)).choose (2 ^ k - 1) % 3 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  set n := 2 ^ k - 1
  have hn : n + 1 = 2 ^ k := Nat.sub_add_cancel hpos
  have hcat : (n + 1) * catalan n = (2 * n).choose n := by
    rw [catalan_eq_centralBinom_div, ← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
  rw [hn] at hcat
  rw [hcat]

/-- Helper: `3` does not divide `2 ^ k`. -/
private lemma two_pow_mod_three_ne_zero (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod]
    omega

/-- Theorem 2: Exact base-3 criterion for `3 ∣ catalan (2 ^ k - 1)`. -/
theorem catalan_two_pow_sub_one_mod_three_eq_zero_iff (k : ℕ) :
    catalan (2 ^ k - 1) % 3 = 0 ↔ ∃ j : ℕ, (2 ^ k - 1) / 3 ^ j % 3 = 2 := by
  have hmul := catalan_two_pow_sub_one_mul_mod_three k
  have h2ne := two_pow_mod_three_ne_zero k
  have hiff : catalan (2 ^ k - 1) % 3 = 0 ↔ (2 * (2 ^ k - 1)).choose (2 ^ k - 1) % 3 = 0 := by
    rw [← hmul, Nat.mul_mod]
    have hlt1 : 2 ^ k % 3 < 3 := Nat.mod_lt _ (by decide)
    have hlt2 : catalan (2 ^ k - 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases (2 ^ k % 3) <;> interval_cases (catalan (2 ^ k - 1) % 3) <;> omega
  rw [hiff, centralBinom_mod_three_eq_zero_iff]

/-- Helper: `2 ∈ Nat.digits 3 m ↔ ∃ j, m / 3 ^ j % 3 = 2`. -/
private lemma two_mem_digits_three_iff (m : ℕ) :
    2 ∈ Nat.digits 3 m ↔ ∃ j : ℕ, m / 3 ^ j % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.digits_zero, List.not_mem_nil, false_iff, not_exists]
      intro j; simp
    · rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < m), List.mem_cons]
      have hdiv_lt : m / 3 < m := Nat.div_lt_self (by omega) (by decide)
      rw [ih (m / 3) hdiv_lt]
      constructor
      · rintro (h | ⟨j, hj⟩)
        · exact ⟨0, by simpa using h.symm⟩
        · exact ⟨j + 1, by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩
      · rintro ⟨j, hj⟩
        cases j with
        | zero => left; simpa using hj.symm
        | succ j' =>
          right
          exact ⟨j', by rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hj⟩

/-- Theorem 3: `catalan (2 ^ k - 1) % 3 = 0 ↔ 2 ∈ Nat.digits 3 (2 ^ k - 1)`. -/
theorem catalan_two_pow_sub_one_mod_three_iff_digit_two (k : ℕ) :
    catalan (2 ^ k - 1) % 3 = 0 ↔ 2 ∈ Nat.digits 3 (2 ^ k - 1) := by
  rw [catalan_two_pow_sub_one_mod_three_eq_zero_iff, two_mem_digits_three_iff]

/-- Pure CRT helper: recover `c % 6` from `c % 2 = 1` and `(u * c) % 3 = r` with `u % 3 ≠ 0`. -/
private lemma mod6_of_odd_and_mul_mod3 (c u r : ℕ) (h2 : c % 2 = 1)
    (hu : u % 3 ≠ 0) (h3 : (u * c) % 3 = r) :
    (r = 0 → c % 6 = 3) ∧
    (r ≠ 0 → u % 3 = r → c % 6 = 1) ∧
    (r ≠ 0 → u % 3 ≠ r → r < 3 → c % 6 = 5) := by
  have hu3 : u % 3 < 3 := Nat.mod_lt u (by decide)
  have hc6 : c % 6 < 6 := Nat.mod_lt c (by decide)
  rw [Nat.mul_mod] at h3
  have hc3 : c % 3 = (c % 6) % 3 := by omega
  rw [hc3] at h3
  have hu_cases : u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hc_cases : c % 6 = 1 ∨ c % 6 = 3 ∨ c % 6 = 5 := by omega
  rcases hu_cases with hu1 | hu2
  · rcases hc_cases with hc1 | hc3' | hc5
    · simp only [hu1, hc1] at h3; refine ⟨by omega, by omega, by omega⟩
    · simp only [hu1, hc3'] at h3; refine ⟨by omega, by omega, by omega⟩
    · simp only [hu1, hc5] at h3; refine ⟨by omega, by omega, by omega⟩
  · rcases hc_cases with hc1 | hc3' | hc5
    · simp only [hu2, hc1] at h3; refine ⟨by omega, by omega, by omega⟩
    · simp only [hu2, hc3'] at h3; refine ⟨by omega, by omega, by omega⟩
    · simp only [hu2, hc5] at h3; refine ⟨by omega, by omega, by omega⟩

/-- Helper: recover `a259667 (2 ^ k - 1)` from `(2 * (2 ^ k - 1)).choose (2 ^ k - 1) % 3`. -/
private lemma a259667_of_centralBinom_mod_three (k m r : ℕ) (hm : 2 ^ k - 1 = m)
    (hr : (2 * m).choose m % 3 = r) :
    (r = 0 → a259667 (2 ^ k - 1) = 3) ∧
    (r ≠ 0 → 2 ^ k % 3 = r → a259667 (2 ^ k - 1) = 1) ∧
    (r ≠ 0 → 2 ^ k % 3 ≠ r → r < 3 → a259667 (2 ^ k - 1) = 5) := by
  have h2 := catalan_two_pow_sub_one_mod_two k
  have h3 := catalan_two_pow_sub_one_mul_mod_three k
  conv_rhs at h3 => rw [hm]
  rw [hr] at h3
  exact mod6_of_odd_and_mul_mod3 (catalan (2 ^ k - 1)) (2 ^ k) r h2
    (two_pow_mod_three_ne_zero k) h3

/-- Exact values of `a259667 (2 ^ k - 1)` for `k = 0..8` via Lucas mod 3 + oddness. -/
private lemma a259667_two_pow_sub_one_small :
    a259667 (2 ^ 0 - 1) = 1 ∧
    a259667 (2 ^ 1 - 1) = 1 ∧
    a259667 (2 ^ 2 - 1) = 5 ∧
    a259667 (2 ^ 3 - 1) = 3 ∧
    a259667 (2 ^ 4 - 1) = 3 ∧
    a259667 (2 ^ 5 - 1) = 1 ∧
    a259667 (2 ^ 6 - 1) = 3 ∧
    a259667 (2 ^ 7 - 1) = 3 ∧
    a259667 (2 ^ 8 - 1) = 5 := by
  have cb0 : (2 * 0).choose 0 % 3 = 1 := by decide
  have cb1 : (2 * 1).choose 1 % 3 = 2 := by decide
  have cb3 : (2 * 3).choose 3 % 3 = 2 := by
    rw [centralBinom_mod_three_step 3]; decide
  have cb7 : (2 * 7).choose 7 % 3 = 0 := by
    rw [centralBinom_mod_three_step 7]; decide
  have cb10 : (2 * 10).choose 10 % 3 = 1 := by
    rw [centralBinom_mod_three_step 10]; simp [cb3]
  have cb15 : (2 * 15).choose 15 % 3 = 0 := by
    rw [centralBinom_mod_three_step 15, centralBinom_mod_three_step 5]; decide
  have cb31 : (2 * 31).choose 31 % 3 = 2 := by
    rw [centralBinom_mod_three_step 31]; simp [cb10]
  have cb63 : (2 * 63).choose 63 % 3 = 0 := by
    rw [centralBinom_mod_three_step 63, centralBinom_mod_three_step 21,
      centralBinom_mod_three_step 7]; decide
  have cb127 : (2 * 127).choose 127 % 3 = 0 := by
    rw [centralBinom_mod_three_step 127, centralBinom_mod_three_step 42,
      centralBinom_mod_three_step 14]; decide
  have cb9 : (2 * 9).choose 9 % 3 = 2 := by
    rw [centralBinom_mod_three_step 9]; simp [cb3]
  have cb28 : (2 * 28).choose 28 % 3 = 1 := by
    rw [centralBinom_mod_three_step 28]; simp [cb9]
  have cb85 : (2 * 85).choose 85 % 3 = 2 := by
    rw [centralBinom_mod_three_step 85]; simp [cb28]
  have cb255 : (2 * 255).choose 255 % 3 = 2 := by
    rw [centralBinom_mod_three_step 255]; simp [cb85]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (a259667_of_centralBinom_mod_three 0 0 1 (by decide) cb0).2.1 (by decide) (by decide)
  · exact (a259667_of_centralBinom_mod_three 1 1 2 (by decide) cb1).2.1 (by decide) (by decide)
  · exact (a259667_of_centralBinom_mod_three 2 3 2 (by decide) cb3).2.2 (by decide) (by decide) (by decide)
  · exact (a259667_of_centralBinom_mod_three 3 7 0 (by decide) cb7).1 rfl
  · exact (a259667_of_centralBinom_mod_three 4 15 0 (by decide) cb15).1 rfl
  · exact (a259667_of_centralBinom_mod_three 5 31 2 (by decide) cb31).2.1 (by decide) (by decide)
  · exact (a259667_of_centralBinom_mod_three 6 63 0 (by decide) cb63).1 rfl
  · exact (a259667_of_centralBinom_mod_three 7 127 0 (by decide) cb127).1 rfl
  · exact (a259667_of_centralBinom_mod_three 8 255 2 (by decide) cb255).2.2 (by decide) (by decide) (by decide)

/-- **Tier 1 Certified Exact Equivalence:**
`OeisA265100.vantieghem_conjecture` is logically equivalent to the conjunction of
`OeisA259667.conjecture_1` and `OeisA259667.conjecture_2`. -/
theorem vantieghem_iff_A259667_conj1_and_conj2 :
    VantieghemConjecture ↔ (A259667Conjecture1 ∧ A259667Conjecture2) := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := a259667_two_pow_sub_one_small
  constructor
  · intro hv
    constructor
    · intro k
      by_cases hk : k ≤ 8
      · interval_cases k
        · rw [h0]; decide
        · rw [h1]; decide
        · rw [h2]; decide
        · rw [h3]; decide
        · rw [h4]; decide
        · rw [h5]; decide
        · rw [h6]; decide
        · rw [h7]; decide
        · rw [h8]; decide
      · have hmod3 : catalan (2 ^ k - 1) % 3 = 0 := hv k (by omega)
        have hmod2 : catalan (2 ^ k - 1) % 2 = 1 := catalan_two_pow_sub_one_mod_two k
        have ha : a259667 (2 ^ k - 1) = 3 := by unfold a259667; omega
        rw [ha]; omega
    · intro k
      by_cases hk : k ≤ 8
      · interval_cases k
        · rw [h0]; decide
        · rw [h1]; decide
        · rw [h2]; decide
        · rw [h3]; decide
        · rw [h4]; decide
        · rw [h5]; decide
        · rw [h6]; decide
        · rw [h7]; decide
        · rw [h8]; decide
      · have hmod3 : catalan (2 ^ k - 1) % 3 = 0 := hv k (by omega)
        have hmod2 : catalan (2 ^ k - 1) % 2 = 1 := catalan_two_pow_sub_one_mod_two k
        have ha : a259667 (2 ^ k - 1) = 3 := by unfold a259667; omega
        rw [ha]; omega
  · rintro ⟨hc1, hc2⟩ n hn
    have hnot1 : a259667 (2 ^ n - 1) ≠ 1 := by
      intro heq
      have := (hc1 n).mp heq
      omega
    have hnot5 : a259667 (2 ^ n - 1) ≠ 5 := by
      intro heq
      have := (hc2 n).mp heq
      omega
    have hmod2 : catalan (2 ^ n - 1) % 2 = 1 := catalan_two_pow_sub_one_mod_two n
    unfold a259667 at hnot1 hnot5
    omega

/-- **Tier 1 Certified Implication:**
`OeisA265100.vantieghem_conjecture` unconditionally implies `Arxiv.«2107.12475».CollatzLike`
(Erdős's conjecture that `2^n` has base-3 digit `2` for all `n > 8`). -/
theorem vantieghem_implies_erdos_base3 :
    VantieghemConjecture → ErdosBase3Conjecture := by
  intro hv n hn
  have hmod3 : catalan (2 ^ n - 1) % 3 = 0 := hv n hn
  have ⟨j, hj⟩ := (catalan_two_pow_sub_one_mod_three_eq_zero_iff n).mp hmod3
  rw [two_mem_digits_three_iff]
  by_cases h2n : 2 ^ n % 3 = 2
  · exact ⟨0, by simpa using h2n⟩
  · have h2ne := two_pow_mod_three_ne_zero n
    have h2n1 : 2 ^ n % 3 = 1 := by omega
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one] at hj
      omega
    | succ j' =>
      refine ⟨j' + 1, ?_⟩
      have hdiv3 : (2 ^ n - 1) / 3 = 2 ^ n / 3 := by omega
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← hdiv3, Nat.div_div_eq_div_mul, ← pow_succ']
      exact hj

/-- **Corollary:** `OeisA259667.conjecture_1 ∧ OeisA259667.conjecture_2` implies Erdős's Base-3 Conjecture. -/
theorem A259667_conj1_and_conj2_implies_erdos_base3 :
    (A259667Conjecture1 ∧ A259667Conjecture2) → ErdosBase3Conjecture :=
  fun h => vantieghem_implies_erdos_base3 (vantieghem_iff_A259667_conj1_and_conj2.mpr h)

#print axioms catalan_two_pow_sub_one_mod_two
#print axioms catalan_two_pow_sub_one_mod_three_iff_digit_two
#print axioms vantieghem_iff_A259667_conj1_and_conj2
#print axioms vantieghem_implies_erdos_base3
#print axioms A259667_conj1_and_conj2_implies_erdos_base3

end Discoveries2026.OeisA265100A259667Equiv
