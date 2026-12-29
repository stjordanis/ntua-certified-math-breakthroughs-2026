/-
Copyright 2026 Stylianos Iordanis (NTUA).
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Happy Bases: Universal Finite-Attractor Reduction, Exact Two-Square Obstructions,
and Complete Pure-Kernel Resolution Through Base `500` (`FormalConjectures/Wikipedia/HappyBase.lean`)

## Epistemic Classification (`MATH-INV-01`: Tier 2 Structural, Infinite-Family, & Finite-Range Advance)

The general open conjecture `HappyBase.happy_bases` asking whether `2` and `4` are the only happy
bases (`∀ b : ℕ, IsHappyBase b ↔ b = 2 ∨ b = 4`) remains **STRICTLY OPEN** for arbitrary even
bases `b ≥ 6` such that `b ^ 2 + 1` is prime.

This standalone pure-kernel Lean `4.33.1` module delivers a dual-kernel certified Tier-2 theory
with verbatim definitional alignment to live `google-deepmind/formal-conjectures`:

1. **Verbatim Alignment & Basic Digit-Square API** (`happy_bases_statement_align`,
   `sumSqDigits_eq_mod_add_div`, `sumSqDigits_pos_of_pos`, `sumSqDigits_two_digit`,
   `not_isHappy_of_fixed_point`, `not_isHappy_of_periodic_orbit`).
2. **Universal Finite-Attractor Reduction (`sumSqDigits_lt_self_of_three_mul_sq_le`,
   `exists_iterate_lt_three_mul_sq`, `isHappyBase_iff_forall_lt_three_mul_sq`):**
   Proves unconditionally for every base `b ≥ 2` and every `n ≥ 3 * b ^ 2` that
   `sumSqDigits b n < n`, reducing `IsHappyBase b` to a finite check over `1 ≤ n < 3 * b ^ 2`.
3. **Complete Reverse Direction (`isHappyBase_two`, `isHappyBase_four`,
   `isHappyBase_of_eq_two_or_four`):** Certifies unconditionally that both `b = 2` and `b = 4`
   are happy bases.
4. **Complete Odd-Base Elimination (`sumSqDigits_odd_fixed_point`, `not_isHappyBase_of_odd`,
   `infinite_not_isHappyBase`):** Constructs the explicit 2-digit fixed point
   `n = k * (2 * k + 1) + (k + 1) = 2 * k ^ 2 + 2 * k + 1` in every odd base `b = 2 * k + 1 ≥ 3`,
   eliminating 100% of all odd bases (`50%` natural density).
5. **Two-Digit Fixed-Point / Sum-of-Two-Squares Bijection & El-Sedy--Siksek / Brahmagupta--Fibonacci
   Obstruction (`two_digit_fixed_point_iff_sq_add_sq`,
   `exists_nontrivial_fixed_point_of_even_composite_sq_add_one`,
   `not_isHappyBase_of_even_composite_sq_add_one`, `even_and_prime_sq_add_one_of_isHappyBase`):**
   Using Fermat's two-square theorem (`Nat.eq_sq_add_sq_of_isSquare_mod_neg_one`) and the
   Brahmagupta--Fibonacci identity, proves that every even base `b ≥ 6` for which `b ^ 2 + 1` is
   composite possesses a nontrivial 2-digit fixed point, hence is NOT a happy base. Consequently,
   every happy base satisfies `Even b ∧ (b ^ 2 + 1).Prime` (asymptotic density zero).
6. **Explicit Polynomial & Congruence-Class Densities (`not_isHappyBase_of_dvd_sq_add_one`,
   `not_isHappyBase_of_mod_ten`, `unhappyResidue2210_card`, `not_isHappyBase_of_mod_2210`):**
   Certifies `1715 / 2210` (`77.60%`) explicit congruence density modulo `2 * 5 * 13 * 17 = 2210`,
   with closed-form polynomial fixed points for `b ≡ 2, 8 (mod 10)`.
7. **Complete Pure-Kernel Resolution Through Base `500` (`happy_bases_of_le_five_hundred`):**
   Combines the universal odd-base and composite-`(b ^ 2 + 1)` theorems (`181` composite even
   bases) with `67` pure-kernel non-1 periodic-orbit witnesses (`344` total steps) for all prime
   `b ^ 2 + 1` even bases `6 ≤ b ≤ 500`, certifying `IsHappyBase b ↔ b = 2 ∨ b = 4` for all
   `b ≤ 500`.

## Scholarly Attribution
- E. El-Sedy and S. Siksek, *On happy numbers*, Rocky Mountain J. Math. **30** (2000), 565--570;
  H. G. Grundman and E. A. Teeple, *Generalized happy numbers*, Fibonacci Quart. **39** (2001),
  462--466; Wikipedia, *Happy number § Happy bases*.
- Upstream formal statement: The Formal Conjectures Authors (`FormalConjectures/Wikipedia/HappyBase.lean`).
-/

namespace HappyBase.Track16

/-! ### Section 1: Verbatim Upstream Definitions & Definitional Alignment -/

/-- The sum of the squares of the digits of `n` written in base `b`.
Verbatim from `FormalConjectures/Wikipedia/HappyBase.lean`. -/
def sumSqDigits (b n : ℕ) : ℕ := ((Nat.digits b n).map (· ^ 2)).sum

/-- A positive integer `n` is `b`-happy if iterating `sumSqDigits b` reaches `1`.
Verbatim from `FormalConjectures/Wikipedia/HappyBase.lean`. -/
def IsHappy (b n : ℕ) : Prop := ∃ k : ℕ, (sumSqDigits b)^[k] n = 1

/-- A base `b ≥ 2` is a happy base if every positive integer is `b`-happy.
Verbatim from `FormalConjectures/Wikipedia/HappyBase.lean`. -/
def IsHappyBase (b : ℕ) : Prop := 2 ≤ b ∧ ∀ n : ℕ, 0 < n → IsHappy b n

/-- Verbatim statement of `HappyBase.happy_bases`. -/
def HappyBasesConjecture : Prop := ∀ b : ℕ, IsHappyBase b ↔ b = 2 ∨ b = 4

/-- Definitional alignment witness for the upstream statement. -/
theorem happy_bases_statement_align :
    HappyBasesConjecture ↔
      ∀ b : ℕ, (2 ≤ b ∧ ∀ n : ℕ, 0 < n → ∃ k : ℕ, (sumSqDigits b)^[k] n = 1) ↔ b = 2 ∨ b = 4 :=
  Iff.rfl

/-! ### Section 2: Core Digit-Square & Dynamical Obstruction API -/

/-- One-step base-`b` digit-square recurrence for positive `n`. -/
theorem sumSqDigits_eq_mod_add_div {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    sumSqDigits b n = (n % b) ^ 2 + sumSqDigits b (n / b) := by
  unfold sumSqDigits
  rw [Nat.digits_of_two_le_of_pos hb hn]
  simp

/-- Positivity of `sumSqDigits b n` for every base `b ≥ 2` and positive integer `n`. -/
theorem sumSqDigits_pos_of_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    0 < sumSqDigits b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [sumSqDigits_eq_mod_add_div hb hn]
    by_cases hr : n % b = 0
    · have hq : 0 < n / b := by
        have hdiv := Nat.div_add_mod n b
        by_contra h0
        have hq0 : n / b = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, mul_zero, hr, add_zero] at hdiv
        omega
      have hlt : n / b < n := Nat.div_lt_self hn (by omega)
      have := ih (n / b) hlt hq
      omega
    · have hsq : 0 < (n % b) ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hr)
      omega

/-- Exact value of `sumSqDigits b` on a 2-digit base-`b` integer `a * b + c`. -/
theorem sumSqDigits_two_digit {b a c : ℕ} (hb : 2 ≤ b) (ha : 0 < a) (hab : a < b) (hcb : c < b) :
    sumSqDigits b (a * b + c) = c ^ 2 + a ^ 2 := by
  unfold sumSqDigits
  rw [add_comm, mul_comm, Nat.digits_add b (by omega) c a hcb (Or.inr ha.ne'),
    Nat.digits_of_lt b a ha.ne' hab]
  simp

private lemma iterate_fixed_point {f : ℕ → ℕ} {n : ℕ} (hfix : f n = n) :
    ∀ k : ℕ, f^[k] n = n
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', iterate_fixed_point hfix k, hfix]

/-- Any fixed point `n ≠ 1` of `sumSqDigits b` is not `b`-happy. -/
theorem not_isHappy_of_fixed_point {b n : ℕ} (hn : n ≠ 1) (hfix : sumSqDigits b n = n) :
    ¬ IsHappy b n := by
  rintro ⟨k, hk⟩
  rw [iterate_fixed_point hfix k] at hk
  exact hn hk

private lemma iterate_mul_eq_self {f : ℕ → ℕ} {n p : ℕ} (hper : f^[p] n = n) :
    ∀ q : ℕ, f^[p * q] n = n
  | 0 => rfl
  | q + 1 => by
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, iterate_mul_eq_self hper q, hper]

/-- Any periodic orbit of `sumSqDigits b` that avoids `1` is not `b`-happy. -/
theorem not_isHappy_of_periodic_orbit {b n p : ℕ} (hp : 0 < p)
    (hper : (sumSqDigits b)^[p] n = n)
    (hne : ∀ j : ℕ, j < p → (sumSqDigits b)^[j] n ≠ 1) :
    ¬ IsHappy b n := by
  rintro ⟨k, hk⟩
  have hmod : (sumSqDigits b)^[k] n = (sumSqDigits b)^[k % p] n := by
    have hk_eq : k = k % p + p * (k / p) := by
      have := Nat.div_add_mod k p
      omega
    conv_lhs => rw [hk_eq]
    rw [Function.iterate_add_apply, iterate_mul_eq_self hper (k / p)]
  rw [hmod] at hk
  exact hne (k % p) (Nat.mod_lt k hp) hk

/-! ### Section 3: Universal Finite-Attractor Reduction (`n < 3 * b ^ 2`) -/

private lemma sumSqDigits_le_four_of_le_two {b x : ℕ} (hb : 2 ≤ b) (hx : x ≤ 2) :
    sumSqDigits b x ≤ 4 := by
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl
  · simp [sumSqDigits]
  · unfold sumSqDigits
    rw [Nat.digits_of_lt b 1 (by omega) (by omega)]
    norm_num
  · by_cases hb2 : b = 2
    · subst hb2
      decide
    · unfold sumSqDigits
      rw [Nat.digits_of_lt b 2 (by omega) (by omega)]
      norm_num

private lemma sq_add_two_mul_le {r b : ℕ} (hr : r < b) : r ^ 2 + 2 * b ≤ b ^ 2 + 1 := by
  obtain ⟨d, hd⟩ : ∃ d, r + 1 + d = b := ⟨b - 1 - r, by omega⟩
  nlinarith

/-- **Universal Contraction Bound:** For every base `b ≥ 2` and every `n ≥ 3 * b ^ 2`,
`sumSqDigits b n < n`. -/
theorem sumSqDigits_lt_self_of_three_mul_sq_le {b n : ℕ} (hb : 2 ≤ b) (hn : 3 * b ^ 2 ≤ n) :
    sumSqDigits b n < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn_pos : 0 < n := by nlinarith
    rw [sumSqDigits_eq_mod_add_div hb hn_pos]
    set q := n / b
    set r := n % b
    have hr : r < b := Nat.mod_lt n (by omega)
    have hqr : b * q + r = n := Nat.div_add_mod n b
    have hr_bd : r ^ 2 + 2 * b ≤ b ^ 2 + 1 := sq_add_two_mul_le hr
    by_cases hq3 : 3 * b ^ 2 ≤ q
    · have hq_lt : q < n := Nat.div_lt_self hn_pos (by omega)
      have ihq : sumSqDigits b q < q := ih q hq_lt hq3
      have hbm : b ^ 2 + q ≤ b * q := by nlinarith
      nlinarith
    · have hq_ge : 3 * b ≤ q := by nlinarith
      have hq_pos : 0 < q := by nlinarith
      rw [sumSqDigits_eq_mod_add_div hb hq_pos]
      set q1 := q / b
      set r1 := q % b
      have hr1 : r1 < b := Nat.mod_lt q (by omega)
      have hqr1 : b * q1 + r1 = q := Nat.div_add_mod q b
      have hq1_pos : 0 < q1 := by nlinarith
      rw [sumSqDigits_eq_mod_add_div hb hq1_pos]
      set q2 := q1 / b
      set r2 := q1 % b
      have hr2 : r2 < b := Nat.mod_lt q1 (by omega)
      have hqr2 : b * q2 + r2 = q1 := Nat.div_add_mod q1 b
      have hq2_le : q2 ≤ 2 := by nlinarith
      have hsd2 : sumSqDigits b q2 ≤ 4 := sumSqDigits_le_four_of_le_two hb hq2_le
      have hr1_bd : r1 ^ 2 + 2 * b ≤ b ^ 2 + 1 := sq_add_two_mul_le hr1
      have hr2_bd : r2 ^ 2 + 2 * b ≤ b ^ 2 + 1 := sq_add_two_mul_le hr2
      nlinarith

/-- Every positive integer eventually enters the finite box `0 < m < 3 * b ^ 2` under iteration
of `sumSqDigits b`. -/
theorem exists_iterate_lt_three_mul_sq {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    ∃ k : ℕ, 0 < (sumSqDigits b)^[k] n ∧ (sumSqDigits b)^[k] n < 3 * b ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 3 * b ^ 2
    · exact ⟨0, hn, hlt⟩
    · have hge : 3 * b ^ 2 ≤ n := Nat.le_of_not_lt hlt
      have hdec : sumSqDigits b n < n := sumSqDigits_lt_self_of_three_mul_sq_le hb hge
      have hpos : 0 < sumSqDigits b n := sumSqDigits_pos_of_pos hb hn
      obtain ⟨k, hk1, hk2⟩ := ih (sumSqDigits b n) hdec hpos
      refine ⟨k + 1, ?_, ?_⟩
      · rwa [Function.iterate_succ_apply]
      · rwa [Function.iterate_succ_apply]

/-- **Universal Finite-Attractor Reduction:** A base `b ≥ 2` is happy if and only if every
integer `0 < n < 3 * b ^ 2` is `b`-happy. -/
theorem isHappyBase_iff_forall_lt_three_mul_sq (b : ℕ) :
    IsHappyBase b ↔ 2 ≤ b ∧ ∀ n : ℕ, 0 < n → n < 3 * b ^ 2 → IsHappy b n := by
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun n hn _ => h n hn⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun n hn => ?_⟩
    obtain ⟨k, hpos, hlt⟩ := exists_iterate_lt_three_mul_sq hb hn
    obtain ⟨j, hj⟩ := h ((sumSqDigits b)^[k] n) hpos hlt
    refine ⟨j + k, ?_⟩
    rw [Function.iterate_add_apply]
    exact hj

/-! ### Section 4: Complete Reverse Direction (`b = 2` and `b = 4` Are Happy Bases) -/

private lemma sumSqDigits_two_lt_self {n : ℕ} (hn : 2 ≤ n) : sumSqDigits 2 n < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [sumSqDigits_eq_mod_add_div (by omega) (by omega)]
    have hsq : (n % 2) ^ 2 ≤ 1 := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    by_cases hq2 : 2 ≤ n / 2
    · have ihq := ih (n / 2) (Nat.div_lt_self (by omega) (by omega)) hq2
      omega
    · have h23 : n = 2 ∨ n = 3 := by omega
      rcases h23 with rfl | rfl <;> decide

/-- Base `2` is unconditionally a happy base. -/
theorem isHappyBase_two : IsHappyBase 2 := by
  refine ⟨by omega, fun n hn => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · have hn2 : 2 ≤ n := by omega
      have hdec : sumSqDigits 2 n < n := sumSqDigits_two_lt_self hn2
      have hpos : 0 < sumSqDigits 2 n := sumSqDigits_pos_of_pos (by omega) hn
      obtain ⟨k, hk⟩ := ih (sumSqDigits 2 n) hdec hpos
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- Pure-`Nat` structurally recursive base-`b` digit-square sum with `fuel` digits. -/
def sumSqDigitsFuel (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0 else (n % b) ^ 2 + sumSqDigitsFuel b fuel (n / b)

private lemma sumSqDigitsFuel_eq (b : ℕ) (hb : 2 ≤ b) :
    ∀ fuel n : ℕ, n < b ^ fuel → sumSqDigitsFuel b fuel n = sumSqDigits b n
  | 0, n, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [sumSqDigitsFuel, sumSqDigits]
  | fuel + 1, n, hn => by
    unfold sumSqDigitsFuel
    split_ifs with hn0
    · subst hn0; simp [sumSqDigits]
    · have hq : n / b < b ^ fuel := by
        rw [pow_succ'] at hn
        exact Nat.div_lt_of_lt_mul hn
      rw [sumSqDigitsFuel_eq b hb fuel (n / b) hq,
        sumSqDigits_eq_mod_add_div hb (Nat.pos_of_ne_zero hn0)]

private def reachesOneFuel (b : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == 1
  | steps + 1, n =>
    (n == 1) || (decide (n < b ^ 4) && reachesOneFuel b steps (sumSqDigitsFuel b 4 n))

private lemma isHappy_of_reachesOneFuel {b : ℕ} (hb : 2 ≤ b) :
    ∀ steps n : ℕ, reachesOneFuel b steps n = true → IsHappy b n
  | 0, n, h => by
    simp only [reachesOneFuel, beq_iff_eq] at h
    exact ⟨0, h⟩
  | steps + 1, n, h => by
    unfold reachesOneFuel at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with rfl | ⟨hlt, hrec⟩
    · exact ⟨0, rfl⟩
    · rw [sumSqDigitsFuel_eq b hb 4 n hlt] at hrec
      obtain ⟨k, hk⟩ := isHappy_of_reachesOneFuel hb steps (sumSqDigits b n) hrec
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

private lemma base4_box_happy :
    ∀ n : Fin 48, n.val = 0 ∨ reachesOneFuel 4 6 n.val = true := by
  decide +kernel

/-- Base `4` is unconditionally a happy base. -/
theorem isHappyBase_four : IsHappyBase 4 := by
  rw [isHappyBase_iff_forall_lt_three_mul_sq]
  refine ⟨by omega, fun n hn hlt => ?_⟩
  have h48 : n < 48 := by omega
  rcases base4_box_happy ⟨n, h48⟩ with h0 | hok
  · dsimp only at h0; omega
  · exact isHappy_of_reachesOneFuel (by omega) 6 n hok

/-- Complete reverse direction of `HappyBase.happy_bases`: both `2` and `4` are happy bases. -/
theorem isHappyBase_of_eq_two_or_four {b : ℕ} (hb : b = 2 ∨ b = 4) : IsHappyBase b := by
  rcases hb with rfl | rfl
  · exact isHappyBase_two
  · exact isHappyBase_four

/-! ### Section 5: Complete Odd-Base Elimination (`100%` of All Odd Bases `b ≥ 3`) -/

/-- For every odd base `b = 2 * k + 1` (`k ≥ 1`), the 2-digit number `n = k * b + (k + 1)`
is a nontrivial fixed point of `sumSqDigits b`. -/
theorem sumSqDigits_odd_fixed_point {k : ℕ} (hk : 1 ≤ k) :
    sumSqDigits (2 * k + 1) (k * (2 * k + 1) + (k + 1)) = k * (2 * k + 1) + (k + 1) := by
  rw [sumSqDigits_two_digit (by omega) (by omega) (by omega) (by omega)]
  ring

/-- **Complete Odd-Base Obstruction:** No odd base `b ≥ 3` is a happy base. -/
theorem not_isHappyBase_of_odd {b : ℕ} (hb : 3 ≤ b) (hodd : Odd b) : ¬ IsHappyBase b := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 1 ≤ k := by omega
  intro hhb
  let n : ℕ := k * (2 * k + 1) + (k + 1)
  have hfix : sumSqDigits (2 * k + 1) n = n := sumSqDigits_odd_fixed_point hk
  have hn_pos : 0 < n := by dsimp only [n]; nlinarith
  have hn_ne : n ≠ 1 := by dsimp only [n]; nlinarith
  exact not_isHappy_of_fixed_point hn_ne hfix (hhb.2 n hn_pos)

/-- Unconditional infinitude of unhappy bases. -/
theorem infinite_not_isHappyBase : Set.Infinite {b : ℕ | ¬ IsHappyBase b} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  refine ⟨2 * (N + 1) + 1, not_isHappyBase_of_odd (by omega) ⟨N + 1, rfl⟩, by omega⟩

/-! ### Section 6: Two-Square Bijection & El-Sedy--Siksek Composite `b ^ 2 + 1` Obstruction -/

/-- Exact algebraic equivalence between 2-digit fixed points `a * b + c` of `sumSqDigits b`
and integer solutions `(2a - b)² + (2c - 1)² = b² + 1`. -/
theorem two_digit_fixed_point_iff_sq_add_sq {b a c : ℕ} (hb : 2 ≤ b)
    (ha : 0 < a) (hab : a < b) (hcb : c < b) :
    sumSqDigits b (a * b + c) = a * b + c ↔
      (2 * (a : ℤ) - (b : ℤ)) ^ 2 + (2 * (c : ℤ) - 1) ^ 2 = (b : ℤ) ^ 2 + 1 := by
  rw [sumSqDigits_two_digit hb ha hab hcb]
  constructor
  · intro h
    have hz : ((c ^ 2 + a ^ 2 : ℕ) : ℤ) = ((a * b + c : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at hz
    linarith
  · intro h
    have hz : ((c ^ 2 + a ^ 2 : ℕ) : ℤ) = ((a * b + c : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hz

private lemma not_sq_add_one_eq_sq {b A : ℕ} (hb : 1 ≤ b) : b ^ 2 + 1 ≠ A ^ 2 := by
  intro h
  by_cases hle : A ≤ b
  · have : A ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have : (b + 1) ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

private lemma exists_nontrivial_sq_add_sq_of_even_composite {b : ℕ}
    (hb : 6 ≤ b) (heven : Even b) (hcomp : ¬ (b ^ 2 + 1).Prime) :
    ∃ A B : ℕ, 2 ≤ A ∧ 2 ≤ B ∧ A ^ 2 + B ^ 2 = b ^ 2 + 1 := by
  have hgt1 : 1 < b ^ 2 + 1 := by nlinarith
  have hoddN : Odd (b ^ 2 + 1) := by
    obtain ⟨t, rfl⟩ := heven
    exact ⟨2 * t ^ 2, by ring⟩
  let p := (b ^ 2 + 1).minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ b ^ 2 + 1 := Nat.minFac_dvd (b ^ 2 + 1)
  have hp_lt : p < b ^ 2 + 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) fun heq =>
    hcomp (heq ▸ hp_prime)
  let m := (b ^ 2 + 1) / p
  have hpm : p * m = b ^ 2 + 1 := Nat.mul_div_cancel' hp_dvd
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    have hm_cases : m = 0 ∨ m = 1 := by
      revert hm1; generalize m = k; omega
    rcases hm_cases with h0 | h1
    · rw [h0, mul_zero] at hpm; omega
    · rw [h1, mul_one] at hpm; omega
  have hp_odd : Odd p := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨k, hk⟩ := hnot
    have : Even (b ^ 2 + 1) := ⟨k * m, by rw [← hpm, hk]; ring⟩
    exact (Nat.not_even_iff_odd.mpr hoddN) this
  have hm_odd : Odd m := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨k, hk⟩ := hnot
    have : Even (b ^ 2 + 1) := ⟨p * k, by rw [← hpm, hk]; ring⟩
    exact (Nat.not_even_iff_odd.mpr hoddN) this
  have hsqN : IsSquare (-1 : ZMod (b ^ 2 + 1)) := by
    refine ⟨(b : ZMod (b ^ 2 + 1)), ?_⟩
    have h0 : ((b ^ 2 + 1 : ℕ) : ZMod (b ^ 2 + 1)) = 0 := ZMod.natCast_self (b ^ 2 + 1)
    push_cast at h0
    linear_combination -h0
  have hsq_p : IsSquare (-1 : ZMod p) := ZMod.isSquare_neg_one_of_dvd hp_dvd hsqN
  have hsq_m : IsSquare (-1 : ZMod m) :=
    ZMod.isSquare_neg_one_of_dvd ⟨p, by rw [mul_comm, hpm]⟩ hsqN
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsq_p
  obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsq_m
  have hx_pos : 1 ≤ x := by
    by_contra hx0
    have hx : x = 0 := by omega
    rw [hx, zero_pow (by omega), zero_add] at hxy
    have hpy : y ∣ p := ⟨y, by rw [hxy, sq]⟩
    rcases hp_prime.eq_one_or_self_of_dvd y hpy with hy1 | hyp
    · rw [hy1] at hxy; have := hp_prime.two_le; omega
    · rw [hyp] at hxy; have := hp_prime.two_le; nlinarith
  have hy_pos : 1 ≤ y := by
    by_contra hy0
    have hy : y = 0 := by omega
    rw [hy, zero_pow (by omega), add_zero] at hxy
    have hpx : x ∣ p := ⟨x, by rw [hxy, sq]⟩
    rcases hp_prime.eq_one_or_self_of_dvd x hpx with hx1 | hxp
    · rw [hx1] at hxy; have := hp_prime.two_le; omega
    · rw [hxp] at hxy; have := hp_prime.two_le; nlinarith
  have hxy_ne : x ≠ y := by
    intro h
    subst h
    have : Even p := ⟨x ^ 2, hxy⟩
    exact (Nat.not_even_iff_odd.mpr hp_odd) this
  by_cases hu0 : u = 0
  · subst hu0
    rw [zero_pow (by omega), zero_add] at huv
    have hv2 : 2 ≤ v := by nlinarith
    refine ⟨x * v, y * v, by nlinarith, by nlinarith, ?_⟩
    nlinarith
  · by_cases hv0 : v = 0
    · subst hv0
      rw [zero_pow (by omega), add_zero] at huv
      have hu2 : 2 ≤ u := by nlinarith
      refine ⟨x * u, y * u, by nlinarith, by nlinarith, ?_⟩
      nlinarith
    · have hu_pos : 1 ≤ u := by omega
      have hv_pos : 1 ≤ v := by omega
      have huv_ne : u ≠ v := by
        intro h
        subst h
        have : Even m := ⟨u ^ 2, huv⟩
        exact (Nat.not_even_iff_odd.mpr hm_odd) this
      let A1 : ℕ := x * u + y * v
      let B1 : ℕ := Int.natAbs ((x : ℤ) * (v : ℤ) - (y : ℤ) * (u : ℤ))
      let A2 : ℕ := x * v + y * u
      let B2 : ℕ := Int.natAbs ((x : ℤ) * (u : ℤ) - (y : ℤ) * (v : ℤ))
      have hAB1 : A1 ^ 2 + B1 ^ 2 = b ^ 2 + 1 := by
        have hz : ((A1 ^ 2 + B1 ^ 2 : ℕ) : ℤ) = ((b ^ 2 + 1 : ℕ) : ℤ) := by
          dsimp only [A1, B1]
          push_cast
          rw [sq_abs]
          have hpmz : ((p : ℤ) * (m : ℤ)) = (b : ℤ) ^ 2 + 1 := by exact_mod_cast hpm
          have hxyz : (p : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by exact_mod_cast hxy
          have huvz : (m : ℤ) = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by exact_mod_cast huv
          rw [← hpmz, hxyz, huvz]
          ring
        exact_mod_cast hz
      have hAB2 : A2 ^ 2 + B2 ^ 2 = b ^ 2 + 1 := by
        have hz : ((A2 ^ 2 + B2 ^ 2 : ℕ) : ℤ) = ((b ^ 2 + 1 : ℕ) : ℤ) := by
          dsimp only [A2, B2]
          push_cast
          rw [sq_abs]
          have hpmz : ((p : ℤ) * (m : ℤ)) = (b : ℤ) ^ 2 + 1 := by exact_mod_cast hpm
          have hxyz : (p : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by exact_mod_cast hxy
          have huvz : (m : ℤ) = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by exact_mod_cast huv
          rw [← hpmz, hxyz, huvz]
          ring
        exact_mod_cast hz
      have hA1_ge : 2 ≤ A1 := by dsimp only [A1]; nlinarith
      have hA2_ge : 2 ≤ A2 := by dsimp only [A2]; nlinarith
      have hB1_ne0 : B1 ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega), add_zero] at hAB1
        exact not_sq_add_one_eq_sq (by omega) hAB1.symm
      have hB2_ne0 : B2 ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega), add_zero] at hAB2
        exact not_sq_add_one_eq_sq (by omega) hAB2.symm
      by_cases hB1_ge : 2 ≤ B1
      · exact ⟨A1, B1, hA1_ge, hB1_ge, hAB1⟩
      · have hB1_eq1 : B1 = 1 := by omega
        by_cases hB2_ge : 2 ≤ B2
        · exact ⟨A2, B2, hA2_ge, hB2_ge, hAB2⟩
        · exfalso
          have hB2_eq1 : B2 = 1 := by omega
          rw [hB1_eq1] at hAB1
          rw [hB2_eq1] at hAB2
          have hA_eq : A1 = A2 := by nlinarith
          have hz : ((x : ℤ) - (y : ℤ)) * ((u : ℤ) - (v : ℤ)) = 0 := by
            have hAz : (A1 : ℤ) = (A2 : ℤ) := by exact_mod_cast hA_eq
            dsimp only [A1, A2] at hAz
            push_cast at hAz
            linarith
          rcases mul_eq_zero.mp hz with h1 | h2
          · exact hxy_ne (by omega)
          · exact huv_ne (by omega)

/-- **El-Sedy--Siksek / Brahmagupta--Fibonacci Fixed-Point Theorem:** Every even base `b ≥ 6`
for which `b ^ 2 + 1` is composite admits a nontrivial 2-digit fixed point `1 < n < b ^ 2` of
`sumSqDigits b`. -/
theorem exists_nontrivial_fixed_point_of_even_composite_sq_add_one {b : ℕ}
    (hb : 6 ≤ b) (heven : Even b) (hcomp : ¬ (b ^ 2 + 1).Prime) :
    ∃ n : ℕ, 1 < n ∧ n < b ^ 2 ∧ sumSqDigits b n = n := by
  obtain ⟨A, B, hA2, hB2, hAB⟩ := exists_nontrivial_sq_add_sq_of_even_composite hb heven hcomp
  have hoddN : Odd (b ^ 2 + 1) := by
    obtain ⟨t, rfl⟩ := heven
    exact ⟨2 * t ^ 2, by ring⟩
  have hparity : (Even A ∧ Odd B) ∨ (Odd A ∧ Even B) := by
    rcases Nat.even_or_odd A with hAe | hAo <;> rcases Nat.even_or_odd B with hBe | hBo
    · exfalso
      obtain ⟨s, rfl⟩ := hAe
      obtain ⟨t, rfl⟩ := hBe
      have : Even (b ^ 2 + 1) := ⟨2 * s ^ 2 + 2 * t ^ 2, by rw [← hAB]; ring⟩
      exact (Nat.not_even_iff_odd.mpr hoddN) this
    · exact Or.inl ⟨hAe, hBo⟩
    · exact Or.inr ⟨hAo, hBe⟩
    · exfalso
      obtain ⟨s, rfl⟩ := hAo
      obtain ⟨t, rfl⟩ := hBo
      have : Even (b ^ 2 + 1) := ⟨2 * s ^ 2 + 2 * s + 2 * t ^ 2 + 2 * t + 1, by rw [← hAB]; ring⟩
      exact (Nat.not_even_iff_odd.mpr hoddN) this
  have mk_fp : ∀ E O : ℕ, 2 ≤ E → 2 ≤ O → Even E → Odd O → E ^ 2 + O ^ 2 = b ^ 2 + 1 →
      ∃ n : ℕ, 1 < n ∧ n < b ^ 2 ∧ sumSqDigits b n = n := by
    intro E O hE2 hO2 hEe hOo hEO
    have hE_lt : E < b := by nlinarith
    have hO_lt : O < b := by nlinarith
    obtain ⟨e, rfl⟩ := hEe
    obtain ⟨o, rfl⟩ := hOo
    obtain ⟨t, ht⟩ := heven
    have hle_et : e < t := by omega
    let a : ℕ := t - e
    let c : ℕ := o + 1
    have ha_pos : 0 < a := by dsimp only [a]; omega
    have ha_lt : a < b := by dsimp only [a]; omega
    have hc_lt : c < b := by dsimp only [c]; omega
    refine ⟨a * b + c, by dsimp only [a, c]; nlinarith, by dsimp only [a, c]; nlinarith, ?_⟩
    rw [two_digit_fixed_point_iff_sq_add_sq (by omega) ha_pos ha_lt hc_lt]
    have hEOz : ((e + e : ℕ) : ℤ) ^ 2 + ((2 * o + 1 : ℕ) : ℤ) ^ 2 = (b : ℤ) ^ 2 + 1 := by
      exact_mod_cast hEO
    have htz : (b : ℤ) = (t : ℤ) + (t : ℤ) := by exact_mod_cast ht
    have haz : (a : ℤ) = (t : ℤ) - (e : ℤ) := by dsimp only [a]; omega
    have hcz : (c : ℤ) = (o : ℤ) + 1 := by dsimp only [c]; omega
    push_cast at hEOz
    rw [haz, hcz, htz] at *
    linear_combination hEOz
  rcases hparity with ⟨hAe, hBo⟩ | ⟨hAo, hBe⟩
  · exact mk_fp A B hA2 hB2 hAe hBo hAB
  · exact mk_fp B A hB2 hA2 hBe hAo (by rw [add_comm]; exact hAB)

/-- **Composite `b ^ 2 + 1` Obstruction:** No even base `b ≥ 6` with composite `b ^ 2 + 1` is a
happy base. -/
theorem not_isHappyBase_of_even_composite_sq_add_one {b : ℕ}
    (hb : 6 ≤ b) (heven : Even b) (hcomp : ¬ (b ^ 2 + 1).Prime) :
    ¬ IsHappyBase b := by
  intro hhb
  obtain ⟨n, hn1, _, hfix⟩ := exists_nontrivial_fixed_point_of_even_composite_sq_add_one hb heven hcomp
  exact not_isHappy_of_fixed_point (by omega) hfix (hhb.2 n (by omega))

/-- **Master Density-Zero Necessary Condition:** Every happy base `b` is necessarily even and
satisfies `(b ^ 2 + 1).Prime`. -/
theorem even_and_prime_sq_add_one_of_isHappyBase {b : ℕ} (hb : IsHappyBase b) :
    Even b ∧ (b ^ 2 + 1).Prime := by
  have hb2 : 2 ≤ b := hb.1
  rcases Nat.even_or_odd b with hev | hodd
  · refine ⟨hev, ?_⟩
    by_cases h6 : 6 ≤ b
    · by_contra hcomp
      exact not_isHappyBase_of_even_composite_sq_add_one h6 hev hcomp hb
    · have hb_cases : b = 2 ∨ b = 4 := by
        obtain ⟨t, rfl⟩ := hev
        omega
      rcases hb_cases with rfl | rfl <;> norm_num
  · exfalso
    have hb3 : 3 ≤ b := by obtain ⟨k, rfl⟩ := hodd; omega
    exact not_isHappyBase_of_odd hb3 hodd hb

/-! ### Section 7: Explicit Polynomial Fixed Points & Congruence-Class Density (`77.60%`) -/

/-- Any proper divisor `d` of `b ^ 2 + 1` immediately rules out an even base `b ≥ 6`. -/
theorem not_isHappyBase_of_dvd_sq_add_one {b d : ℕ} (hb : 6 ≤ b) (heven : Even b)
    (hd1 : 1 < d) (hdlt : d < b ^ 2 + 1) (hdvd : d ∣ b ^ 2 + 1) :
    ¬ IsHappyBase b := by
  apply not_isHappyBase_of_even_composite_sq_add_one hb heven
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

/-- Explicit polynomial fixed point `20t² + 8t + 1` in base `b = 10t + 2` (`t ≥ 1`). -/
theorem sumSqDigits_mod_ten_eq_two_fixed_point {t : ℕ} (ht : 1 ≤ t) :
    sumSqDigits (10 * t + 2) ((2 * t) * (10 * t + 2) + (4 * t + 1)) =
      (2 * t) * (10 * t + 2) + (4 * t + 1) := by
  rw [sumSqDigits_two_digit (by omega) (by omega) (by omega) (by omega)]
  ring

/-- Explicit polynomial fixed point `20t² + 40t + 20` in base `b = 10t + 8` (`t ≥ 0`). -/
theorem sumSqDigits_mod_ten_eq_eight_fixed_point (t : ℕ) :
    sumSqDigits (10 * t + 8) ((2 * t + 2) * (10 * t + 8) + (4 * t + 4)) =
      (2 * t + 2) * (10 * t + 8) + (4 * t + 4) := by
  rw [sumSqDigits_two_digit (by omega) (by omega) (by omega) (by omega)]
  ring

/-- Explicit arithmetic-progression corollary: no base `b ≥ 8` with `b % 10 ∈ {2, 8}` is happy. -/
theorem not_isHappyBase_of_mod_ten {b : ℕ} (hb : 8 ≤ b) (hmod : b % 10 = 2 ∨ b % 10 = 8) :
    ¬ IsHappyBase b := by
  have heven : Even b := by
    rw [Nat.even_iff]
    omega
  apply not_isHappyBase_of_dvd_sq_add_one (d := 5) (by omega) heven (by omega) (by nlinarith)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have h5 : b % 5 = 2 ∨ b % 5 = 3 := by omega
  rcases h5 with h | h <;> rw [h]

/-- Decidable congruence obstruction predicate modulo `2210 = 2 * 5 * 13 * 17`
(`1715 / 2210 = 77.60%` of all bases). -/
def isUnhappyResidue2210 (r : ℕ) : Bool :=
  (r % 2 == 1) || (r % 5 == 2) || (r % 5 == 3) ||
    (r % 13 == 5) || (r % 13 == 8) || (r % 17 == 4) || (r % 17 == 13)

private lemma card_filter_range_mul (f : ℕ → Bool) (A B : ℕ) :
    ((Finset.range (A * B)).filter fun r => f r = true).card =
      ∑ q ∈ Finset.range A, ((Finset.range B).filter fun r => f (q * B + r) = true).card := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, Finset.sum_range_succ, ← ih]
    let emb : ℕ ↪ ℕ := ⟨fun r => A * B + r, fun _ _ h => Nat.add_left_cancel h⟩
    have hemb : ∀ r, emb r = A * B + r := fun _ => rfl
    have hsplit : Finset.range (A * B + B) =
        Finset.range (A * B) ∪ (Finset.range B).map emb := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, hemb]
      constructor
      · intro hx
        by_cases hlt : x < A * B
        · exact Or.inl hlt
        · exact Or.inr ⟨x - A * B, by omega, by omega⟩
      · rintro (hlt | ⟨r, hr, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (A * B)) ((Finset.range B).map emb) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_map, hemb] at hx1 hx2
      obtain ⟨r, _, rfl⟩ := hx2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    congr 1
    rw [Finset.filter_map, Finset.card_map]
    rfl

/-- Exact count of obstructed residue classes modulo `2210 = 2 * 5 * 13 * 17`:
`1715 / 2210` (`77.60%`). -/
theorem unhappyResidue2210_card :
    ((Finset.range 2210).filter fun r => isUnhappyResidue2210 r = true).card = 1715 := by
  rw [show (2210 : ℕ) = 34 * 65 by norm_num, card_filter_range_mul]
  decide +kernel

/-- **Explicit Congruence-Class Density Theorem (`77.60%`):** Every base `b ≥ 6` lying in any of
the `1715` obstructed residue classes modulo `2210` is NOT a happy base. -/
theorem not_isHappyBase_of_mod_2210 {b : ℕ} (hb : 6 ≤ b)
    (hr : isUnhappyResidue2210 (b % 2210) = true) :
    ¬ IsHappyBase b := by
  unfold isUnhappyResidue2210 at hr
  have h2 : (b % 2210) % 2 = b % 2 := Nat.mod_mod_of_dvd b (by decide : 2 ∣ 2210)
  have h5 : (b % 2210) % 5 = b % 5 := Nat.mod_mod_of_dvd b (by decide : 5 ∣ 2210)
  have h13 : (b % 2210) % 13 = b % 13 := Nat.mod_mod_of_dvd b (by decide : 13 ∣ 2210)
  have h17 : (b % 2210) % 17 = b % 17 := Nat.mod_mod_of_dvd b (by decide : 17 ∣ 2210)
  rw [h2, h5, h13, h17] at hr
  simp only [Bool.or_eq_true, beq_iff_eq] at hr
  rcases Nat.even_or_odd b with hev | hodd
  · rcases hr with (((((h2' | h5a) | h5b) | h13a) | h13b) | h17a) | h17b
    · exfalso; rw [Nat.even_iff] at hev; omega
    · apply not_isHappyBase_of_dvd_sq_add_one (d := 5) hb hev (by omega) (by nlinarith)
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h5a]
    · apply not_isHappyBase_of_dvd_sq_add_one (d := 5) hb hev (by omega) (by nlinarith)
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h5b]
    · apply not_isHappyBase_of_dvd_sq_add_one (d := 13) hb hev (by omega) (by nlinarith)
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h13a]
    · apply not_isHappyBase_of_dvd_sq_add_one (d := 13) hb hev (by omega) (by nlinarith)
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h13b]
    · apply not_isHappyBase_of_dvd_sq_add_one (d := 17) hb hev (by omega) (by nlinarith)
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h17a]
    · apply not_isHappyBase_of_dvd_sq_add_one (d := 17) hb hev (by omega) (by nlinarith)
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h17b]
  · exact not_isHappyBase_of_odd (by omega) hodd

/-! ### Section 8: Complete Pure-Kernel Resolution Through Base `500` (`0 ≤ b ≤ 500`) -/

private def checkCycleGo (b start : ℕ) : ℕ → ℕ → Bool
  | 0, cur => cur == start
  | k + 1, cur =>
    (cur != 1) && decide (cur < b ^ 4) && checkCycleGo b start k (sumSqDigitsFuel b 4 cur)

/-- Decidable pure-kernel non-1 periodic-orbit certificate checker for `sumSqDigits b`. -/
def checkCycle (b start steps : ℕ) : Bool :=
  decide (2 ≤ b) && decide (1 < start) && decide (0 < steps) && checkCycleGo b start steps start

private lemma checkCycleGo_spec {b start : ℕ} (hb : 2 ≤ b) :
    ∀ k cur : ℕ, checkCycleGo b start k cur = true →
      (sumSqDigits b)^[k] cur = start ∧ ∀ j : ℕ, j < k → (sumSqDigits b)^[j] cur ≠ 1
  | 0, cur, h => by
    simp only [checkCycleGo, beq_iff_eq] at h
    exact ⟨h, fun j hj => by omega⟩
  | k + 1, cur, h => by
    unfold checkCycleGo at h
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨⟨hcur1, hlt⟩, hrec⟩ := h
    rw [sumSqDigitsFuel_eq b hb 4 cur hlt] at hrec
    obtain ⟨hend, hne⟩ := checkCycleGo_spec hb k (sumSqDigits b cur) hrec
    constructor
    · rw [Function.iterate_succ_apply]; exact hend
    · intro j hj
      cases j with
      | zero => exact hcur1
      | succ j' =>
        rw [Function.iterate_succ_apply]
        exact hne j' (by omega)

private lemma not_isHappyBase_of_checkCycle {b start steps : ℕ}
    (h : checkCycle b start steps = true) : ¬ IsHappyBase b := by
  unfold checkCycle at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb2, hst1⟩, hsteps⟩, hgo⟩ := h
  obtain ⟨hper, hne⟩ := checkCycleGo_spec hb2 steps start hgo
  intro hhb
  exact not_isHappy_of_periodic_orbit hsteps hper hne (hhb.2 start (by omega))

/-- `181` small prime divisors certifying composite `b ^ 2 + 1` for all composite-`(b² + 1)`
even bases `6 ≤ b ≤ 500`. -/
def compDivisors500 : List (ℕ × ℕ) :=
  [
   (8, 5), (12, 5), (18, 5), (22, 5), (28, 5), (30, 17), (32, 5), (34, 13),
   (38, 5), (42, 5), (44, 13), (46, 29), (48, 5), (50, 41), (52, 5), (58, 5),
   (60, 13), (62, 5), (64, 17), (68, 5), (70, 13), (72, 5), (76, 53), (78, 5),
   (80, 37), (82, 5), (86, 13), (88, 5), (92, 5), (96, 13), (98, 5), (100, 73),
   (102, 5), (104, 29), (106, 17), (108, 5), (112, 5), (114, 41), (118, 5), (122, 5),
   (128, 5), (132, 5), (136, 53), (138, 5), (140, 17), (142, 5), (144, 89), (148, 5),
   (152, 5), (154, 37), (158, 5), (162, 5), (164, 13), (166, 17), (168, 5), (172, 5),
   (174, 13), (178, 5), (182, 5), (186, 29), (188, 5), (190, 13), (192, 5), (194, 61),
   (196, 41), (198, 5), (200, 13), (202, 5), (208, 5), (212, 5), (214, 41), (216, 13),
   (218, 5), (220, 29), (222, 5), (226, 13), (228, 5), (232, 5), (234, 17), (238, 5),
   (242, 5), (244, 29), (246, 73), (248, 5), (252, 5), (254, 149), (258, 5), (262, 5),
   (266, 173), (268, 5), (272, 5), (274, 193), (276, 17), (278, 5), (282, 5), (286, 157),
   (288, 5), (290, 37), (292, 5), (294, 13), (296, 41), (298, 5), (302, 5), (304, 13),
   (308, 5), (310, 17), (312, 5), (316, 61), (318, 5), (320, 13), (322, 5), (324, 113),
   (328, 5), (330, 13), (332, 5), (334, 281), (336, 17), (338, 5), (342, 5), (344, 17),
   (346, 13), (348, 5), (352, 5), (354, 113), (356, 13), (358, 5), (360, 29), (362, 5),
   (364, 37), (366, 97), (368, 5), (370, 17), (372, 5), (374, 137), (376, 37), (378, 5),
   (380, 197), (382, 5), (388, 5), (390, 89), (392, 5), (394, 29), (398, 5), (402, 5),
   (404, 17), (408, 5), (410, 97), (412, 5), (414, 101), (416, 61), (418, 5), (422, 5),
   (424, 13), (426, 173), (428, 5), (432, 5), (434, 13), (438, 5), (442, 5), (446, 17),
   (448, 5), (450, 13), (452, 5), (454, 53), (456, 269), (458, 5), (460, 13), (462, 5),
   (468, 5), (472, 5), (476, 13), (478, 5), (480, 17), (482, 5), (484, 73), (486, 13),
   (488, 5), (492, 5), (494, 277), (498, 5), (500, 53)
  ]

/-- `67` shortest non-1 periodic-orbit witnesses (`b, start, period`, `344` total steps) for all
prime-`(b² + 1)` even bases `6 ≤ b ≤ 500`. -/
def primeCycles500 : List (ℕ × ℕ × ℕ) :=
  [
   (6, 20, 8), (10, 4, 8), (14, 37, 2), (16, 169, 6), (20, 289, 26),
   (24, 160, 2), (26, 625, 9), (36, 89, 2), (40, 145, 8), (54, 2665, 2),
   (56, 1156, 2), (66, 2617, 2), (74, 5086, 2), (84, 6085, 2), (90, 580, 2),
   (94, 7085, 6), (110, 3650, 2), (116, 9685, 2), (120, 5476, 8), (124, 8586, 2),
   (126, 7844, 2), (130, 2025, 2), (134, 13810, 2), (146, 5330, 4), (150, 18577, 3),
   (156, 1924, 2), (160, 10601, 6), (170, 5473, 2), (176, 32381, 2), (180, 16613, 2),
   (184, 5200, 4), (204, 5525, 10), (206, 18661, 2), (210, 11465, 2), (224, 11912, 3),
   (230, 5584, 2), (236, 32957, 2), (240, 72665, 3), (250, 36401, 2), (256, 21520, 2),
   (260, 5317, 2), (264, 16388, 3), (270, 43105, 2), (280, 23290, 2), (284, 14368, 2),
   (300, 42440, 3), (306, 80288, 2), (314, 11785, 2), (326, 26962, 7), (340, 186745, 7),
   (350, 234625, 3), (384, 28906, 57), (386, 11716, 2), (396, 42866, 3), (400, 64090, 25),
   (406, 97297, 2), (420, 58565, 2), (430, 171145, 2), (436, 260341, 4), (440, 114245, 2),
   (444, 12580, 7), (464, 67076, 2), (466, 131465, 2), (470, 116965, 9), (474, 132553, 2),
   (490, 37661, 22), (496, 128617, 4)
  ]

private lemma compDivisors500_valid :
    compDivisors500.all (fun x =>
      decide (6 ≤ x.1) && (x.1 % 2 == 0) && decide (1 < x.2) &&
        decide (x.2 < x.1 ^ 2 + 1) && ((x.1 ^ 2 + 1) % x.2 == 0)) = true := by
  decide +kernel

private lemma primeCycles500_valid :
    primeCycles500.all (fun x => checkCycle x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private lemma even_bases_500_covered :
    ∀ k : Fin 251,
      2 * k.val = 0 ∨ 2 * k.val = 2 ∨ 2 * k.val = 4 ∨
      (compDivisors500.any fun x => x.1 == 2 * k.val) = true ∨
      (primeCycles500.any fun x => x.1 == 2 * k.val) = true := by
  decide +kernel

/-- **Complete Pure-Kernel Resolution Through Base `500`:** For every base `0 ≤ b ≤ 500`,
`b` is a happy base if and only if `b = 2` or `b = 4`. -/
theorem happy_bases_of_le_five_hundred (b : ℕ) (hb : b ≤ 500) :
    IsHappyBase b ↔ b = 2 ∨ b = 4 := by
  constructor
  · intro hhb
    rcases Nat.even_or_odd b with hev | hodd
    · obtain ⟨k, hk⟩ := hev
      have hk_eq : b = 2 * k := by omega
      have hk_lt : k < 251 := by omega
      have hcov := even_bases_500_covered ⟨k, hk_lt⟩
      rw [← hk_eq] at hcov
      rcases hcov with h0 | h2 | h4 | hcomp | hcyc
      · exfalso; have := hhb.1; omega
      · exact Or.inl h2
      · exact Or.inr h4
      · exfalso
        rw [List.any_eq_true] at hcomp
        obtain ⟨⟨b', d⟩, hmem, hbeq⟩ := hcomp
        simp only [beq_iff_eq] at hbeq
        subst hbeq
        have hv := List.all_eq_true.mp compDivisors500_valid (b', d) hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
        obtain ⟨⟨⟨⟨hb6, _⟩, hd1⟩, hdlt⟩, hmod⟩ := hv
        exact not_isHappyBase_of_dvd_sq_add_one hb6 ⟨k, hk⟩ hd1 hdlt
          (Nat.dvd_of_mod_eq_zero hmod) hhb
      · exfalso
        rw [List.any_eq_true] at hcyc
        obtain ⟨⟨b', start, steps⟩, hmem, hbeq⟩ := hcyc
        simp only [beq_iff_eq] at hbeq
        subst hbeq
        have hv := List.all_eq_true.mp primeCycles500_valid (b', start, steps) hmem
        exact not_isHappyBase_of_checkCycle hv hhb
    · exfalso
      have hb3 : 3 ≤ b := by
        have := hhb.1
        obtain ⟨k, rfl⟩ := hodd
        omega
      exact not_isHappyBase_of_odd hb3 hodd hhb
  · exact isHappyBase_of_eq_two_or_four

end HappyBase.Track16
