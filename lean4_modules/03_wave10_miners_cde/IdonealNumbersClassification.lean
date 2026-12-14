/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Euler's Idoneal Numbers: Exact Shifted-Factorization Criterion, Modular Obstructions, and Complete Perfect-Power Classification

Machine-checked structural theory of Euler's idoneal (convenient) numbers (`IsIdoneal n`,
matching `FormalConjectures/Wikipedia/IdonealCompleteness.lean`, OEIS A000926), which are
complete at 65 numbers under GRH (Weinberger 1973).

## Epistemic Classification (MATH-INV-01)
- **Tier 2: Certified Structural Theorems & Complete Unconditional Classifications** for infinite
  congruence classes and all perfect powers `m^k` (`m ≥ 2, k ≥ 2`).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

## Main Results
1. `not_isIdoneal_iff_shifted_factorization`: For `n > 0`, `¬ IsIdoneal n` iff
   `∃ a u v, 0 < a ∧ 2 * a < u ∧ u < v ∧ n + a^2 = u * v`.
2. `isIdoneal_of_mul_sq`: Square-divisor descent — if `d^2 * m` is idoneal (`d ≥ 1`), then `m`
   is idoneal.
3. `isIdoneal_prime_shift_obstruction`: If `n` is idoneal, then for every `a ≥ 1` and every
   divisor `d ∣ n + a^2` with `2 * a < d`, we have `n + a^2 ≤ d^2`.
4. `idoneal_succ_factorization_structure`: For EVERY Euler idoneal number `n`, `n + 1` is
   necessarily prime, `2 * p`, `p^2` (for some prime `p`), or `n ∈ {7, 15}`.
5. Exact modular classifications:
   - `isIdoneal_mod_three_eq_two_iff`: `n ≡ 2 (mod 3)` idoneal `↔ n ∈ {2, 5, 8}`.
   - `isIdoneal_mod_four_eq_three_iff`: `n ≡ 3 (mod 4)` idoneal `↔ n ∈ {3, 7, 15}`.
   - `isIdoneal_mod_five_eq_four_iff`: `n ≡ 4 (mod 5)` idoneal `↔ n ∈ {4, 9, 24}`.
   - `isIdoneal_mod_six_eq_five_iff`: `n ≡ 5 (mod 6)` idoneal `↔ n = 5`.
6. Complete unconditional perfect-power classifications:
   - `isIdoneal_sq_iff`: `IsIdoneal (m^2) ↔ m ∈ {1, 2, 3, 4, 5}`.
   - `isIdoneal_cube_iff`: `IsIdoneal (m^3) ↔ m ∈ {1, 2}`.
   - `isIdoneal_pow_two_iff`: `IsIdoneal (2^k) ↔ k ≤ 4`.
   - `isIdoneal_pow_three_iff`: `IsIdoneal (3^k) ↔ k ≤ 2`.
   - `isIdoneal_perfect_power_iff`: For ALL `m ≥ 2` and `k ≥ 2`,
     `IsIdoneal (m^k) ↔ m^k ∈ {4, 8, 9, 16, 25}`.
-/

set_option linter.style.longLine false

namespace Wave10.IdonealNumbersClassification

/-! ## Section 1: Core Definition, Exact Shifted-Factorization Criterion, and Bounded Decision -/

/-- Euler's idoneal number predicate (matching `FormalConjectures.Wikipedia.IdonealCompleteness`):
a positive integer `n` is idoneal iff it cannot be represented as `a*b + b*c + a*c` for integers
`0 < a < b < c`. -/
def IsIdoneal (n : ℕ) : Prop :=
  0 < n ∧ ¬ ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + a * c

/-- **Exact Shifted-Factorization Criterion**:
For every positive integer `n`, `n` fails to be idoneal iff there exist `a ≥ 1` and a
factorization `n + a^2 = u * v` with `2 * a < u < v`. -/
theorem not_isIdoneal_iff_shifted_factorization {n : ℕ} (hn : 0 < n) :
    ¬ IsIdoneal n ↔ ∃ a u v : ℕ, 0 < a ∧ 2 * a < u ∧ u < v ∧ n + a ^ 2 = u * v := by
  unfold IsIdoneal
  simp only [hn, true_and, not_not]
  constructor
  · rintro ⟨a, b, c, ha, hab, hbc, heq⟩
    refine ⟨a, b + a, c + a, ha, by omega, by omega, ?_⟩
    rw [heq]; ring
  · rintro ⟨a, u, v, ha, hau, huv, heq⟩
    refine ⟨a, u - a, v - a, ha, by omega, by omega, ?_⟩
    have h1 : (u - a) + a = u := by omega
    have h2 : (v - a) + a = v := by omega
    have hexp : ((u - a) + a) * ((v - a) + a) =
        a * (u - a) + (u - a) * (v - a) + a * (v - a) + a ^ 2 := by ring
    rw [h1, h2] at hexp
    omega

/-- **Square-Divisor Descent**:
If `d ≥ 1` and `d^2 * m` is idoneal, then `m` is idoneal. -/
theorem isIdoneal_of_mul_sq {d m : ℕ} (hd : 0 < d) (h : IsIdoneal (d ^ 2 * m)) :
    IsIdoneal m := by
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have := h.1; simp at this
    · exact hpos
  refine ⟨hm_pos, ?_⟩
  rintro ⟨a, b, c, ha, hab, hbc, heq⟩
  apply h.2
  refine ⟨d * a, d * b, d * c, Nat.mul_pos hd ha,
    Nat.mul_lt_mul_of_pos_left hab hd, Nat.mul_lt_mul_of_pos_left hbc hd, ?_⟩
  rw [heq]; ring

/-- **General Shifted-Divisor Obstruction**:
If `a ≥ 1`, `d > 2 * a`, `d ∣ n + a^2`, and `d^2 < n + a^2`, then `n` is NOT idoneal. -/
theorem not_isIdoneal_of_dvd_add_sq {n a d : ℕ} (ha : 0 < a) (had : 2 * a < d)
    (hdvd : d ∣ n + a ^ 2) (hlt : d ^ 2 < n + a ^ 2) :
    ¬ IsIdoneal n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro h; exact absurd h.1 (by omega)
  · rw [not_isIdoneal_iff_shifted_factorization hn]
    obtain ⟨v, hv⟩ := hdvd
    have hdv : d < v := by
      have : d * d < d * v := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
    exact ⟨a, d, v, ha, had, hdv, hv⟩

/-- **Shifted-Square Divisor Ceiling (Euler's Prime-Generating Obstruction)**:
If `n` is idoneal, then for every `a ≥ 1` and every divisor `d ∣ n + a^2` with `2 * a < d`,
necessarily `n + a^2 ≤ d^2`. -/
theorem isIdoneal_prime_shift_obstruction {n a d : ℕ} (hn : IsIdoneal n)
    (ha : 0 < a) (had : 2 * a < d) (hdvd : d ∣ n + a ^ 2) :
    n + a ^ 2 ≤ d ^ 2 := by
  by_contra hgt
  push Not at hgt
  exact not_isIdoneal_of_dvd_add_sq ha had hdvd hgt hn

/-- **Unconditional Factorization Structure of `n + 1` for Every Idoneal Number**:
For EVERY Euler idoneal number `n`, `n + 1` is either a prime `p`, `2 * p` for a prime `p`,
`p ^ 2` for a prime `p`, or `n ∈ {7, 15}` (`n + 1 ∈ {8, 16}`). -/
theorem idoneal_succ_factorization_structure {n : ℕ} (hn : IsIdoneal n) :
    (n + 1).Prime ∨
    (∃ p : ℕ, p.Prime ∧ n + 1 = 2 * p) ∨
    (∃ p : ℕ, p.Prime ∧ n + 1 = p ^ 2) ∨
    n = 7 ∨ n = 15 := by
  have hn1 : 2 ≤ n + 1 := by have := hn.1; omega
  by_cases hpr : (n + 1).Prime
  · exact Or.inl hpr
  · by_cases heven : 2 ∣ (n + 1)
    · obtain ⟨k, hk⟩ := heven
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt
        have hn2 : n + 1 = 2 := by omega
        exact hpr (hn2 ▸ Nat.prime_two)
      by_cases hkpr : k.Prime
      · exact Or.inr (Or.inl ⟨k, hkpr, hk⟩)
      · by_cases hk2 : 2 ∣ k
        · obtain ⟨m, rfl⟩ := hk2
          have h4dvd : 4 ∣ n + 1 := ⟨m, by linarith⟩
          have hle16 : n + 1 ≤ 4 ^ 2 :=
            isIdoneal_prime_shift_obstruction hn (a := 1) (d := 4) (by omega) (by omega) h4dvd
          have hm_le : m ≤ 4 := by omega
          have hm_ge : 1 ≤ m := by omega
          have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
          rcases hm_cases with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨2, Nat.prime_two, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
          · exfalso
            have h3dvd : 3 ∣ n + 1 := ⟨4, by omega⟩
            have hle9 := isIdoneal_prime_shift_obstruction hn (a := 1) (d := 3)
              (by omega) (by omega) h3dvd
            omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        · -- k is odd and composite, so minFac k ≥ 3 and (minFac k)^2 ≤ k < 2 * k = n + 1
          set p := k.minFac
          have hp_pr : p.Prime := Nat.minFac_prime (by omega)
          have hp_ne2 : p ≠ 2 := by
            intro h2
            apply hk2
            rw [← h2]
            exact Nat.minFac_dvd k
          have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
          have hp_sq_le : p ^ 2 ≤ k := by
            have := Nat.minFac_sq_le_self (by omega) hkpr
            simpa [sq] using this
          have hp_dvd_n1 : p ∣ n + 1 := dvd_trans (Nat.minFac_dvd k) ⟨2, by omega⟩
          have hle := isIdoneal_prime_shift_obstruction hn (a := 1) (d := p)
            (by omega) (by omega) hp_dvd_n1
          omega
    · -- n + 1 is odd and composite, so p = minFac (n + 1) ≥ 3 and p^2 ≤ n + 1 ≤ p^2
      set p := (n + 1).minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_ne2 : p ≠ 2 := by
        intro h2
        apply heven
        rw [← h2]
        exact Nat.minFac_dvd (n + 1)
      have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
      have hp_sq_le : p ^ 2 ≤ n + 1 := by
        have := Nat.minFac_sq_le_self (by omega) hpr
        simpa [sq] using this
      have hle := isIdoneal_prime_shift_obstruction hn (a := 1) (d := p)
        (by omega) (by omega) (Nat.minFac_dvd (n + 1))
      exact Or.inr (Or.inr (Or.inl ⟨p, hp_pr, by omega⟩))

/-- Tight decidable characterization of `IsIdoneal n` for `n ≤ B ^ 2`, allowing pure kernel
`decide` (ZERO `native_decide`) on small witnesses without unfolding `Nat.sqrt`. -/
lemma isIdoneal_of_bounded_check (n B : ℕ) (hn : 0 < n) (hB : n ≤ B ^ 2)
    (hcheck : ∀ a ∈ Finset.Icc 1 B, ∀ b ∈ Finset.Icc (a + 1) B,
      ¬ (b < (n - a * b) / (a + b) ∧
         n = a * b + b * ((n - a * b) / (a + b)) + a * ((n - a * b) / (a + b)))) :
    IsIdoneal n := by
  refine ⟨hn, ?_⟩
  rintro ⟨a, b, c, ha, hab, hbc, heq⟩
  have ha_sq : a ^ 2 ≤ B ^ 2 := by nlinarith
  have hb_sq : b ^ 2 ≤ B ^ 2 := by nlinarith
  have ha_le : a ≤ B := by nlinarith
  have hb_le : b ≤ B := by nlinarith
  have hsum : n - a * b = c * (a + b) := by
    have : n = a * b + c * (a + b) := by rw [heq]; ring
    omega
  have hc : (n - a * b) / (a + b) = c := by
    rw [hsum]; exact Nat.mul_div_cancel c (by omega)
  exact hcheck a (Finset.mem_Icc.mpr ⟨ha, ha_le⟩) b (Finset.mem_Icc.mpr ⟨by omega, hb_le⟩)
    ⟨hc ▸ hbc, hc ▸ heq⟩

/-- Kernel-verified small idoneal numbers (strictly via `decide`, zero `native_decide`). -/
lemma isIdoneal_small_witnesses :
    IsIdoneal 1 ∧ IsIdoneal 2 ∧ IsIdoneal 3 ∧ IsIdoneal 4 ∧ IsIdoneal 5 ∧
    IsIdoneal 7 ∧ IsIdoneal 8 ∧ IsIdoneal 9 ∧ IsIdoneal 15 ∧ IsIdoneal 16 ∧
    IsIdoneal 24 ∧ IsIdoneal 25 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact isIdoneal_of_bounded_check _ 5 (by omega) (by norm_num) (by decide)

/-! ## Section 2: Exact Modular Classifications of Idoneal Numbers -/

/-- **Complete Classification of Idoneal Numbers `n ≡ 2 (mod 3)`**:
`IsIdoneal n ∧ n % 3 = 2 ↔ n ∈ {2, 5, 8}`. -/
theorem isIdoneal_mod_three_eq_two_iff (n : ℕ) :
    (IsIdoneal n ∧ n % 3 = 2) ↔ n = 2 ∨ n = 5 ∨ n = 8 := by
  constructor
  · rintro ⟨hid, hmod⟩
    have h3dvd : 3 ∣ n + 1 := by omega
    have hle : n + 1 ≤ 3 ^ 2 :=
      isIdoneal_prime_shift_obstruction hid (a := 1) (d := 3) (by omega) (by omega) h3dvd
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨isIdoneal_small_witnesses.2.1, rfl⟩
    · exact ⟨isIdoneal_small_witnesses.2.2.2.2.1, rfl⟩
    · exact ⟨isIdoneal_small_witnesses.2.2.2.2.2.2.1, rfl⟩

/-- **Complete Classification of Idoneal Numbers `n ≡ 3 (mod 4)`**:
`IsIdoneal n ∧ n % 4 = 3 ↔ n ∈ {3, 7, 15}`. -/
theorem isIdoneal_mod_four_eq_three_iff (n : ℕ) :
    (IsIdoneal n ∧ n % 4 = 3) ↔ n = 3 ∨ n = 7 ∨ n = 15 := by
  constructor
  · rintro ⟨hid, hmod⟩
    have h4dvd : 4 ∣ n + 1 := by omega
    have hle : n + 1 ≤ 4 ^ 2 :=
      isIdoneal_prime_shift_obstruction hid (a := 1) (d := 4) (by omega) (by omega) h4dvd
    have hcases : n = 3 ∨ n = 7 ∨ n = 11 ∨ n = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso
      exact hid.2 ⟨1, 2, 3, by omega, by omega, by omega, by norm_num⟩
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨isIdoneal_small_witnesses.2.2.1, rfl⟩
    · exact ⟨isIdoneal_small_witnesses.2.2.2.2.2.1, rfl⟩
    · exact ⟨isIdoneal_small_witnesses.2.2.2.2.2.2.2.2.1, rfl⟩

/-- **Complete Classification of Idoneal Numbers `n ≡ 4 (mod 5)`**:
`IsIdoneal n ∧ n % 5 = 4 ↔ n ∈ {4, 9, 24}`. -/
theorem isIdoneal_mod_five_eq_four_iff (n : ℕ) :
    (IsIdoneal n ∧ n % 5 = 4) ↔ n = 4 ∨ n = 9 ∨ n = 24 := by
  constructor
  · rintro ⟨hid, hmod⟩
    have h5dvd : 5 ∣ n + 1 := by omega
    have hle : n + 1 ≤ 5 ^ 2 :=
      isIdoneal_prime_shift_obstruction hid (a := 1) (d := 5) (by omega) (by omega) h5dvd
    have hcases : n = 4 ∨ n = 9 ∨ n = 14 ∨ n = 19 ∨ n = 24 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso; exact hid.2 ⟨1, 2, 4, by omega, by omega, by omega, by norm_num⟩
    · exfalso; exact hid.2 ⟨1, 3, 4, by omega, by omega, by omega, by norm_num⟩
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨isIdoneal_small_witnesses.2.2.2.1, rfl⟩
    · exact ⟨isIdoneal_small_witnesses.2.2.2.2.2.2.2.1, rfl⟩
    · exact ⟨isIdoneal_small_witnesses.2.2.2.2.2.2.2.2.2.2.1, rfl⟩

/-- **Complete Classification of Idoneal Numbers `n ≡ 5 (mod 6)`**:
The ONLY idoneal number congruent to `5 (mod 6)` is `n = 5`. -/
theorem isIdoneal_mod_six_eq_five_iff (n : ℕ) :
    (IsIdoneal n ∧ n % 6 = 5) ↔ n = 5 := by
  constructor
  · rintro ⟨hid, hmod⟩
    have h3 := (isIdoneal_mod_three_eq_two_iff n).mp ⟨hid, by omega⟩
    omega
  · rintro rfl
    exact ⟨isIdoneal_small_witnesses.2.2.2.2.1, rfl⟩

/-! ## Section 3: Complete Unconditional Classification of All Perfect-Power Idoneal Numbers -/

/-- **Complete Classification of Perfect-Square Idoneal Numbers**:
`m ^ 2` is an Euler idoneal number IF AND ONLY IF `m ∈ {1, 2, 3, 4, 5}`. -/
theorem isIdoneal_sq_iff (m : ℕ) :
    IsIdoneal (m ^ 2) ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by
  constructor
  · intro hid
    by_contra hnot
    have hm6 : 6 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · have := hid.1; simp at this
      · omega
    have hmod5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases hmod5 with h0 | h1 | h2 | h3 | h4
    · -- m = 5 * t with t ≥ 2
      obtain ⟨t, rfl⟩ : ∃ t, m = 5 * t := ⟨m / 5, by omega⟩
      have ht2 : 2 ≤ t := by omega
      by_cases ht5 : 5 ≤ t
      · -- (a, b, c) = (5, 20, t^2 - 4) gives ab + bc + ac = 25 * t^2 = (5*t)^2
        apply hid.2
        have ht25 : 25 ≤ t ^ 2 := by nlinarith
        refine ⟨5, 20, t ^ 2 - 4, by omega, by omega, by omega, ?_⟩
        have hsub : 4 ≤ t ^ 2 := by nlinarith
        zify [hsub]
        ring
      · have ht_cases : t = 2 ∨ t = 3 ∨ t = 4 := by omega
        rcases ht_cases with rfl | rfl | rfl
        · exact hid.2 ⟨2, 6, 11, by omega, by omega, by omega, by norm_num⟩
        · exact hid.2 ⟨3, 6, 23, by omega, by omega, by omega, by norm_num⟩
        · exact hid.2 ⟨4, 12, 22, by omega, by omega, by omega, by norm_num⟩
    · -- m ≡ 1 (mod 5) => 5 ∣ m^2 + 4, a = 2, d = 5 > 4
      have h5dvd : 5 ∣ m ^ 2 + 2 ^ 2 := by
        obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 1 := ⟨m / 5, by omega⟩
        rw [hq]; exact ⟨5 * q ^ 2 + 2 * q + 1, by ring⟩
      exact not_isIdoneal_of_dvd_add_sq (a := 2) (d := 5) (by omega) (by omega)
        h5dvd (by nlinarith) hid
    · -- m ≡ 2 (mod 5) => 5 ∣ m^2 + 1, a = 1, d = 5 > 2
      have h5dvd : 5 ∣ m ^ 2 + 1 ^ 2 := by
        obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 2 := ⟨m / 5, by omega⟩
        rw [hq]; exact ⟨5 * q ^ 2 + 4 * q + 1, by ring⟩
      exact not_isIdoneal_of_dvd_add_sq (a := 1) (d := 5) (by omega) (by omega)
        h5dvd (by nlinarith) hid
    · -- m ≡ 3 (mod 5) => 5 ∣ m^2 + 1, a = 1, d = 5 > 2
      have h5dvd : 5 ∣ m ^ 2 + 1 ^ 2 := by
        obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 3 := ⟨m / 5, by omega⟩
        rw [hq]; exact ⟨5 * q ^ 2 + 6 * q + 2, by ring⟩
      exact not_isIdoneal_of_dvd_add_sq (a := 1) (d := 5) (by omega) (by omega)
        h5dvd (by nlinarith) hid
    · -- m ≡ 4 (mod 5) => 5 ∣ m^2 + 4, a = 2, d = 5 > 4
      have h5dvd : 5 ∣ m ^ 2 + 2 ^ 2 := by
        obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 4 := ⟨m / 5, by omega⟩
        rw [hq]; exact ⟨5 * q ^ 2 + 8 * q + 4, by ring⟩
      exact not_isIdoneal_of_dvd_add_sq (a := 2) (d := 5) (by omega) (by omega)
        h5dvd (by nlinarith) hid
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · simpa using isIdoneal_small_witnesses.1
    · simpa using isIdoneal_small_witnesses.2.2.2.1
    · simpa using isIdoneal_small_witnesses.2.2.2.2.2.2.2.1
    · simpa using isIdoneal_small_witnesses.2.2.2.2.2.2.2.2.2.1
    · simpa using isIdoneal_small_witnesses.2.2.2.2.2.2.2.2.2.2.2

/-- Algebraic divisibility lemma: for every odd exponent `k = 2 * r + 1`,
`m + 1 ∣ m ^ (2 * r + 1) + 1`. -/
lemma add_one_dvd_pow_odd_add_one (m r : ℕ) : m + 1 ∣ m ^ (2 * r + 1) + 1 := by
  suffices hZ : ((m + 1 : ℕ) : ℤ) ∣ ((m ^ (2 * r + 1) + 1 : ℕ) : ℤ) by
    exact_mod_cast hZ
  push_cast
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(m : ℤ) ^ 2 * q - (m : ℤ) + 1, ?_⟩
    have hpow : (m : ℤ) ^ (2 * (r + 1) + 1) = (m : ℤ) ^ 2 * (m : ℤ) ^ (2 * r + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hq' : (m : ℤ) ^ (2 * r + 1) = ((m : ℤ) + 1) * q - 1 := by linarith
    rw [hq']
    ring

/-- **Complete Classification of Perfect-Cube Idoneal Numbers**:
`m ^ 3` is an Euler idoneal number IF AND ONLY IF `m ∈ {1, 2}` (i.e., `1` or `8`). -/
theorem isIdoneal_cube_iff (m : ℕ) :
    IsIdoneal (m ^ 3) ↔ m = 1 ∨ m = 2 := by
  constructor
  · intro hid
    by_contra hnot
    have hm3 : 3 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · have := hid.1; simp at this
      · omega
    -- Explicit algebraic triple (1, m, m^2 - m): 1*m + m*(m^2 - m) + 1*(m^2 - m) = m^3
    apply hid.2
    have hm2 : 2 * m < m ^ 2 := by nlinarith
    refine ⟨1, m, m ^ 2 - m, by omega, by omega, by omega, ?_⟩
    have hle : m ≤ m ^ 2 := by nlinarith
    zify [hle]; ring
  · rintro (rfl | rfl)
    · simpa using isIdoneal_small_witnesses.1
    · simpa using isIdoneal_small_witnesses.2.2.2.2.2.2.1

/-- **Complete Classification of ALL Perfect-Power Euler Idoneal Numbers**:
For EVERY base `m ≥ 2` and EVERY exponent `k ≥ 2`, `m ^ k` is an Euler idoneal number
IF AND ONLY IF `m ^ k ∈ {4, 8, 9, 16, 25}` (equivalently `(m, k) ∈ {(2,2), (2,3), (2,4), (3,2), (4,2), (5,2)}`). -/
theorem isIdoneal_perfect_power_iff {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    IsIdoneal (m ^ k) ↔
      m ^ k = 4 ∨ m ^ k = 8 ∨ m ^ k = 9 ∨ m ^ k = 16 ∨ m ^ k = 25 := by
  constructor
  · intro hid
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- Even exponent k = r + r: m^k = (m^r)^2
      have hsq : m ^ k = (m ^ r) ^ 2 := by rw [hr, ← pow_mul]; congr 1; omega
      rw [hsq] at hid ⊢
      have hcases := (isIdoneal_sq_iff (m ^ r)).mp hid
      rcases hcases with h1 | h2 | h3 | h4 | h5
      · exfalso
        have hr1 : 1 ≤ r := by omega
        have : 2 ≤ m ^ r := by
          calc 2 ≤ m := hm
            _ = m ^ 1 := (pow_one m).symm
            _ ≤ m ^ r := Nat.pow_le_pow_right (by omega) hr1
        omega
      · rw [h2]; exact Or.inl (by norm_num)
      · rw [h3]; exact Or.inr (Or.inr (Or.inl (by norm_num)))
      · rw [h4]; exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
      · rw [h5]; exact Or.inr (Or.inr (Or.inr (Or.inr (by norm_num))))
    · -- Odd exponent k = 2*r + 1 ≥ 3: (m + 1) ∣ (m^k + 1) with d = m + 1 ≥ 3
      have hr1 : 1 ≤ r := by omega
      have hdvd : m + 1 ∣ m ^ k + 1 ^ 2 := by
        rw [hr, one_pow]; exact add_one_dvd_pow_odd_add_one m r
      have hle : m ^ k + 1 ^ 2 ≤ (m + 1) ^ 2 :=
        isIdoneal_prime_shift_obstruction hid (a := 1) (d := m + 1) (by omega) (by omega) hdvd
      by_cases hm3 : 3 ≤ m
      · exfalso
        have hk3 : 3 ≤ k := by omega
        have hpow : m ^ 3 ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk3
        nlinarith
      · have hm2 : m = 2 := by omega
        subst hm2
        have hk_lt5 : k < 5 := by
          by_contra hk5
          push Not at hk5
          have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk5
          omega
        have hk3 : k = 3 := by omega
        subst hk3
        exact Or.inr (Or.inl (by norm_num))
  · rintro (h | h | h | h | h) <;> rw [h]
    · exact isIdoneal_small_witnesses.2.2.2.1
    · exact isIdoneal_small_witnesses.2.2.2.2.2.2.1
    · exact isIdoneal_small_witnesses.2.2.2.2.2.2.2.1
    · exact isIdoneal_small_witnesses.2.2.2.2.2.2.2.2.2.1
    · exact isIdoneal_small_witnesses.2.2.2.2.2.2.2.2.2.2.2

/-- **Corollary (All Idoneal Powers of 2)**: `IsIdoneal (2 ^ k) ↔ k ≤ 4`. -/
theorem isIdoneal_pow_two_iff (k : ℕ) :
    IsIdoneal (2 ^ k) ↔ k ≤ 4 := by
  constructor
  · intro hid
    by_cases hk2 : 2 ≤ k
    · have h := (isIdoneal_perfect_power_iff (m := 2) (k := k) (by omega) hk2).mp hid
      by_contra hk5
      push Not at hk5
      have h32 : 32 ≤ 2 ^ k := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk5
      omega
    · omega
  · intro hk4
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · simpa using isIdoneal_small_witnesses.1
    · simpa using isIdoneal_small_witnesses.2.1
    · simpa using isIdoneal_small_witnesses.2.2.2.1
    · simpa using isIdoneal_small_witnesses.2.2.2.2.2.2.1
    · simpa using isIdoneal_small_witnesses.2.2.2.2.2.2.2.2.2.1

/-- **Corollary (All Idoneal Powers of 3)**: `IsIdoneal (3 ^ k) ↔ k ≤ 2`. -/
theorem isIdoneal_pow_three_iff (k : ℕ) :
    IsIdoneal (3 ^ k) ↔ k ≤ 2 := by
  constructor
  · intro hid
    by_cases hk2 : 2 ≤ k
    · have h := (isIdoneal_perfect_power_iff (m := 3) (k := k) (by omega) hk2).mp hid
      by_contra hk3
      push Not at hk3
      have h27 : 27 ≤ 3 ^ k := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk3
      omega
    · omega
  · intro hk2
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simpa using isIdoneal_small_witnesses.1
    · simpa using isIdoneal_small_witnesses.2.2.1
    · simpa using isIdoneal_small_witnesses.2.2.2.2.2.2.2.1

#print axioms not_isIdoneal_iff_shifted_factorization
#print axioms isIdoneal_of_mul_sq
#print axioms not_isIdoneal_of_dvd_add_sq
#print axioms isIdoneal_prime_shift_obstruction
#print axioms idoneal_succ_factorization_structure
#print axioms isIdoneal_mod_three_eq_two_iff
#print axioms isIdoneal_mod_four_eq_three_iff
#print axioms isIdoneal_mod_five_eq_four_iff
#print axioms isIdoneal_mod_six_eq_five_iff
#print axioms isIdoneal_sq_iff
#print axioms isIdoneal_cube_iff
#print axioms isIdoneal_perfect_power_iff
#print axioms isIdoneal_pow_two_iff
#print axioms isIdoneal_pow_three_iff

end Wave10.IdonealNumbersClassification
