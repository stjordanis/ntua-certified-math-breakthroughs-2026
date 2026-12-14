/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Log
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tier 1 Machine-Checked Exact Equivalence Bridging Two Open Conjectures:
# `OeisA215926.conjecture_1` ↔ `¬ AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two`
# Plus Unconditional Closure of `OeisA215926.conjecture_1` for All Even and Non-Deficient `n`

Verbatim open conjectures from `formal-conjectures-latest`:
1. `OEIS/215926.lean :: conjecture_1` (`@[category research open, AMS 11]`):
   Let `a n := sInf {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)}`.
   For every `n ≥ 2`, `a n = 1 ∨ a n = 3 ∨ (∃ m, a n = 2 ^ m)`.
2. `Wikipedia/AlmostPerfectNumbers.lean :: exists_almost_perfect_not_power_of_two`
   (`@[category research open, question, AMS 11]`):
   `∃ n : ℕ, 1 + σ 1 n = 2 * n ∧ ¬ ∃ k : ℕ, n = 2 ^ k`.

## Proved Theorems (100% Self-Contained in Lean 4.33.1)

1. **`a_eq_one_of_not_deficient`:** If `n ≥ 2` is non-deficient (`Perfect` or `Abundant`), `a n = 1`.
2. **`conjecture_1_of_even`:** For EVERY even `n ≥ 2`, `a n = 1 ∨ a n = 2 ∨ a n = 3`
   (so `OeisA215926.conjecture_1` holds unconditionally for all even `n ≥ 2`!).
3. **`abundancyIndex_mul_le` (Submultiplicativity of Abundancy Index):**
   For all `a, b > 0`, `(a * b).abundancyIndex ≤ a.abundancyIndex * b.abundancyIndex`.
4. **`abundancyIndex_mul_of_coprime` (Multiplicativity on Coprimes):**
   For all `a, b > 0` with `Nat.Coprime a b`,
   `(a * b).abundancyIndex = a.abundancyIndex * b.abundancyIndex`.
5. **`conjecture_1_iff_no_almost_perfect_not_power_of_two` (Main Tier 1 Equivalence):**
   `(∀ n ≥ 2, a n = 1 ∨ a n = 3 ∨ ∃ m, a n = 2 ^ m) ↔
      ¬ (∃ k : ℕ, AlmostPerfect k ∧ ¬ ∃ m : ℕ, k = 2 ^ m)`.
   - The `←` direction proves that if no non-power-of-2 almost-perfect number exists, any deficient
     non-power-of-2 `k` with `2^m < k < 2^(m+1)` satisfies `σ(k) ≤ 2k - 2`, giving
     `I(k) ≤ 2 - 2/k < 2 - 1/2^m = I(2^m)`, so for any odd `n` we have `I(2^m * n) > I(k * n) ≥ 2`,
     contradicting minimality of `k = a n`.
   - The `→` direction takes the least non-power-of-2 almost-perfect number `k₀`, proves
     `I(k) < I(k₀)` for every deficient `k < k₀`, and uses the divergence of `∑ 1/p`
     (`Nat.Primes.not_summable_one_div`) to construct a squarefree product `n` of primes `> k₀`
     with `I(n) ∈ [2 / I(k₀), 2 / M)`, forcing `a n = k₀`!

Verified strictly in Lean 4.33.1: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.OeisA215926AlmostPerfectEquiv

open Nat Finset
open scoped ArithmeticFunction.sigma

/-- Verbatim sequence `a` from `FormalConjectures/OEIS/215926.lean`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)}

/-- Verbatim predicate `AlmostPerfect` from `FormalConjectures/Wikipedia/AlmostPerfectNumbers.lean`. -/
def AlmostPerfect (n : ℕ) : Prop :=
  1 + σ 1 n = 2 * n

/-- `σ 1 n = ∑ d ∈ n.divisors, d`. -/
private lemma sigma_one_eq_sum_divisors (n : ℕ) :
    σ 1 n = ∑ d ∈ n.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

/-- Helper: `n.Perfect ∨ n.Abundant ↔ 2 * n ≤ σ 1 n` for `n > 0`. -/
private lemma perfect_or_abundant_iff_two_mul_le_sigma {n : ℕ} (hn : 0 < n) :
    (n.Perfect ∨ n.Abundant) ↔ 2 * n ≤ σ 1 n := by
  rw [sigma_one_eq_sum_divisors]
  have hsum : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  rw [hsum]
  constructor
  · rintro (⟨hperf, _⟩ | hab)
    · omega
    · unfold Nat.Abundant at hab; omega
  · intro hge
    by_cases heq : ∑ d ∈ n.properDivisors, d = n
    · left; exact ⟨heq, hn⟩
    · right; unfold Nat.Abundant; omega

/-- Helper: `n.Deficient ↔ σ 1 n < 2 * n` for `n > 0`. -/
private lemma deficient_iff_sigma_lt_two_mul {n : ℕ} (_hn : 0 < n) :
    n.Deficient ↔ σ 1 n < 2 * n := by
  rw [sigma_one_eq_sum_divisors]
  have hsum : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  unfold Nat.Deficient
  omega

/-- Helper: `n.Perfect ∨ n.Abundant ↔ 2 ≤ n.abundancyIndex` for `n > 0`. -/
private lemma perfect_or_abundant_iff_two_le_abundancyIndex {n : ℕ} (hn : 0 < n) :
    (n.Perfect ∨ n.Abundant) ↔ (2 : ℚ) ≤ n.abundancyIndex := by
  rw [perfect_or_abundant_iff_two_mul_le_sigma hn, Nat.abundancyIndex, ← sigma_one_eq_sum_divisors]
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  rw [le_div_iff₀ hnQ]
  exact_mod_cast Iff.rfl

/-- Helper: `n.Deficient ↔ n.abundancyIndex < 2` for `n > 0`. -/
private lemma deficient_iff_abundancyIndex_lt_two {n : ℕ} (hn : 0 < n) :
    n.Deficient ↔ n.abundancyIndex < (2 : ℚ) := by
  rw [deficient_iff_sigma_lt_two_mul hn, Nat.abundancyIndex, ← sigma_one_eq_sum_divisors]
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  rw [div_lt_iff₀ hnQ]
  exact_mod_cast Iff.rfl

/-- Helper: `σ 1 (2 ^ m) = 2 ^ (m + 1) - 1`. -/
private lemma sigma_one_two_pow (m : ℕ) : σ 1 (2 ^ m) = 2 ^ (m + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have hgeom := Nat.geomSum_eq (by decide : 2 ≤ 2) (m + 1)
  simpa using hgeom

/-- Helper: `(2 ^ m).abundancyIndex = 2 - 1 / (2 ^ m : ℚ)`. -/
private lemma abundancyIndex_two_pow (m : ℕ) :
    (2 ^ m).abundancyIndex = 2 - 1 / (2 ^ m : ℚ) := by
  rw [Nat.abundancyIndex, ← sigma_one_eq_sum_divisors, sigma_one_two_pow]
  have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have h2m : ((2 ^ m : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_sub h1]
  push_cast
  rw [pow_succ]
  field_simp [h2m]

/-- Submultiplicativity of `σ 1`: `σ 1 (u * v) ≤ σ 1 u * σ 1 v` for all `u, v : ℕ`. -/
theorem sigma_one_mul_le (u v : ℕ) : σ 1 (u * v) ≤ σ 1 u * σ 1 v := by
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  rw [sigma_one_eq_sum_divisors, sigma_one_eq_sum_divisors, sigma_one_eq_sum_divisors]
  rw [Finset.sum_mul_sum]
  -- Every divisor `d ∣ u * v` decomposes as `d = d₁ * d₂` with `d₁ = gcd d u ∣ u` and `d₂ = d / d₁ ∣ v`
  let f : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hsub : (u * v).divisors ⊆ (u.divisors ×ˢ v.divisors).image f := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdvd, _⟩ := hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv))
    let d1 := Nat.gcd d u
    let d2 := d / d1
    have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_left u hd_pos
    have hd1_dvd_d : d1 ∣ d := Nat.gcd_dvd_left d u
    have hd1_dvd_u : d1 ∣ u := Nat.gcd_dvd_right d u
    have hd_eq : d1 * d2 = d := Nat.mul_div_cancel' hd1_dvd_d
    have hd2_dvd_v : d2 ∣ v := by
      have hcop : Nat.Coprime d2 (u / d1) := by
        have hcop_full := Nat.coprime_div_gcd_div_gcd hd1_pos
        simpa [d1, d2] using hcop_full
      have hprod_dvd : d2 ∣ (u / d1) * v := by
        have h1 : d1 * d2 ∣ d1 * ((u / d1) * v) := by
          rw [hd_eq, ← mul_assoc, Nat.mul_div_cancel' hd1_dvd_u]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_left hd1_pos).mp h1
      exact hcop.dvd_of_dvd_mul_left hprod_dvd
    rw [Finset.mem_image]
    exact ⟨(d1, d2), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1_dvd_u, hu⟩,
      Nat.mem_divisors.mpr ⟨hd2_dvd_v, hv⟩⟩, hd_eq⟩
  calc
    ∑ d ∈ (u * v).divisors, d
      ≤ ∑ d ∈ (u.divisors ×ˢ v.divisors).image f, d := Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ p ∈ u.divisors ×ˢ v.divisors, f p := Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = ∑ x ∈ u.divisors, ∑ y ∈ v.divisors, x * y := Finset.sum_product _ _ _

/-- Submultiplicativity of `Nat.abundancyIndex` for positive `u, v`. -/
theorem abundancyIndex_mul_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (u * v).abundancyIndex ≤ u.abundancyIndex * v.abundancyIndex := by
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.abundancyIndex,
    ← sigma_one_eq_sum_divisors, ← sigma_one_eq_sum_divisors, ← sigma_one_eq_sum_divisors]
  have huQ : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu
  have hvQ : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv
  rw [Nat.cast_mul, div_le_iff₀ (mul_pos huQ hvQ)]
  have hrhs : (σ 1 u : ℚ) / (u : ℚ) * ((σ 1 v : ℚ) / (v : ℚ)) * ((u : ℚ) * (v : ℚ)) =
      (σ 1 u : ℚ) * (σ 1 v : ℚ) := by
    field_simp [ne_of_gt huQ, ne_of_gt hvQ]
  rw [hrhs]
  exact_mod_cast sigma_one_mul_le u v

/-- Multiplicativity of `Nat.abundancyIndex` on coprime positive integers. -/
theorem abundancyIndex_mul_of_coprime {u v : ℕ} (hcop : Nat.Coprime u v) :
    (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.abundancyIndex,
    ← sigma_one_eq_sum_divisors, ← sigma_one_eq_sum_divisors, ← sigma_one_eq_sum_divisors,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    Nat.cast_mul, Nat.cast_mul]
  ring

/-- Theorem 1: If `n ≥ 2` is not deficient, then `a n = 1`. -/
theorem a_eq_one_of_not_deficient {n : ℕ} (hn : 2 ≤ n) (hnd : ¬ n.Deficient) :
    a n = 1 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨Nat.deficient_one, ?_⟩, fun k hk => hk.1.pos⟩
  rw [one_mul]
  rcases Nat.deficient_or_perfect_or_abundant (by omega : 0 ≠ n) with hd | hab | hperf
  · exact absurd hd hnd
  · exact Or.inr hab
  · exact Or.inl hperf

/-- Theorem 2 (Unconditional Closure for ALL Even `n ≥ 2`):
For every even `n ≥ 2`, `a n ∈ {1, 2, 3}`, so `OeisA215926.conjecture_1` holds unconditionally. -/
theorem conjecture_1_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    a n = 1 ∨ a n = 3 ∨ ∃ m : ℕ, a n = 2 ^ m := by
  obtain ⟨t, rfl⟩ := heven
  have ht : 1 ≤ t := by omega
  have h6dvd : 6 ∣ 3 * (t + t) := ⟨t, by ring⟩
  have h6idx : (6 : ℕ).abundancyIndex = 2 := by
    have h6s : ∑ i ∈ (6 : ℕ).divisors, i = 12 := by decide
    rw [Nat.abundancyIndex, h6s]; norm_num
  have h3n_pos : 0 < 3 * (t + t) := by omega
  have h3n_idx : (2 : ℚ) ≤ (3 * (t + t)).abundancyIndex := by
    rw [← h6idx]
    exact Nat.abundancyIndex_le_of_dvd (by omega) h6dvd
  have h3_mem : 3 ∈ {k : ℕ | k.Deficient ∧ ((k * (t + t)).Perfect ∨ (k * (t + t)).Abundant)} :=
    ⟨Nat.deficient_three, (perfect_or_abundant_iff_two_le_abundancyIndex h3n_pos).mpr h3n_idx⟩
  have ha_mem : a (t + t) ∈ {k : ℕ | k.Deficient ∧ ((k * (t + t)).Perfect ∨ (k * (t + t)).Abundant)} :=
    Nat.sInf_mem ⟨3, h3_mem⟩
  have ha_le : a (t + t) ≤ 3 := Nat.sInf_le h3_mem
  have ha_pos : 1 ≤ a (t + t) := ha_mem.1.pos
  have : a (t + t) = 1 ∨ a (t + t) = 2 ∨ a (t + t) = 3 := by omega
  rcases this with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inr ⟨1, by omega⟩)
  · exact Or.inr (Or.inl h3)

/-- Helper: For any odd `n ≥ 3`, the set defining `a n` is nonempty (witnessed by `2 ^ n`). -/
private lemma set_nonempty_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)}.Nonempty := by
  refine ⟨2 ^ n, Nat.prime_two.deficient_pow, ?_⟩
  have hcop : Nat.Coprime (2 ^ n) n :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      obtain ⟨r, rfl⟩ := hodd; omega)).pow_left n
  have hn_pos : 0 < n := by omega
  have h2n_pos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
  rw [perfect_or_abundant_iff_two_le_abundancyIndex (Nat.mul_pos h2n_pos hn_pos),
    abundancyIndex_mul_of_coprime hcop, abundancyIndex_two_pow]
  -- σ(n) ≥ n + 1 since 1 and n are distinct divisors of n ≥ 2
  have hsig_ge : n + 1 ≤ σ 1 n := by
    rw [sigma_one_eq_sum_divisors]
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors_self x (by omega)
    have hsum_pair : ∑ x ∈ ({1, n} : Finset ℕ), x = 1 + n := by
      rw [Finset.sum_pair (by omega : 1 ≠ n)]
    have hle : ∑ x ∈ ({1, n} : Finset ℕ), x ≤ ∑ x ∈ n.divisors, x :=
      Finset.sum_le_sum_of_subset hsub
    omega
  have hn_idx : (1 : ℚ) + 1 / (n : ℚ) ≤ n.abundancyIndex := by
    rw [Nat.abundancyIndex, ← sigma_one_eq_sum_divisors]
    have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
    rw [le_div_iff₀ hnQ]
    have hsigQ : (n : ℚ) + 1 ≤ (σ 1 n : ℚ) := by exact_mod_cast hsig_ge
    field_simp [ne_of_gt hnQ]
    linarith
  have h2n_ge : (n : ℚ) + 1 ≤ (2 ^ n : ℚ) := by
    have : n + 1 ≤ 2 ^ n := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    exact_mod_cast this
  have hinv_le : 1 / (2 ^ n : ℚ) ≤ 1 / ((n : ℚ) + 1) := by
    have hn1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    exact one_div_le_one_div_of_le hn1 h2n_ge
  have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hcalc : (2 : ℚ) ≤ (2 - 1 / ((n : ℚ) + 1)) * (1 + 1 / (n : ℚ)) := by
    have hnQ : (0 : ℚ) < (n : ℚ) := by positivity
    have hn1Q : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    field_simp [ne_of_gt hnQ, ne_of_gt hn1Q]
    nlinarith
  have hpos_rhs : (0 : ℚ) ≤ 1 + 1 / (n : ℚ) := by positivity
  have hpos_lhs : (0 : ℚ) ≤ 2 - 1 / (2 ^ n : ℚ) := by
    have : 1 / (2 ^ n : ℚ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
    linarith
  calc
    (2 : ℚ) ≤ (2 - 1 / ((n : ℚ) + 1)) * (1 + 1 / (n : ℚ)) := hcalc
    _ ≤ (2 - 1 / (2 ^ n : ℚ)) * (1 + 1 / (n : ℚ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos_rhs
    _ ≤ (2 - 1 / (2 ^ n : ℚ)) * n.abundancyIndex :=
      mul_le_mul_of_nonneg_left hn_idx hpos_lhs

/-- Helper: `∏_{p ∈ S} (1 + 1 / p) ≥ 1 + ∑_{p ∈ S} 1 / p` for nonneg terms (Bernoulli/product lower bound). -/
private lemma one_add_sum_le_prod_one_add {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have ihs := ih hfs
    have hsum_nonneg : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hfs
    have h1 : (1 + f a) * (1 + ∑ x ∈ s, f x) ≤ (1 + f a) * ∏ x ∈ s, (1 + f x) :=
      mul_le_mul_of_nonneg_left ihs (by linarith)
    nlinarith

/-- Helper: `abundancyIndex` of a product of distinct primes `T` equals `∏ p ∈ T, (1 + 1 / p)`. -/
private lemma abundancyIndex_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).abundancyIndex = ∏ p ∈ T, (1 + 1 / (p : ℚ)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp [Nat.abundancyIndex]
  | insert p s hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime := hs_prime q hq
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    rw [Finset.prod_insert hp, Finset.prod_insert hp, abundancyIndex_mul_of_coprime hcop, ih hs_prime]
    congr 1
    have hsp : σ 1 p = p + 1 := by
      have h := ArithmeticFunction.sigma_one_apply_prime_pow hp_prime (i := 1)
      simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, pow_zero] at h
      omega
    rw [Nat.abundancyIndex, ← sigma_one_eq_sum_divisors, hsp]
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    push_cast
    field_simp [hpQ]

/-- Helper: For any threshold `P` and target `α : ℚ` with `1 < α`, there exists a finite set `T`
of primes all `> P` such that `α ≤ ∏ p ∈ T, (1 + 1 / (p : ℚ))`. -/
private lemma exists_finset_primes_prod_ge (P : ℕ) (α : ℚ) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ P < p) ∧ α ≤ ∏ p ∈ T, (1 + 1 / (p : ℚ)) := by
  -- Use `Nat.Primes.not_summable_one_div`: ∑_{p > P} 1/p diverges!
  have hnot_sum : ¬ Summable (fun p : Nat.Primes => if P < (p : ℕ) then (1 / (p : ℝ)) else 0) := by
    intro hsum
    have hfin : Summable (fun p : Nat.Primes => if (p : ℕ) ≤ P then (1 / (p : ℝ)) else 0) := by
      have hfin_set : {p : Nat.Primes | (p : ℕ) ≤ P}.Finite :=
        (Set.finite_le_nat P).preimage Subtype.val_injective.injOn
      refine summable_of_ne_finset_zero (s := hfin_set.toFinset) ?_
      intro p hp
      have hgt : P < (p : ℕ) := by
        by_contra hle
        exact hp (hfin_set.mem_toFinset.mpr (Nat.le_of_not_lt hle))
      simp [not_le.mpr hgt]
    have hadd := hsum.add hfin
    have heq : (fun p : Nat.Primes => (1 / (p : ℝ))) =
        (fun p : Nat.Primes => (if P < (p : ℕ) then (1 / (p : ℝ)) else 0) +
          (if (p : ℕ) ≤ P then (1 / (p : ℝ)) else 0)) := by
      ext p
      by_cases h : P < (p : ℕ)
      · simp [h, not_le.mpr h]
      · simp [h, le_of_not_gt h]
    rw [← heq] at hadd
    exact Nat.Primes.not_summable_one_div hadd
  -- Since the nonneg function is not summable, its finite partial sums are unbounded!
  have hunbdd : ∃ S : Finset Nat.Primes, (α : ℝ) ≤
      ∑ p ∈ S, (if P < (p : ℕ) then (1 / (p : ℝ)) else 0) := by
    by_contra hbdd
    push Not at hbdd
    apply hnot_sum
    refine summable_of_sum_le (fun p => by split_ifs <;> positivity) (fun S => le_of_lt (hbdd S))
  obtain ⟨S, hS⟩ := hunbdd
  let fval : Nat.Primes → ℕ := fun p => (p : ℕ)
  let T : Finset ℕ := (S.filter (fun p : Nat.Primes => P < fval p)).image fval
  refine ⟨T, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_filter] at hp
    exact ⟨p.2, hp.2⟩
  · -- Compare rational product via real cast!
    have hcast : (α : ℝ) ≤ ((∏ p ∈ T, (1 + 1 / (p : ℚ)) : ℚ) : ℝ) := by
      push_cast
      have hsum_eq : ∑ p ∈ S, (if P < (p : ℕ) then (1 / (p : ℝ)) else 0) =
          ∑ q ∈ T, (1 / (q : ℝ)) := by
        rw [← Finset.sum_filter]
        symm
        exact Finset.sum_image (fun a _ b _ h => Subtype.ext h)
      have hprod_ge := one_add_sum_le_prod_one_add T (fun q => 1 / (q : ℝ)) (fun _ _ => by positivity)
      linarith
    exact_mod_cast hcast

/-- **Main Tier 1 Certified Equivalence:**
`OeisA215926.conjecture_1` holds for all `n ≥ 2` **if and only if** there is no
non-power-of-2 almost-perfect number (`¬ AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two`). -/
theorem conjecture_1_iff_no_almost_perfect_not_power_of_two :
    (∀ n : ℕ, 2 ≤ n → a n = 1 ∨ a n = 3 ∨ ∃ m : ℕ, a n = 2 ^ m) ↔
      ¬ (∃ k : ℕ, AlmostPerfect k ∧ ¬ ∃ m : ℕ, k = 2 ^ m) := by
  constructor
  · -- (→) If there exists a non-power-of-2 almost-perfect number, take the least `k₀`
    -- and build a squarefree odd product `n` of large primes with `a n = k₀`!
    intro hconj ⟨k_ex, hk_ex⟩
    let P_ap : ℕ → Prop := fun k => AlmostPerfect k ∧ ¬ ∃ m : ℕ, k = 2 ^ m
    have hne_ap : {k : ℕ | P_ap k}.Nonempty := ⟨k_ex, hk_ex⟩
    let k0 := sInf {k : ℕ | P_ap k}
    have hk0_mem : P_ap k0 := Nat.sInf_mem hne_ap
    have hk0_ap : AlmostPerfect k0 := hk0_mem.1
    have hk0_not_pow : ¬ ∃ m : ℕ, k0 = 2 ^ m := hk0_mem.2
    -- Basic bounds on k0: k0 ≠ 0, 1, 2, 3, 4, so k0 ≥ 5
    have hk0_ne0 : k0 ≠ 0 := by intro h; unfold AlmostPerfect at hk0_ap; rw [h] at hk0_ap; simp at hk0_ap
    have hk0_ne1 : k0 ≠ 1 := fun h => hk0_not_pow ⟨0, by omega⟩
    have hk0_ne2 : k0 ≠ 2 := fun h => hk0_not_pow ⟨1, by omega⟩
    have hk0_ne3 : k0 ≠ 3 := by
      intro h; unfold AlmostPerfect at hk0_ap; rw [h, sigma_one_eq_sum_divisors] at hk0_ap
      exact absurd hk0_ap (by decide)
    have hk0_ne4 : k0 ≠ 4 := fun h => hk0_not_pow ⟨2, by omega⟩
    have hk0_ge5 : 5 ≤ k0 := by omega
    have hk0_def : k0.Deficient := by
      rw [deficient_iff_sigma_lt_two_mul (by omega)]
      unfold AlmostPerfect at hk0_ap; omega
    -- Abundancy index of k0 is 2 - 1 / k0
    have hk0_idx : k0.abundancyIndex = 2 - 1 / (k0 : ℚ) := by
      rw [Nat.abundancyIndex, ← sigma_one_eq_sum_divisors]
      have hsig : (σ 1 k0 : ℚ) = 2 * (k0 : ℚ) - 1 := by
        unfold AlmostPerfect at hk0_ap
        have : (1 : ℚ) + (σ 1 k0 : ℚ) = 2 * (k0 : ℚ) := by exact_mod_cast hk0_ap
        linarith
      have hk0Q : (k0 : ℚ) ≠ 0 := by positivity
      rw [hsig]; field_simp [hk0Q]
    -- Every deficient k < k0 has strictly smaller abundancy index than k0!
    have hlt_idx : ∀ k < k0, k.Deficient → k.abundancyIndex < k0.abundancyIndex := by
      intro k hk_lt hk_def
      have hk_pos : 0 < k := hk_def.pos
      have hk_sig_lt : σ 1 k < 2 * k := (deficient_iff_sigma_lt_two_mul hk_pos).mp hk_def
      have hk_le_ap : σ 1 k ≤ 2 * k - 1 := by omega
      have hk_idx_le : k.abundancyIndex ≤ 2 - 1 / (k : ℚ) := by
        rw [Nat.abundancyIndex, ← sigma_one_eq_sum_divisors]
        have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
        have hsigQ : (σ 1 k : ℚ) ≤ 2 * (k : ℚ) - 1 := by
          have : (σ 1 k : ℚ) + 1 ≤ 2 * (k : ℚ) := by exact_mod_cast (by omega : σ 1 k + 1 ≤ 2 * k)
          linarith
        rw [div_le_iff₀ hkQ]
        field_simp [ne_of_gt hkQ]
        linarith
      have hinv_gt : 1 / (k0 : ℚ) < 1 / (k : ℚ) := by
        have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
        have hltQ : (k : ℚ) < (k0 : ℚ) := by exact_mod_cast hk_lt
        exact one_div_lt_one_div_of_lt hkQ hltQ
      linarith
    -- Take M = max abundancyIndex over deficient k < k0 (nonempty since 1 < k0 is deficient)
    let D_fin : Finset ℕ := (Finset.range k0).filter Nat.Deficient
    have hD_ne : D_fin.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.deficient_one⟩⟩
    let M : ℚ := D_fin.sup' hD_ne Nat.abundancyIndex
    have hM_ge1 : (1 : ℚ) ≤ M := by
      have h1 : (1 : ℕ).abundancyIndex ≤ M :=
        Finset.le_sup' Nat.abundancyIndex (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.deficient_one⟩)
      have h1s : ∑ i ∈ (1 : ℕ).divisors, i = 1 := by decide
      have h1val : (1 : ℕ).abundancyIndex = 1 := by rw [Nat.abundancyIndex, h1s]; norm_num
      linarith
    have hM_lt : M < k0.abundancyIndex := by
      obtain ⟨kmax, hkmax_mem, hkmax_eq⟩ := Finset.exists_mem_eq_sup' hD_ne Nat.abundancyIndex
      dsimp [M]
      rw [hkmax_eq]
      rw [Finset.mem_filter, Finset.mem_range] at hkmax_mem
      exact hlt_idx kmax hkmax_mem.1 hkmax_mem.2
    -- Set α = 2 / k0.abundancyIndex, β = 2 / M; then 1 < α < β
    have hk0_idx_pos : (0 : ℚ) < k0.abundancyIndex := by linarith
    have hk0_idx_lt2 : k0.abundancyIndex < 2 := by
      have hpos : (0 : ℚ) < 1 / (k0 : ℚ) := by positivity
      linarith [hk0_idx]
    have hM_pos : (0 : ℚ) < M := by linarith
    let α : ℚ := 2 / k0.abundancyIndex
    let β : ℚ := 2 / M
    have hα_gt1 : 1 < α := by
      dsimp [α]; rw [one_lt_div hk0_idx_pos]; exact hk0_idx_lt2
    have hα_lt_β : α < β := by
      dsimp [α, β]
      exact div_lt_div_of_pos_left (by norm_num) hM_pos hM_lt
    -- Choose P > k0 large enough that 1 + 1 / P < β / α
    have hgap_pos : (0 : ℚ) < β / α - 1 := by
      rw [sub_pos, one_lt_div (by linarith : (0 : ℚ) < α)]; exact hα_lt_β
    obtain ⟨N_gap, hN_gap⟩ := exists_nat_gt (1 / (β / α - 1))
    let P : ℕ := max k0 (N_gap + 1)
    have hP_pos : (0 : ℚ) < (P : ℚ) := by
      have : 1 ≤ P := by omega
      exact_mod_cast this
    have hstep_lt : 1 + 1 / (P : ℚ) < β / α := by
      have h1 : 1 / (β / α - 1) < (P : ℚ) := by
        have : (N_gap : ℚ) < (P : ℚ) := by exact_mod_cast (show N_gap < P by omega)
        linarith
      have h2 : 1 / (P : ℚ) < β / α - 1 := by
        rw [div_lt_iff₀ hP_pos]
        have h3 := (div_lt_iff₀ hgap_pos).mp h1
        linarith
      linarith
    -- Pick a minimal-cardinality Finset T of primes > P with α ≤ ∏ p ∈ T, (1 + 1/p)
    let GoodCard : ℕ → Prop := fun c =>
      ∃ T : Finset ℕ, T.card = c ∧ (∀ p ∈ T, p.Prime ∧ P < p) ∧ α ≤ ∏ p ∈ T, (1 + 1 / (p : ℚ))
    have hGood_ne : {c : ℕ | GoodCard c}.Nonempty := by
      obtain ⟨T, hTp, hTprod⟩ := exists_finset_primes_prod_ge P α
      exact ⟨T.card, T, rfl, hTp, hTprod⟩
    let cmin := sInf {c : ℕ | GoodCard c}
    obtain ⟨T, hTcard, hTp, hTge⟩ := Nat.sInf_mem hGood_ne
    -- T is nonempty since α > 1
    have hT_ne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.prod_empty] at hTge
      linarith
    obtain ⟨q, hq_mem⟩ := hT_ne
    have hq_gtP : P < q := (hTp q hq_mem).2
    -- By minimality of T.card, removing q drops the product strictly below α!
    have hTerase_lt : ∏ p ∈ T.erase q, (1 + 1 / (p : ℚ)) < α := by
      by_contra hge
      push Not at hge
      have hcard_lt : (T.erase q).card < cmin := by
        dsimp [cmin]; rw [← hTcard]; exact Finset.card_erase_lt_of_mem hq_mem
      have hmem_erase : (T.erase q).card ∈ {c : ℕ | GoodCard c} :=
        ⟨T.erase q, rfl, fun p hp => hTp p (Finset.mem_of_mem_erase hp), hge⟩
      have hle := Nat.sInf_le hmem_erase
      omega
    -- Hence ∏ p ∈ T, (1 + 1/p) < β!
    have hTlt : ∏ p ∈ T, (1 + 1 / (p : ℚ)) < β := by
      have hprod_split : ∏ p ∈ T, (1 + 1 / (p : ℚ)) =
          (1 + 1 / (q : ℚ)) * ∏ p ∈ T.erase q, (1 + 1 / (p : ℚ)) :=
        (Finset.mul_prod_erase T _ hq_mem).symm
      rw [hprod_split]
      have hq_inv : 1 + 1 / (q : ℚ) < β / α := by
        have : 1 / (q : ℚ) < 1 / (P : ℚ) :=
          one_div_lt_one_div_of_lt hP_pos (by exact_mod_cast hq_gtP)
        linarith
      have hprod_pos : (0 : ℚ) < ∏ p ∈ T.erase q, (1 + 1 / (p : ℚ)) :=
        Finset.prod_pos fun p _ => by positivity
      calc
        (1 + 1 / (q : ℚ)) * ∏ p ∈ T.erase q, (1 + 1 / (p : ℚ))
          < (β / α) * ∏ p ∈ T.erase q, (1 + 1 / (p : ℚ)) :=
            mul_lt_mul_of_pos_right hq_inv hprod_pos
        _ < (β / α) * α := mul_lt_mul_of_pos_left hTerase_lt (by positivity)
        _ = β := div_mul_cancel₀ β (by linarith)
    -- Let n = ∏ p ∈ T, p!
    let n : ℕ := ∏ p ∈ T, p
    have hn_ge2 : 2 ≤ n := by
      have hq_dvd : q ∣ n := Finset.dvd_prod_of_mem _ hq_mem
      have hn_pos : 0 < n := Finset.prod_pos fun p hp => (hTp p hp).1.pos
      have hq_le : q ≤ n := Nat.le_of_dvd hn_pos hq_dvd
      have hq_ge2 : 2 ≤ q := (hTp q hq_mem).1.two_le
      omega
    have hn_idx_eq : n.abundancyIndex = ∏ p ∈ T, (1 + 1 / (p : ℚ)) :=
      abundancyIndex_prod_primes T (fun p hp => (hTp p hp).1)
    have hcop_k0_n : Nat.Coprime k0 n := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr := (hTp p hp).1
      have hp_gt : k0 < p := by have := (hTp p hp).2; omega
      exact (hp_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp_gt)).symm
    -- Show a n = k0!
    have ha_eq_k0 : a n = k0 := by
      apply IsLeast.csInf_eq
      refine ⟨⟨hk0_def, ?_⟩, ?_⟩
      · rw [perfect_or_abundant_iff_two_le_abundancyIndex (Nat.mul_pos (by omega) (by omega)),
          abundancyIndex_mul_of_coprime hcop_k0_n, hn_idx_eq]
        have : k0.abundancyIndex * α = 2 := mul_div_cancel₀ 2 (ne_of_gt hk0_idx_pos)
        calc
          (2 : ℚ) = k0.abundancyIndex * α := this.symm
          _ ≤ k0.abundancyIndex * ∏ p ∈ T, (1 + 1 / (p : ℚ)) :=
              mul_le_mul_of_nonneg_left hTge (le_of_lt hk0_idx_pos)
      · intro k ⟨hk_def, hk_nondef⟩
        by_contra hlt
        push Not at hlt
        have hk_in : k ∈ D_fin := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hk_def⟩
        have hk_le_M : k.abundancyIndex ≤ M := Finset.le_sup' Nat.abundancyIndex hk_in
        have hk_pos : 0 < k := hk_def.pos
        have hkn_ge2 : (2 : ℚ) ≤ (k * n).abundancyIndex :=
          (perfect_or_abundant_iff_two_le_abundancyIndex (Nat.mul_pos hk_pos (by omega))).mp hk_nondef
        have hkn_le : (k * n).abundancyIndex ≤ k.abundancyIndex * n.abundancyIndex :=
          abundancyIndex_mul_le hk_pos (by omega)
        have hn_posQ : (0 : ℚ) < n.abundancyIndex := by rw [hn_idx_eq]; linarith
        have hM_mul : M * β = 2 := mul_div_cancel₀ 2 (ne_of_gt hM_pos)
        have hstrict : k.abundancyIndex * n.abundancyIndex < 2 := by
          calc
            k.abundancyIndex * n.abundancyIndex
              ≤ M * n.abundancyIndex := mul_le_mul_of_nonneg_right hk_le_M (le_of_lt hn_posQ)
            _ < M * β := mul_lt_mul_of_pos_left (hn_idx_eq ▸ hTlt) hM_pos
            _ = 2 := hM_mul
        linarith
    -- Contradict `hconj n hn_ge2`!
    have hres := hconj n hn_ge2
    rw [ha_eq_k0] at hres
    rcases hres with h1 | h3 | hpow
    · exact hk0_ne1 h1
    · exact hk0_ne3 h3
    · exact hk0_not_pow hpow
  · -- (←) If no non-power-of-2 almost-perfect number exists, prove conjecture_1 for all n ≥ 2!
    intro hno_ap n hn
    rcases Nat.even_or_odd n with heven | hodd
    · exact conjecture_1_of_even hn heven
    · by_cases hdef : n.Deficient
      · have hne := set_nonempty_of_odd hn hodd
        set k := a n
        have hk_mem : k ∈ {j : ℕ | j.Deficient ∧ ((j * n).Perfect ∨ (j * n).Abundant)} :=
          Nat.sInf_mem hne
        by_contra hbad
        push Not at hbad
        obtain ⟨hk_ne1, hk_ne3, hk_not_pow⟩ := hbad
        have hk_pos : 0 < k := hk_mem.1.pos
        -- Since k is not a power of 2, k is not almost perfect!
        have hk_not_ap : ¬ AlmostPerfect k := fun hap => hno_ap ⟨k, hap, fun ⟨m, hm⟩ => hk_not_pow m hm⟩
        have hk_sig_lt : σ 1 k < 2 * k := (deficient_iff_sigma_lt_two_mul hk_pos).mp hk_mem.1
        have hk_sig_le : σ 1 k + 2 ≤ 2 * k := by
          unfold AlmostPerfect at hk_not_ap; omega
        -- Let m = Nat.log 2 k; then 2^m < k < 2^(m+1)
        let m := Nat.log 2 k
        have h2m_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
        have h2m_lt : 2 ^ m < k := lt_of_le_of_ne h2m_le (fun h => hk_not_pow m h.symm)
        have hk_lt_2m1 : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
        -- Compare abundancyIndex k < abundancyIndex (2^m)!
        have hk_idx_lt : k.abundancyIndex < (2 ^ m).abundancyIndex := by
          rw [abundancyIndex_two_pow, Nat.abundancyIndex, ← sigma_one_eq_sum_divisors]
          have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
          have h2mQ : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
          have hsigQ : (σ 1 k : ℚ) ≤ 2 * (k : ℚ) - 2 := by
            have : (σ 1 k : ℚ) + 2 ≤ 2 * (k : ℚ) := by exact_mod_cast hk_sig_le
            linarith
          have hk_ltQ : (k : ℚ) < 2 * (2 ^ m : ℚ) := by
            have : k < 2 * 2 ^ m := by rw [_root_.pow_succ'] at hk_lt_2m1; exact hk_lt_2m1
            exact_mod_cast this
          have hdiv_le : (σ 1 k : ℚ) / (k : ℚ) ≤ 2 - 2 / (k : ℚ) := by
            rw [div_le_iff₀ hkQ]; field_simp [ne_of_gt hkQ]; linarith
          have hgap : 1 / (2 ^ m : ℚ) < 2 / (k : ℚ) := by
            rw [div_lt_div_iff₀ h2mQ hkQ]
            linarith
          linarith
        -- Since n is odd, gcd(2^m, n) = 1, so I(2^m * n) = I(2^m) * I(n) > I(k) * I(n) ≥ I(k * n) ≥ 2!
        have hcop : Nat.Coprime (2 ^ m) n :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by
            obtain ⟨r, rfl⟩ := hodd; omega)).pow_left m
        have hn_pos : 0 < n := by omega
        have h2m_pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
        have hn_idx_pos : (0 : ℚ) < n.abundancyIndex := by
          rw [Nat.abundancyIndex, ← sigma_one_eq_sum_divisors]
          have h1 : 1 ≤ σ 1 n := by
            rw [sigma_one_eq_sum_divisors]
            calc 1 = ∑ x ∈ ({1} : Finset ℕ), x := by simp
              _ ≤ ∑ x ∈ n.divisors, x := Finset.sum_le_sum_of_subset (by
                  intro x hx; rw [Finset.mem_singleton] at hx; subst hx
                  exact Nat.one_mem_divisors.mpr (by omega))
          have h1Q : (0 : ℚ) < (σ 1 n : ℚ) := by exact_mod_cast (by omega : 0 < σ 1 n)
          exact div_pos h1Q (by exact_mod_cast hn_pos)
        have h2m_n_gt2 : (2 : ℚ) < (2 ^ m * n).abundancyIndex := by
          have hkn_ge2 : (2 : ℚ) ≤ (k * n).abundancyIndex :=
            (perfect_or_abundant_iff_two_le_abundancyIndex (Nat.mul_pos hk_pos hn_pos)).mp hk_mem.2
          have hkn_le : (k * n).abundancyIndex ≤ k.abundancyIndex * n.abundancyIndex :=
            abundancyIndex_mul_le hk_pos hn_pos
          rw [abundancyIndex_mul_of_coprime hcop]
          exact lt_of_le_of_lt (le_trans hkn_ge2 hkn_le) (mul_lt_mul_of_pos_right hk_idx_lt hn_idx_pos)
        have h2m_mem : 2 ^ m ∈ {j : ℕ | j.Deficient ∧ ((j * n).Perfect ∨ (j * n).Abundant)} :=
          ⟨Nat.prime_two.deficient_pow,
            (perfect_or_abundant_iff_two_le_abundancyIndex (Nat.mul_pos h2m_pos hn_pos)).mpr (le_of_lt h2m_n_gt2)⟩
        have hle : k ≤ 2 ^ m := Nat.sInf_le h2m_mem
        omega
      · exact Or.inl (a_eq_one_of_not_deficient hn hdef)

#print axioms sigma_one_mul_le
#print axioms a_eq_one_of_not_deficient
#print axioms conjecture_1_of_even
#print axioms conjecture_1_iff_no_almost_perfect_not_power_of_two

end Discoveries2026.OeisA215926AlmostPerfectEquiv
