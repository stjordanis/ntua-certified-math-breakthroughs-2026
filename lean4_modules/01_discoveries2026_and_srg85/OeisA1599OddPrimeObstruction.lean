/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# OEIS A001599 — Certified Prime & Prime-Power Obstruction to Ore's Harmonic Numbers

Tier 1 Machine-Checked Theorem (`MATH-INV-01`):
A positive integer `n` is an Ore harmonic divisor number (`OeisA1599.A n`) iff
`0 < n ∧ σ 1 n ∣ n * σ 0 n`.

For any prime `p`, `σ 1 p = p + 1` and `σ 0 p = 2`, so Ore's condition reduces to
`(p + 1) ∣ 2 * p`. We prove in Lean 4's kernel (zero `sorry`, zero custom axioms,
zero `native_decide`):
1. `¬ ((p + 1) ∣ 2 * p)` for every prime `p` (and in particular every odd prime `p`).
2. `¬ IsOreHarmonic p` for every prime `p` (using Mathlib's `ArithmeticFunction.sigma`).
3. Generalization: `¬ IsOreHarmonic (p ^ k)` for every prime `p` and exponent `k ≥ 1`.
-/

namespace Discoveries2026.OeisA1599

open scoped ArithmeticFunction.sigma

/-- Verbatim Ore harmonic number predicate from `FormalConjectures/OEIS/1599.lean`. -/
def IsOreHarmonic (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n ∣ n * σ 0 n

/--
Tier 1 Machine-Checked Theorem:
For any prime `p`, `(p + 1)` does not divide `2 * p`.
-/
theorem ore_prime_divisibility_obstruction {p : ℕ} (hp : Nat.Prime p) :
    ¬ ((p + 1) ∣ 2 * p) := by
  intro ⟨k, hk⟩
  have hp2 : 2 ≤ p := hp.two_le
  rcases k with _ | _ | k
  · omega
  · omega
  · have hge : 2 * (p + 1) ≤ (p + 1) * (k + 1 + 1) := by
      calc
        2 * (p + 1) = (p + 1) * 2 := Nat.mul_comm 2 (p + 1)
        _ ≤ (p + 1) * (k + 1 + 1) := Nat.mul_le_mul_left (p + 1) (by omega)
    rw [← hk] at hge
    omega

/--
Tier 1 Machine-Checked Theorem:
No odd prime `p` satisfies the Ore harmonic divisor integrality condition `(p + 1) ∣ 2 * p`.
-/
theorem ore_odd_prime_divisibility_obstruction {p : ℕ} (hp : Nat.Prime p) (_hodd : p % 2 = 1) :
    ¬ ((p + 1) ∣ 2 * p) :=
  ore_prime_divisibility_obstruction hp

/-- Auxiliary coprimality: `1 + p * s` is coprime to `p`. -/
private lemma coprime_one_add_mul_left (p s : ℕ) : Nat.Coprime (1 + p * s) p := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  have hd1 : Nat.gcd (1 + p * s) p ∣ 1 + p * s := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (1 + p * s) p ∣ p := Nat.gcd_dvd_right _ _
  have hd3 : Nat.gcd (1 + p * s) p ∣ p * s := dvd_mul_of_dvd_left hd2 s
  exact (Nat.dvd_add_left hd3).mp hd1

/-- Auxiliary strict lower bound: for `p ≥ 2` and `k ≥ 1`, `k + 1 < ∑ j ∈ range (k + 1), p ^ j`. -/
private lemma lt_sum_pow_range {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    k + 1 < ∑ j ∈ Finset.range (k + 1), p ^ j := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one]
    omega
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ≤ p ^ (k + 1) := by
      calc
        2 ≤ p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/--
Tier 1 Machine-Checked Theorem (Generalization):
No prime power `p ^ k` (`p` prime, `k ≥ 1`) is an Ore harmonic divisor number.
-/
theorem no_prime_power_is_ore_harmonic {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    ¬ IsOreHarmonic (p ^ k) := by
  rintro ⟨_, hdvd⟩
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ArithmeticFunction.sigma_zero_apply_prime_pow hp] at hdvd
  have hsum : ∑ j ∈ Finset.range (k + 1), p ^ j =
      1 + p * ∑ j ∈ Finset.range k, p ^ j := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ']
  have hcop : Nat.Coprime (∑ j ∈ Finset.range (k + 1), p ^ j) (p ^ k) := by
    rw [hsum]
    exact (coprime_one_add_mul_left p _).pow_right k
  have hdvd_k1 : (∑ j ∈ Finset.range (k + 1), p ^ j) ∣ (k + 1) :=
    hcop.dvd_of_dvd_mul_left hdvd
  have hle : ∑ j ∈ Finset.range (k + 1), p ^ j ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k) hdvd_k1
  have hlt : k + 1 < ∑ j ∈ Finset.range (k + 1), p ^ j :=
    lt_sum_pow_range hp.two_le hk
  omega

/--
Tier 1 Machine-Checked Theorem:
No prime `p` is an Ore harmonic divisor number.
-/
theorem no_prime_is_ore_harmonic {p : ℕ} (hp : Nat.Prime p) :
    ¬ IsOreHarmonic p := by
  simpa using no_prime_power_is_ore_harmonic hp (k := 1) le_rfl

/--
Tier 1 Machine-Checked Theorem:
No odd prime `p` is an Ore harmonic divisor number (`OeisA1599.A p` is false for all odd primes).
-/
theorem no_odd_prime_is_ore_harmonic {p : ℕ} (hp : Nat.Prime p) (_hodd : p % 2 = 1) :
    ¬ IsOreHarmonic p :=
  no_prime_is_ore_harmonic hp

#print axioms ore_prime_divisibility_obstruction
#print axioms ore_odd_prime_divisibility_obstruction
#print axioms no_prime_power_is_ore_harmonic
#print axioms no_prime_is_ore_harmonic
#print axioms no_odd_prime_is_ore_harmonic

end Discoveries2026.OeisA1599
