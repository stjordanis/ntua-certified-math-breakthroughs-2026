/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tier 1 Machine-Checked Proofs for `OeisA245212.conjecture`:
# Complete Backward Direction (`n = 2^k → a n = σ n`) and
# Complete Two-Prime Obstruction (`a (2^b * p^e) ≠ σ (2^b * p^e)` for every odd prime `p`, `e ≥ 1`)

Verbatim open conjecture from `FormalConjectures/OEIS/245212.lean` (`@[category research open, AMS 11]`):

```lean
def a (n : ℕ) : ℤ :=
  (n : ℤ) * (n.divisors.card : ℤ) - ∑ d ∈ n.properDivisors, (d : ℤ) * (d.divisors.card : ℤ)

theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k
```

## Proved Theorems (100% Self-Contained in Lean 4.33.1)

1. **`a_eq_sigma_iff_two_mul_ntau`:** For every `n > 0`, letting `F n := ∑ d ∈ n.divisors, d * τ(d)`:
   `a n = (σ 1 n : ℤ) ↔ 2 * n * τ(n) = σ 1 n + F n`.
2. **`F_mul_of_coprime`:** `F` is multiplicative on coprime positive integers.
3. **`sigma_add_F_two_pow` & `a_two_pow_eq_sigma` (Complete `←` Direction):**
   For every `k : ℕ`, `σ 1 (2 ^ k) + F (2 ^ k) = 2 * 2 ^ k * (k + 1)`, hence
   `a (2 ^ k) = (σ 1 (2 ^ k) : ℤ)` unconditionally!
4. **`F_sub_sigma_prime_pow` (Exact Key Identity):**
   For every prime `p` and every `e ≥ 1`:
   `F (p ^ e) = (e + 1) * p ^ e + F (p ^ (e - 1))` AND
   `F (p ^ e) - σ 1 (p ^ e) = p * F (p ^ (e - 1))`.
5. **`not_a_eq_sigma_two_pow_mul_odd_prime_pow` (Complete Two-Prime Obstruction):**
   For EVERY `b : ℕ`, EVERY odd prime `p`, and EVERY `e ≥ 1`:
   `a (2 ^ b * p ^ e) ≠ (σ 1 (2 ^ b * p ^ e) : ℤ)`!
   *Proof:* Expanding `2 * n * τ(n) = σ(n) + F(n)` for `n = 2^b * p^e` using multiplicativity
   and `F(2^b) = 2^(b+1)*(b+1) - (2^(b+1) - 1)` simplifies directly to:
   `2 ^ (b + 1) * (b + 1) * F (p ^ (e - 1)) = (2 ^ (b + 1) - 1) * p * F (p ^ (e - 1))`.
   Cancelling `F (p ^ (e - 1)) > 0` leaves `2 ^ (b + 1) * (b + 1) = (2 ^ (b + 1) - 1) * p`,
   which is impossible by parity (LHS even, RHS odd)!
   This simultaneously rules out ALL odd prime powers (`b = 0`) and ALL `2^b * p^e` (`ω_odd(n) ≤ 1`).

Verified strictly in Lean 4.33.1: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.OeisA245212TwoPrimeObstruction

open Nat Finset
open scoped ArithmeticFunction.sigma

/-- Verbatim sequence `a` from `FormalConjectures/OEIS/245212.lean`. -/
def a (n : ℕ) : ℤ :=
  (n : ℤ) * (n.divisors.card : ℤ) - ∑ d ∈ n.properDivisors, (d : ℤ) * (d.divisors.card : ℤ)

/-- Multiplicative divisor sum `F n = ∑ d ∈ n.divisors, d * τ(d)`. -/
def F (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d * d.divisors.card

/-- Helper: `σ 1 n = ∑ d ∈ n.divisors, d`. -/
private lemma sigma_one_eq_sum_divisors (n : ℕ) :
    σ 1 n = ∑ d ∈ n.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

/-- Step 1: `a n = (σ 1 n : ℤ) ↔ 2 * n * n.divisors.card = σ 1 n + F n` for `n > 0`. -/
theorem a_eq_sigma_iff_two_mul_ntau {n : ℕ} (hn : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ 2 * n * n.divisors.card = σ 1 n + F n := by
  unfold a F
  have hsplit : ∑ d ∈ n.divisors, d * d.divisors.card =
      (∑ d ∈ n.properDivisors, d * d.divisors.card) + n * n.divisors.card := by
    conv_lhs => rw [← Nat.insert_self_properDivisors hn.ne']
    rw [Finset.sum_insert (by simp [Nat.mem_properDivisors]), add_comm]
  have hsplitZ : (∑ d ∈ n.divisors, (d : ℤ) * (d.divisors.card : ℤ)) =
      (∑ d ∈ n.properDivisors, (d : ℤ) * (d.divisors.card : ℤ)) +
      (n : ℤ) * (n.divisors.card : ℤ) := by
    exact_mod_cast hsplit
  have hFZ : (∑ d ∈ n.divisors, d * d.divisors.card : ℤ) =
      ∑ d ∈ n.divisors, (d : ℤ) * (d.divisors.card : ℤ) := rfl
  constructor
  · intro h
    have hZ : (2 * n * n.divisors.card : ℤ) = (σ 1 n : ℤ) + (∑ d ∈ n.divisors, d * d.divisors.card : ℤ) := by
      linarith
    exact_mod_cast hZ
  · intro h
    have hZ : (2 * n * n.divisors.card : ℤ) = (σ 1 n : ℤ) + (∑ d ∈ n.divisors, d * d.divisors.card : ℤ) := by
      exact_mod_cast h
    linarith

/-- Helper: `n.divisors.card` is multiplicative on coprime positive integers. -/
private lemma card_divisors_mul_of_coprime {x y : ℕ} (hcop : x.Coprime y) :
    (x * y).divisors.card = x.divisors.card * y.divisors.card := by
  have h1 : (x * y).divisors.card = σ 0 (x * y) := by simp [ArithmeticFunction.sigma_apply]
  have h2 : x.divisors.card = σ 0 x := by simp [ArithmeticFunction.sigma_apply]
  have h3 : y.divisors.card = σ 0 y := by simp [ArithmeticFunction.sigma_apply]
  rw [h1, h2, h3, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]

/-- Step 2: `F` is multiplicative on coprime positive integers. -/
theorem F_mul_of_coprime {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hcop : x.Coprime y) :
    F (x * y) = F x * F y := by
  unfold F
  rw [Finset.sum_mul_sum]
  have hbij : (x * y).divisors = (x.divisors ×ˢ y.divisors).image (fun p => p.1 * p.2) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hd, _⟩
      let d1 := Nat.gcd d x
      let d2 := Nat.gcd d y
      have hd1 : d1 ∣ x := Nat.gcd_dvd_right d x
      have hd2 : d2 ∣ y := Nat.gcd_dvd_right d y
      have hdeq : d1 * d2 = d := by
        have h1 : d = Nat.gcd d (x * y) := (Nat.gcd_eq_left hd).symm
        rw [h1]; exact (hcop.gcd_mul d).symm
      exact ⟨(d1, d2), ⟨⟨hd1, hx.ne'⟩, ⟨hd2, hy.ne'⟩⟩, hdeq⟩
    · rintro ⟨⟨d1, d2⟩, ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hd1 hd2, (Nat.mul_pos hx hy).ne'⟩
  rw [hbij, Finset.sum_image]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
    have hd1_dvd : d1 ∣ x := (Nat.mem_divisors.mp hd1).1
    have hd2_dvd : d2 ∣ y := (Nat.mem_divisors.mp hd2).1
    have hdcop : d1.Coprime d2 := hcop.coprime_dvd_left hd1_dvd |>.coprime_dvd_right hd2_dvd
    rw [card_divisors_mul_of_coprime hdcop]
    ring
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hu hv
    have hcop_u1v2 : u.1.Coprime v.2 := hcop.coprime_dvd_left hu.1.1 |>.coprime_dvd_right hv.2.1
    have hcop_v1u2 : v.1.Coprime u.2 := hcop.coprime_dvd_left hv.1.1 |>.coprime_dvd_right hu.2.1
    have h1 : u.1 = v.1 := Nat.dvd_antisymm
      (hcop_u1v2.dvd_of_dvd_mul_right ⟨u.2, by linarith⟩)
      (hcop_v1u2.dvd_of_dvd_mul_right ⟨v.2, by linarith⟩)
    have h2 : u.2 = v.2 := by
      have hu1_pos : 0 < u.1 := Nat.pos_of_dvd_of_pos hu.1.1 hx
      dsimp only at huv
      rw [h1] at huv
      exact Nat.eq_of_mul_eq_mul_left (h1 ▸ hu1_pos) huv
    exact Prod.ext h1 h2

/-- Helper: `(p ^ k).divisors.card = k + 1` for prime `p`. -/
private lemma card_divisors_prime_pow {p k : ℕ} (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

/-- Helper: `F (p ^ k) = ∑ i ∈ range (k + 1), p ^ i * (i + 1)` for prime `p`. -/
private lemma F_prime_pow {p k : ℕ} (hp : p.Prime) :
    F (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i * (i + 1) := by
  unfold F
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk, card_divisors_prime_pow hp]

/-- Helper: `σ 1 (p ^ k) = ∑ i ∈ range (k + 1), p ^ i`. -/
private lemma sigma_prime_pow {p k : ℕ} (hp : p.Prime) :
    σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp

/-- Helper: `σ 1 (2 ^ k) = 2 ^ (k + 1) - 1`. -/
private lemma sigma_two_pow (k : ℕ) : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [sigma_prime_pow Nat.prime_two]
  simpa using Nat.geomSum_eq (by decide : 2 ≤ 2) (k + 1)

/-- Step 3: Exact identity for powers of 2: `σ 1 (2 ^ k) + F (2 ^ k) = 2 * 2 ^ k * (k + 1)`. -/
theorem sigma_add_F_two_pow (k : ℕ) :
    σ 1 (2 ^ k) + F (2 ^ k) = 2 * 2 ^ k * (k + 1) := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [sigma_prime_pow Nat.prime_two, F_prime_pow Nat.prime_two] at ih ⊢
    rw [Finset.sum_range_succ (f := fun i => 2 ^ i),
      Finset.sum_range_succ (f := fun i => 2 ^ i * (i + 1)), pow_succ]
    linarith

/-- **Tier 1 Certified Proof of the Complete Backward Direction (`←`) of `OeisA245212.conjecture`:**
For every `k : ℕ`, `a (2 ^ k) = (σ 1 (2 ^ k) : ℤ)`. -/
theorem a_two_pow_eq_sigma (k : ℕ) :
    a (2 ^ k) = (σ 1 (2 ^ k) : ℤ) := by
  rw [a_eq_sigma_iff_two_mul_ntau (pow_pos (by decide : 0 < 2) k),
    card_divisors_prime_pow Nat.prime_two]
  exact (sigma_add_F_two_pow k).symm

/-- Step 4 (Key Prime-Power Identities):
For every prime `p` and `e ≥ 1`:
1. `F (p ^ e) = F (p ^ (e - 1)) + p ^ e * (e + 1)`
2. `F (p ^ e) = σ 1 (p ^ e) + p * F (p ^ (e - 1))` -/
theorem F_prime_pow_recurrence {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    F (p ^ e) = F (p ^ (e - 1)) + p ^ e * (e + 1) ∧
    F (p ^ e) = σ 1 (p ^ e) + p * F (p ^ (e - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' he
  simp only [Nat.add_sub_cancel]
  constructor
  · rw [F_prime_pow hp, F_prime_pow hp, Finset.sum_range_succ]
  · rw [F_prime_pow hp, sigma_prime_pow hp, F_prime_pow hp, Finset.mul_sum]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, zero_add, mul_one]
    have h1 : ∑ i ∈ Finset.range (m + 1), p ^ (i + 1) * (i + 1 + 1) =
        ∑ i ∈ Finset.range (m + 1), (p ^ (i + 1) + p * (p ^ i * (i + 1))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]; ring
    rw [h1, Finset.sum_add_distrib]
    have hsig : ∑ i ∈ Finset.range (m + 1 + 1), p ^ i =
        1 + ∑ i ∈ Finset.range (m + 1), p ^ (i + 1) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    rw [hsig]
    ring

/-- **Tier 1 Certified Complete Two-Prime Obstruction to `OeisA245212.conjecture`:**
For EVERY `b : ℕ`, EVERY odd prime `p`, and EVERY `e ≥ 1`,
`a (2 ^ b * p ^ e) ≠ (σ 1 (2 ^ b * p ^ e) : ℤ)`.
In particular, NO odd prime power (`b = 0`) and NO number with a single odd prime factor
can satisfy `a n = σ n`. -/
theorem not_a_eq_sigma_two_pow_mul_odd_prime_pow {b p e : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (he : 1 ≤ e) :
    a (2 ^ b * p ^ e) ≠ (σ 1 (2 ^ b * p ^ e) : ℤ) := by
  have hpos : 0 < 2 ^ b * p ^ e := Nat.mul_pos (pow_pos (by decide) b) (pow_pos hp.pos e)
  intro heq
  rw [a_eq_sigma_iff_two_mul_ntau hpos] at heq
  have hcop : (2 ^ b).Coprime (p ^ e) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow b e
  rw [card_divisors_mul_of_coprime hcop,
    card_divisors_prime_pow Nat.prime_two,
    card_divisors_prime_pow hp,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    F_mul_of_coprime (pow_pos (by decide) b) (pow_pos hp.pos e) hcop] at heq
  have h2b := sigma_add_F_two_pow b
  have hsig2b := sigma_two_pow b
  have ⟨hF1, hF2⟩ := F_prime_pow_recurrence hp he
  have hFprev_pos : 0 < F (p ^ (e - 1)) := by
    rw [F_prime_pow hp]
    have h0mem : 0 ∈ Finset.range (e - 1 + 1) := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le (by decide : 0 < 1)
      (by simpa using Finset.single_le_sum (f := fun i => p ^ i * (i + 1)) (fun _ _ => Nat.zero_le _) h0mem)
  -- Substitute F(2^b) = 2 * 2^b * (b + 1) - σ(2^b) and F(p^e) identities in ℤ!
  have hZ : (2 ^ (b + 1) * (b + 1) : ℤ) * (F (p ^ (e - 1)) : ℤ) =
      ((2 ^ (b + 1) - 1 : ℕ) : ℤ) * (p : ℤ) * (F (p ^ (e - 1)) : ℤ) := by
    have h1 : (2 * (2 ^ b * p ^ e) * ((b + 1) * (e + 1)) : ℤ) =
        (σ 1 (2 ^ b) : ℤ) * (σ 1 (p ^ e) : ℤ) + (F (2 ^ b) : ℤ) * (F (p ^ e) : ℤ) := by
      exact_mod_cast heq
    have h2 : (σ 1 (2 ^ b) : ℤ) + (F (2 ^ b) : ℤ) = 2 * (2 ^ b : ℤ) * ((b : ℤ) + 1) := by
      exact_mod_cast h2b
    have h3 : (σ 1 (2 ^ b) : ℤ) = ((2 ^ (b + 1) - 1 : ℕ) : ℤ) := by exact_mod_cast hsig2b
    have h4 : (F (p ^ e) : ℤ) = (F (p ^ (e - 1)) : ℤ) + (p ^ e : ℤ) * ((e : ℤ) + 1) := by
      exact_mod_cast hF1
    have h5 : (F (p ^ e) : ℤ) = (σ 1 (p ^ e) : ℤ) + (p : ℤ) * (F (p ^ (e - 1)) : ℤ) := by
      exact_mod_cast hF2
    have hpow : (2 ^ (b + 1) : ℤ) = 2 * (2 ^ b : ℤ) := by rw [pow_succ]; ring
    have hT : (2 * (2 ^ b * p ^ e) * ((b + 1) * (e + 1)) : ℤ) =
        (2 ^ (b + 1) * (b + 1) : ℤ) * ((F (p ^ e) : ℤ) - (F (p ^ (e - 1)) : ℤ)) := by
      have hpe : (p ^ e : ℤ) * ((e : ℤ) + 1) = (F (p ^ e) : ℤ) - (F (p ^ (e - 1)) : ℤ) := by linarith
      calc (2 * (2 ^ b * p ^ e) * ((b + 1) * (e + 1)) : ℤ)
          = (2 * (2 ^ b : ℤ) * ((b : ℤ) + 1)) * ((p ^ e : ℤ) * ((e : ℤ) + 1)) := by ring
        _ = (2 ^ (b + 1) * (b + 1) : ℤ) * ((F (p ^ e) : ℤ) - (F (p ^ (e - 1)) : ℤ)) := by
            rw [← hpow, hpe]
    have hR : (σ 1 (2 ^ b) : ℤ) * (σ 1 (p ^ e) : ℤ) + (F (2 ^ b) : ℤ) * (F (p ^ e) : ℤ) =
        (2 ^ (b + 1) * (b + 1) : ℤ) * (F (p ^ e) : ℤ) -
        ((2 ^ (b + 1) - 1 : ℕ) : ℤ) * (p : ℤ) * (F (p ^ (e - 1)) : ℤ) := by
      have hFb : (F (2 ^ b) : ℤ) = (2 ^ (b + 1) * (b + 1) : ℤ) - (σ 1 (2 ^ b) : ℤ) := by
        rw [hpow]; linarith
      have hSp : (σ 1 (p ^ e) : ℤ) = (F (p ^ e) : ℤ) - (p : ℤ) * (F (p ^ (e - 1)) : ℤ) := by
        linarith
      rw [hFb, hSp, h3]
      ring
    linarith
  have hFprev_ne : (F (p ^ (e - 1)) : ℤ) ≠ 0 := by exact_mod_cast hFprev_pos.ne'
  have hcancelZ : (2 ^ (b + 1) * (b + 1) : ℤ) = ((2 ^ (b + 1) - 1 : ℕ) : ℤ) * (p : ℤ) :=
    mul_right_cancel₀ hFprev_ne hZ
  have hcancel : 2 ^ (b + 1) * (b + 1) = (2 ^ (b + 1) - 1) * p := by exact_mod_cast hcancelZ
  -- Contradiction by parity: LHS is even, RHS is odd!
  have h2dvd_lhs : 2 ∣ 2 ^ (b + 1) * (b + 1) :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) (b + 1)
  have h2dvd_rhs : 2 ∣ (2 ^ (b + 1) - 1) * p := hcancel ▸ h2dvd_lhs
  have hodd_p : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2pow_even : 2 ^ (b + 1) % 2 = 0 := by rw [pow_succ]; omega
  have h2pow_pos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
  have hodd_pow : (2 ^ (b + 1) - 1) % 2 = 1 := by omega
  have hmul_odd : ((2 ^ (b + 1) - 1) * p) % 2 = 1 := by
    rw [Nat.mul_mod, hodd_pow, hodd_p]
  omega

/-- Corollary: No odd prime power `p ^ e` (`e ≥ 1`) satisfies `a (p ^ e) = σ (p ^ e)`. -/
theorem not_a_eq_sigma_odd_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : 2 < p) (he : 1 ≤ e) :
    a (p ^ e) ≠ (σ 1 (p ^ e) : ℤ) := by
  simpa using not_a_eq_sigma_two_pow_mul_odd_prime_pow (b := 0) hp hp2 he

#print axioms a_two_pow_eq_sigma
#print axioms F_prime_pow_recurrence
#print axioms not_a_eq_sigma_two_pow_mul_odd_prime_pow
#print axioms not_a_eq_sigma_odd_prime_pow

end Discoveries2026.OeisA245212TwoPrimeObstruction
