/-
Copyright 2026 Stylianos Iordanis (NTUA).
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic

/-!
# Triangular Factorials: Quadratic-Reciprocity Wilson Obstructions, Prime-Power Splitting,
and Pure-Kernel Resolution Through `100!` (`FormalConjectures/OEIS/142.lean`, OEIS A000142)

## Epistemic Classification (`MATH-INV-01`: Tier 2 Structural & Infinite-Family Advance)

The general open conjecture `OeisA142.triangular_factorials` stating that `1`, `6`, and `120`
are the only integers that are simultaneously factorial and triangular (`n ! = k (k + 1) / 2`)
remains **STRICTLY OPEN** for arbitrary `n : ℕ` (a Brocard-type Diophantine equation
`8 · n! + 1 = y²`).

This standalone pure-kernel Lean `4.33.1` module delivers a dual-kernel certified Tier-2 theory
with verbatim definitional alignment to live `google-deepmind/formal-conjectures`:

1. **Verbatim Alignment & Structural Equivalences:**
   - `isTriangular_iff_isSquare_eight_mul_add_one`: `IsTriangular m ↔ IsSquare (8 * m + 1)`.
   - `isTriangular_iff_sqrt`: `IsTriangular m ↔ Nat.sqrt (2 * m) * (Nat.sqrt (2 * m) + 1) = 2 * m`.
   - `factorial_eq_one_six_120_iff`: `n ! = 1 ∨ n ! = 6 ∨ n ! = 120 ↔ n ∈ {0, 1, 3, 5}`.
   - `isTriangular_factorial_of_mem_small`: verifies all four known triangular factorials.
2. **Coprime Consecutive-Factor Prime-Power Splitting:**
   - `triangular_factorial_prime_pow_split`: every prime power `p ^ e ∣ 2 * n !` divides
     exclusively either `k` or `k + 1`.
   - `coprime_eight_mul_factorial_add_one_of_le`: `8 * n ! + 1` is coprime to every prime `p ≤ n`.
3. **Four Unconditional Infinite Prime-Shifted Families via Wilson's Theorem & Quadratic
   Reciprocity (each eliminating `50%` of all primes):**
   - `not_isTriangular_factorial_prime_sub_one`: `p.Prime → p % 7 ∈ {3, 5, 6} → ¬ IsTriangular (p - 1)!`
     (via `8 (p - 1)! + 1 ≡ -7 (mod p)` and `(-7 / p) = (p / 7) = -1`).
   - `not_isTriangular_factorial_prime_sub_three`: `p.Prime → 5 ≤ p → p % 3 = 2 → ¬ IsTriangular (p - 3)!`
     (via `8 (p - 3)! + 1 ≡ -3 (mod p)` and `(-3 / p) = (p / 3) = -1`).
   - `not_isTriangular_factorial_prime_sub_five`: `p.Prime → 7 ≤ p → p % 24 ∈ {7, 11, 13, 17} → ¬ IsTriangular (p - 5)!`
     (via `3 (8 (p - 5)! + 1) ≡ 2 (mod p)` and `(6 / p) = -1`).
   - `not_isTriangular_factorial_prime_sub_six`: `p.Prime → 7 ≤ p → p % 60 ∈ {13, 19, 23, 29, 31, 37, 41, 47} → ¬ IsTriangular (p - 6)!`
     (via `15 (8 (p - 6)! + 1) ≡ 4² (mod p)` and `(15 / p) = -1`).
   - `infinite_non_triangular_factorials`: proves unconditionally (via Euclid's infinitude of
     primes `≡ 2 (mod 3)`) that `{n : ℕ | ¬ IsTriangular (a n)}` is infinite.
4. **Euler-Criterion Modular QNR Certificate Engine & Complete Resolution Through `n ≤ 100`:**
   - `triangular_factorials_of_le_hundred`: resolves `IsTriangular (n !) ↔ n ! = 1 ∨ n ! = 6 ∨ n ! = 120`
     for all `0 ≤ n ≤ 100` (up to `100!`, 158 decimal digits) purely inside the kernel using
     fast structural modular factorials `factMod`, binary `powModFuel`, `isPrimeBounded`, and `97`
     prime quadratic-nonresidue witnesses `p ≤ 109`.

## Scholarly Attribution
- OEIS A000142 & A000217; C. M. Tomaszewski (Mar 30, 2005); classical Brocard-type Diophantine
  theory (H. Brocard 1876; S. Ramanujan 1913; B. Berndt & W. Galway 2000).
- Upstream formal statement: The Formal Conjectures Authors (`FormalConjectures/OEIS/142.lean`).
-/

namespace OeisA142.Track14

open scoped Nat

/-- Verbatim upstream `Nat.triangular`. -/
def triangular (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Verbatim upstream `Nat.IsTriangular`. -/
def IsTriangular (n : ℕ) : Prop := ∃ k : ℕ, n = triangular k

/-- Verbatim upstream sequence `OeisA142.a`. -/
def a (n : ℕ) : ℕ := n.factorial

/-- Verbatim upstream open conjecture `OeisA142.triangular_factorials`. -/
def TriangularFactorialsConjecture : Prop :=
  ∀ n : ℕ, IsTriangular (a n) ↔ a n = 1 ∨ a n = 6 ∨ a n = 120

/-- Definitional alignment witness for the upstream statement. -/
theorem triangular_factorials_statement_align :
    TriangularFactorialsConjecture ↔
      ∀ n : ℕ, (∃ k : ℕ, n ! = k * (k + 1) / 2) ↔ n ! = 1 ∨ n ! = 6 ∨ n ! = 120 :=
  Iff.rfl

/-! ### Section 1: Exact Quadratic, `Nat.sqrt`, & Coprime-Splitting Characterizations -/

/-- Twice a triangular number equals `k * (k + 1)`. -/
theorem two_mul_triangular (k : ℕ) : 2 * triangular k = k * (k + 1) := by
  unfold triangular
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- **Brocard-Type Quadratic Equivalence:** `m` is triangular iff `8 * m + 1` is a perfect square. -/
theorem isTriangular_iff_isSquare_eight_mul_add_one (m : ℕ) :
    IsTriangular m ↔ IsSquare (8 * m + 1) := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨2 * k + 1, ?_⟩
    have h2 := two_mul_triangular k
    nlinarith
  · rintro ⟨y, hy⟩
    have hodd : y % 2 = 1 := by
      by_contra h
      have h0 : y % 2 = 0 := by omega
      have h4 : (y * y) % 4 = 0 := by
        obtain ⟨q, rfl⟩ : ∃ q, y = 2 * q := ⟨y / 2, by omega⟩
        rw [show (2 * q) * (2 * q) = 4 * (q * q) by ring]
        omega
      omega
    refine ⟨y / 2, ?_⟩
    have hyk : y = 2 * (y / 2) + 1 := by omega
    have h2 := two_mul_triangular (y / 2)
    rw [hyk] at hy
    nlinarith

/-- **Unique `Nat.sqrt` Characterization:** `m` is triangular iff `k = ⌊√(2m)⌋` satisfies
`k * (k + 1) = 2 * m`. -/
theorem isTriangular_iff_sqrt (m : ℕ) :
    IsTriangular m ↔ Nat.sqrt (2 * m) * (Nat.sqrt (2 * m) + 1) = 2 * m := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [two_mul_triangular]
    have hlo : k * k ≤ k * (k + 1) := Nat.mul_le_mul_left k (Nat.le_succ k)
    have hhi : k * (k + 1) < (k + 1) * (k + 1) := by nlinarith
    have hsq : Nat.sqrt (k * (k + 1)) = k :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr hhi)) (Nat.le_sqrt.mpr hlo)
    rw [hsq]
  · intro h
    refine ⟨Nat.sqrt (2 * m), ?_⟩
    have h2 := two_mul_triangular (Nat.sqrt (2 * m))
    omega

/-- Exact index classification of the three known triangular factorial values `{1, 6, 120}`. -/
theorem factorial_eq_one_six_120_iff (n : ℕ) :
    a n = 1 ∨ a n = 6 ∨ a n = 120 ↔ n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 5 := by
  unfold a
  constructor
  · intro h
    by_contra hne
    have h6 : n = 2 ∨ n = 4 ∨ 6 ≤ n := by omega
    rcases h6 with rfl | rfl | hn6
    · norm_num at h
    · norm_num at h
    · have hge : 720 ≤ n ! := by
        have := Nat.factorial_le hn6
        norm_num at this
        exact this
      omega
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

/-- Reverse direction of the conjecture: `0! = 1`, `1! = 1`, `3! = 6`, and `5! = 120` are all
triangular. -/
theorem isTriangular_factorial_of_mem_small (n : ℕ)
    (h : a n = 1 ∨ a n = 6 ∨ a n = 120) : IsTriangular (a n) := by
  rw [factorial_eq_one_six_120_iff] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨15, rfl⟩

/-- **Coprime Prime-Power Splitting:** If `n ! = triangular k`, then every prime power
`p ^ e ∣ 2 * n !` divides either `k` or `k + 1` (and for `e ≥ 1`, not both). -/
theorem triangular_factorial_prime_pow_split {n k p e : ℕ} (hp : p.Prime)
    (ht : a n = triangular k) (hdvd : p ^ e ∣ 2 * a n) :
    (p ^ e ∣ k ∨ p ^ e ∣ k + 1) ∧ (1 ≤ e → ¬ (p ^ e ∣ k ∧ p ^ e ∣ k + 1)) := by
  have hprod : k * (k + 1) = 2 * a n := by
    rw [ht, two_mul_triangular]
  constructor
  · rw [← hprod] at hdvd
    by_cases hpk : p ∣ k
    · left
      have hcop2 : Nat.Coprime (p ^ e) (k + 1) := by
        refine Nat.Coprime.pow_left e ?_
        rw [hp.coprime_iff_not_dvd]
        intro hpk1
        have h1 : p ∣ (k + 1) - k := Nat.dvd_sub hpk1 hpk
        rw [Nat.add_sub_cancel_left] at h1
        exact hp.not_dvd_one h1
      exact hcop2.dvd_of_dvd_mul_right hdvd
    · right
      have hcop1 : Nat.Coprime (p ^ e) k :=
        Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hpk)
      exact hcop1.dvd_of_dvd_mul_left hdvd
  · intro he ⟨h1, h2⟩
    have hpe1 : p ^ e ∣ (k + 1) - k := Nat.dvd_sub h2 h1
    rw [Nat.add_sub_cancel_left] at hpe1
    have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
    have hle : p ^ e ≤ 1 := Nat.le_of_dvd (by omega) hpe1
    omega

/-- `8 * n ! + 1` is coprime to every prime `p ≤ n`. -/
theorem coprime_eight_mul_factorial_add_one_of_le {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    Nat.Coprime p (8 * a n + 1) := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have hfac : p ∣ 8 * a n := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpn) 8
  have h1 : p ∣ (8 * a n + 1) - 8 * a n := Nat.dvd_sub hdvd hfac
  rw [Nat.add_sub_cancel_left] at h1
  exact hp.not_dvd_one h1

/-! ### Section 2: Four Unconditional Infinite Prime-Shifted Families via Wilson & QR -/

private lemma not_isTriangular_factorial_of_zmod_not_sq {n p : ℕ} [Fact p.Prime]
    (hnsq : ¬ IsSquare ((8 * a n + 1 : ℕ) : ZMod p)) :
    ¬ IsTriangular (a n) := by
  intro ht
  rw [isTriangular_iff_isSquare_eight_mul_add_one] at ht
  obtain ⟨y, hy⟩ := ht
  apply hnsq
  refine ⟨(y : ZMod p), ?_⟩
  simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod p)) hy

private lemma legendreSym_mod_nat {p : ℕ} [Fact p.Prime] (k : ℕ) :
    legendreSym p (k : ℤ) = legendreSym p ((k % p : ℕ) : ℤ) := by
  rw [legendreSym.mod p (k : ℤ), Int.natCast_emod]

private lemma not_sq_2_mod_3 : ¬ IsSquare ((2 : ℕ) : ZMod 3) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide

private lemma sq_4_mod_5 : IsSquare ((4 : ℕ) : ZMod 5) := ⟨2, by decide⟩
private lemma ne_zero_4_mod_5 : ((4 : ℕ) : ZMod 5) ≠ 0 := by decide

private lemma not_sq_2_mod_5 : ¬ IsSquare ((2 : ℕ) : ZMod 5) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide

private lemma not_sq_3_mod_5 : ¬ IsSquare ((3 : ℕ) : ZMod 5) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide

private lemma not_sq_3_mod_7 : ¬ IsSquare ((3 : ℕ) : ZMod 7) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide

private lemma not_sq_5_mod_7 : ¬ IsSquare ((5 : ℕ) : ZMod 7) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide

private lemma not_sq_6_mod_7 : ¬ IsSquare ((6 : ℕ) : ZMod 7) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide

private lemma leg3_one [Fact (Nat.Prime 3)] : legendreSym 3 (1 : ℤ) = 1 :=
  legendreSym.at_one 3

private lemma leg3_two [Fact (Nat.Prime 3)] : legendreSym 3 (2 : ℤ) = -1 := by
  simpa using (legendreSym.eq_neg_one_iff' 3 (a := 2)).mpr not_sq_2_mod_3

private lemma leg5_one [Fact (Nat.Prime 5)] : legendreSym 5 (1 : ℤ) = 1 :=
  legendreSym.at_one 5

private lemma leg5_four [Fact (Nat.Prime 5)] : legendreSym 5 (4 : ℤ) = 1 := by
  simpa using (legendreSym.eq_one_iff' 5 (a := 4) ne_zero_4_mod_5).mpr sq_4_mod_5

private lemma leg5_two [Fact (Nat.Prime 5)] : legendreSym 5 (2 : ℤ) = -1 := by
  simpa using (legendreSym.eq_neg_one_iff' 5 (a := 2)).mpr not_sq_2_mod_5

private lemma leg5_three [Fact (Nat.Prime 5)] : legendreSym 5 (3 : ℤ) = -1 := by
  simpa using (legendreSym.eq_neg_one_iff' 5 (a := 3)).mpr not_sq_3_mod_5

private lemma leg7_three [Fact (Nat.Prime 7)] : legendreSym 7 (3 : ℤ) = -1 := by
  simpa using (legendreSym.eq_neg_one_iff' 7 (a := 3)).mpr not_sq_3_mod_7

private lemma leg7_five [Fact (Nat.Prime 7)] : legendreSym 7 (5 : ℤ) = -1 := by
  simpa using (legendreSym.eq_neg_one_iff' 7 (a := 5)).mpr not_sq_5_mod_7

private lemma leg7_six [Fact (Nat.Prime 7)] : legendreSym 7 (6 : ℤ) = -1 := by
  simpa using (legendreSym.eq_neg_one_iff' 7 (a := 6)).mpr not_sq_6_mod_7

/-- **Wilson–QR Infinite Family #1 (`50%` of primes):** For every prime `p` with
`p % 7 ∈ {3, 5, 6}`, `(p - 1)!` is NOT triangular (`8(p - 1)! + 1 ≡ -7 (mod p)`). -/
theorem not_isTriangular_factorial_prime_sub_one {p : ℕ} (hp : p.Prime)
    (hmod : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    ¬ IsTriangular (a (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  apply not_isTriangular_factorial_of_zmod_not_sq (p := p)
  have hval : ((8 * a (p - 1) + 1 : ℕ) : ZMod p) = ((-7 : ℤ) : ZMod p) := by
    unfold a
    push_cast
    rw [ZMod.wilsons_lemma p]
    ring
  rw [hval, ← legendreSym.eq_neg_one_iff]
  have hneg7 : legendreSym p (-7 : ℤ) = legendreSym p (-1) * legendreSym p 7 := by
    rw [show (-7 : ℤ) = (-1) * 7 by norm_num, legendreSym.mul]
  rw [hneg7, legendreSym.at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow hodd]
  have hqr := legendreSym.quadratic_reciprocity' (p := 7) (q := p) (by decide) hp2
  have h72 : (7 : ℕ) / 2 = 3 := by decide
  rw [h72, Nat.cast_ofNat] at hqr
  have hpow : (-1 : ℤ) ^ (p / 2) * ((-1 : ℤ) ^ (3 * (p / 2))) = 1 := by
    rw [← pow_add, show p / 2 + 3 * (p / 2) = 2 * (2 * (p / 2)) by ring, pow_mul]
    norm_num
  have hleg7 : legendreSym 7 (p : ℤ) = -1 := by
    rw [legendreSym_mod_nat (p := 7) p]
    rcases hmod with h | h | h <;> rw [h]
    · simpa using leg7_three
    · simpa using leg7_five
    · simpa using leg7_six
  calc
    (-1 : ℤ) ^ (p / 2) * legendreSym p 7
        = (-1 : ℤ) ^ (p / 2) * ((-1 : ℤ) ^ (3 * (p / 2)) * legendreSym 7 p) := by rw [hqr]
    _ = ((-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (3 * (p / 2))) * legendreSym 7 p := by ring
    _ = legendreSym 7 p := by rw [hpow, one_mul]
    _ = -1 := hleg7

/-- **Wilson–QR Infinite Family #2 (`50%` of primes):** For every prime `p ≥ 5` with
`p % 3 = 2`, `(p - 3)!` is NOT triangular (`8(p - 3)! + 1 ≡ -3 (mod p)`). -/
theorem not_isTriangular_factorial_prime_sub_three {p : ℕ} (hp : p.Prime)
    (hge : 5 ≤ p) (hmod : p % 3 = 2) :
    ¬ IsTriangular (a (p - 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  apply not_isTriangular_factorial_of_zmod_not_sq (p := p)
  have hfac_eq : (p - 1)! = (p - 1) * ((p - 2) * (p - 3)!) := by
    have h1 : p - 1 = (p - 2) + 1 := by omega
    have h2 : p - 2 = (p - 3) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
    conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
  have h2fac : (2 : ZMod p) * ((p - 3)! : ZMod p) = -1 := by
    have hcast := congrArg (Nat.cast (R := ZMod p)) hfac_eq
    simp only [Nat.cast_mul, ZMod.wilsons_lemma p] at hcast
    have hm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hm2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
    rw [hm1, hm2] at hcast
    linear_combination -hcast
  have hval : ((8 * a (p - 3) + 1 : ℕ) : ZMod p) = ((-3 : ℤ) : ZMod p) := by
    unfold a
    push_cast
    linear_combination 4 * h2fac
  rw [hval, ← legendreSym.eq_neg_one_iff]
  have hneg3 : legendreSym p (-3 : ℤ) = legendreSym p (-1) * legendreSym p 3 := by
    rw [show (-3 : ℤ) = (-1) * 3 by norm_num, legendreSym.mul]
  rw [hneg3, legendreSym.at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow hodd]
  have hqr := legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by decide) hp2
  have h32 : (3 : ℕ) / 2 = 1 := by decide
  rw [h32, one_mul, Nat.cast_ofNat] at hqr
  have hpow : (-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hleg3 : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym_mod_nat (p := 3) p, hmod]
    simpa using leg3_two
  calc
    (-1 : ℤ) ^ (p / 2) * legendreSym p 3
        = (-1 : ℤ) ^ (p / 2) * ((-1 : ℤ) ^ (p / 2) * legendreSym 3 p) := by rw [hqr]
    _ = ((-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2)) * legendreSym 3 p := by ring
    _ = legendreSym 3 p := by rw [hpow, one_mul]
    _ = -1 := hleg3

/-- **Wilson–QR Infinite Family #3 (`50%` of primes):** For every prime `p ≥ 7` with
`p % 24 ∈ {7, 11, 13, 17}`, `(p - 5)!` is NOT triangular (`3(8(p - 5)! + 1) ≡ 2 (mod p)` and
`(6 / p) = -1`). -/
theorem not_isTriangular_factorial_prime_sub_five {p : ℕ} (hp : p.Prime)
    (hge : 7 ≤ p) (hmod : p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17) :
    ¬ IsTriangular (a (p - 5)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  apply not_isTriangular_factorial_of_zmod_not_sq (p := p)
  have hfac_eq : (p - 1)! = (p - 1) * ((p - 2) * ((p - 3) * ((p - 4) * (p - 5)!))) := by
    have h1 : p - 1 = (p - 2) + 1 := by omega
    have h2 : p - 2 = (p - 3) + 1 := by omega
    have h3 : p - 3 = (p - 4) + 1 := by omega
    have h4 : p - 4 = (p - 5) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
    conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
    conv_lhs => rw [h3, Nat.factorial_succ, ← h3]
    conv_lhs => rw [h4, Nat.factorial_succ, ← h4]
  have h24fac : (24 : ZMod p) * ((p - 5)! : ZMod p) = -1 := by
    have hcast := congrArg (Nat.cast (R := ZMod p)) hfac_eq
    simp only [Nat.cast_mul, ZMod.wilsons_lemma p] at hcast
    have hm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hm2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
    have hm3 : ((p - 3 : ℕ) : ZMod p) = -3 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
    have hm4 : ((p - 4 : ℕ) : ZMod p) = -4 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
    rw [hm1, hm2, hm3, hm4] at hcast
    linear_combination -hcast
  have hmul3 : (3 : ZMod p) * ((8 * a (p - 5) + 1 : ℕ) : ZMod p) = (2 : ZMod p) := by
    unfold a
    push_cast
    linear_combination h24fac
  intro hsq
  have hsq6 : IsSquare ((6 : ℤ) : ZMod p) := by
    obtain ⟨y, hy⟩ := hsq
    refine ⟨(3 : ZMod p) * y, ?_⟩
    have h6 : ((6 : ℤ) : ZMod p) = (3 : ZMod p) * (2 : ZMod p) := by norm_num
    rw [h6, ← hmul3, hy]
    ring
  have hleg6 : legendreSym p (6 : ℤ) = -1 := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num, legendreSym.mul, legendreSym.at_two hp2]
    have hqr := legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by decide) hp2
    have h32 : (3 : ℕ) / 2 = 1 := by decide
    rw [h32, one_mul, Nat.cast_ofNat] at hqr
    rw [hqr, ← ZMod.χ₄_eq_neg_one_pow hodd, ZMod.χ₈_nat_eq_if_mod_eight,
      ZMod.χ₄_nat_eq_if_mod_four, legendreSym_mod_nat (p := 3) p]
    have h2 : p % 2 = (p % 24) % 2 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 24)).symm
    have h8 : p % 8 = (p % 24) % 8 := (Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)).symm
    have h4 : p % 4 = (p % 24) % 4 := (Nat.mod_mod_of_dvd p (by decide : 4 ∣ 24)).symm
    have h3 : p % 3 = (p % 24) % 3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24)).symm
    rw [h2, h8, h4, h3]
    rcases hmod with h | h | h | h <;> rw [h] <;> norm_num [leg3_one, leg3_two]
  exact (legendreSym.eq_neg_one_iff p).mp hleg6 hsq6

/-- **Wilson–QR Infinite Family #4 (`50%` of primes):** For every prime `p ≥ 7` with
`p % 60 ∈ {13, 19, 23, 29, 31, 37, 41, 47}`, `(p - 6)!` is NOT triangular
(`15(8(p - 6)! + 1) ≡ 4² (mod p)` and `(15 / p) = -1`). -/
theorem not_isTriangular_factorial_prime_sub_six {p : ℕ} (hp : p.Prime)
    (hge : 7 ≤ p)
    (hmod : p % 60 = 13 ∨ p % 60 = 19 ∨ p % 60 = 23 ∨ p % 60 = 29 ∨
      p % 60 = 31 ∨ p % 60 = 37 ∨ p % 60 = 41 ∨ p % 60 = 47) :
    ¬ IsTriangular (a (p - 6)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  apply not_isTriangular_factorial_of_zmod_not_sq (p := p)
  have hfac_eq :
      (p - 1)! = (p - 1) * ((p - 2) * ((p - 3) * ((p - 4) * ((p - 5) * (p - 6)!)))) := by
    have h1 : p - 1 = (p - 2) + 1 := by omega
    have h2 : p - 2 = (p - 3) + 1 := by omega
    have h3 : p - 3 = (p - 4) + 1 := by omega
    have h4 : p - 4 = (p - 5) + 1 := by omega
    have h5 : p - 5 = (p - 6) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
    conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
    conv_lhs => rw [h3, Nat.factorial_succ, ← h3]
    conv_lhs => rw [h4, Nat.factorial_succ, ← h4]
    conv_lhs => rw [h5, Nat.factorial_succ, ← h5]
  have h120fac : (120 : ZMod p) * ((p - 6)! : ZMod p) = 1 := by
    have hcast := congrArg (Nat.cast (R := ZMod p)) hfac_eq
    simp only [Nat.cast_mul, ZMod.wilsons_lemma p] at hcast
    have hm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hm2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
    have hm3 : ((p - 3 : ℕ) : ZMod p) = -3 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
    have hm4 : ((p - 4 : ℕ) : ZMod p) = -4 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
    have hm5 : ((p - 5 : ℕ) : ZMod p) = -5 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
    rw [hm1, hm2, hm3, hm4, hm5] at hcast
    linear_combination hcast
  have hmul15 : (15 : ZMod p) * ((8 * a (p - 6) + 1 : ℕ) : ZMod p) = (16 : ZMod p) := by
    unfold a
    push_cast
    linear_combination h120fac
  intro hsq
  have hsq15 : IsSquare ((15 : ℤ) : ZMod p) := by
    obtain ⟨y, hy⟩ := hsq
    have h4ne : (4 : ZMod p) ≠ 0 := by
      intro h40
      have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h40)
      have hle : p ≤ 4 := Nat.le_of_dvd (by omega) hdvd
      omega
    refine ⟨(4 : ZMod p)⁻¹ * ((15 : ZMod p) * y), ?_⟩
    have hinv : (4 : ZMod p)⁻¹ * (4 : ZMod p) = 1 := inv_mul_cancel₀ h4ne
    have h15eq : ((15 : ℤ) : ZMod p) = (15 : ZMod p) := by norm_num
    rw [h15eq]
    calc
      (15 : ZMod p) = (4 : ZMod p)⁻¹ * (4 : ZMod p) * ((4 : ZMod p)⁻¹ * (4 : ZMod p)) * (15 : ZMod p) := by
        rw [hinv]; ring
      _ = (4 : ZMod p)⁻¹ * (4 : ZMod p)⁻¹ * ((15 : ZMod p) * (16 : ZMod p)) := by ring
      _ = (4 : ZMod p)⁻¹ * (4 : ZMod p)⁻¹ *
            ((15 : ZMod p) * ((15 : ZMod p) * ((8 * a (p - 6) + 1 : ℕ) : ZMod p))) := by
        rw [← hmul15]
      _ = (4 : ZMod p)⁻¹ * (4 : ZMod p)⁻¹ * ((15 : ZMod p) * ((15 : ZMod p) * (y * y))) := by
        rw [hy]
      _ = ((4 : ZMod p)⁻¹ * ((15 : ZMod p) * y)) * ((4 : ZMod p)⁻¹ * ((15 : ZMod p) * y)) := by
        ring
  have hleg15 : legendreSym p (15 : ℤ) = -1 := by
    rw [show (15 : ℤ) = 3 * 5 by norm_num, legendreSym.mul]
    have hqr3 := legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by decide) hp2
    have hqr5 := legendreSym.quadratic_reciprocity' (p := 5) (q := p) (by decide) hp2
    have h32 : (3 : ℕ) / 2 = 1 := by decide
    have h52 : (5 : ℕ) / 2 = 2 := by decide
    rw [h32, one_mul, Nat.cast_ofNat] at hqr3
    rw [h52, pow_mul, show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow, one_mul, Nat.cast_ofNat] at hqr5
    rw [hqr3, hqr5, ← ZMod.χ₄_eq_neg_one_pow hodd, ZMod.χ₄_nat_eq_if_mod_four,
      legendreSym_mod_nat (p := 3) p, legendreSym_mod_nat (p := 5) p]
    have h2 : p % 2 = (p % 60) % 2 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 60)).symm
    have h4 : p % 4 = (p % 60) % 4 := (Nat.mod_mod_of_dvd p (by decide : 4 ∣ 60)).symm
    have h3 : p % 3 = (p % 60) % 3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 60)).symm
    have h5 : p % 5 = (p % 60) % 5 := (Nat.mod_mod_of_dvd p (by decide : 5 ∣ 60)).symm
    rw [h2, h4, h3, h5]
    rcases hmod with h | h | h | h | h | h | h | h <;> rw [h] <;>
      norm_num [leg3_one, leg3_two, leg5_one, leg5_two, leg5_three, leg5_four]
  exact (legendreSym.eq_neg_one_iff p).mp hleg15 hsq15

/-- Elementary Euclid proof: there are arbitrarily large primes `p ≡ 2 (mod 3)`. -/
theorem exists_prime_gt_mod_three_eq_two (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p % 3 = 2 := by
  let M : ℕ := 3 * (max N 4)! - 1
  have hfac_ge : 24 ≤ (max N 4)! := by
    have := Nat.factorial_le (le_max_right N 4)
    norm_num at this
    exact this
  have hM_mod : M % 3 = 2 := by
    dsimp only [M]
    omega
  have hex : ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm2
      have hm2_ge : 2 ≤ m := by omega
      by_cases hmp : m.Prime
      · exact ⟨m, hmp, dvd_rfl, hm2⟩
      · let q := m.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqdvd : q ∣ m := Nat.minFac_dvd m
        have hq_ne3 : q % 3 ≠ 0 := by
          intro hq0
          have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero hq0
          have h3m : 3 ∣ m := h3q.trans hqdvd
          omega
        by_cases hq2 : q % 3 = 2
        · exact ⟨q, hqp, hqdvd, hq2⟩
        · have hq1 : q % 3 = 1 := by omega
          have hlt : m / q < m := Nat.div_lt_self (by omega) hqp.one_lt
          have hdiv_mod : (m / q) % 3 = 2 := by
            have hmul : q * (m / q) = m := Nat.mul_div_cancel' hqdvd
            have hmod := congrArg (· % 3) hmul
            rw [Nat.mul_mod, hq1, one_mul, Nat.mod_mod, hm2] at hmod
            exact hmod
          obtain ⟨p, hp, hpdvd, hp2⟩ := ih (m / q) hlt hdiv_mod
          exact ⟨p, hp, hpdvd.trans (Nat.div_dvd_of_dvd hqdvd), hp2⟩
  obtain ⟨p, hp, hpdvd, hp2⟩ := hex M hM_mod
  refine ⟨p, ?_, hp, hp2⟩
  by_contra hle
  have hpN : p ≤ N := Nat.le_of_not_lt hle
  have hpm : p ≤ max N 4 := le_trans hpN (le_max_left N 4)
  have hpfac : p ∣ 3 * (max N 4)! := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpm) 3
  have hp1 : p ∣ 3 * (max N 4)! - M := Nat.dvd_sub hpfac hpdvd
  have hsub : 3 * (max N 4)! - M = 1 := by dsimp only [M]; omega
  rw [hsub] at hp1
  exact hp.not_dvd_one hp1

/-- **Unconditional Infinitude Corollary:** There are infinitely many non-triangular factorials
(explicitly realized by the Wilson–QR family `n = p - 3` with `p ≡ 2 (mod 3)`). -/
theorem infinite_non_triangular_factorials :
    Set.Infinite {n : ℕ | ¬ IsTriangular (a n)} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hp_gt, hp, hp2⟩ := exists_prime_gt_mod_three_eq_two (N + 4)
  exact ⟨p - 3, not_isTriangular_factorial_prime_sub_three hp (by omega) hp2, by omega⟩

/-! ### Section 3: Pure-Kernel Euler-Criterion QNR Engine & Complete Resolution `n ≤ 100` -/

private def isPrimeBounded (p s : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < (s + 1) * (s + 1)) &&
    (List.range (s + 1)).all fun m => decide (m < 2) || decide (p ≤ m) || (p % m != 0)

private lemma prime_of_isPrimeBounded {p s : ℕ} (h : isPrimeBounded p s = true) : p.Prime := by
  unfold isPrimeBounded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨hp2, hlt⟩, hall⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun m hm2 hmp hdvd => ?_⟩
  by_cases hms : m ≤ s
  · have hmem : m ∈ List.range (s + 1) := List.mem_range.mpr (by omega)
    rcases hall m hmem with (h1 | h2) | hne
    · omega
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · let q := p / m
    have hmq : m * q = p := Nat.mul_div_cancel' hdvd
    have hq2 : 2 ≤ q := by nlinarith
    have hqp : q < p := by nlinarith
    have hqs : q ≤ s := by
      by_contra hqgt
      have hsq : (s + 1) * (s + 1) ≤ m * q := by nlinarith
      omega
    have hqdvd : q ∣ p := ⟨m, by rw [mul_comm]; exact hmq.symm⟩
    have hmem : q ∈ List.range (s + 1) := List.mem_range.mpr (by omega)
    rcases hall q hmem with (h1 | h2) | hne
    · omega
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hqdvd)

/-- Pure-`Nat` modular factorial `n! % p`. -/
def factMod (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n + 1 => ((n + 1) * factMod p n) % p

private lemma factMod_zmod (p n : ℕ) : ((factMod p n : ℕ) : ZMod p) = ((n ! : ℕ) : ZMod p) := by
  induction n with
  | zero =>
    simp only [factMod, Nat.factorial_zero]
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod 1 p
  | succ n ih =>
    simp only [factMod, Nat.factorial_succ]
    rw [ZMod.natCast_eq_natCast_iff'] at ih ⊢
    rw [Nat.mod_mod, Nat.mul_mod, ih, ← Nat.mul_mod]

/-- Structurally recursive binary modular exponentiation `b ^ e % m` with depth `f`. -/
def powModFuel (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | f + 1, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel b f (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * b) % m

private lemma powModFuel_eq (b m : ℕ) :
    ∀ f e : ℕ, e < 2 ^ f → powModFuel b f e m = b ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | f + 1, e, he => by
    unfold powModFuel
    split_ifs with he0 hev
    · subst he0; simp
    · have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      rw [powModFuel_eq b m f (e / 2) hhalf]
      have h2 : e = 2 * (e / 2) := by omega
      conv_rhs => rw [h2, two_mul, pow_add]
      rw [Nat.mul_mod]
    · have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      rw [powModFuel_eq b m f (e / 2) hhalf]
      have h2 : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [h2, pow_succ, two_mul, pow_add]
      change ((b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m * b) % m =
        (b ^ (e / 2) * b ^ (e / 2) * b) % m
      rw [← Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2)) m,
        Nat.mul_mod ((b ^ (e / 2) * b ^ (e / 2)) % m) b m, Nat.mod_mod, ← Nat.mul_mod]

/-- Decidable Euler-criterion QNR witness check for `8 * n! + 1 (mod p)`. -/
def isQNRWitness (n p : ℕ) : Bool :=
  let v := (8 * factMod p n + 1) % p
  decide (p / 2 < 256) && (v != 0) && (powModFuel v 8 (p / 2) p != 1)

private lemma not_isTriangular_factorial_of_qnr_witness {n p : ℕ} (hp : p.Prime)
    (hw : isQNRWitness n p = true) :
    ¬ IsTriangular (a n) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold isQNRWitness at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hw
  obtain ⟨⟨hlt, hv0⟩, hpow1⟩ := hw
  apply not_isTriangular_factorial_of_zmod_not_sq (p := p)
  have hcast : ((8 * a n + 1 : ℕ) : ZMod p) = (((8 * factMod p n + 1) % p : ℕ) : ZMod p) := by
    unfold a
    rw [ZMod.natCast_eq_natCast_iff']
    have hf := (ZMod.natCast_eq_natCast_iff' _ _ p).mp (factMod_zmod p n)
    rw [Nat.mod_mod, Nat.add_mod, Nat.mul_mod, ← hf, ← Nat.mul_mod, ← Nat.add_mod]
  rw [hcast]
  have hne0 : (((8 * factMod p n + 1) % p : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ (8 * factMod p n + 1) % p := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hmod0 : ((8 * factMod p n + 1) % p) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.mod_mod] at hmod0
    exact hv0 hmod0
  rw [ZMod.euler_criterion p hne0]
  intro h1
  apply hpow1
  rw [powModFuel_eq _ _ 8 (p / 2) (by norm_num; exact hlt)]
  have h1' : ((((8 * factMod p n + 1) % p) ^ (p / 2) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa [Nat.cast_pow, Nat.cast_one] using h1
  rw [ZMod.natCast_eq_natCast_iff'] at h1'
  rw [h1', Nat.mod_eq_of_lt hp.one_lt]

/-- Certified table of `97` prime quadratic-nonresidue witnesses `p ≤ 109` for all
`n ∈ [0, 100] \ {0, 1, 3, 5}`. -/
def qnrWitnessTable100 : List (ℕ × ℕ) :=
  [(2, 3), (4, 5), (6, 11), (7, 11), (8, 11), (9, 13), (10, 17), (11, 19), (12, 13), (13, 19),
   (14, 17), (15, 19), (16, 17), (17, 23), (18, 19), (19, 23), (20, 23), (21, 29), (22, 31),
   (23, 29), (24, 31), (25, 29), (26, 29), (27, 31), (28, 37), (29, 37), (30, 31), (31, 37),
   (32, 37), (33, 41), (34, 41), (35, 41), (36, 41), (37, 47), (38, 41), (39, 61), (40, 41),
   (41, 47), (42, 53), (43, 53), (44, 47), (45, 53), (46, 47), (47, 59), (48, 59), (49, 53),
   (50, 53), (51, 59), (52, 71), (53, 61), (54, 59), (55, 71), (56, 59), (57, 61), (58, 59),
   (59, 89), (60, 61), (61, 73), (62, 73), (63, 73), (64, 79), (65, 73), (66, 73), (67, 71),
   (68, 71), (69, 73), (70, 79), (71, 103), (72, 73), (73, 79), (74, 79), (75, 83), (76, 83),
   (77, 83), (78, 83), (79, 103), (80, 83), (81, 89), (82, 83), (83, 89), (84, 89), (85, 97),
   (86, 89), (87, 101), (88, 89), (89, 101), (90, 97), (91, 97), (92, 103), (93, 97), (94, 107),
   (95, 101), (96, 97), (97, 109), (98, 101), (99, 103), (100, 101)]

private lemma qnrWitnessTable100_valid :
    qnrWitnessTable100.all (fun x => isPrimeBounded x.2 10 && isQNRWitness x.1 x.2) = true := by
  decide +kernel

private lemma qnrWitnessTable100_covers :
    ∀ n : Fin 101, n.val = 0 ∨ n.val = 1 ∨ n.val = 3 ∨ n.val = 5 ∨
      (qnrWitnessTable100.any fun x => x.1 == n.val) = true := by
  decide +kernel

/-- **Complete Pure-Kernel Resolution Through `100!` (`158` Decimal Digits):**
For every `0 ≤ n ≤ 100`, `n !` is triangular if and only if `n ! ∈ {1, 6, 120}`
(i.e. `n ∈ {0, 1, 3, 5}`). -/
theorem triangular_factorials_of_le_hundred (n : ℕ) (hn : n ≤ 100) :
    IsTriangular (a n) ↔ a n = 1 ∨ a n = 6 ∨ a n = 120 := by
  constructor
  · intro ht
    have hcov := qnrWitnessTable100_covers ⟨n, by omega⟩
    rcases hcov with h0 | h1 | h3 | h5 | hany
    · rw [factorial_eq_one_six_120_iff]; exact Or.inl h0
    · rw [factorial_eq_one_six_120_iff]; exact Or.inr (Or.inl h1)
    · rw [factorial_eq_one_six_120_iff]; exact Or.inr (Or.inr (Or.inl h3))
    · rw [factorial_eq_one_six_120_iff]; exact Or.inr (Or.inr (Or.inr h5))
    · exfalso
      rw [List.any_eq_true] at hany
      obtain ⟨⟨m, p⟩, hmem, hmn⟩ := hany
      simp only [beq_iff_eq] at hmn
      subst hmn
      have hall := List.all_eq_true.mp qnrWitnessTable100_valid (m, p) hmem
      simp only [Bool.and_eq_true] at hall
      exact not_isTriangular_factorial_of_qnr_witness (prime_of_isPrimeBounded hall.1) hall.2 ht
  · exact isTriangular_factorial_of_mem_small n

end OeisA142.Track14
