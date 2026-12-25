import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Structure Theory of OEIS A111035 (Integral Fibonacci Means / Luca–Marques Q1.20)

This module provides a self-contained, pure-kernel Lean `4.33.1` formalization
(zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}`
only) of the five structure theorems for OEIS **A111035** (`m ≥ 1` such that
`m ∣ ∑_{k=1}^m F_k = F_{m+2} - 1`), along with the foundational `FibMod` library
(Pisano periods `π(n)`, entry points `z(n)`, Wall's evenness theorem, Vinson's theorem,
Frobenius period bounds, and Wall `p`-adic prime-power lifting).

## Epistemic Status (`MATH-INV-01`)
Luca–Marques / Mandal–Mohan Question 1.20 (whether three consecutive integers lie in `A111035`)
remains **strictly open**. This module formalizes our five original structure theorems
governing `A111035`, including a strengthened version of Theorem 3.
-/

namespace FibonacciMeansA111035

open Matrix Finset

/-! ## Section 1: Exact Verbatim Definition of `A111035` & Basic Identities -/

/-- Exact verbatim definition matching upstream `three-consecutive-integral-fibonacci-means`
and OEIS A111035: `m > 0` divides the sum of the first `m` Fibonacci numbers. -/
def HasIntegralFibonacciMean (m : ℕ) : Prop :=
  0 < m ∧ m ∣ ∑ k ∈ Finset.Icc 1 m, Nat.fib k

/-- Membership in OEIS A111035. -/
abbrev InA111035 (m : ℕ) : Prop := HasIntegralFibonacciMean m

/-- The Lucas sequence extended to all integers: `L_n = F_{n+1} + F_{n-1}`. -/
def lucas (n : ℤ) : ℤ := Int.fib (n + 1) + Int.fib (n - 1)

theorem sum_Icc_fib (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, Nat.fib k = Nat.fib (m + 2) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hpos : 1 ≤ Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have heq : m + 1 + 2 = m + 3 := by omega
    rw [heq]
    omega

theorem inA111035_iff_dvd_fib_sub_one (m : ℕ) :
    InA111035 m ↔ 0 < m ∧ m ∣ Nat.fib (m + 2) - 1 := by
  simp only [InA111035, HasIntegralFibonacciMean, sum_Icc_fib]

theorem inA111035_iff_int_dvd (m : ℕ) :
    InA111035 m ↔ 0 < m ∧ (m : ℤ) ∣ Int.fib (m + 2) - 1 := by
  rw [inA111035_iff_dvd_fib_sub_one]
  refine and_congr_right fun _ => ?_
  have h1 : 1 ≤ Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
  have hcast : ((Nat.fib (m + 2) - 1 : ℕ) : ℤ) = Int.fib (m + 2) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
    have : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; rfl
    rw [← this, Int.fib_natCast]
  rw [← hcast, Int.ofNat_dvd]

theorem inA111035_iff_zmod (m : ℕ) :
    InA111035 m ↔ 0 < m ∧ (Int.fib (m + 2) : ZMod m) = 1 := by
  rw [inA111035_iff_int_dvd]
  refine and_congr_right fun _ => ?_
  rw [← sub_eq_zero]
  have hsub : ((Int.fib (m + 2) - 1 : ℤ) : ZMod m) = (Int.fib (m + 2) : ZMod m) - 1 := by
    push_cast; rfl
  rw [← hsub, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma prime_pow_factorization_dvd_iff {m : ℕ} (hm : 0 < m) (x : ℤ) :
    (m : ℤ) ∣ x ↔ ∀ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℤ) ∣ x := by
  constructor
  · intro h p hp
    have hdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
    exact dvd_trans (Int.ofNat_dvd.mpr hdvd) h
  · intro h
    have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
      Nat.prod_factorization_pow_eq_self hm.ne'
    have hprod_int : (∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℤ)) = (m : ℤ) := by
      rw [← Nat.cast_prod, hprod]
    rw [← hprod_int]
    refine Finset.prod_dvd_of_coprime ?_ h
    intro p hp q hq hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hcop : Nat.Coprime (p ^ m.factorization p) (q ^ m.factorization q) :=
      ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
    exact hcop.isCoprime

theorem inA111035_iff_prime_pow {m : ℕ} (hm : 0 < m) :
    InA111035 m ↔
      ∀ p ∈ m.primeFactors, (Int.fib (m + 2) : ZMod (p ^ m.factorization p)) = 1 := by
  rw [inA111035_iff_int_dvd]
  simp only [hm, true_and, prime_pow_factorization_dvd_iff hm]
  refine forall₂_congr fun p _ => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]

/-! ### Exact Fibonacci–Lucas Factorization Lens (All `k : ℤ`) -/

private lemma fib_cassini_even (n : ℤ) (hn : Even n) :
    Int.fib (n + 1) * Int.fib (n - 1) - Int.fib n ^ 2 = 1 := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq n
  obtain ⟨k, rfl⟩ := hn
  have habs : Even (k + k).natAbs := Nat.even_iff.mpr (by omega)
  rw [habs.neg_one_pow] at h
  exact h

private lemma fib_cassini_odd (n : ℤ) (hn : Odd n) :
    Int.fib (n + 1) * Int.fib (n - 1) - Int.fib n ^ 2 = -1 := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq n
  obtain ⟨k, rfl⟩ := hn
  have habs : Odd (2 * k + 1).natAbs := Nat.odd_iff.mpr (by omega)
  rw [habs.neg_one_pow] at h
  exact h

theorem fib_4k_sub_one (k : ℤ) :
    Int.fib (4 * k) - 1 = Int.fib (2 * k + 1) * lucas (2 * k - 1) := by
  have hadd : Int.fib (4 * k) =
      Int.fib (2 * k) * Int.fib (2 * k - 1) + Int.fib (2 * k + 1) * Int.fib (2 * k) := by
    have h := Int.fib_add (2 * k + 1) (2 * k - 1)
    have h1 : (2 * k + 1) + (2 * k - 1) = 4 * k := by ring
    have h2 : (2 * k + 1) - 1 = 2 * k := by ring
    have h3 : (2 * k - 1) + 1 = 2 * k := by ring
    rw [h1, h2, h3] at h
    exact h
  have hcas := fib_cassini_even (2 * k) ⟨k, by ring⟩
  have hrec : Int.fib (2 * k) = Int.fib (2 * k - 2) + Int.fib (2 * k - 1) := by
    have := Int.fib_add_two (2 * k - 2)
    have h1 : 2 * k - 2 + 2 = 2 * k := by ring
    have h2 : 2 * k - 2 + 1 = 2 * k - 1 := by ring
    rw [h1, h2] at this
    exact this
  have hrec2 : Int.fib (2 * k + 1) = Int.fib (2 * k - 1) + Int.fib (2 * k) := by
    have := Int.fib_add_two (2 * k - 1)
    have h1 : 2 * k - 1 + 2 = 2 * k + 1 := by ring
    have h2 : 2 * k - 1 + 1 = 2 * k := by ring
    rw [h1, h2] at this
    exact this
  unfold lucas
  have h3 : 2 * k - 1 + 1 = 2 * k := by ring
  have h4 : 2 * k - 1 - 1 = 2 * k - 2 := by ring
  rw [h3, h4, hadd]
  linear_combination hcas + Int.fib (2 * k + 1) * hrec - Int.fib (2 * k) * hrec2

theorem fib_4k_add_1_sub_one (k : ℤ) :
    Int.fib (4 * k + 1) - 1 = Int.fib (2 * k) * lucas (2 * k + 1) := by
  have hadd : Int.fib (4 * k + 1) =
      Int.fib (2 * k) * Int.fib (2 * k) + Int.fib (2 * k + 1) * Int.fib (2 * k + 1) := by
    have h := Int.fib_add (2 * k + 1) (2 * k)
    have h1 : (2 * k + 1) + 2 * k = 4 * k + 1 := by ring
    have h2 : (2 * k + 1) - 1 = 2 * k := by ring
    rw [h1, h2] at h
    exact h
  have hcas := fib_cassini_odd (2 * k + 1) ⟨k, by ring⟩
  unfold lucas
  have h1 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
  have h2 : 2 * k + 1 - 1 = 2 * k := by ring
  rw [h1, h2, hadd]
  rw [h1, h2] at hcas
  linear_combination -hcas

theorem fib_4k_add_2_sub_one (k : ℤ) :
    Int.fib (4 * k + 2) - 1 = Int.fib (2 * k) * lucas (2 * k + 2) := by
  have hadd : Int.fib (4 * k + 2) =
      Int.fib (2 * k) * Int.fib (2 * k + 1) + Int.fib (2 * k + 1) * Int.fib (2 * k + 2) := by
    have h := Int.fib_add (2 * k + 1) (2 * k + 1)
    have h1 : (2 * k + 1) + (2 * k + 1) = 4 * k + 2 := by ring
    have h2 : (2 * k + 1) - 1 = 2 * k := by ring
    have h3 : (2 * k + 1) + 1 = 2 * k + 2 := by ring
    rw [h1, h2, h3] at h
    exact h
  have hcas := fib_cassini_odd (2 * k + 1) ⟨k, by ring⟩
  have hrec1 : Int.fib (2 * k + 2) = Int.fib (2 * k) + Int.fib (2 * k + 1) :=
    Int.fib_add_two (2 * k)
  have hrec2 : Int.fib (2 * k + 3) = Int.fib (2 * k + 1) + Int.fib (2 * k + 2) := by
    have := Int.fib_add_two (2 * k + 1)
    have h1 : 2 * k + 1 + 2 = 2 * k + 3 := by ring
    have h2 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
    rw [h1, h2] at this
    exact this
  unfold lucas
  have h1 : 2 * k + 2 + 1 = 2 * k + 3 := by ring
  have h2 : 2 * k + 2 - 1 = 2 * k + 1 := by ring
  have h3 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
  have h4 : 2 * k + 1 - 1 = 2 * k := by ring
  rw [h1, h2, hadd]
  rw [h3, h4] at hcas
  linear_combination -hcas + Int.fib (2 * k + 1) * hrec1 - Int.fib (2 * k) * hrec2

theorem fib_4k_add_3_sub_one (k : ℤ) :
    Int.fib (4 * k + 3) - 1 = Int.fib (2 * k + 2) * lucas (2 * k + 1) := by
  have hadd : Int.fib (4 * k + 3) =
      Int.fib (2 * k + 1) * Int.fib (2 * k + 1) + Int.fib (2 * k + 2) * Int.fib (2 * k + 2) := by
    have h := Int.fib_add (2 * k + 2) (2 * k + 1)
    have h1 : (2 * k + 2) + (2 * k + 1) = 4 * k + 3 := by ring
    have h2 : (2 * k + 2) - 1 = 2 * k + 1 := by ring
    have h3 : (2 * k + 1) + 1 = 2 * k + 2 := by ring
    rw [h1, h2, h3] at h
    exact h
  have hcas := fib_cassini_odd (2 * k + 1) ⟨k, by ring⟩
  unfold lucas
  have h1 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
  have h2 : 2 * k + 1 - 1 = 2 * k := by ring
  rw [h1, h2, hadd]
  rw [h1, h2] at hcas
  linear_combination -hcas

/-! ## Section 2: `FibMod` — Fibonacci Matrix Group `GL₂(ZMod n)`, Pisano Period & Entry Point -/

/-- The Fibonacci matrix `Q = [[1, 1], [1, 0]]` over `ℤ`. -/
def fibMatInt : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

/-- The inverse of `Q` over `ℤ`: `Q⁻¹ = [[0, 1], [1, -1]]`. -/
def fibMatInvInt : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -1]

lemma fibMatInt_mul_inv : fibMatInt * fibMatInvInt = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma fibMatInvInt_mul : fibMatInvInt * fibMatInt = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `Q` as a unit in `Matrix (Fin 2) (Fin 2) ℤ`. -/
def fibUnitInt : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ⟨fibMatInt, fibMatInvInt, fibMatInt_mul_inv, fibMatInvInt_mul⟩

lemma fibUnitInt_val : (fibUnitInt : Matrix (Fin 2) (Fin 2) ℤ) = fibMatInt := rfl

lemma fibUnitInt_inv_val :
    ((fibUnitInt⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) =
      fibMatInvInt := rfl

private lemma mat2_mul {R : Type*} [Semiring R] (a b c d e f g h : R) :
    !![a, b; c, d] * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma natCast_mat_eq_smul {R : Type*} [Semiring R] (n : ℕ) :
    (n : Matrix (Fin 2) (Fin 2) R) = (n : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul R]

private lemma mat2_eq_iff {R : Type*} (a b c d e f g h : R) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) = !![e, f; g, h] ↔
      a = e ∧ b = f ∧ c = g ∧ d = h := by
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congr_fun (congr_fun heq 0) 0
    · simpa using congr_fun (congr_fun heq 0) 1
    · simpa using congr_fun (congr_fun heq 1) 0
    · simpa using congr_fun (congr_fun heq 1) 1
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem fibUnitInt_zpow (k : ℤ) :
    ((fibUnitInt ^ k : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![Int.fib (k + 1), Int.fib k; Int.fib k, Int.fib (k - 1)] := by
  induction k using Int.induction_on with
  | zero =>
    simp only [zpow_zero, Units.val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, fibUnitInt_val, fibMatInt, mat2_mul, mat2_eq_iff]
    refine ⟨?_, by ring, ?_, ?_⟩
    · have h := Int.fib_add_two (k : ℤ)
      have h1 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rw [h1, h]; ring
    · have h := Int.fib_add_two ((k : ℤ) - 1)
      have h1 : (k : ℤ) - 1 + 2 = (k : ℤ) + 1 := by ring
      have h2 : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
      rw [h1, h2] at h
      rw [h]; ring
    · have h : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      rw [h]; ring
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, fibUnitInt_inv_val, fibMatInvInt, mat2_mul, mat2_eq_iff]
    refine ⟨?_, ?_, by ring, ?_⟩
    · have h : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      rw [h]; ring
    · have h := Int.fib_add_two (-(k : ℤ) - 1)
      have h1 : -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 := by ring
      have h2 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      rw [h1, h2] at h
      linear_combination h
    · have h := Int.fib_add_two (-(k : ℤ) - 2)
      have h1 : -(k : ℤ) - 2 + 2 = -(k : ℤ) := by ring
      have h2 : -(k : ℤ) - 2 + 1 = -(k : ℤ) - 1 := by ring
      have h3 : -(k : ℤ) - 1 - 1 = -(k : ℤ) - 2 := by ring
      rw [h1, h2] at h
      rw [h3]
      linear_combination h

/-- Reduction of `Q` modulo `n` as a unit in `Matrix (Fin 2) (Fin 2) (ZMod n)`. -/
def fibUnitMod (n : ℕ) : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ :=
  Units.map ((Int.castRingHom (ZMod n)).mapMatrix.toMonoidHom) fibUnitInt

lemma fibUnitMod_val (n : ℕ) :
    ((fibUnitMod n : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod n)) =
      !![(1 : ZMod n), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fibUnitMod, fibUnitInt, fibMatInt]

theorem fibUnitMod_zpow (n : ℕ) (k : ℤ) :
    ((fibUnitMod n ^ k : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod n)) =
      !![(Int.fib (k + 1) : ZMod n), (Int.fib k : ZMod n);
         (Int.fib k : ZMod n), (Int.fib (k - 1) : ZMod n)] := by
  have hmap : fibUnitMod n ^ k =
      Units.map ((Int.castRingHom (ZMod n)).mapMatrix.toMonoidHom) (fibUnitInt ^ k) := by
    rw [fibUnitMod, map_zpow]
  rw [hmap, Units.coe_map]
  change ((Int.castRingHom (ZMod n)).mapMatrix)
      ((fibUnitInt ^ k : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) = _
  rw [fibUnitInt_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem fibUnitMod_pow (n k : ℕ) :
    ((fibUnitMod n ^ k : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod n)) =
      !![(Int.fib ((k : ℤ) + 1) : ZMod n), (Int.fib k : ZMod n);
         (Int.fib k : ZMod n), (Int.fib ((k : ℤ) - 1) : ZMod n)] := by
  simpa using fibUnitMod_zpow n (k : ℤ)

lemma fibUnitMod_det (n : ℕ) :
    Matrix.det ((fibUnitMod n : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) :
      Matrix (Fin 2) (Fin 2) (ZMod n)) = -1 := by
  rw [fibUnitMod_val, Matrix.det_fin_two]
  simp

lemma fibUnitMod_pow_det (n k : ℕ) :
    Matrix.det ((fibUnitMod n ^ k : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) :
      Matrix (Fin 2) (Fin 2) (ZMod n)) = (-1 : ZMod n) ^ k := by
  rw [Units.val_pow_eq_pow_val, Matrix.det_pow, fibUnitMod_det]

/-- The Pisano period `π(n)`: multiplicative order of `Q` in `GL₂(ZMod n)`. -/
noncomputable def pisanoPeriod (n : ℕ) : ℕ := orderOf (fibUnitMod n)

theorem pisanoPeriod_pos {n : ℕ} (hn : 0 < n) : 0 < pisanoPeriod n := by
  have : NeZero n := ⟨hn.ne'⟩
  exact orderOf_pos (fibUnitMod n)

theorem pisanoPeriod_int_dvd_iff {n : ℕ} (k : ℤ) :
    (pisanoPeriod n : ℤ) ∣ k ↔
      (Int.fib k : ZMod n) = 0 ∧ (Int.fib (k + 1) : ZMod n) = 1 := by
  rw [pisanoPeriod, orderOf_dvd_iff_zpow_eq_one, Units.ext_iff, Units.val_one, fibUnitMod_zpow]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h01 := congr_fun (congr_fun h 0) 1
      simpa using h01
    · have h00 := congr_fun (congr_fun h 0) 0
      simpa using h00
  · rintro ⟨h0, h1⟩
    have hrec : Int.fib (k + 1) = Int.fib (k - 1) + Int.fib k := by
      have := Int.fib_add_two (k - 1)
      have ha : k - 1 + 2 = k + 1 := by ring
      have hb : k - 1 + 1 = k := by ring
      rw [ha, hb] at this
      exact this
    have hm1 : (Int.fib (k - 1) : ZMod n) = 1 := by
      have hcast : (Int.fib (k + 1) : ZMod n) =
          (Int.fib (k - 1) : ZMod n) + (Int.fib k : ZMod n) := by
        rw [hrec]; push_cast; rfl
      rw [h1, h0, add_zero] at hcast
      exact hcast.symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, hm1]

theorem pisanoPeriod_dvd_iff {n k : ℕ} :
    pisanoPeriod n ∣ k ↔
      (Nat.fib k : ZMod n) = 0 ∧ (Nat.fib (k + 1) : ZMod n) = 1 := by
  have h := pisanoPeriod_int_dvd_iff (n := n) (k : ℤ)
  rw [Int.ofNat_dvd] at h
  have h1 : (Int.fib (k : ℤ) : ZMod n) = (Nat.fib k : ZMod n) := by
    rw [Int.fib_natCast]; simp
  have h2 : (Int.fib ((k : ℤ) + 1) : ZMod n) = (Nat.fib (k + 1) : ZMod n) := by
    have : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
    rw [← this, Int.fib_natCast]; simp
  rw [h1, h2] at h
  exact h

/-- Purity & State Uniqueness on the Fibonacci orbit mod `n`:
two states `(F_r, F_{r+1})` and `(F_s, F_{s+1})` coincide mod `n` iff `π(n) ∣ r - s`. -/
theorem fib_state_eq_iff_pisanoPeriod_dvd {n : ℕ} (r s : ℤ) :
    ((Int.fib r : ZMod n) = (Int.fib s : ZMod n) ∧
      (Int.fib (r + 1) : ZMod n) = (Int.fib (s + 1) : ZMod n)) ↔
      (pisanoPeriod n : ℤ) ∣ r - s := by
  rw [pisanoPeriod, orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one,
      Units.ext_iff, fibUnitMod_zpow, fibUnitMod_zpow]
  constructor
  · rintro ⟨hr, hr1⟩
    have hrec_r : Int.fib (r + 1) = Int.fib (r - 1) + Int.fib r := by
      have := Int.fib_add_two (r - 1)
      have ha : r - 1 + 2 = r + 1 := by ring
      have hb : r - 1 + 1 = r := by ring
      rw [ha, hb] at this; exact this
    have hrec_s : Int.fib (s + 1) = Int.fib (s - 1) + Int.fib s := by
      have := Int.fib_add_two (s - 1)
      have ha : s - 1 + 2 = s + 1 := by ring
      have hb : s - 1 + 1 = s := by ring
      rw [ha, hb] at this; exact this
    have hm1 : (Int.fib (r - 1) : ZMod n) = (Int.fib (s - 1) : ZMod n) := by
      have hcr : (Int.fib (r + 1) : ZMod n) =
          (Int.fib (r - 1) : ZMod n) + (Int.fib r : ZMod n) := by
        rw [hrec_r]; push_cast; rfl
      have hcs : (Int.fib (s + 1) : ZMod n) =
          (Int.fib (s - 1) : ZMod n) + (Int.fib s : ZMod n) := by
        rw [hrec_s]; push_cast; rfl
      rw [hr, hr1] at hcr
      exact add_right_cancel (hcr.symm.trans hcs)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hr, hr1, hm1]
  · intro h
    refine ⟨?_, ?_⟩
    · have h01 := congr_fun (congr_fun h 0) 1; simpa using h01
    · have h00 := congr_fun (congr_fun h 0) 0; simpa using h00

/-- Periodicity of `Int.fib` modulo `n` along multiples of `pisanoPeriod n`. -/
theorem fib_mod_eq_of_pisanoPeriod_dvd {n : ℕ} {r s : ℤ} (h : (pisanoPeriod n : ℤ) ∣ r - s) :
    (Int.fib r : ZMod n) = (Int.fib s : ZMod n) :=
  ((fib_state_eq_iff_pisanoPeriod_dvd r s).mpr h).1

/-- Divisibility monotonicity: `d ∣ n → π(d) ∣ π(n)`. -/
theorem pisanoPeriod_dvd_of_dvd {d n : ℕ} (hd : d ∣ n) : pisanoPeriod d ∣ pisanoPeriod n := by
  let f : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ →* (Matrix (Fin 2) (Fin 2) (ZMod d))ˣ :=
    Units.map ((ZMod.castHom hd (ZMod d)).mapMatrix.toMonoidHom)
  have hf : f (fibUnitMod n) = fibUnitMod d := by
    apply Units.ext
    ext i j
    have hcomp : (ZMod.castHom hd (ZMod d)).comp (Int.castRingHom (ZMod n)) =
        Int.castRingHom (ZMod d) := Subsingleton.elim _ _
    have hval : ((f (fibUnitMod n) : (Matrix (Fin 2) (Fin 2) (ZMod d))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod d)) i j =
        (ZMod.castHom hd (ZMod d)) ((Int.castRingHom (ZMod n)) (fibMatInt i j)) := rfl
    rw [hval]
    exact RingHom.congr_fun hcomp (fibMatInt i j)
  rw [pisanoPeriod, pisanoPeriod, ← hf]
  exact orderOf_map_dvd f (fibUnitMod n)

/-- **Wall's Evenness Theorem**: `π(n)` is even for every `n > 2`. -/
theorem wall_even {n : ℕ} (hn : 2 < n) : Even (pisanoPeriod n) := by
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  have hpow : fibUnitMod n ^ pisanoPeriod n = 1 := pow_orderOf_eq_one (fibUnitMod n)
  have hdet := fibUnitMod_pow_det n (pisanoPeriod n)
  rw [hpow, Units.val_one, Matrix.det_one] at hdet
  rw [hnot.neg_one_pow] at hdet
  have h2 : (2 : ZMod n) = 0 := by
    have : (1 : ZMod n) + 1 = 0 := by
      calc (1 : ZMod n) + 1 = 1 + (-1) := by rw [← hdet]
        _ = 0 := add_neg_cancel 1
    simpa [one_add_one_eq_two] using this
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h2)
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- No prime power `p^a` (`a ≥ 1`) has `π(p^a) ∣ 4`. -/
theorem pisanoPeriod_prime_pow_not_dvd_four {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ¬ pisanoPeriod (p ^ a) ∣ 4 := by
  intro h
  have h1 : pisanoPeriod p ∣ pisanoPeriod (p ^ a) :=
    pisanoPeriod_dvd_of_dvd (dvd_pow_self p (by omega))
  have h4 : pisanoPeriod p ∣ 4 := dvd_trans h1 h
  obtain ⟨hf4, hf5⟩ := pisanoPeriod_dvd_iff.mp h4
  have hd3 : p ∣ 3 := by
    have : (3 : ZMod p) = 0 := by simpa [Nat.fib_add_two] using hf4
    exact (ZMod.natCast_eq_zero_iff 3 p).mp this
  have hd4 : p ∣ 4 := by
    have hfib5 : Nat.fib 5 = 5 := by decide
    rw [hfib5] at hf5
    have h51 : (5 : ZMod p) = 1 := by simpa using hf5
    have h40 : ((4 : ℕ) : ZMod p) = 0 := by
      calc ((4 : ℕ) : ZMod p) = (5 : ZMod p) - 1 := by norm_num
        _ = 1 - 1 := by rw [h51]
        _ = 0 := sub_self 1
    exact (ZMod.natCast_eq_zero_iff 4 p).mp h40
  have hd1 : p ∣ 1 := by
    have : p ∣ 4 - 3 := Nat.dvd_sub hd4 hd3
    simpa using this
  exact hp.not_dvd_one hd1

/-! ### Exact Pisano Period Values for Small Moduli -/

private lemma pisanoPeriod_eq_of_check {n k : ℕ} (hk : 0 < k)
    (hdvd : pisanoPeriod n ∣ k)
    (hproper : ∀ p ∈ k.primeFactors, ¬ pisanoPeriod n ∣ k / p) :
    pisanoPeriod n = k := by
  obtain ⟨d, hd⟩ := hdvd
  by_contra hne
  have hd_gt : 1 < d := by
    rcases d with _ | _ | d
    · simp at hd; omega
    · simp at hd; exact (hne hd.symm).elim
    · omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hd_gt.ne'
  have hp_mem : p ∈ k.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp_prime, dvd_trans hp_dvd ⟨pisanoPeriod n, by rw [hd, mul_comm]⟩, hk.ne'⟩
  apply hproper p hp_mem
  obtain ⟨q, rfl⟩ := hp_dvd
  have hdiv : k / p = pisanoPeriod n * q := by
    rw [hd, show pisanoPeriod n * (p * q) = (pisanoPeriod n * q) * p by ring]
    exact Nat.mul_div_cancel _ hp_prime.pos
  rw [hdiv]
  exact dvd_mul_right _ _

theorem pisanoPeriod_one : pisanoPeriod 1 = 1 := by
  have h1 : pisanoPeriod 1 ∣ 1 := pisanoPeriod_dvd_iff.mpr ⟨by decide, by decide⟩
  exact Nat.eq_one_of_dvd_one h1

theorem pisanoPeriod_two : pisanoPeriod 2 = 3 := by
  refine pisanoPeriod_eq_of_check (by decide) (pisanoPeriod_dvd_iff.mpr ⟨by decide, by decide⟩) ?_
  intro p hp
  have hp3 : p = 3 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact (Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp hdvd
  subst hp3
  rw [pisanoPeriod_dvd_iff]; decide

theorem pisanoPeriod_three : pisanoPeriod 3 = 8 := by
  refine pisanoPeriod_eq_of_check (by decide) (pisanoPeriod_dvd_iff.mpr ⟨by decide, by decide⟩) ?_
  intro p hp
  have hp2 : p = 2 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ 2 ^ 3 := Nat.dvd_of_mem_primeFactors hp
    exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow hdvd)
  subst hp2
  rw [pisanoPeriod_dvd_iff]; decide

theorem pisanoPeriod_four : pisanoPeriod 4 = 6 := by
  refine pisanoPeriod_eq_of_check (by decide) (pisanoPeriod_dvd_iff.mpr ⟨by decide, by decide⟩) ?_
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hcases : p = 2 ∨ p = 3 := by
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hprime.two_le
    interval_cases p <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hprime (by decide) |
        exact absurd hdvd (by decide)
  rcases hcases with rfl | rfl <;> (rw [pisanoPeriod_dvd_iff]; decide)

theorem pisanoPeriod_five : pisanoPeriod 5 = 20 := by
  refine pisanoPeriod_eq_of_check (by decide) (pisanoPeriod_dvd_iff.mpr ⟨by decide, by decide⟩) ?_
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hcases : p = 2 ∨ p = 5 := by
    have hle : p ≤ 20 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hprime.two_le
    interval_cases p <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hprime (by decide) |
        exact absurd hdvd (by decide)
  rcases hcases with rfl | rfl <;> (rw [pisanoPeriod_dvd_iff]; decide)

theorem pisanoPeriod_nine : pisanoPeriod 9 = 24 := by
  refine pisanoPeriod_eq_of_check (by decide) (pisanoPeriod_dvd_iff.mpr ⟨by decide, by decide⟩) ?_
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hcases : p = 2 ∨ p = 3 := by
    have hle : p ≤ 24 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hprime.two_le
    interval_cases p <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hprime (by decide) |
        exact absurd hdvd (by decide)
  rcases hcases with rfl | rfl <;> (rw [pisanoPeriod_dvd_iff]; decide)

/-! ### Entry Point (Rank of Apparition) `z(n)` -/

lemma exists_pos_fib_mod_eq_zero {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ (Nat.fib k : ZMod n) = 0 :=
  ⟨pisanoPeriod n, pisanoPeriod_pos hn, (pisanoPeriod_dvd_iff.mp dvd_rfl).1⟩

/-- The entry point (rank of apparition) `z(n)`: smallest `k > 0` such that `n ∣ F_k`. -/
noncomputable def entryPoint (n : ℕ) : ℕ :=
  if h : 0 < n then Nat.find (exists_pos_fib_mod_eq_zero h) else 0

theorem entryPoint_pos {n : ℕ} (hn : 0 < n) : 0 < entryPoint n := by
  simp only [entryPoint, dif_pos hn]
  exact (Nat.find_spec (exists_pos_fib_mod_eq_zero hn)).1

theorem fib_entryPoint_mod_eq_zero {n : ℕ} (hn : 0 < n) :
    (Nat.fib (entryPoint n) : ZMod n) = 0 := by
  simp only [entryPoint, dif_pos hn]
  exact (Nat.find_spec (exists_pos_fib_mod_eq_zero hn)).2

theorem entryPoint_dvd_iff {n : ℕ} (hn : 0 < n) (k : ℕ) :
    entryPoint n ∣ k ↔ (Nat.fib k : ZMod n) = 0 := by
  constructor
  · intro hdvd
    have hfib : Nat.fib (entryPoint n) ∣ Nat.fib k := Nat.isDvdSequence_fib _ _ hdvd
    have hz : n ∣ Nat.fib (entryPoint n) :=
      (ZMod.natCast_eq_zero_iff _ n).mp (fib_entryPoint_mod_eq_zero hn)
    exact (ZMod.natCast_eq_zero_iff _ n).mpr (dvd_trans hz hfib)
  · intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact dvd_zero _
    have hz : n ∣ Nat.fib (entryPoint n) :=
      (ZMod.natCast_eq_zero_iff _ n).mp (fib_entryPoint_mod_eq_zero hn)
    have hkn : n ∣ Nat.fib k := (ZMod.natCast_eq_zero_iff _ n).mp hk
    have hgcd : n ∣ Nat.fib (Nat.gcd (entryPoint n) k) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hz hkn
    have hgpos : 0 < Nat.gcd (entryPoint n) k := Nat.gcd_pos_of_pos_right _ hkpos
    have hgle : entryPoint n ≤ Nat.gcd (entryPoint n) k := by
      simp only [entryPoint, dif_pos hn] at hgpos hgcd ⊢
      exact Nat.find_min' (exists_pos_fib_mod_eq_zero hn)
        ⟨hgpos, (ZMod.natCast_eq_zero_iff _ n).mpr hgcd⟩
    have hgle2 : Nat.gcd (entryPoint n) k ≤ entryPoint n :=
      Nat.gcd_le_left k (entryPoint_pos hn)
    have heq : Nat.gcd (entryPoint n) k = entryPoint n := le_antisymm hgle2 hgle
    rw [← heq]
    exact Nat.gcd_dvd_right _ _

theorem entryPoint_dvd_pisanoPeriod {n : ℕ} (hn : 0 < n) :
    entryPoint n ∣ pisanoPeriod n :=
  (entryPoint_dvd_iff hn _).mpr (pisanoPeriod_dvd_iff.mp dvd_rfl).1

theorem entryPoint_dvd_of_dvd {d n : ℕ} (hd : 0 < d) (hdn : d ∣ n) :
    entryPoint d ∣ entryPoint n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [entryPoint]
  · rw [entryPoint_dvd_iff hd]
    have hzn : n ∣ Nat.fib (entryPoint n) :=
      (ZMod.natCast_eq_zero_iff _ n).mp (fib_entryPoint_mod_eq_zero hn)
    exact (ZMod.natCast_eq_zero_iff _ d).mpr (dvd_trans hdn hzn)

/-! ## Section 3: Vinson's Theorem, Frobenius Period Bound & Wall `p`-adic Lifting -/

/-- Prime-power divisibility cancellation over `ℤ`. -/
lemma prime_pow_int_dvd_mul_of_not_dvd {p a : ℕ} (hp : p.Prime) {u v : ℤ}
    (hnu : ¬ (p : ℤ) ∣ u) (hdvd : ((p ^ a : ℕ) : ℤ) ∣ u * v) :
    ((p ^ a : ℕ) : ℤ) ∣ v := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime (p : ℤ) u := hpZ.coprime_iff_not_dvd.mpr hnu
  have hcopPow : IsCoprime ((p : ℤ) ^ a) u := hcop.pow_left
  rw [Nat.cast_pow] at hdvd ⊢
  exact hcopPow.dvd_of_dvd_mul_left hdvd

/-- Prime-power divisibility dichotomizes products whose difference is coprime to `p`. -/
lemma prime_pow_int_dvd_mul_or {p a : ℕ} (hp : p.Prime) {u v : ℤ}
    (hdiff : ¬ (p : ℤ) ∣ (u - v)) (hdvd : ((p ^ a : ℕ) : ℤ) ∣ u * v) :
    ((p ^ a : ℕ) : ℤ) ∣ u ∨ ((p ^ a : ℕ) : ℤ) ∣ v := by
  by_cases hpu : (p : ℤ) ∣ u
  · left
    have hpv : ¬ (p : ℤ) ∣ v := by
      intro hv
      exact hdiff (dvd_sub hpu hv)
    rw [mul_comm] at hdvd
    exact prime_pow_int_dvd_mul_of_not_dvd hp hpv hdvd
  · right
    exact prime_pow_int_dvd_mul_of_not_dvd hp hpu hdvd

lemma neg_one_ne_one_zmod {n : ℕ} (hn : 2 < n) : (-1 : ZMod n) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod n) = 0 := by
    calc (2 : ZMod n) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [h]
      _ = 0 := add_neg_cancel 1
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h2)
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma neg_one_ne_one_mat_zmod {n : ℕ} (hn : 2 < n) :
    (-1 : Matrix (Fin 2) (Fin 2) (ZMod n)) ≠ 1 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
  exact neg_one_ne_one_zmod hn h00

private lemma smul_one_pow {R : Type*} [CommRing R] (c : R) (t : ℕ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) R)) ^ t = (c ^ t) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, mul_one]

/-- `Q^{z(n)} = F_{z(n)+1} • I` in `M₂(ZMod n)`. -/
theorem fibUnitMod_pow_entryPoint {n : ℕ} (hn : 0 < n) :
    ((fibUnitMod n ^ entryPoint n : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod n)) =
      (Nat.fib (entryPoint n + 1) : ZMod n) • (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) := by
  rw [fibUnitMod_pow]
  have hz0 : (Int.fib (entryPoint n) : ZMod n) = 0 := by
    rw [Int.fib_natCast]; exact_mod_cast fib_entryPoint_mod_eq_zero hn
  have hz1 : (Int.fib ((entryPoint n : ℤ) + 1) : ZMod n) =
      (Nat.fib (entryPoint n + 1) : ZMod n) := by
    have : ((entryPoint n + 1 : ℕ) : ℤ) = (entryPoint n : ℤ) + 1 := by push_cast; rfl
    rw [← this, Int.fib_natCast]; simp
  have hrec : Int.fib ((entryPoint n : ℤ) + 1) =
      Int.fib ((entryPoint n : ℤ) - 1) + Int.fib (entryPoint n) := by
    have := Int.fib_add_two ((entryPoint n : ℤ) - 1)
    have ha : (entryPoint n : ℤ) - 1 + 2 = (entryPoint n : ℤ) + 1 := by ring
    have hb : (entryPoint n : ℤ) - 1 + 1 = (entryPoint n : ℤ) := by ring
    rw [ha, hb] at this; exact this
  have hzm1 : (Int.fib ((entryPoint n : ℤ) - 1) : ZMod n) =
      (Nat.fib (entryPoint n + 1) : ZMod n) := by
    have hcast : (Int.fib ((entryPoint n : ℤ) + 1) : ZMod n) =
        (Int.fib ((entryPoint n : ℤ) - 1) : ZMod n) + (Int.fib (entryPoint n) : ZMod n) := by
      rw [hrec]; push_cast; rfl
    rw [hz1, hz0, add_zero] at hcast
    exact hcast.symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hz1, hzm1, fib_entryPoint_mod_eq_zero hn]

/-- **Vinson's Theorem** for every odd prime power `p^a` (`p ≥ 3`, `a ≥ 1`):
complete classification of `π(p^a) / z(p^a)` and the half-period negation criterion
`Q^{π/2} = -I ↔ z(p^a) % 4 ≠ 2`. -/
theorem vinson_odd_prime_pow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) :
    (Odd (entryPoint (p ^ a)) →
      pisanoPeriod (p ^ a) = 4 * entryPoint (p ^ a) ∧
      ((fibUnitMod (p ^ a) ^ (pisanoPeriod (p ^ a) / 2) :
        (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) = -1) ∧
    (entryPoint (p ^ a) % 4 = 2 →
      pisanoPeriod (p ^ a) = entryPoint (p ^ a) ∧
      ((fibUnitMod (p ^ a) ^ (pisanoPeriod (p ^ a) / 2) :
        (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) ≠ -1) ∧
    (entryPoint (p ^ a) % 4 = 0 →
      pisanoPeriod (p ^ a) = 2 * entryPoint (p ^ a) ∧
      ((fibUnitMod (p ^ a) ^ (pisanoPeriod (p ^ a) / 2) :
        (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) = -1) := by
  set N := p ^ a
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hN2 : 2 < N := by
    have : p ≤ N := Nat.le_self_pow (by omega) p
    omega
  have hNpos : 0 < N := by omega
  set z := entryPoint N
  set π := pisanoPeriod N
  set μ : ZMod N := (Nat.fib (z + 1) : ZMod N)
  have hQz : ((fibUnitMod N ^ z : (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ) :
      Matrix (Fin 2) (Fin 2) (ZMod N)) = μ • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) :=
    fibUnitMod_pow_entryPoint hNpos
  have hQt : ∀ t : ℕ, ((fibUnitMod N ^ (t * z) : (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ) :
      Matrix (Fin 2) (Fin 2) (ZMod N)) = (μ ^ t) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    intro t
    rw [mul_comm, pow_mul, Units.val_pow_eq_pow_val, hQz, smul_one_pow]
  have hdvd_iff : ∀ t : ℕ, π ∣ t * z ↔ μ ^ t = 1 := by
    intro t
    rw [show π = orderOf (fibUnitMod N) from rfl, orderOf_dvd_iff_pow_eq_one,
      Units.ext_iff, Units.val_one, hQt t]
    constructor
    · intro h
      have h00 := congr_fun (congr_fun h 0) 0
      simpa using h00
    · intro h
      rw [h, one_smul]
  have hμsq : μ ^ 2 = (-1 : ZMod N) ^ z := by
    have hdet := fibUnitMod_pow_det N z
    rw [hQz, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
    exact hdet
  have hz_pos : 0 < z := entryPoint_pos hNpos
  have hz_dvd_π : z ∣ π := entryPoint_dvd_pisanoPeriod hNpos
  obtain ⟨q, hq⟩ := hz_dvd_π
  have hπq : π = q * z := by rw [hq, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: `z` is odd
    intro hodd
    have hμ2 : μ ^ 2 = -1 := by rw [hμsq, hodd.neg_one_pow]
    have hμ4 : μ ^ 4 = 1 := by
      calc μ ^ 4 = (μ ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hμ2]
        _ = 1 := by ring
    have hq4 : q ∣ 4 := by
      have h4 : π ∣ 4 * z := (hdvd_iff 4).mpr hμ4
      rw [hπq] at h4
      exact (Nat.mul_dvd_mul_iff_right hz_pos).mp h4
    have hq_not2 : ¬ q ∣ 2 := by
      intro h2
      have h2z : π ∣ 2 * z := by
        rw [hπq]; exact Nat.mul_dvd_mul_right h2 z
      have hμ2_one : μ ^ 2 = 1 := (hdvd_iff 2).mp h2z
      rw [hμ2] at hμ2_one
      exact neg_one_ne_one_zmod hN2 hμ2_one
    have hq_eq : q = 4 := by
      have hle : q ≤ 4 := Nat.le_of_dvd (by decide) hq4
      interval_cases q <;> first | rfl | exact absurd (by decide) hq_not2 |
        exact absurd hq4 (by decide)
    have hπ_eq : π = 4 * z := by rw [hπq, hq_eq]
    refine ⟨hπ_eq, ?_⟩
    have hhalf : π / 2 = 2 * z := by omega
    rw [hhalf, hQt 2, hμ2, neg_smul, one_smul]
  · -- Case 2: `z % 4 = 2`, and Case 3 shares the even-`z` Lucas computation
    intro hmod2
    have hk_eq : z = 2 * (z / 2) := by omega
    set k := z / 2
    have hk_pos : 0 < k := by omega
    have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    have hN_dvd_F2k : (N : ℤ) ∣ Int.fib (2 * (k : ℤ)) := by
      have h2k : (2 * (k : ℤ)) = (z : ℤ) := by exact_mod_cast hk_eq.symm
      rw [h2k, Int.fib_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast fib_entryPoint_mod_eq_zero hNpos
    have hN_not_Fk : ¬ (N : ℤ) ∣ Int.fib k := by
      intro hd
      have hzk : (Nat.fib k : ZMod N) = 0 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (Int.fib k) N).mpr hd
        rw [Int.fib_natCast] at this
        exact_mod_cast this
      have hzd : z ∣ k := (entryPoint_dvd_iff hNpos k).mpr hzk
      have hle : z ≤ k := Nat.le_of_dvd hk_pos hzd
      omega
    have hF2k : Int.fib (2 * (k : ℤ)) = Int.fib k * lucas k := by
      rw [Int.fib_two_mul]
      unfold lucas
      have hrec := Int.fib_add_two ((k : ℤ) - 1)
      have ha : (k : ℤ) - 1 + 2 = (k : ℤ) + 1 := by ring
      have hb : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
      rw [ha, hb] at hrec
      linear_combination Int.fib k * hrec
    have hp_not_both : ¬ ((p : ℤ) ∣ Int.fib k ∧ (p : ℤ) ∣ lucas k) := by
      rintro ⟨h1, h2⟩
      have hrec := Int.fib_add_two ((k : ℤ) - 1)
      have ha : (k : ℤ) - 1 + 2 = (k : ℤ) + 1 := by ring
      have hb : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
      rw [ha, hb] at hrec
      have h2Fk1 : (p : ℤ) ∣ 2 * Int.fib ((k : ℤ) + 1) := by
        have heq : 2 * Int.fib ((k : ℤ) + 1) = lucas k + Int.fib k := by
          unfold lucas; linear_combination hrec
        rw [heq]; exact dvd_add h2 h1
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_not_2 : ¬ (p : ℤ) ∣ 2 := by
        intro hd2
        have : p ∣ 2 := Int.ofNat_dvd.mp hd2
        have := Nat.le_of_dvd (by decide) this
        omega
      have hFk1 : (p : ℤ) ∣ Int.fib ((k : ℤ) + 1) :=
        (hpZ.dvd_or_dvd h2Fk1).resolve_left hp_not_2
      have hnat1 : p ∣ Nat.fib k := by
        rw [Int.fib_natCast] at h1; exact Int.ofNat_dvd.mp h1
      have hnat2 : p ∣ Nat.fib (k + 1) := by
        have : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
        rw [← this, Int.fib_natCast] at hFk1; exact Int.ofNat_dvd.mp hFk1
      have hcop := Nat.fib_coprime_fib_succ k
      have hd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hnat1 hnat2
      exact hp.not_dvd_one hd1
    have hp_not_Fk : ¬ (p : ℤ) ∣ Int.fib k := by
      intro hpk
      have hpl : ¬ (p : ℤ) ∣ lucas k := fun h => hp_not_both ⟨hpk, h⟩
      rw [hF2k, mul_comm] at hN_dvd_F2k
      exact hN_not_Fk (prime_pow_int_dvd_mul_of_not_dvd hp hpl hN_dvd_F2k)
    have hN_dvd_Lk : (N : ℤ) ∣ lucas k := by
      rw [hF2k] at hN_dvd_F2k
      exact prime_pow_int_dvd_mul_of_not_dvd hp hp_not_Fk hN_dvd_F2k
    have hLk0 : (lucas k : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hN_dvd_Lk
    have hcas := fib_cassini_odd k (by exact_mod_cast hk_odd)
    have hF2k1 : Int.fib (2 * (k : ℤ) + 1) =
        Int.fib ((k : ℤ) + 1) ^ 2 + Int.fib k ^ 2 := Int.fib_two_mul_add_one k
    have hμ_eq : μ = 1 := by
      have hz1 : (Int.fib (2 * (k : ℤ) + 1) : ZMod N) = μ := by
        have h1 : (2 * (k : ℤ) + 1) = ((z + 1 : ℕ) : ℤ) := by
          have : (2 * k + 1 : ℕ) = z + 1 := by omega
          exact_mod_cast this
        rw [h1, Int.fib_natCast]; simp [μ]
      rw [← hz1, hF2k1]
      have hrel : Int.fib ((k : ℤ) + 1) ^ 2 + Int.fib k ^ 2 - 1 =
          Int.fib ((k : ℤ) + 1) * lucas k -
            (Int.fib ((k : ℤ) + 1) * Int.fib ((k : ℤ) - 1) - Int.fib k ^ 2 + 1) := by
        unfold lucas; ring
      have hrelZ : ((Int.fib ((k : ℤ) + 1) ^ 2 + Int.fib k ^ 2 : ℤ) : ZMod N) - 1 = 0 := by
        have hcas0 : Int.fib ((k : ℤ) + 1) * Int.fib ((k : ℤ) - 1) - Int.fib k ^ 2 + 1 = 0 := by
          linarith
        rw [hcas0, sub_zero] at hrel
        have hcast : ((Int.fib ((k : ℤ) + 1) ^ 2 + Int.fib k ^ 2 - 1 : ℤ) : ZMod N) =
            (Int.fib ((k : ℤ) + 1) : ZMod N) * (lucas k : ZMod N) := by
          rw [hrel]; push_cast; rfl
        rw [hLk0, mul_zero] at hcast
        simpa using hcast
      exact sub_eq_zero.mp hrelZ
    have hπ_dvd_z : π ∣ z := by
      have h1 : π ∣ 1 * z := (hdvd_iff 1).mpr (by simpa using hμ_eq)
      simpa using h1
    have hπ_eq : π = z := dvd_antisymm hπ_dvd_z (entryPoint_dvd_pisanoPeriod hNpos)
    refine ⟨hπ_eq, ?_⟩
    intro hneg
    have hhalf : π / 2 = k := by rw [hπ_eq]
    rw [hhalf, fibUnitMod_pow] at hneg
    have h01 := congr_fun (congr_fun hneg 0) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.neg_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      neg_zero] at h01
    exact hN_not_Fk ((ZMod.intCast_zmod_eq_zero_iff_dvd (Int.fib k) N).mp h01)
  · -- Case 3: `z % 4 = 0`
    intro hmod0
    have hk_eq : z = 2 * (z / 2) := by omega
    set k := z / 2
    have hk_pos : 0 < k := by omega
    have hk_even : Even k := Nat.even_iff.mpr (by omega)
    have hN_dvd_F2k : (N : ℤ) ∣ Int.fib (2 * (k : ℤ)) := by
      have h2k : (2 * (k : ℤ)) = (z : ℤ) := by exact_mod_cast hk_eq.symm
      rw [h2k, Int.fib_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast fib_entryPoint_mod_eq_zero hNpos
    have hN_not_Fk : ¬ (N : ℤ) ∣ Int.fib k := by
      intro hd
      have hzk : (Nat.fib k : ZMod N) = 0 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (Int.fib k) N).mpr hd
        rw [Int.fib_natCast] at this
        exact_mod_cast this
      have hzd : z ∣ k := (entryPoint_dvd_iff hNpos k).mpr hzk
      have hle : z ≤ k := Nat.le_of_dvd hk_pos hzd
      omega
    have hF2k : Int.fib (2 * (k : ℤ)) = Int.fib k * lucas k := by
      rw [Int.fib_two_mul]
      unfold lucas
      have hrec := Int.fib_add_two ((k : ℤ) - 1)
      have ha : (k : ℤ) - 1 + 2 = (k : ℤ) + 1 := by ring
      have hb : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
      rw [ha, hb] at hrec
      linear_combination Int.fib k * hrec
    have hp_not_both : ¬ ((p : ℤ) ∣ Int.fib k ∧ (p : ℤ) ∣ lucas k) := by
      rintro ⟨h1, h2⟩
      have hrec := Int.fib_add_two ((k : ℤ) - 1)
      have ha : (k : ℤ) - 1 + 2 = (k : ℤ) + 1 := by ring
      have hb : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
      rw [ha, hb] at hrec
      have h2Fk1 : (p : ℤ) ∣ 2 * Int.fib ((k : ℤ) + 1) := by
        have heq : 2 * Int.fib ((k : ℤ) + 1) = lucas k + Int.fib k := by
          unfold lucas; linear_combination hrec
        rw [heq]; exact dvd_add h2 h1
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_not_2 : ¬ (p : ℤ) ∣ 2 := by
        intro hd2
        have : p ∣ 2 := Int.ofNat_dvd.mp hd2
        have := Nat.le_of_dvd (by decide) this
        omega
      have hFk1 : (p : ℤ) ∣ Int.fib ((k : ℤ) + 1) :=
        (hpZ.dvd_or_dvd h2Fk1).resolve_left hp_not_2
      have hnat1 : p ∣ Nat.fib k := by
        rw [Int.fib_natCast] at h1; exact Int.ofNat_dvd.mp h1
      have hnat2 : p ∣ Nat.fib (k + 1) := by
        have : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
        rw [← this, Int.fib_natCast] at hFk1; exact Int.ofNat_dvd.mp hFk1
      have hcop := Nat.fib_coprime_fib_succ k
      have hd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hnat1 hnat2
      exact hp.not_dvd_one hd1
    have hp_not_Fk : ¬ (p : ℤ) ∣ Int.fib k := by
      intro hpk
      have hpl : ¬ (p : ℤ) ∣ lucas k := fun h => hp_not_both ⟨hpk, h⟩
      rw [hF2k, mul_comm] at hN_dvd_F2k
      exact hN_not_Fk (prime_pow_int_dvd_mul_of_not_dvd hp hpl hN_dvd_F2k)
    have hN_dvd_Lk : (N : ℤ) ∣ lucas k := by
      rw [hF2k] at hN_dvd_F2k
      exact prime_pow_int_dvd_mul_of_not_dvd hp hp_not_Fk hN_dvd_F2k
    have hLk0 : (lucas k : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hN_dvd_Lk
    have hcas := fib_cassini_even k (by exact_mod_cast hk_even)
    have hF2k1 : Int.fib (2 * (k : ℤ) + 1) =
        Int.fib ((k : ℤ) + 1) ^ 2 + Int.fib k ^ 2 := Int.fib_two_mul_add_one k
    have hμ_eq : μ = -1 := by
      have hz1 : (Int.fib (2 * (k : ℤ) + 1) : ZMod N) = μ := by
        have h1 : (2 * (k : ℤ) + 1) = ((z + 1 : ℕ) : ℤ) := by
          have : (2 * k + 1 : ℕ) = z + 1 := by omega
          exact_mod_cast this
        rw [h1, Int.fib_natCast]; simp [μ]
      rw [← hz1, hF2k1]
      have hrel : Int.fib ((k : ℤ) + 1) ^ 2 + Int.fib k ^ 2 + 1 =
          Int.fib ((k : ℤ) + 1) * lucas k -
            (Int.fib ((k : ℤ) + 1) * Int.fib ((k : ℤ) - 1) - Int.fib k ^ 2 - 1) := by
        unfold lucas; ring
      have hrelZ : ((Int.fib ((k : ℤ) + 1) ^ 2 + Int.fib k ^ 2 : ℤ) : ZMod N) + 1 = 0 := by
        have hcas0 : Int.fib ((k : ℤ) + 1) * Int.fib ((k : ℤ) - 1) - Int.fib k ^ 2 - 1 = 0 := by
          linarith
        rw [hcas0, sub_zero] at hrel
        have hcast : ((Int.fib ((k : ℤ) + 1) ^ 2 + Int.fib k ^ 2 + 1 : ℤ) : ZMod N) =
            (Int.fib ((k : ℤ) + 1) : ZMod N) * (lucas k : ZMod N) := by
          rw [hrel]; push_cast; rfl
        rw [hLk0, mul_zero] at hcast
        simpa using hcast
      exact eq_neg_of_add_eq_zero_left hrelZ
    have hμ2 : μ ^ 2 = 1 := by rw [hμ_eq]; ring
    have hq2 : q ∣ 2 := by
      have h2 : π ∣ 2 * z := (hdvd_iff 2).mpr hμ2
      rw [hπq] at h2
      exact (Nat.mul_dvd_mul_iff_right hz_pos).mp h2
    have hq_not1 : q ≠ 1 := by
      intro h1
      have hz1 : π ∣ 1 * z := by rw [hπq, h1]
      have hμ1 : μ = 1 := by simpa using (hdvd_iff 1).mp hz1
      rw [hμ_eq] at hμ1
      exact neg_one_ne_one_zmod hN2 hμ1
    have hq_eq : q = 2 := by
      have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hq2
      interval_cases q <;> first | rfl | exact absurd rfl hq_not1 | exact absurd hq2 (by decide)
    have hπ_eq : π = 2 * z := by rw [hπq, hq_eq]
    refine ⟨hπ_eq, ?_⟩
    have hhalf : π / 2 = z := by omega
    rw [hhalf, hQz, hμ_eq, neg_smul, one_smul]

/-- Half-period negation criterion for any odd prime power `p^a`:
`Q^{π(p^a)/2} = -I` iff `z(p^a) % 4 ≠ 2`. -/
theorem fibUnitMod_half_pisano_eq_neg_one_iff {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 1 ≤ a) :
    ((fibUnitMod (p ^ a) ^ (pisanoPeriod (p ^ a) / 2) :
        (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) = -1 ↔
      entryPoint (p ^ a) % 4 ≠ 2 := by
  obtain ⟨hodd, h2, h0⟩ := vinson_odd_prime_pow hp hp2 ha
  constructor
  · intro heq hmod2
    exact (h2 hmod2).2 heq
  · intro hne2
    have hmod : entryPoint (p ^ a) % 4 = 0 ∨ entryPoint (p ^ a) % 4 = 1 ∨
        entryPoint (p ^ a) % 4 = 3 := by omega
    rcases hmod with h | h | h
    · exact (h0 h).2
    · exact (hodd (Nat.odd_iff.mpr (by omega))).2
    · exact (hodd (Nat.odd_iff.mpr (by omega))).2

/-! ### Frobenius Period Bound `π(p) ∣ p - 1 ∨ π(p) ∣ 2(p + 1)` -/

/-- For every prime `p ≠ 2, 5`, `π(p) ∣ p - 1` or `π(p) ∣ 2 * (p + 1)`
(proved directly via `B = 2Q - I`, `B² = 5I`, and Frobenius `(I + B)^p = I + B^p`). -/
theorem pisanoPeriod_prime_dvd_sub_or_add {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    pisanoPeriod p ∣ p - 1 ∨ pisanoPeriod p ∣ 2 * (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let Q : Matrix (Fin 2) (Fin 2) (ZMod p) := (fibUnitMod p : Matrix (Fin 2) (Fin 2) (ZMod p))
  let B : Matrix (Fin 2) (Fin 2) (ZMod p) := !![(1 : ZMod p), 2; 2, -1]
  have h2Q : (2 : ZMod p) • Q = 1 + B := by
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Q, B, fibUnitMod_val]; try ring)
  have hB2 : B ^ 2 = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [B, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  have hQ2 : Q * (1 - Q) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, fibUnitMod_val, Matrix.mul_apply, Fin.sum_univ_two]
  have hFrob : (1 + B) ^ p = 1 + B ^ p := by
    rw [(Commute.one_left B).add_pow]
    have hsplit : ∑ m ∈ Finset.range (p + 1),
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ m * B ^ (p - m) * (p.choose m) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 0 * B ^ (p - 0) * (p.choose 0) +
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ p * B ^ (p - p) * (p.choose p) := by
      rw [Finset.sum_range_succ]
      have hmid : ∑ k ∈ Finset.range (p - 1),
          (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (k + 1) * B ^ (p - (k + 1)) *
            (p.choose (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hlt : k + 1 < p := by
          rw [Finset.mem_range] at hk; omega
        have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hlt
        have h0 : ((p.choose (k + 1) : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
          have hz : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
          rw [natCast_mat_eq_smul, hz, zero_smul]
        rw [h0, mul_zero]
      have hlen : p = (p - 1) + 1 := by have := hp.two_le; omega
      have hsum : ∑ k ∈ Finset.range p,
          (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k * B ^ (p - k) * (p.choose k) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 0 * B ^ (p - 0) * (p.choose 0) := by
        have hrange : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range hlen
        rw [hrange, Finset.sum_range_succ', hmid, zero_add]
      rw [hsum]
    rw [hsplit]
    simp [add_comm]
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by
    obtain ⟨t, ht⟩ := hp_odd; omega
  have hBp : B ^ p = ((5 : ZMod p) ^ ((p - 1) / 2)) • B := by
    have h1 : B ^ p = B ^ (2 * ((p - 1) / 2) + 1) := congrArg (B ^ ·) hp_eq
    rw [h1, pow_succ, pow_mul, hB2, smul_one_pow, smul_mul_assoc, one_mul]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    have := hp.two_le; omega
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
    have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd
    exact hp5 this
  have h2p : (2 : ZMod p) ^ p = 2 := by
    have hflt := ZMod.pow_card_sub_one_eq_one h2ne
    calc (2 : ZMod p) ^ p = (2 : ZMod p) ^ (p - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      _ = 1 * 2 := by rw [hflt]
      _ = 2 := one_mul 2
  have h5sq : ((5 : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h5ne
  have h5cases : (5 : ZMod p) ^ ((p - 1) / 2) = 1 ∨ (5 : ZMod p) ^ ((p - 1) / 2) = -1 :=
    sq_eq_one_iff.mp h5sq
  have h2Qp : (2 : ZMod p) • (Q ^ p) = 1 + ((5 : ZMod p) ^ ((p - 1) / 2)) • B := by
    calc (2 : ZMod p) • (Q ^ p) = ((2 : ZMod p) ^ p) • (Q ^ p) := by rw [h2p]
      _ = ((2 : ZMod p) • Q) ^ p := by rw [smul_pow]
      _ = (1 + B) ^ p := by rw [h2Q]
      _ = 1 + B ^ p := hFrob
      _ = 1 + ((5 : ZMod p) ^ ((p - 1) / 2)) • B := by rw [hBp]
  rcases h5cases with h51 | h5m1
  · left
    rw [h51, one_smul, ← h2Q] at h2Qp
    have hQp : Q ^ p = Q := by
      have := congr_arg ((2 : ZMod p)⁻¹ • ·) h2Qp
      simpa [smul_smul, inv_mul_cancel₀ h2ne] using this
    have hpow : fibUnitMod p ^ p = fibUnitMod p := by
      apply Units.ext
      simpa [Q] using hQp
    have hpow1 : fibUnitMod p ^ (p - 1) = 1 := by
      have hmul : fibUnitMod p ^ (p - 1) * fibUnitMod p = 1 * fibUnitMod p := by
        rw [← pow_succ, Nat.sub_add_cancel hp.pos, hpow, one_mul]
      exact mul_right_cancel hmul
    rw [pisanoPeriod, orderOf_dvd_iff_pow_eq_one]
    exact hpow1
  · right
    rw [h5m1, neg_smul, one_smul] at h2Qp
    have h1mB : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + -B = (2 : ZMod p) • (1 - Q) := by
      ext i j
      fin_cases i <;> fin_cases j <;> (simp [Q, B, fibUnitMod_val]; try ring)
    rw [h1mB] at h2Qp
    have hQp : Q ^ p = 1 - Q := by
      have := congr_arg ((2 : ZMod p)⁻¹ • ·) h2Qp
      simpa [smul_smul, inv_mul_cancel₀ h2ne] using this
    have hQp1 : Q ^ (p + 1) = -1 := by
      rw [pow_succ', hQp, hQ2]
    have hQ2p1 : Q ^ (2 * (p + 1)) = 1 := by
      rw [mul_comm, pow_mul, hQp1]
      simp
    have hpow1 : fibUnitMod p ^ (2 * (p + 1)) = 1 := by
      apply Units.ext
      simpa [Q] using hQ2p1
    rw [pisanoPeriod, orderOf_dvd_iff_pow_eq_one]
    exact hpow1

/-! ### Wall `p`-adic Matrix Lifting & Wall–Sun–Sun Dichotomy -/

/-- A prime `p` is a **Wall–Sun–Sun (Fibonacci–Wieferich) prime** if `π(p²) = π(p)`
(Wall 1960, Theorem 5). No Wall–Sun–Sun prime is known (none exists below `2^64`). -/
def IsWallSunSunPrime (p : ℕ) : Prop :=
  p.Prime ∧ pisanoPeriod (p ^ 2) = pisanoPeriod p

/-- Matrix binomial lifting over `ℤ` (level 1):
`(1 + p^c • A)^p ≡ 1 (mod p^{c+1})` for all `p : ℕ`, `c ≥ 1`. -/
lemma matrix_one_add_pow_sub_one_dvd {p c : ℕ} (hc : 1 ≤ c)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    ((p ^ (c + 1) : ℕ) : ℤ) ∣ (((1 + ((p ^ c : ℕ) : ℤ) • A) ^ p - 1) i j) := by
  have hcomm : Commute (((p ^ c : ℕ) : ℤ) • A) (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
    Commute.one_right _
  rw [add_comm (1 : Matrix (Fin 2) (Fin 2) ℤ), hcomm.add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  rw [Matrix.sum_apply]
  refine Finset.dvd_sum fun k _ => ?_
  simp only [smul_pow]
  have hterm : ((((p ^ c : ℕ) : ℤ) ^ (k + 1) • A ^ (k + 1)) *
      ((p.choose (k + 1) : ℕ) : Matrix (Fin 2) (Fin 2) ℤ)) i j =
      ((p ^ c : ℕ) : ℤ) ^ (k + 1) * (p.choose (k + 1) : ℤ) * ((A ^ (k + 1)) i j) := by
    rw [natCast_mat_eq_smul, Matrix.mul_smul, mul_one, smul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hterm]
  refine dvd_mul_of_dvd_left ?_ _
  rcases k with _ | k
  · simp only [zero_add, pow_one, Nat.choose_one_right]
    push_cast
    rw [pow_succ]
  · have hpow : c + 1 ≤ c * (k + 2) := by nlinarith
    have hdvd : p ^ (c + 1) ∣ (p ^ c) ^ (k + 2) := by
      rw [← pow_mul]
      exact pow_dvd_pow p hpow
    have hdvdZ : ((p ^ (c + 1) : ℕ) : ℤ) ∣ ((p ^ c : ℕ) : ℤ) ^ (k + 2) := by
      exact_mod_cast hdvd
    exact dvd_mul_of_dvd_left hdvdZ _

/-- Matrix binomial lifting over `ℤ` (level 2):
`(1 + p^c • A)^p ≡ 1 + p^{c+1} • A (mod p^{c+2})` whenever
(`p` is an odd prime and `c ≥ 1`) or (`p = 2` and `c ≥ 2`). -/
lemma matrix_one_add_pow_sub_lin_dvd {p c : ℕ} (hp : p.Prime)
    (hcond : (p ≠ 2 ∧ 1 ≤ c) ∨ (p = 2 ∧ 2 ≤ c))
    (A : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    ((p ^ (c + 2) : ℕ) : ℤ) ∣
      (((1 + ((p ^ c : ℕ) : ℤ) • A) ^ p - (1 + ((p ^ (c + 1) : ℕ) : ℤ) • A)) i j) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hc1 : 1 ≤ c := by rcases hcond with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hcomm : Commute (((p ^ c : ℕ) : ℤ) • A) (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
    Commute.one_right _
  have hlen : p + 1 = (p - 1) + 2 := by omega
  rw [add_comm (1 : Matrix (Fin 2) (Fin 2) ℤ), hcomm.add_pow, hlen]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hterm1 : ((((p ^ c : ℕ) : ℤ) • A) ^ 1 * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - 1) *
      ((p.choose 1 : ℕ) : Matrix (Fin 2) (Fin 2) ℤ)) =
      ((p ^ (c + 1) : ℕ) : ℤ) • A := by
    simp only [pow_one, one_pow, mul_one, Nat.choose_one_right]
    rw [natCast_mat_eq_smul, Matrix.mul_smul, mul_one, smul_smul]
    congr 1
    push_cast
    rw [pow_succ]; ring
  have hterm0 : ((((p ^ c : ℕ) : ℤ) • A) ^ 0 * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ p *
      ((p.choose 0 : ℕ) : Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
    simp
  simp only [Nat.sub_zero, zero_add]
  rw [hterm0, hterm1]
  have hcancel : (∑ k ∈ Finset.range (p - 1),
      (((p ^ c : ℕ) : ℤ) • A) ^ (k + 1 + 1) * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - (k + 1 + 1)) *
        ((p.choose (k + 1 + 1) : ℕ) : Matrix (Fin 2) (Fin 2) ℤ)) +
      ((p ^ (c + 1) : ℕ) : ℤ) • A + 1 - (1 + ((p ^ (c + 1) : ℕ) : ℤ) • A) =
      ∑ k ∈ Finset.range (p - 1),
      (((p ^ c : ℕ) : ℤ) • A) ^ (k + 2) * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - (k + 2)) *
        ((p.choose (k + 2) : ℕ) : Matrix (Fin 2) (Fin 2) ℤ) := by
    abel
  rw [hcancel, Matrix.sum_apply]
  refine Finset.dvd_sum fun k _ => ?_
  simp only [one_pow, mul_one, smul_pow]
  have hterm : ((((p ^ c : ℕ) : ℤ) ^ (k + 2) • A ^ (k + 2)) *
      ((p.choose (k + 2) : ℕ) : Matrix (Fin 2) (Fin 2) ℤ)) i j =
      ((p ^ c : ℕ) : ℤ) ^ (k + 2) * (p.choose (k + 2) : ℤ) * ((A ^ (k + 2)) i j) := by
    rw [natCast_mat_eq_smul, Matrix.mul_smul, mul_one, smul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hterm]
  refine dvd_mul_of_dvd_left ?_ _
  rcases k with _ | k
  · -- `k = 0`: term index `2`
    rcases hcond with ⟨hpne2, hc⟩ | ⟨rfl, hc⟩
    · have hp3 : 3 ≤ p := by omega
      have hdvd_ch : p ∣ p.choose 2 := hp.dvd_choose_self (by omega) (by omega)
      have hpow : c + 1 ≤ 2 * c := by omega
      have hdvd_pow : p ^ (c + 1) ∣ (p ^ c) ^ 2 := by
        rw [← pow_mul, mul_comm]; exact pow_dvd_pow p hpow
      have hmul : p ^ (c + 2) ∣ (p ^ c) ^ 2 * p.choose 2 := by
        rw [show p ^ (c + 2) = p ^ (c + 1) * p by rw [pow_succ]]
        exact mul_dvd_mul hdvd_pow hdvd_ch
      exact_mod_cast hmul
    · have hpow : c + 2 ≤ 2 * c := by omega
      have hdvd_pow : 2 ^ (c + 2) ∣ (2 ^ c) ^ 2 := by
        rw [← pow_mul, mul_comm]; exact pow_dvd_pow 2 hpow
      have hmul : 2 ^ (c + 2) ∣ (2 ^ c) ^ 2 * Nat.choose 2 2 := dvd_mul_of_dvd_left hdvd_pow _
      exact_mod_cast hmul
  · -- `k + 1`: term index `k + 3 ≥ 3`
    have hpow : c + 2 ≤ c * (k + 3) := by nlinarith
    have hdvd : p ^ (c + 2) ∣ (p ^ c) ^ (k + 3) := by
      rw [← pow_mul]; exact pow_dvd_pow p hpow
    have hdvdZ : ((p ^ (c + 2) : ℕ) : ℤ) ∣ ((p ^ c : ℕ) : ℤ) ^ (k + 3) := by
      exact_mod_cast hdvd
    exact dvd_mul_of_dvd_left hdvdZ _

/-- Helper: `π(n) ∣ m` iff `fibUnitInt ^ m - 1` has every entry divisible by `n`. -/
lemma pisanoPeriod_dvd_iff_mat_dvd {n m : ℕ} :
    pisanoPeriod n ∣ m ↔
      ∀ i j : Fin 2, (n : ℤ) ∣
        (((fibUnitInt ^ m : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) - 1) i j := by
  rw [pisanoPeriod, orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_one]
  have hmap : ((fibUnitMod n ^ m : (Matrix (Fin 2) (Fin 2) (ZMod n))ˣ) :
      Matrix (Fin 2) (Fin 2) (ZMod n)) =
      ((Int.castRingHom (ZMod n)).mapMatrix)
        ((fibUnitInt ^ m : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h1 : fibUnitMod n ^ m =
        Units.map ((Int.castRingHom (ZMod n)).mapMatrix.toMonoidHom) (fibUnitInt ^ m) := by
      rw [fibUnitMod, map_pow]
    rw [h1, Units.coe_map]; rfl
  rw [hmap]
  constructor
  · intro h i j
    have hij := congr_fun (congr_fun h i) j
    have hsub : ((((fibUnitInt ^ m : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℤ) - 1) i j : ZMod n) = 0 := by
      simp only [Matrix.sub_apply, Int.cast_sub]
      rw [sub_eq_zero]
      simpa [Matrix.one_apply] using hij
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hsub
  · intro h
    ext i j
    have h0 : ((((fibUnitInt ^ m : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℤ) - 1) i j : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr (h i j)
    simp only [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at h0
    simpa [Matrix.one_apply] using h0

/-- For every prime `p` and `c ≥ 1`, `π(p^{c+1}) ∣ p * π(p^c)`. -/
theorem pisanoPeriod_prime_pow_succ_dvd {p c : ℕ} (hc : 1 ≤ c) :
    pisanoPeriod (p ^ (c + 1)) ∣ p * pisanoPeriod (p ^ c) := by
  have hpc : ∀ i j : Fin 2, ((p ^ c : ℕ) : ℤ) ∣
      (((fibUnitInt ^ pisanoPeriod (p ^ c) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℤ) - 1) i j :=
    pisanoPeriod_dvd_iff_mat_dvd.mp dvd_rfl
  choose A hA using hpc
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of A
  have hQ : ((fibUnitInt ^ pisanoPeriod (p ^ c) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ) = 1 + ((p ^ c : ℕ) : ℤ) • M := by
    ext i j
    have := hA i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M, Matrix.of_apply]
    linarith
  rw [pisanoPeriod_dvd_iff_mat_dvd]
  intro i j
  have hQp : ((fibUnitInt ^ (p * pisanoPeriod (p ^ c)) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ) = (1 + ((p ^ c : ℕ) : ℤ) • M) ^ p := by
    rw [mul_comm, pow_mul, Units.val_pow_eq_pow_val, hQ]
  rw [hQp]
  exact matrix_one_add_pow_sub_one_dvd hc M i j

/-- **Wall Prime-Power Dichotomy**: for every prime `p` and `c ≥ 1`,
`π(p^{c+1}) ∈ {π(p^c), p * π(p^c)}`. -/
theorem pisanoPeriod_prime_pow_succ_dichotomy {p c : ℕ} (hp : p.Prime) (hc : 1 ≤ c) :
    pisanoPeriod (p ^ (c + 1)) = pisanoPeriod (p ^ c) ∨
      pisanoPeriod (p ^ (c + 1)) = p * pisanoPeriod (p ^ c) := by
  have h1 : pisanoPeriod (p ^ c) ∣ pisanoPeriod (p ^ (c + 1)) :=
    pisanoPeriod_dvd_of_dvd (pow_dvd_pow p (Nat.le_succ c))
  have h2 : pisanoPeriod (p ^ (c + 1)) ∣ p * pisanoPeriod (p ^ c) :=
    pisanoPeriod_prime_pow_succ_dvd hc
  obtain ⟨k, hk⟩ := h1
  rw [hk, mul_comm p] at h2
  have hpos : 0 < pisanoPeriod (p ^ c) := pisanoPeriod_pos (pow_pos hp.pos c)
  have hk_dvd : k ∣ p := (Nat.mul_dvd_mul_iff_left hpos).mp h2
  rcases (Nat.dvd_prime hp).mp hk_dvd with rfl | rfl
  · left; simpa using hk
  · right; rw [hk, mul_comm]

/-- Specialization to `c = 1`: every prime `p` satisfies `π(p²) = π(p)` (Wall–Sun–Sun)
or `π(p²) = p * π(p)`. -/
theorem pisanoPeriod_prime_sq_dichotomy {p : ℕ} (hp : p.Prime) :
    pisanoPeriod (p ^ 2) = pisanoPeriod p ∨ pisanoPeriod (p ^ 2) = p * pisanoPeriod p := by
  simpa using pisanoPeriod_prime_pow_succ_dichotomy hp (c := 1) le_rfl

/-- If `p` is prime and NOT a Wall–Sun–Sun prime, then `π(p²) = p * π(p)`. -/
theorem pisanoPeriod_prime_sq_of_not_wss {p : ℕ} (hp : p.Prime) (hnwss : ¬ IsWallSunSunPrime p) :
    pisanoPeriod (p ^ 2) = p * pisanoPeriod p :=
  (pisanoPeriod_prime_sq_dichotomy hp).resolve_left fun h => hnwss ⟨hp, h⟩

/-- Lifting step: if `¬ (π(p^{c+1}) ∣ π(p^c))` and `((p odd prime, c ≥ 1) ∨ (p = 2, c ≥ 2))`,
then `π(p^{c+1}) = p * π(p^c)` AND `¬ (π(p^{c+2}) ∣ π(p^{c+1}))`. -/
lemma pisanoPeriod_lift_step {p c : ℕ} (hp : p.Prime)
    (hcond : (p ≠ 2 ∧ 1 ≤ c) ∨ (p = 2 ∧ 2 ≤ c))
    (hstrict : ¬ pisanoPeriod (p ^ (c + 1)) ∣ pisanoPeriod (p ^ c)) :
    pisanoPeriod (p ^ (c + 1)) = p * pisanoPeriod (p ^ c) ∧
      ¬ pisanoPeriod (p ^ (c + 2)) ∣ pisanoPeriod (p ^ (c + 1)) := by
  have hc1 : 1 ≤ c := by rcases hcond with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hstep : pisanoPeriod (p ^ (c + 1)) = p * pisanoPeriod (p ^ c) :=
    (pisanoPeriod_prime_pow_succ_dichotomy hp hc1).resolve_left fun heq =>
      hstrict (heq ▸ dvd_rfl)
  refine ⟨hstep, ?_⟩
  intro hdiv
  rw [hstep] at hdiv
  have hpc : ∀ i j : Fin 2, ((p ^ c : ℕ) : ℤ) ∣
      (((fibUnitInt ^ pisanoPeriod (p ^ c) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℤ) - 1) i j :=
    pisanoPeriod_dvd_iff_mat_dvd.mp dvd_rfl
  choose A hA using hpc
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of A
  have hQ : ((fibUnitInt ^ pisanoPeriod (p ^ c) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ) = 1 + ((p ^ c : ℕ) : ℤ) • M := by
    ext i j
    have := hA i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M, Matrix.of_apply]
    linarith
  have hQp : ((fibUnitInt ^ (p * pisanoPeriod (p ^ c)) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ) = (1 + ((p ^ c : ℕ) : ℤ) • M) ^ p := by
    rw [mul_comm, pow_mul, Units.val_pow_eq_pow_val, hQ]
  have hmat2 := pisanoPeriod_dvd_iff_mat_dvd.mp hdiv
  apply hstrict
  rw [pisanoPeriod_dvd_iff_mat_dvd]
  intro i j
  have hd1 : ((p ^ (c + 2) : ℕ) : ℤ) ∣ (((1 + ((p ^ c : ℕ) : ℤ) • M) ^ p - 1) i j) := by
    rw [← hQp]; exact hmat2 i j
  have hd2 := matrix_one_add_pow_sub_lin_dvd hp hcond M i j
  have hd_diff : ((p ^ (c + 2) : ℕ) : ℤ) ∣
      (((1 + ((p ^ c : ℕ) : ℤ) • M) ^ p - 1) i j -
        ((1 + ((p ^ c : ℕ) : ℤ) • M) ^ p - (1 + ((p ^ (c + 1) : ℕ) : ℤ) • M)) i j) :=
    dvd_sub hd1 hd2
  have hsimp : (((1 + ((p ^ c : ℕ) : ℤ) • M) ^ p - 1) i j -
      ((1 + ((p ^ c : ℕ) : ℤ) • M) ^ p - (1 + ((p ^ (c + 1) : ℕ) : ℤ) • M)) i j) =
      ((p ^ (c + 1) : ℕ) : ℤ) * M i j := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsimp] at hd_diff
  have hp_dvd_M : (p : ℤ) ∣ M i j := by
    have hrew : ((p ^ (c + 2) : ℕ) : ℤ) = ((p ^ (c + 1) : ℕ) : ℤ) * (p : ℤ) := by
      push_cast; rw [pow_succ]
    rw [hrew] at hd_diff
    have hposZ : ((p ^ (c + 1) : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (pow_pos hp.pos (c + 1)).ne'
    exact (mul_dvd_mul_iff_left hposZ).mp hd_diff
  rw [hQ]
  have hent : ((1 + ((p ^ c : ℕ) : ℤ) • M - 1) i j) = ((p ^ c : ℕ) : ℤ) * M i j := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hent]
  have hrew : ((p ^ (c + 1) : ℕ) : ℤ) = ((p ^ c : ℕ) : ℤ) * (p : ℤ) := by
    push_cast; rw [pow_succ]
  rw [hrew]
  exact mul_dvd_mul_left _ hp_dvd_M

/-- **Wall's Prime-Power Lifting Theorem** for any non-Wall–Sun–Sun odd prime `p`:
`∀ a ≥ 1, π(p^a) = p^{a - 1} * π(p)`. -/
theorem pisanoPeriod_prime_pow_of_not_wss {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnwss : ¬ IsWallSunSunPrime p) :
    ∀ a : ℕ, 1 ≤ a → pisanoPeriod (p ^ a) = p ^ (a - 1) * pisanoPeriod p := by
  suffices h : ∀ k : ℕ,
      pisanoPeriod (p ^ (k + 1)) = p ^ k * pisanoPeriod p ∧
        ¬ pisanoPeriod (p ^ (k + 2)) ∣ pisanoPeriod (p ^ (k + 1)) by
    intro a ha
    have ha' : a = (a - 1) + 1 := by omega
    rw [ha']
    simpa using (h (a - 1)).1
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    intro hdiv
    simp only [zero_add, pow_one] at hdiv
    have hle : pisanoPeriod (p ^ 2) ≤ pisanoPeriod p :=
      Nat.le_of_dvd (pisanoPeriod_pos hp.pos) hdiv
    have hge : pisanoPeriod p ≤ pisanoPeriod (p ^ 2) :=
      Nat.le_of_dvd (pisanoPeriod_pos (pow_pos hp.pos 2))
        (pisanoPeriod_dvd_of_dvd (dvd_pow_self p (by decide)))
    exact hnwss ⟨hp, le_antisymm hle hge⟩
  | succ k ih =>
    have hstep := pisanoPeriod_lift_step hp (c := k + 1) (Or.inl ⟨hp2, by omega⟩) ih.2
    refine ⟨?_, hstep.2⟩
    rw [hstep.1, ih.1, pow_succ']
    ring

theorem not_isWallSunSunPrime_three : ¬ IsWallSunSunPrime 3 := by
  intro ⟨_, heq⟩
  rw [show (3 : ℕ) ^ 2 = 9 by decide, pisanoPeriod_nine, pisanoPeriod_three] at heq
  omega

theorem not_isWallSunSunPrime_five : ¬ IsWallSunSunPrime 5 := by
  intro ⟨_, heq⟩
  have hdvd : pisanoPeriod (5 ^ 2) ∣ 20 := by
    rw [heq, pisanoPeriod_five]
  have hf20 := (pisanoPeriod_dvd_iff.mp hdvd).1
  revert hf20
  decide

/-- Exact Pisano period of powers of `3`: `π(3^b) = 8 * 3^{b - 1}` for all `b ≥ 1`. -/
theorem pisanoPeriod_three_pow {b : ℕ} (hb : 1 ≤ b) :
    pisanoPeriod (3 ^ b) = 8 * 3 ^ (b - 1) := by
  have h := pisanoPeriod_prime_pow_of_not_wss (by decide) (by decide)
    not_isWallSunSunPrime_three b hb
  rw [h, pisanoPeriod_three, mul_comm]

/-- Exact Pisano period of powers of `5`: `π(5^c) = 4 * 5^c` for all `c ≥ 1`. -/
theorem pisanoPeriod_five_pow {c : ℕ} (hc : 1 ≤ c) :
    pisanoPeriod (5 ^ c) = 4 * 5 ^ c := by
  have h := pisanoPeriod_prime_pow_of_not_wss (by decide) (by decide)
    not_isWallSunSunPrime_five c hc
  rw [h, pisanoPeriod_five]
  have heq : 5 ^ c = 5 ^ (c - 1) * 5 := by
    rw [← pow_succ, Nat.sub_add_cancel hc]
  rw [heq]; ring

/-- Exact Pisano period of powers of `2`: `π(2^a) = 3 * 2^{a - 1}` for all `a ≥ 1`. -/
theorem pisanoPeriod_two_pow {a : ℕ} (ha : 1 ≤ a) :
    pisanoPeriod (2 ^ a) = 3 * 2 ^ (a - 1) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · simpa using pisanoPeriod_two
  suffices h : ∀ k : ℕ,
      pisanoPeriod (2 ^ (k + 2)) = 3 * 2 ^ (k + 1) ∧
        ¬ pisanoPeriod (2 ^ (k + 3)) ∣ pisanoPeriod (2 ^ (k + 2)) by
    have ha' : a = (a - 2) + 2 := by omega
    rw [ha']
    simpa [show (a - 2) + 1 = a - 1 by omega] using (h (a - 2)).1
  intro k
  induction k with
  | zero =>
    refine ⟨by simpa using pisanoPeriod_four, ?_⟩
    intro hdiv
    rw [show (2 : ℕ) ^ 2 = 4 by decide, pisanoPeriod_four] at hdiv
    have hf6 := (pisanoPeriod_dvd_iff.mp hdiv).2
    revert hf6
    decide
  | succ k ih =>
    have hstep := pisanoPeriod_lift_step Nat.prime_two (c := k + 2) (Or.inr ⟨rfl, by omega⟩) ih.2
    refine ⟨?_, hstep.2⟩
    rw [hstep.1, ih.1]
    rw [pow_succ]; ring

/-! ### Fast Modular Fibonacci Pair Helper (Kernel-Friendly Small-Modulus Checks) -/

/-- Iterative modular Fibonacci pair `(F_k mod n, F_{k+1} mod n)` using only arithmetic mod `n`. -/
def fibModPair (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0 % n, 1 % n)
  | k + 1 =>
    let p := fibModPair n k
    (p.2, (p.1 + p.2) % n)

lemma fibModPair_eq (n k : ℕ) :
    fibModPair n k = (Nat.fib k % n, Nat.fib (k + 1) % n) := by
  induction k with
  | zero => simp [fibModPair]
  | succ k ih =>
    simp only [fibModPair, ih, Prod.mk.injEq, true_and]
    rw [Nat.fib_add_two]
    simp [Nat.add_mod]

lemma fib_zmod_eq_zero_iff_fibModPair {n k : ℕ} :
    (Nat.fib k : ZMod n) = 0 ↔ (fibModPair n k).1 = 0 := by
  rw [fibModPair_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

lemma pisanoPeriod_dvd_iff_fibModPair {n k : ℕ} (hn : 1 < n) :
    pisanoPeriod n ∣ k ↔ fibModPair n k = (0, 1) := by
  rw [pisanoPeriod_dvd_iff, fibModPair_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ n).mp h0), ?_⟩
    have hsub : ((Nat.fib (k + 1) : ZMod n) - 1) = 0 := sub_eq_zero.mpr h1
    have hpos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
    have hnat : ((Nat.fib (k + 1) - 1 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]; exact hsub
    have hdvd : n ∣ Nat.fib (k + 1) - 1 := (ZMod.natCast_eq_zero_iff _ n).mp hnat
    obtain ⟨q, hq⟩ := hdvd
    have hEq : Nat.fib (k + 1) = n * q + 1 := by omega
    rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hn]
  · rintro ⟨h0, h1⟩
    refine ⟨(ZMod.natCast_eq_zero_iff _ n).mpr (Nat.dvd_iff_mod_eq_zero.mpr h0), ?_⟩
    have hpos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
    have hdiv := Nat.div_add_mod (Nat.fib (k + 1)) n
    have hdvd : n ∣ Nat.fib (k + 1) - 1 := ⟨Nat.fib (k + 1) / n, by omega⟩
    have h0' : ((Nat.fib (k + 1) - 1 : ℕ) : ZMod n) = 0 :=
      (ZMod.natCast_eq_zero_iff _ n).mpr hdvd
    rw [Nat.cast_sub hpos, Nat.cast_one, sub_eq_zero] at h0'
    exact h0'

private lemma entryPoint_eq_of_fibModPair {n z : ℕ} (hn : 0 < n) (hz : 0 < z)
    (h0 : (fibModPair n z).1 = 0)
    (hmin : ∀ k < z, 0 < k → (fibModPair n k).1 ≠ 0) :
    entryPoint n = z := by
  have hdvd : entryPoint n ∣ z :=
    (entryPoint_dvd_iff hn z).mpr (fib_zmod_eq_zero_iff_fibModPair.mpr h0)
  have hle : entryPoint n ≤ z := Nat.le_of_dvd hz hdvd
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · exfalso
    exact hmin (entryPoint n) hlt (entryPoint_pos hn)
      (fib_zmod_eq_zero_iff_fibModPair.mp (fib_entryPoint_mod_eq_zero hn))

theorem entryPoint_seven : entryPoint 7 = 8 := by
  refine entryPoint_eq_of_fibModPair (by decide) (by decide) (by decide) ?_
  intro k hk hpos
  interval_cases k <;> decide

theorem entryPoint_nineteen : entryPoint 19 = 18 := by
  refine entryPoint_eq_of_fibModPair (by decide) (by decide) (by decide) ?_
  intro k hk hpos
  interval_cases k <;> decide

theorem entryPoint_thirtyone : entryPoint 31 = 30 := by
  refine entryPoint_eq_of_fibModPair (by decide) (by decide) (by decide) ?_
  intro k hk hpos
  interval_cases k <;> decide

/-- Note: `z(61) = 15` (and `π(61) = 4 * 15 = 60`), still divisible by `3`. -/
theorem entryPoint_sixtyone : entryPoint 61 = 15 := by
  refine entryPoint_eq_of_fibModPair (by decide) (by decide) (by decide) ?_
  intro k hk hpos
  interval_cases k <;> decide

private lemma one_le_factorization_of_mem_primeFactors {m p : ℕ} (hp : p ∈ m.primeFactors) :
    1 ≤ m.factorization p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hne : m ≠ 0 := by
    rintro rfl; simp at hp
  exact (hprime.pow_dvd_iff_le_factorization hne).mp (by simpa using hdvd)

/-! ## Section 4: Theorem 1 (Odd-Root Rigidity) & Theorem 4 (Two-Channel Hierarchy) -/

/-- **Theorem 1 (Odd-Root Rigidity, `ℤ` form)**:
For every prime power `p^a` (`p` prime, `a ≥ 1`) and every odd integer `r`,
`F_r ≡ 1 (mod p^a) ↔ r ≡ ±1 (mod π(p^a))`. No sporadic odd root ever exists. -/
theorem theorem1_odd_root_rigidity_int {p a : ℕ} (hp : p.Prime) (_ha : 1 ≤ a) {r : ℤ}
    (hr : Odd r) :
    (Int.fib r : ZMod (p ^ a)) = 1 ↔
      (pisanoPeriod (p ^ a) : ℤ) ∣ r - 1 ∨ (pisanoPeriod (p ^ a) : ℤ) ∣ r + 1 := by
  constructor
  · intro hFr
    set y : ℤ := Int.fib (r + 1)
    have hrec : Int.fib (r + 1) = Int.fib (r - 1) + Int.fib r := by
      have := Int.fib_add_two (r - 1)
      have h1 : r - 1 + 2 = r + 1 := by ring
      have h2 : r - 1 + 1 = r := by ring
      rw [h1, h2] at this; exact this
    have hFm1 : (Int.fib (r - 1) : ZMod (p ^ a)) = (y : ZMod (p ^ a)) - 1 := by
      have hcast : (y : ZMod (p ^ a)) =
          (Int.fib (r - 1) : ZMod (p ^ a)) + (Int.fib r : ZMod (p ^ a)) := by
        dsimp [y]; rw [hrec]; push_cast; rfl
      rw [hFr] at hcast
      linear_combination -hcast
    have hcas := fib_cassini_odd r hr
    have hcasZ : (y : ZMod (p ^ a)) * (Int.fib (r - 1) : ZMod (p ^ a)) -
        (Int.fib r : ZMod (p ^ a)) ^ 2 = -1 := by
      have : ((Int.fib (r + 1) * Int.fib (r - 1) - Int.fib r ^ 2 : ℤ) : ZMod (p ^ a)) = -1 := by
        rw [hcas]; simp
      simpa [y] using this
    rw [hFm1, hFr] at hcasZ
    have hprod0 : ((y * (y - 1) : ℤ) : ZMod (p ^ a)) = 0 := by
      push_cast
      linear_combination hcasZ
    have hdvd : ((p ^ a : ℕ) : ℤ) ∣ y * (y - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ a)).mp hprod0
    have hdiff : ¬ (p : ℤ) ∣ (y - (y - 1)) := by
      have : y - (y - 1) = 1 := by ring
      rw [this]
      intro h1
      exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
    rcases prime_pow_int_dvd_mul_or hp hdiff hdvd with hy0 | hy1
    · right
      have hy0Z : (Int.fib (r + 1) : ZMod (p ^ a)) = (Int.fib (-1 + 1) : ZMod (p ^ a)) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd y (p ^ a)).mpr hy0
        simpa [y] using h0
      have hstate := (fib_state_eq_iff_pisanoPeriod_dvd (n := p ^ a) r (-1)).mp
        ⟨by simpa using hFr, hy0Z⟩
      simpa [sub_neg_eq_add] using hstate
    · left
      have hy1Z : (Int.fib (r + 1) : ZMod (p ^ a)) = (Int.fib (1 + 1) : ZMod (p ^ a)) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - 1) (p ^ a)).mpr hy1
        push_cast at h0
        simpa [y, sub_eq_zero] using h0
      exact (fib_state_eq_iff_pisanoPeriod_dvd (n := p ^ a) r 1).mp
        ⟨by simpa using hFr, hy1Z⟩
  · rintro (h1 | hm1)
    · have h := fib_mod_eq_of_pisanoPeriod_dvd h1
      simpa using h
    · have h := fib_mod_eq_of_pisanoPeriod_dvd (s := -1) (by simpa [sub_neg_eq_add] using hm1)
      simpa using h

/-- **Theorem 1 (Odd-Root Rigidity, `ℕ` form)**:
For every prime power `p^a` (`a ≥ 1`) and every odd `r : ℕ`,
`F_r ≡ 1 (mod p^a) ↔ π(p^a) ∣ r - 1 ∨ π(p^a) ∣ r + 1`. -/
theorem theorem1_odd_root_rigidity {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) {r : ℕ}
    (hr : Odd r) :
    (Nat.fib r : ZMod (p ^ a)) = 1 ↔
      pisanoPeriod (p ^ a) ∣ r - 1 ∨ pisanoPeriod (p ^ a) ∣ r + 1 := by
  have hr1 : 1 ≤ r := by obtain ⟨k, rfl⟩ := hr; omega
  have hrZ : Odd (r : ℤ) := by obtain ⟨k, rfl⟩ := hr; exact ⟨k, by push_cast; ring⟩
  have h := theorem1_odd_root_rigidity_int hp ha hrZ
  have hfib : (Int.fib (r : ℤ) : ZMod (p ^ a)) = (Nat.fib r : ZMod (p ^ a)) := by
    rw [Int.fib_natCast]; simp
  rw [hfib] at h
  have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  have hadd : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
  rw [h, ← hsub, ← hadd, Int.ofNat_dvd, Int.ofNat_dvd]

/-- **Theorem 4 (Two-Channel Theorem for Odd Members of `A111035`)**:
An odd positive integer `m` lies in `A111035` if and only if every prime power `p^a ∥ m`
satisfies `π(p^a) ∣ m + 1` (Channel A) or `π(p^a) ∣ m + 3` (Channel B).
No sporadic escape exists for odd members. -/
theorem theorem4_odd_two_channel {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    InA111035 m ↔
      ∀ p ∈ m.primeFactors,
        pisanoPeriod (p ^ m.factorization p) ∣ m + 1 ∨
        pisanoPeriod (p ^ m.factorization p) ∣ m + 3 := by
  rw [inA111035_iff_prime_pow hm]
  refine forall₂_congr fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have ha_pos : 1 ≤ m.factorization p := one_le_factorization_of_mem_primeFactors hp
  have hodd2 : Odd (m + 2) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k + 1, by ring⟩
  have h1 := theorem1_odd_root_rigidity hp_prime ha_pos hodd2
  have hfib : (Int.fib ((m : ℤ) + 2) : ZMod (p ^ m.factorization p)) =
      (Nat.fib (m + 2) : ZMod (p ^ m.factorization p)) := by
    have : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; rfl
    rw [← this, Int.fib_natCast]; simp
  rw [hfib, h1]
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = m + 3 by omega]

/-- **Corollary 4.1(1)**: `5` never divides any odd member of `A111035`. -/
theorem corollary4_1_five_not_dvd_odd {m : ℕ} (hodd : Odd m) (hA : InA111035 m) :
    ¬ 5 ∣ m := by
  intro h5
  have hm : 0 < m := hA.1
  have hmem : 5 ∈ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨by decide, h5, hm.ne'⟩
  have hch := (theorem4_odd_two_channel hm hodd).mp hA 5 hmem
  have ha1 : 1 ≤ m.factorization 5 := one_le_factorization_of_mem_primeFactors hmem
  have h5_dvd_pi : 5 ∣ pisanoPeriod (5 ^ m.factorization 5) := by
    have h1 : pisanoPeriod 5 ∣ pisanoPeriod (5 ^ m.factorization 5) :=
      pisanoPeriod_dvd_of_dvd (dvd_pow_self 5 (by omega))
    rw [pisanoPeriod_five] at h1
    exact dvd_trans (by decide : 5 ∣ 20) h1
  rcases hch with hA_ch | hB_ch
  · have h51 : 5 ∣ m + 1 := dvd_trans h5_dvd_pi hA_ch
    omega
  · have h53 : 5 ∣ m + 3 := dvd_trans h5_dvd_pi hB_ch
    omega

/-- **Corollary 4.1(2)** (Class-1 Prime Constraints, `m ≡ 1 (mod 24)`):
Every prime `p ∣ m` satisfies `3 ∤ z(p)` and `z(p) % 4 ≠ 0`; moreover, if `p` enters via
Channel A (`π(p^a) ∣ m + 1`), then `z(p) % 4 = 2`. -/
theorem corollary4_1_class1_prime_constraints {m : ℕ} (hmod : m % 24 = 1) (hA : InA111035 m)
    {p : ℕ} (hp : p ∈ m.primeFactors) :
    ¬ 3 ∣ entryPoint p ∧ entryPoint p % 4 ≠ 0 ∧
      (pisanoPeriod (p ^ m.factorization p) ∣ m + 1 → entryPoint p % 4 = 2) := by
  have hm : 0 < m := hA.1
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : m % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hp_dvd
    omega
  have ha1 : 1 ≤ m.factorization p := one_le_factorization_of_mem_primeFactors hp
  have hpi_p_dvd : pisanoPeriod p ∣ pisanoPeriod (p ^ m.factorization p) :=
    pisanoPeriod_dvd_of_dvd (dvd_pow_self p (by omega))
  have hz_dvd_pi : entryPoint p ∣ pisanoPeriod p := entryPoint_dvd_pisanoPeriod hp_prime.pos
  have hch := (theorem4_odd_two_channel hm hodd).mp hA p hp
  have hnot3_m1 : ¬ 3 ∣ m + 1 := by omega
  have hnot3_m3 : ¬ 3 ∣ m + 3 := by omega
  have hnot8_m1 : ¬ 8 ∣ m + 1 := by omega
  have hnot8_m3 : ¬ 8 ∣ m + 3 := by omega
  have hnot4_m1 : ¬ 4 ∣ m + 1 := by omega
  obtain ⟨hv_odd, _, hv_0⟩ := vinson_odd_prime_pow hp_prime hp2 (a := 1) le_rfl
  simp only [pow_one] at hv_odd hv_0
  refine ⟨?_, ?_, ?_⟩
  · intro h3z
    have h3pi : 3 ∣ pisanoPeriod (p ^ m.factorization p) :=
      dvd_trans h3z (dvd_trans hz_dvd_pi hpi_p_dvd)
    rcases hch with h1 | h3
    · exact hnot3_m1 (dvd_trans h3pi h1)
    · exact hnot3_m3 (dvd_trans h3pi h3)
  · intro hz0
    have hpi_eq : pisanoPeriod p = 2 * entryPoint p := (hv_0 hz0).1
    have h8pi : 8 ∣ pisanoPeriod p := by omega
    have h8pa : 8 ∣ pisanoPeriod (p ^ m.factorization p) := dvd_trans h8pi hpi_p_dvd
    rcases hch with h1 | h3
    · exact hnot8_m1 (dvd_trans h8pa h1)
    · exact hnot8_m3 (dvd_trans h8pa h3)
  · intro hchA
    have hpi_m1 : pisanoPeriod p ∣ m + 1 := dvd_trans hpi_p_dvd hchA
    have hz_mod : entryPoint p % 4 = 0 ∨ entryPoint p % 4 = 1 ∨
        entryPoint p % 4 = 2 ∨ entryPoint p % 4 = 3 := by omega
    rcases hz_mod with h0 | h1 | h2 | h3
    · exfalso
      have hpi_eq := (hv_0 h0).1
      have h4pi : 4 ∣ pisanoPeriod p := by omega
      exact hnot4_m1 (dvd_trans h4pi hpi_m1)
    · exfalso
      have hpi_eq := (hv_odd (Nat.odd_iff.mpr (by omega))).1
      have h4pi : 4 ∣ pisanoPeriod p := by omega
      exact hnot4_m1 (dvd_trans h4pi hpi_m1)
    · exact h2
    · exfalso
      have hpi_eq := (hv_odd (Nat.odd_iff.mpr (by omega))).1
      have h4pi : 4 ∣ pisanoPeriod p := by omega
      exact hnot4_m1 (dvd_trans h4pi hpi_m1)

/-- Concrete forbidden primes for class-1 members (`m ≡ 1 (mod 24)`): `7, 19, 31, 61 ∤ m`. -/
theorem corollary4_1_class1_forbidden_primes {m : ℕ} (hmod : m % 24 = 1) (hA : InA111035 m) :
    ¬ 7 ∣ m ∧ ¬ 19 ∣ m ∧ ¬ 31 ∣ m ∧ ¬ 61 ∣ m := by
  have hm : m ≠ 0 := hA.1.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hd
    have hmem : 7 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd, hm⟩
    have hc := (corollary4_1_class1_prime_constraints hmod hA hmem).2.1
    rw [entryPoint_seven] at hc; exact hc (by decide)
  · intro hd
    have hmem : 19 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd, hm⟩
    have hc := (corollary4_1_class1_prime_constraints hmod hA hmem).1
    rw [entryPoint_nineteen] at hc; exact hc (by decide)
  · intro hd
    have hmem : 31 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd, hm⟩
    have hc := (corollary4_1_class1_prime_constraints hmod hA hmem).1
    rw [entryPoint_thirtyone] at hc; exact hc (by decide)
  · intro hd
    have hmem : 61 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd, hm⟩
    have hc := (corollary4_1_class1_prime_constraints hmod hA hmem).1
    rw [entryPoint_sixtyone] at hc; exact hc (by decide)

/-- **Corollary 4.1(3a)** (Re-derivation of Mandal–Mohan odd-class exclusion `m ≢ 3 (mod 24)`):
No integer `m ≡ 3 (mod 24)` lies in `A111035` because the prime `3` fails both channels. -/
theorem corollary4_1_odd_class_3_empty {m : ℕ} (hmod : m % 24 = 3) : ¬ InA111035 m := by
  intro hA
  have hm : 0 < m := hA.1
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h3 : 3 ∣ m := by omega
  have hmem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hm.ne'⟩
  have hch := (theorem4_odd_two_channel hm hodd).mp hA 3 hmem
  have ha1 : 1 ≤ m.factorization 3 := one_le_factorization_of_mem_primeFactors hmem
  have h8 : 8 ∣ pisanoPeriod (3 ^ m.factorization 3) := by
    rw [pisanoPeriod_three_pow ha1]; exact dvd_mul_right _ _
  rcases hch with h1 | h3'
  · have : 8 ∣ m + 1 := dvd_trans h8 h1; omega
  · have : 8 ∣ m + 3 := dvd_trans h8 h3'; omega

/-- **Corollary 4.1(3b)** (Re-derivation of Mandal–Mohan odd-class exclusion `m ≢ 9 (mod 24)`):
No integer `m ≡ 9 (mod 24)` lies in `A111035` because the prime `3` fails both channels. -/
theorem corollary4_1_odd_class_9_empty {m : ℕ} (hmod : m % 24 = 9) : ¬ InA111035 m := by
  intro hA
  have hm : 0 < m := hA.1
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h3 : 3 ∣ m := by omega
  have hmem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hm.ne'⟩
  have hch := (theorem4_odd_two_channel hm hodd).mp hA 3 hmem
  have ha1 : 1 ≤ m.factorization 3 := one_le_factorization_of_mem_primeFactors hmem
  have h8 : 8 ∣ pisanoPeriod (3 ^ m.factorization 3) := by
    rw [pisanoPeriod_three_pow ha1]; exact dvd_mul_right _ _
  rcases hch with h1 | h3'
  · have : 8 ∣ m + 1 := dvd_trans h8 h1; omega
  · have : 8 ∣ m + 3 := dvd_trans h8 h3'; omega

/-- **Corollary 4.1(3c)** (Class-15 forced valuation):
Every `m ≡ 15 (mod 24)` in `A111035` satisfies `9 ∤ m` (so `3 ∥ m`) and `8 ∣ m + 1`. -/
theorem corollary4_1_odd_class_15_forced {m : ℕ} (hmod : m % 24 = 15) (hA : InA111035 m) :
    ¬ 9 ∣ m ∧ 8 ∣ m + 1 := by
  refine ⟨?_, by omega⟩
  intro h9
  have hm : 0 < m := hA.1
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h3 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 9) h9
  have hmem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hm.ne'⟩
  have hch := (theorem4_odd_two_channel hm hodd).mp hA 3 hmem
  have ha2 : 2 ≤ m.factorization 3 := by
    have hd : 3 ^ 2 ∣ m := by simpa using h9
    exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hm.ne').mp hd
  have h24 : 24 ∣ pisanoPeriod (3 ^ m.factorization 3) := by
    have h1 : pisanoPeriod 9 ∣ pisanoPeriod (3 ^ m.factorization 3) :=
      pisanoPeriod_dvd_of_dvd (by
        rw [show (9 : ℕ) = 3 ^ 2 by decide]
        exact pow_dvd_pow 3 ha2)
    rwa [pisanoPeriod_nine] at h1
  rcases hch with h1 | h3'
  · have : 24 ∣ m + 1 := dvd_trans h24 h1; omega
  · have : 24 ∣ m + 3 := dvd_trans h24 h3'; omega

/-- **Corollary 4.2 (Channel-Width Hierarchy for Odd Classes mod 24)**:
Among all 12 odd residue classes mod 24:
- `{3, 9}` are provably empty;
- `{1, 19}` are the unique two narrowest surviving classes (neither `3` nor `8` divides
  `r + 1` or `r + 3`);
- every other surviving odd class `{5, 7, 11, 13, 15, 17, 21, 23}` admits a strictly wider
  `(2, 3)`-divisibility channel (`3 ∣ r + 1 ∨ 3 ∣ r + 3 ∨ 8 ∣ r + 1 ∨ 8 ∣ r + 3`). -/
theorem corollary4_2_odd_channel_width_hierarchy (r : ℕ) (hodd : Odd r) (hr : r < 24) :
    ((r = 3 ∨ r = 9) ∧ ∀ m, m % 24 = r → ¬ InA111035 m) ∨
    ((r = 1 ∨ r = 19) ∧ ¬ 3 ∣ r + 1 ∧ ¬ 3 ∣ r + 3 ∧ ¬ 8 ∣ r + 1 ∧ ¬ 8 ∣ r + 3) ∨
    (r ≠ 1 ∧ r ≠ 3 ∧ r ≠ 9 ∧ r ≠ 19 ∧ (3 ∣ r + 1 ∨ 3 ∣ r + 3 ∨ 8 ∣ r + 1 ∨ 8 ∣ r + 3)) := by
  have hrmod : r % 2 = 1 := Nat.odd_iff.mp hodd
  interval_cases r <;>
    first
    | exact absurd hrmod (by decide)
    | exact Or.inl ⟨Or.inl rfl, fun m hm => corollary4_1_odd_class_3_empty hm⟩
    | exact Or.inl ⟨Or.inr rfl, fun m hm => corollary4_1_odd_class_9_empty hm⟩
    | exact Or.inr (Or.inl ⟨by decide, by decide, by decide, by decide, by decide⟩)
    | exact Or.inr (Or.inr ⟨by decide, by decide, by decide, by decide, by decide⟩)

/-! ## Section 5: Theorem 2 (Complete Root Classification & Even Channels) -/

/-- Auxiliary: `Q^k = -I` modulo `p^a` (`p ≥ 3`) iff `z(p^a) % 4 ≠ 2` and `k ≡ π/2 (mod π)`. -/
lemma fibUnitMod_zpow_eq_neg_one_iff {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (k : ℤ) :
    ((fibUnitMod (p ^ a) ^ k : (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) = -1 ↔
      entryPoint (p ^ a) % 4 ≠ 2 ∧
        (pisanoPeriod (p ^ a) : ℤ) ∣ k - (pisanoPeriod (p ^ a) / 2 : ℕ) := by
  set N := p ^ a
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hN2 : 2 < N := by
    have : p ≤ N := Nat.le_self_pow (show a ≠ 0 by omega) p
    omega
  set π := pisanoPeriod N
  have hπ_even : Even π := wall_even hN2
  obtain ⟨h, hπ_eq⟩ := hπ_even
  have hhalf : π / 2 = h := by omega
  constructor
  · intro hk
    have hk2 : fibUnitMod N ^ (2 * k) = 1 := by
      apply Units.ext
      rw [show (2 : ℤ) * k = k + k by ring, zpow_add, Units.val_mul, hk]
      simp
    have hπ_dvd_2k : (π : ℤ) ∣ 2 * k :=
      (orderOf_dvd_iff_zpow_eq_one).mpr hk2
    have hh_dvd_k : (h : ℤ) ∣ k := by
      rw [hπ_eq] at hπ_dvd_2k
      have h2 : ((h + h : ℕ) : ℤ) = 2 * (h : ℤ) := by push_cast; ring
      rw [h2] at hπ_dvd_2k
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hπ_dvd_2k
    obtain ⟨t, ht⟩ := hh_dvd_k
    have ht_odd : Odd t := by
      by_contra hnot
      rw [Int.not_odd_iff_even] at hnot
      obtain ⟨s, rfl⟩ := hnot
      have hπ_dvd_k : (π : ℤ) ∣ k := by
        refine ⟨s, ?_⟩
        rw [ht, hπ_eq]; push_cast; ring
      have hk1 : fibUnitMod N ^ k = 1 := orderOf_dvd_iff_zpow_eq_one.mp hπ_dvd_k
      have h1 : ((fibUnitMod N ^ k : (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ) :
          Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 := by rw [hk1]; rfl
      rw [hk] at h1
      exact neg_one_ne_one_mat_zmod hN2 h1
    obtain ⟨s, rfl⟩ := ht_odd
    have hdiff : (π : ℤ) ∣ k - (π / 2 : ℕ) := by
      refine ⟨s, ?_⟩
      rw [hhalf, ht, hπ_eq]; push_cast; ring
    have hshift : fibUnitMod N ^ k = fibUnitMod N ^ ((π / 2 : ℕ) : ℤ) := by
      rw [← mul_inv_eq_one, ← zpow_sub]
      exact orderOf_dvd_iff_zpow_eq_one.mp hdiff
    have hhalf_neg : ((fibUnitMod N ^ (π / 2) : (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod N)) = -1 := by
      rw [← zpow_natCast, ← hshift]
      exact hk
    exact ⟨(fibUnitMod_half_pisano_eq_neg_one_iff hp hp2 ha).mp hhalf_neg, hdiff⟩
  · rintro ⟨hz, hdiff⟩
    have hhalf_neg := (fibUnitMod_half_pisano_eq_neg_one_iff hp hp2 ha).mpr hz
    have hshift : fibUnitMod N ^ k = fibUnitMod N ^ ((π / 2 : ℕ) : ℤ) := by
      rw [← mul_inv_eq_one, ← zpow_sub]
      exact orderOf_dvd_iff_zpow_eq_one.mp hdiff
    rw [hshift, zpow_natCast]
    exact hhalf_neg

/-- **Theorem 2a (Complete Root Classification for `p ≥ 5`)**:
For every prime power `p^a` with `p ≥ 5`, `a ≥ 1`, and every integer `r`:
`F_r ≡ 1 (mod p^a)` iff `r ∈ {1, -1, 2} ∪ {π/2 - 2  iff  z(p^a) % 4 ≠ 2} (mod π(p^a))`. -/
theorem theorem2_complete_root_classification_ge_five {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 1 ≤ a) (r : ℤ) :
    (Int.fib r : ZMod (p ^ a)) = 1 ↔
      (pisanoPeriod (p ^ a) : ℤ) ∣ r - 1 ∨
      (pisanoPeriod (p ^ a) : ℤ) ∣ r + 1 ∨
      (pisanoPeriod (p ^ a) : ℤ) ∣ r - 2 ∨
      (entryPoint (p ^ a) % 4 ≠ 2 ∧
        (pisanoPeriod (p ^ a) : ℤ) ∣ r + 2 - (pisanoPeriod (p ^ a) / 2 : ℕ)) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  constructor
  · intro hFr
    rcases Int.even_or_odd r with heven | hodd
    · set y : ℤ := Int.fib (r + 1)
      have hrec : Int.fib (r + 1) = Int.fib (r - 1) + Int.fib r := by
        have := Int.fib_add_two (r - 1)
        have h1 : r - 1 + 2 = r + 1 := by ring
        have h2 : r - 1 + 1 = r := by ring
        rw [h1, h2] at this; exact this
      have hFm1 : (Int.fib (r - 1) : ZMod (p ^ a)) = (y : ZMod (p ^ a)) - 1 := by
        have hcast : (y : ZMod (p ^ a)) =
            (Int.fib (r - 1) : ZMod (p ^ a)) + (Int.fib r : ZMod (p ^ a)) := by
          dsimp [y]; rw [hrec]; push_cast; rfl
        rw [hFr] at hcast
        linear_combination -hcast
      have hcas := fib_cassini_even r heven
      have hcasZ : (y : ZMod (p ^ a)) * (Int.fib (r - 1) : ZMod (p ^ a)) -
          (Int.fib r : ZMod (p ^ a)) ^ 2 = 1 := by
        have : ((Int.fib (r + 1) * Int.fib (r - 1) - Int.fib r ^ 2 : ℤ) : ZMod (p ^ a)) = 1 := by
          rw [hcas]; simp
        simpa [y] using this
      rw [hFm1, hFr] at hcasZ
      have hprod0 : (((y - 2) * (y + 1) : ℤ) : ZMod (p ^ a)) = 0 := by
        push_cast
        linear_combination hcasZ
      have hdvd : ((p ^ a : ℕ) : ℤ) ∣ (y - 2) * (y + 1) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ a)).mp hprod0
      have hdiff : ¬ (p : ℤ) ∣ ((y - 2) - (y + 1)) := by
        have : (y - 2) - (y + 1) = -3 := by ring
        rw [this, dvd_neg]
        intro h3
        have hd3 : p ∣ 3 := Int.ofNat_dvd.mp h3
        have := Nat.le_of_dvd (by decide) hd3
        omega
      rcases prime_pow_int_dvd_mul_or hp hdiff hdvd with hy2 | hym1
      · right; right; left
        have hy2Z : (Int.fib (r + 1) : ZMod (p ^ a)) = (Int.fib (2 + 1) : ZMod (p ^ a)) := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - 2) (p ^ a)).mpr hy2
          push_cast at h0
          have hF3 : (Int.fib (2 + 1) : ZMod (p ^ a)) = 2 := by
            have : Int.fib (2 + 1) = 2 := by decide
            rw [this]; norm_num
          rw [hF3]
          simpa [y, sub_eq_zero] using h0
        exact (fib_state_eq_iff_pisanoPeriod_dvd (n := p ^ a) r 2).mp
          ⟨by simpa using hFr, hy2Z⟩
      · right; right; right
        have hym1Z : (y : ZMod (p ^ a)) = -1 := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y + 1) (p ^ a)).mpr hym1
          push_cast at h0
          exact eq_neg_of_add_eq_zero_left h0
        have hQr : ((fibUnitMod (p ^ a) ^ r : (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) :
            Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) =
            !![(-1 : ZMod (p ^ a)), 1; 1, -2] := by
          rw [fibUnitMod_zpow, mat2_eq_iff]
          refine ⟨by simpa [y] using hym1Z, hFr, hFr, ?_⟩
          rw [hFm1, hym1Z]; ring
        have hQ2 : ((fibUnitMod (p ^ a) ^ (2 : ℤ) : (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) :
            Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) =
            !![(2 : ZMod (p ^ a)), 1; 1, 1] := by
          rw [fibUnitMod_zpow, mat2_eq_iff]
          refine ⟨?_, ?_, ?_, ?_⟩
          · have : Int.fib (2 + 1) = 2 := by decide
            rw [this]; norm_num
          · simp
          · simp
          · simp
        have hQr2 : ((fibUnitMod (p ^ a) ^ (r + 2) : (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) :
            Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) = -1 := by
          rw [zpow_add, Units.val_mul, hQr, hQ2, mat2_mul]
          ext i j
          fin_cases i <;> fin_cases j <;> simp <;> ring
        exact (fibUnitMod_zpow_eq_neg_one_iff hp hp2 ha (r + 2)).mp hQr2
    · rcases (theorem1_odd_root_rigidity_int hp ha hodd).mp hFr with h1 | hm1
      · exact Or.inl h1
      · exact Or.inr (Or.inl hm1)
  · rintro (h1 | hm1 | h2 | ⟨hz, hH⟩)
    · simpa using fib_mod_eq_of_pisanoPeriod_dvd h1
    · simpa using fib_mod_eq_of_pisanoPeriod_dvd (s := -1) (by simpa [sub_neg_eq_add] using hm1)
    · simpa using fib_mod_eq_of_pisanoPeriod_dvd h2
    · have hQr2 := (fibUnitMod_zpow_eq_neg_one_iff hp hp2 ha (r + 2)).mpr ⟨hz, hH⟩
      have hQm2 : ((fibUnitMod (p ^ a) ^ (-2 : ℤ) : (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) =
          !![(1 : ZMod (p ^ a)), -1; -1, 2] := by
        rw [fibUnitMod_zpow, mat2_eq_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have : Int.fib (-2 + 1) = 1 := by decide
          rw [this]; simp
        · simp
        · simp
        · have : Int.fib (-2 - 1) = 2 := by decide
          rw [this]; norm_num
      have hQr : ((fibUnitMod (p ^ a) ^ r : (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) =
          -((fibUnitMod (p ^ a) ^ (-2 : ℤ) : (Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))ˣ) :
          Matrix (Fin 2) (Fin 2) (ZMod (p ^ a))) := by
        have hsplit : r = (r + 2) + (-2) := by ring
        conv_lhs => rw [hsplit]
        rw [zpow_add, Units.val_mul, hQr2, neg_mul, one_mul]
      rw [fibUnitMod_zpow, hQm2] at hQr
      have h01 := congr_fun (congr_fun hQr 0) 1
      simpa using h01

/-- `-I` is never a power of `Q` modulo `4`. -/
lemma fibUnitMod_four_zpow_ne_neg_one (k : ℤ) :
    ((fibUnitMod 4 ^ k : (Matrix (Fin 2) (Fin 2) (ZMod 4))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod 4)) ≠ -1 := by
  have hpi : pisanoPeriod 4 = 6 := pisanoPeriod_four
  have hmod : (pisanoPeriod 4 : ℤ) ∣ k - (k % 6) := by
    rw [hpi]; exact ⟨k / 6, by omega⟩
  have hshift : fibUnitMod 4 ^ k = fibUnitMod 4 ^ (k % 6) := by
    rw [← mul_inv_eq_one, ← zpow_sub]
    exact orderOf_dvd_iff_zpow_eq_one.mp hmod
  rw [hshift]
  have hnonneg : 0 ≤ k % 6 := Int.emod_nonneg k (by decide)
  have hlt : k % 6 < 6 := Int.emod_lt_of_pos k (by decide)
  have hcases : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
    omega
  rcases hcases with h | h | h | h | h | h <;> rw [h, fibUnitMod_zpow] <;> decide

/-- **Theorem 2b (Complete Root Classification for `p = 2`)**:
For every `a ≥ 1` and every integer `r`,
`F_r ≡ 1 (mod 2^a)` iff `r ≡ 1, -1, or 2 (mod π(2^a))`. -/
theorem theorem2_complete_root_classification_two {a : ℕ} (ha : 1 ≤ a) (r : ℤ) :
    (Int.fib r : ZMod (2 ^ a)) = 1 ↔
      (pisanoPeriod (2 ^ a) : ℤ) ∣ r - 1 ∨
      (pisanoPeriod (2 ^ a) : ℤ) ∣ r + 1 ∨
      (pisanoPeriod (2 ^ a) : ℤ) ∣ r - 2 := by
  constructor
  · intro hFr
    rcases Int.even_or_odd r with heven | hodd
    · set y : ℤ := Int.fib (r + 1)
      have hrec : Int.fib (r + 1) = Int.fib (r - 1) + Int.fib r := by
        have := Int.fib_add_two (r - 1)
        have h1 : r - 1 + 2 = r + 1 := by ring
        have h2 : r - 1 + 1 = r := by ring
        rw [h1, h2] at this; exact this
      have hFm1 : (Int.fib (r - 1) : ZMod (2 ^ a)) = (y : ZMod (2 ^ a)) - 1 := by
        have hcast : (y : ZMod (2 ^ a)) =
            (Int.fib (r - 1) : ZMod (2 ^ a)) + (Int.fib r : ZMod (2 ^ a)) := by
          dsimp [y]; rw [hrec]; push_cast; rfl
        rw [hFr] at hcast
        linear_combination -hcast
      have hcas := fib_cassini_even r heven
      have hcasZ : (y : ZMod (2 ^ a)) * (Int.fib (r - 1) : ZMod (2 ^ a)) -
          (Int.fib r : ZMod (2 ^ a)) ^ 2 = 1 := by
        have : ((Int.fib (r + 1) * Int.fib (r - 1) - Int.fib r ^ 2 : ℤ) : ZMod (2 ^ a)) = 1 := by
          rw [hcas]; simp
        simpa [y] using this
      rw [hFm1, hFr] at hcasZ
      have hprod0 : (((y - 2) * (y + 1) : ℤ) : ZMod (2 ^ a)) = 0 := by
        push_cast; linear_combination hcasZ
      have hdvd : ((2 ^ a : ℕ) : ℤ) ∣ (y - 2) * (y + 1) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ a)).mp hprod0
      have hdiff : ¬ (2 : ℤ) ∣ ((y - 2) - (y + 1)) := by omega
      rcases prime_pow_int_dvd_mul_or Nat.prime_two hdiff hdvd with hy2 | hym1
      · right; right
        have hy2Z : (Int.fib (r + 1) : ZMod (2 ^ a)) = (Int.fib (2 + 1) : ZMod (2 ^ a)) := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - 2) (2 ^ a)).mpr hy2
          push_cast at h0
          have hF3 : (Int.fib (2 + 1) : ZMod (2 ^ a)) = 2 := by
            have : Int.fib (2 + 1) = 2 := by decide
            rw [this]; norm_num
          rw [hF3]; simpa [y, sub_eq_zero] using h0
        exact (fib_state_eq_iff_pisanoPeriod_dvd (n := 2 ^ a) r 2).mp
          ⟨by simpa using hFr, hy2Z⟩
      · rcases eq_or_lt_of_le ha with rfl | ha2
        · -- `a = 1`, `mod 2`: `y ≡ -1 ≡ 1 = F_2 (mod 2)` → `r ≡ 1 (mod 3)`
          left
          have hy1Z : (Int.fib (r + 1) : ZMod (2 ^ 1)) = (Int.fib (1 + 1) : ZMod (2 ^ 1)) := by
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y + 1) (2 ^ 1)).mpr hym1
            have : (y : ZMod 2) = 1 := by
              have h1 : (y : ZMod 2) + 1 = 0 := by simpa using h0
              have h2 : (-1 : ZMod 2) = 1 := by decide
              rw [← h2]; exact eq_neg_of_add_eq_zero_left h1
            simpa [y] using this
          exact (fib_state_eq_iff_pisanoPeriod_dvd (n := 2 ^ 1) r 1).mp
            ⟨by simpa using hFr, hy1Z⟩
        · -- `a ≥ 2`: `Q^{r+2} = -I (mod 2^a)` projects to `Q^{r+2} = -I (mod 4)`, impossible!
          exfalso
          have hym1Z : (y : ZMod (2 ^ a)) = -1 := by
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y + 1) (2 ^ a)).mpr hym1
            push_cast at h0
            exact eq_neg_of_add_eq_zero_left h0
          have hQr : ((fibUnitMod (2 ^ a) ^ r : (Matrix (Fin 2) (Fin 2) (ZMod (2 ^ a)))ˣ) :
              Matrix (Fin 2) (Fin 2) (ZMod (2 ^ a))) =
              !![(-1 : ZMod (2 ^ a)), 1; 1, -2] := by
            rw [fibUnitMod_zpow, mat2_eq_iff]
            refine ⟨by simpa [y] using hym1Z, hFr, hFr, ?_⟩
            rw [hFm1, hym1Z]; ring
          have hQ2 : ((fibUnitMod (2 ^ a) ^ (2 : ℤ) : (Matrix (Fin 2) (Fin 2) (ZMod (2 ^ a)))ˣ) :
              Matrix (Fin 2) (Fin 2) (ZMod (2 ^ a))) =
              !![(2 : ZMod (2 ^ a)), 1; 1, 1] := by
            rw [fibUnitMod_zpow, mat2_eq_iff]
            refine ⟨?_, by simp, by simp, by simp⟩
            have : Int.fib (2 + 1) = 2 := by decide
            rw [this]; norm_num
          have hQr2 : ((fibUnitMod (2 ^ a) ^ (r + 2) :
              (Matrix (Fin 2) (Fin 2) (ZMod (2 ^ a)))ˣ) :
              Matrix (Fin 2) (Fin 2) (ZMod (2 ^ a))) = -1 := by
            rw [zpow_add, Units.val_mul, hQr, hQ2, mat2_mul]
            ext i j
            fin_cases i <;> fin_cases j <;> simp <;> ring
          have hd4 : 4 ∣ 2 ^ a := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide]
            exact pow_dvd_pow 2 (by omega)
          let g : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ a)) →+* Matrix (Fin 2) (Fin 2) (ZMod 4) :=
            (ZMod.castHom hd4 (ZMod 4)).mapMatrix
          have hg : g ((fibUnitMod (2 ^ a) ^ (r + 2) :
              (Matrix (Fin 2) (Fin 2) (ZMod (2 ^ a)))ˣ) :
              Matrix (Fin 2) (Fin 2) (ZMod (2 ^ a))) =
              ((fibUnitMod 4 ^ (r + 2) : (Matrix (Fin 2) (Fin 2) (ZMod 4))ˣ) :
                Matrix (Fin 2) (Fin 2) (ZMod 4)) := by
            have hcomp : (ZMod.castHom hd4 (ZMod 4)).comp (Int.castRingHom (ZMod (2 ^ a))) =
                Int.castRingHom (ZMod 4) := Subsingleton.elim _ _
            rw [fibUnitMod_zpow, fibUnitMod_zpow]
            ext i j
            fin_cases i <;> fin_cases j <;>
              exact RingHom.congr_fun hcomp _
          have hneg4 : ((fibUnitMod 4 ^ (r + 2) : (Matrix (Fin 2) (Fin 2) (ZMod 4))ˣ) :
              Matrix (Fin 2) (Fin 2) (ZMod 4)) = -1 := by
            rw [← hg, hQr2, map_neg, map_one]
          exact fibUnitMod_four_zpow_ne_neg_one (r + 2) hneg4
    · rcases (theorem1_odd_root_rigidity_int Nat.prime_two ha hodd).mp hFr with h1 | hm1
      · exact Or.inl h1
      · exact Or.inr (Or.inl hm1)
  · rintro (h1 | hm1 | h2)
    · simpa using fib_mod_eq_of_pisanoPeriod_dvd h1
    · simpa using fib_mod_eq_of_pisanoPeriod_dvd (s := -1) (by simpa [sub_neg_eq_add] using hm1)
    · simpa using fib_mod_eq_of_pisanoPeriod_dvd h2

/-- **Theorem 2c (`p = 3` anomaly, exact mod-9 classification & all-powers extra root)**:
Modulo `9`, the roots of `F_r ≡ 1 (mod 9)` form the 5-element set `{1, 2, 10, 18, 23} mod 24`
(strictly larger than the ≤ 4 roots of `p ≥ 5`), and for EVERY `a ≥ 2`, `r = 2 + 8 * 3^{a-2}`
is a genuine extra even root modulo `3^a` not congruent to `1, -1, 2, or π(3^a)/2 - 2`. -/
theorem theorem2_mod_nine_exact_roots (r : ℤ) :
    (Int.fib r : ZMod 9) = 1 ↔
      r % 24 = 1 ∨ r % 24 = 2 ∨ r % 24 = 10 ∨ r % 24 = 18 ∨ r % 24 = 23 := by
  have hpi : pisanoPeriod 9 = 24 := pisanoPeriod_nine
  have hmod : (pisanoPeriod 9 : ℤ) ∣ r - (r % 24) := by
    rw [hpi]; exact ⟨r / 24, by omega⟩
  rw [fib_mod_eq_of_pisanoPeriod_dvd hmod]
  have hnonneg : 0 ≤ r % 24 := Int.emod_nonneg r (by decide)
  have hlt : r % 24 < 24 := Int.emod_lt_of_pos r (by decide)
  have hval : ∃ k : ℕ, k < 24 ∧ r % 24 = (k : ℤ) :=
    ⟨(r % 24).toNat, by omega, by omega⟩
  obtain ⟨k, hk, hkeq⟩ := hval
  rw [hkeq]
  interval_cases k <;> decide

/-- For EVERY `a ≥ 2`, `r = 2 + 16 * 3^{a-2}` is a genuine extra even root of `F_r ≡ 1 (mod 3^a)`
that lies outside `{1, -1, 2, π(3^a)/2 - 2} (mod π(3^a))`. -/
theorem theorem2_three_anomaly_all_powers {a : ℕ} (ha : 2 ≤ a) :
    let r : ℤ := 2 + 16 * (3 ^ (a - 2) : ℕ)
    (Int.fib r : ZMod (3 ^ a)) = 1 ∧
      ¬ (pisanoPeriod (3 ^ a) : ℤ) ∣ r - 1 ∧
      ¬ (pisanoPeriod (3 ^ a) : ℤ) ∣ r + 1 ∧
      ¬ (pisanoPeriod (3 ^ a) : ℤ) ∣ r - 2 ∧
      ¬ (pisanoPeriod (3 ^ a) : ℤ) ∣ r + 2 - (pisanoPeriod (3 ^ a) / 2 : ℕ) := by
  have hlift : ∀ k : ℕ, ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      ((fibUnitInt ^ (8 * 3 ^ k) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) =
        1 + ((3 ^ (k + 1) : ℕ) : ℤ) • A ∧
      (3 : ℤ) ∣ (A 0 0 + A 0 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨!![11, 7; 7, 4], ?_, by decide⟩
      have h8 : ((fibUnitInt ^ (8 : ℤ) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℤ) = !![34, 21; 21, 13] := by
        rw [fibUnitInt_zpow, mat2_eq_iff]
        exact ⟨by decide, by decide, by decide, by decide⟩
      have h8' : ((fibUnitInt ^ (8 * 3 ^ 0) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℤ) = !![34, 21; 21, 13] := by
        rw [show 8 * 3 ^ 0 = 8 by decide, ← zpow_natCast]; exact h8
      rw [h8']
      ext i j; fin_cases i <;> fin_cases j <;> decide
    | succ k ih =>
      obtain ⟨A, hA, hdivA⟩ := ih
      have hpow : ((fibUnitInt ^ (8 * 3 ^ (k + 1)) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℤ) = (1 + ((3 ^ (k + 1) : ℕ) : ℤ) • A) ^ 3 := by
        rw [show 8 * 3 ^ (k + 1) = (8 * 3 ^ k) * 3 by rw [pow_succ]; ring,
          pow_mul, Units.val_pow_eq_pow_val, hA]
      have hrem : ∀ i j : Fin 2, ((3 ^ (k + 3) : ℕ) : ℤ) ∣
          ((((1 : Matrix (Fin 2) (Fin 2) ℤ) + ((3 ^ (k + 1) : ℕ) : ℤ) • A) ^ 3 -
            ((1 : Matrix (Fin 2) (Fin 2) ℤ) + ((3 ^ (k + 2) : ℕ) : ℤ) • A)) i j) :=
        matrix_one_add_pow_sub_lin_dvd (p := 3) (c := k + 1) (by decide)
          (Or.inl ⟨by decide, by omega⟩) A
      choose B hB using hrem
      let A' : Matrix (Fin 2) (Fin 2) ℤ := A + (3 : ℤ) • Matrix.of B
      refine ⟨A', ?_, ?_⟩
      · rw [hpow]
        ext i j
        have hij := hB i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, A'] at hij ⊢
        have h3pow : ((3 ^ (k + 3) : ℕ) : ℤ) = ((3 ^ (k + 2) : ℕ) : ℤ) * 3 := by
          push_cast; rw [pow_succ]
        rw [h3pow] at hij
        have hidx : k + 1 + 1 = k + 2 := by omega
        rw [hidx]
        linarith
      · simp only [A', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        have hsum : A 0 0 + 3 * B 0 0 + (A 0 1 + 3 * B 0 1) =
            (A 0 0 + A 0 1) + 3 * (B 0 0 + B 0 1) := by ring
        rw [hsum]
        exact dvd_add hdivA (dvd_mul_right 3 _)
  dsimp only
  set k := a - 2
  have ha_eq : a = k + 2 := by omega
  obtain ⟨A, hA, hdivA⟩ := hlift k
  have hQ2 : ((fibUnitInt ^ (2 : ℕ) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![2, 1; 1, 1] := by
    rw [← zpow_natCast, show ((2 : ℕ) : ℤ) = 2 by rfl, fibUnitInt_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hA2 : ((fibUnitInt ^ (16 * 3 ^ k) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ) =
      1 + ((3 ^ (k + 1) : ℕ) : ℤ) • ((2 : ℤ) • A + ((3 ^ (k + 1) : ℕ) : ℤ) • (A * A)) := by
    have hpow : ((fibUnitInt ^ (16 * 3 ^ k) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℤ) = (1 + ((3 ^ (k + 1) : ℕ) : ℤ) • A) ^ 2 := by
      rw [show 16 * 3 ^ k = (8 * 3 ^ k) * 2 by ring, pow_mul, Units.val_pow_eq_pow_val, hA]
    rw [hpow, sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hFr : (Int.fib (2 + 16 * (3 ^ k : ℕ)) : ZMod (3 ^ a)) = 1 := by
    set C : Matrix (Fin 2) (Fin 2) ℤ := (2 : ℤ) • A + ((3 ^ (k + 1) : ℕ) : ℤ) • (A * A)
    have hdivC : (3 : ℤ) ∣ (C 0 0 + C 0 1) := by
      have h3pow : (3 : ℤ) ∣ ((3 ^ (k + 1) : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self 3 (Nat.succ_ne_zero k)
      have hsum : C 0 0 + C 0 1 = 2 * (A 0 0 + A 0 1) +
          ((3 ^ (k + 1) : ℕ) : ℤ) * ((A * A) 0 0 + (A * A) 0 1) := by
        simp only [C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsum]
      exact dvd_add (dvd_mul_of_dvd_right hdivA 2) (dvd_mul_of_dvd_left h3pow _)
    have hmul : ((fibUnitInt ^ (16 * 3 ^ k + 2) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℤ) = (1 + ((3 ^ (k + 1) : ℕ) : ℤ) • C) * !![2, 1; 1, 1] := by
      rw [pow_add, Units.val_mul, hA2, hQ2]
    have h01 : Int.fib ((16 * 3 ^ k + 2 : ℕ) : ℤ) =
        1 + ((3 ^ (k + 1) : ℕ) : ℤ) * (C 0 0 + C 0 1) := by
      have hz := fibUnitInt_zpow ((16 * 3 ^ k + 2 : ℕ) : ℤ)
      rw [zpow_natCast] at hz
      have h01' := congr_fun (congr_fun (hz.symm.trans hmul) 0) 1
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.smul_apply, smul_eq_mul] at h01'
      linarith
    have hcomm : (2 + 16 * ((3 ^ k : ℕ) : ℤ)) = ((16 * 3 ^ k + 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hcomm, h01]
    have hdvd : ((3 ^ a : ℕ) : ℤ) ∣ ((3 ^ (k + 1) : ℕ) : ℤ) * (C 0 0 + C 0 1) := by
      rw [ha_eq, show ((3 ^ (k + 2) : ℕ) : ℤ) = ((3 ^ (k + 1) : ℕ) : ℤ) * 3 by
        push_cast; rw [pow_succ]]
      exact mul_dvd_mul_left _ hdivC
    have h0 : ((((3 ^ (k + 1) : ℕ) : ℤ) * (C 0 0 + C 0 1) : ℤ) : ZMod (3 ^ a)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ a)).mpr hdvd
    push_cast at h0 ⊢
    rw [h0, add_zero]
  have hpi : pisanoPeriod (3 ^ a) = 8 * 3 ^ (k + 1) := by
    rw [pisanoPeriod_three_pow (by omega), show a - 1 = k + 1 by omega]
  have h3pos : 0 < (3 ^ k : ℕ) := pow_pos (by decide) k
  refine ⟨hFr, ?_, ?_, ?_, ?_⟩
  · rw [hpi]; intro ⟨q, hq⟩
    have hrew : ((8 * 3 ^ (k + 1) : ℕ) : ℤ) = 24 * (3 ^ k : ℕ) := by
      push_cast; rw [pow_succ]; ring
    rw [hrew] at hq
    have h2 : (2 : ℤ) ∣ 1 := ⟨12 * (3 ^ k : ℕ) * q - 8 * (3 ^ k : ℕ), by linarith⟩
    omega
  · rw [hpi]; intro ⟨q, hq⟩
    have hrew : ((8 * 3 ^ (k + 1) : ℕ) : ℤ) = 24 * (3 ^ k : ℕ) := by
      push_cast; rw [pow_succ]; ring
    rw [hrew] at hq
    have h2 : (2 : ℤ) ∣ 3 := ⟨12 * (3 ^ k : ℕ) * q - 8 * (3 ^ k : ℕ), by linarith⟩
    omega
  · rw [hpi]; intro ⟨q, hq⟩
    have hrew : ((8 * 3 ^ (k + 1) : ℕ) : ℤ) = 3 * (8 * (3 ^ k : ℕ)) := by
      push_cast; rw [pow_succ]; ring
    have hne : (8 * (3 ^ k : ℕ) : ℤ) ≠ 0 := by omega
    have h2 : (2 : ℤ) = 3 * q :=
      mul_left_cancel₀ hne (by rw [hrew] at hq; linarith)
    omega
  · rw [hpi]
    have hhalf : 8 * 3 ^ (k + 1) / 2 = 4 * 3 ^ (k + 1) := by omega
    rw [hhalf]
    intro ⟨q, hq⟩
    have h1 : ((8 * 3 ^ (k + 1) : ℕ) : ℤ) = 24 * (3 ^ k : ℕ) := by
      push_cast; rw [pow_succ]; ring
    have h2 : ((4 * 3 ^ (k + 1) : ℕ) : ℤ) = 12 * (3 ^ k : ℕ) := by
      push_cast; rw [pow_succ]; ring
    rw [h1, h2] at hq
    rcases k with _ | k'
    · simp only [pow_zero, Nat.cast_one, mul_one] at hq
      omega
    · have h3m : (3 : ℤ) ∣ ((3 ^ (k' + 1) : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self 3 (Nat.succ_ne_zero k')
      obtain ⟨t, ht⟩ := h3m
      have h34 : (3 : ℤ) ∣ 4 := ⟨24 * t * q - 4 * t, by rw [ht] at hq; linarith⟩
      omega

/-- **Corollary 2.1 (Even-Member Channels)**:
For even `m ∈ A111035` and every prime `p ≥ 5` dividing `m` (`p^a ∥ m`), either
`π(p^a) ∣ m` (Channel 2) or `z(p^a) % 4 ≠ 2 ∧ π(p^a) ∣ m + 4 - π(p^a)/2` (Channel H). -/
theorem corollary2_1_even_channels {m : ℕ} (heven : Even m) (hA : InA111035 m)
    {p : ℕ} (hp : p ∈ m.primeFactors) (hp5 : 5 ≤ p) :
    pisanoPeriod (p ^ m.factorization p) ∣ m ∨
      (entryPoint (p ^ m.factorization p) % 4 ≠ 2 ∧
        (pisanoPeriod (p ^ m.factorization p) : ℤ) ∣
          (m : ℤ) + 4 - (pisanoPeriod (p ^ m.factorization p) / 2 : ℕ)) := by
  have hm : 0 < m := hA.1
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have ha1 : 1 ≤ m.factorization p := one_le_factorization_of_mem_primeFactors hp
  have hFr := (inA111035_iff_prime_pow hm).mp hA p hp
  have hpi_even : Even (pisanoPeriod (p ^ m.factorization p)) := by
    apply wall_even
    have := Nat.le_self_pow (by omega : m.factorization p ≠ 0) p
    omega
  have h2_dvd_pi : (2 : ℤ) ∣ (pisanoPeriod (p ^ m.factorization p) : ℤ) := by
    obtain ⟨t, ht⟩ := hpi_even
    exact ⟨t, by rw [ht]; push_cast; ring⟩
  rcases (theorem2_complete_root_classification_ge_five hp_prime hp5 ha1 ((m : ℤ) + 2)).mp hFr
    with h1 | hm1 | h2 | hH
  · exfalso
    have h2 : (2 : ℤ) ∣ (m : ℤ) + 1 :=
      dvd_trans h2_dvd_pi (by simpa [show (m : ℤ) + 2 - 1 = m + 1 by ring] using h1)
    obtain ⟨t, rfl⟩ := heven; omega
  · exfalso
    have h2 : (2 : ℤ) ∣ (m : ℤ) + 3 :=
      dvd_trans h2_dvd_pi (by simpa [show (m : ℤ) + 2 + 1 = m + 3 by ring] using hm1)
    obtain ⟨t, rfl⟩ := heven; omega
  · left
    have : (pisanoPeriod (p ^ m.factorization p) : ℤ) ∣ (m : ℤ) := by
      simpa [show (m : ℤ) + 2 - 2 = m by ring] using h2
    exact Int.ofNat_dvd.mp this
  · right
    simpa [show (m : ℤ) + 2 + 2 = (m : ℤ) + 4 by ring] using hH

/-- **Corollary 2.2 (Why Class 0 Dominates)**:
Whenever `24 ∣ m` (`m > 0`), the prime-power conditions for `2` and `3` are satisfied
identically at every valuation (`π(2^a) ∣ m` and `π(3^b) ∣ m`), so `m ∈ A111035` depends
solely on primes `p ≥ 5` dividing `m`. -/
theorem corollary2_2_class0_automatic_two_three {m : ℕ} (hm : 0 < m) (h24 : 24 ∣ m) :
    (Int.fib ((m : ℤ) + 2) : ZMod (2 ^ m.factorization 2)) = 1 ∧
      (Int.fib ((m : ℤ) + 2) : ZMod (3 ^ m.factorization 3)) = 1 := by
  have ha : 1 ≤ m.factorization 2 := by
    have h2 : 2 ^ 1 ∣ m := dvd_trans (by decide : 2 ∣ 24) h24
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm.ne').mp h2
  have hb : 1 ≤ m.factorization 3 := by
    have h3 : 3 ^ 1 ∣ m := dvd_trans (by decide : 3 ∣ 24) h24
    exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hm.ne').mp h3
  have hpi2_dvd : pisanoPeriod (2 ^ m.factorization 2) ∣ m := by
    rw [pisanoPeriod_two_pow ha]
    have h3m : 3 ∣ m := dvd_trans (by decide : 3 ∣ 24) h24
    have h2am : 2 ^ (m.factorization 2 - 1) ∣ m :=
      dvd_trans (pow_dvd_pow 2 (Nat.sub_le _ _)) (Nat.ordProj_dvd m 2)
    have hcop : Nat.Coprime 3 (2 ^ (m.factorization 2 - 1)) :=
      (by decide : Nat.Coprime 3 2).pow_right _
    exact hcop.mul_dvd_of_dvd_of_dvd h3m h2am
  have hpi3_dvd : pisanoPeriod (3 ^ m.factorization 3) ∣ m := by
    rw [pisanoPeriod_three_pow hb]
    have h8m : 8 ∣ m := dvd_trans (by decide : 8 ∣ 24) h24
    have h3bm : 3 ^ (m.factorization 3 - 1) ∣ m :=
      dvd_trans (pow_dvd_pow 3 (Nat.sub_le _ _)) (Nat.ordProj_dvd m 3)
    have hcop : Nat.Coprime 8 (3 ^ (m.factorization 3 - 1)) :=
      (by decide : Nat.Coprime 8 3).pow_right _
    exact hcop.mul_dvd_of_dvd_of_dvd h8m h3bm
  refine ⟨?_, ?_⟩
  · have h := fib_mod_eq_of_pisanoPeriod_dvd (n := 2 ^ m.factorization 2)
      (r := (m : ℤ) + 2) (s := 2)
      (by simpa [show (m : ℤ) + 2 - 2 = m by ring] using Int.ofNat_dvd.mpr hpi2_dvd)
    simpa using h
  · have h := fib_mod_eq_of_pisanoPeriod_dvd (n := 3 ^ m.factorization 3)
      (r := (m : ℤ) + 2) (s := 2)
      (by simpa [show (m : ℤ) + 2 - 2 = m by ring] using Int.ofNat_dvd.mpr hpi3_dvd)
    simpa using h

/-- **Corollary 2.3 (Class-2 / Class-14 Anatomy, `m ≡ 2 (mod 4)`)**:
If `m ≡ 2 (mod 4)` and `m ∈ A111035`, then no prime `p ≥ 5` with `z(p^a) ≡ 0 (mod 4)` divides `m`
(Channel 2 forces `z(p^a) % 4 = 2` and Channel H forces `Odd (z(p^a))`); in particular `7 ∤ m`. -/
theorem corollary2_3_class2_14_anatomy {m : ℕ} (hmod : m % 4 = 2) (hA : InA111035 m) :
    (∀ p ∈ m.primeFactors, 5 ≤ p → entryPoint (p ^ m.factorization p) % 4 ≠ 0) ∧ ¬ 7 ∣ m := by
  have heven : Even m := Nat.even_iff.mpr (by omega)
  have hmain : ∀ p ∈ m.primeFactors, 5 ≤ p → entryPoint (p ^ m.factorization p) % 4 ≠ 0 := by
    intro p hp hp5 hz0
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have ha1 : 1 ≤ m.factorization p := one_le_factorization_of_mem_primeFactors hp
    obtain ⟨_, _, hv0⟩ := vinson_odd_prime_pow hp_prime (by omega) ha1
    have hpi_eq := (hv0 hz0).1
    have h8_pi : 8 ∣ pisanoPeriod (p ^ m.factorization p) := by omega
    rcases corollary2_1_even_channels heven hA hp hp5 with hch2 | ⟨_, hchH⟩
    · have : 8 ∣ m := dvd_trans h8_pi hch2
      omega
    · have h4_pi : (4 : ℤ) ∣ (pisanoPeriod (p ^ m.factorization p) : ℤ) := by
        exact_mod_cast dvd_trans (by decide : 4 ∣ 8) h8_pi
      have h4_half : (4 : ℤ) ∣ ((pisanoPeriod (p ^ m.factorization p) / 2 : ℕ) : ℤ) := by
        have : 4 ∣ pisanoPeriod (p ^ m.factorization p) / 2 := by omega
        exact_mod_cast this
      have h4_diff : (4 : ℤ) ∣ (m : ℤ) + 4 - (pisanoPeriod (p ^ m.factorization p) / 2 : ℕ) :=
        dvd_trans h4_pi hchH
      have h4_m : (4 : ℤ) ∣ (m : ℤ) := by
        have : (m : ℤ) = ((m : ℤ) + 4 - (pisanoPeriod (p ^ m.factorization p) / 2 : ℕ)) +
            (pisanoPeriod (p ^ m.factorization p) / 2 : ℕ) - 4 := by ring
        rw [this]
        exact dvd_sub (dvd_add h4_diff h4_half) dvd_rfl
      have : 4 ∣ m := Int.ofNat_dvd.mp h4_m
      omega
  refine ⟨hmain, ?_⟩
  intro h7
  have hmem : 7 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hA.1.ne'⟩
  have hne := hmain 7 hmem (by decide)
  have ha1 : 1 ≤ m.factorization 7 := one_le_factorization_of_mem_primeFactors hmem
  have hz7 : entryPoint 7 ∣ entryPoint (7 ^ m.factorization 7) :=
    entryPoint_dvd_of_dvd (by decide) (dvd_pow_self 7 (by omega))
  rw [entryPoint_seven] at hz7
  omega

/-! ## Section 6: Theorem 3 (Flagship: No Odd Φ-Numbers & No Odd Square `> 1` in `A111035`) -/

/-- **Theorem 3(i) (No Odd Φ-Numbers)**:
No odd integer `m > 1` satisfies `π(p^a) ∣ m` for all `p^a ∥ m` (immediate from Wall evenness). -/
theorem theorem3_i_no_odd_phi_numbers {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    ¬ ∀ p ∈ m.primeFactors, pisanoPeriod (p ^ m.factorization p) ∣ m := by
  intro h
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hm.ne'
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
  have ha1 : 1 ≤ m.factorization p := one_le_factorization_of_mem_primeFactors hmem
  have hp3 : 3 ≤ p := by
    have h2 := hp_prime.two_le
    have hpne2 : p ≠ 2 := by
      rintro rfl
      have : Even m := even_iff_two_dvd.mpr hp_dvd
      exact (Nat.not_even_iff_odd.mpr hodd) this
    omega
  have hpa2 : 2 < p ^ m.factorization p := by
    have := Nat.le_self_pow (show m.factorization p ≠ 0 by omega) p
    omega
  have heven_pi : Even (pisanoPeriod (p ^ m.factorization p)) := wall_even hpa2
  have h2m : 2 ∣ m := dvd_trans (even_iff_two_dvd.mp heven_pi) (h p hmem)
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2m)

/-- Helper: if `p` is a prime and `π(p) ∣ 8`, then `p = 3`. -/
lemma eq_three_of_pisanoPeriod_dvd_eight {p : ℕ} (hp : p.Prime)
    (h8 : pisanoPeriod p ∣ 8) : p = 3 := by
  obtain ⟨hf8, hf9⟩ := pisanoPeriod_dvd_iff.mp h8
  have hd21 : p ∣ 21 := by
    have : Nat.fib 8 = 21 := by decide
    rw [this] at hf8
    exact (ZMod.natCast_eq_zero_iff 21 p).mp hf8
  have hd33 : p ∣ 33 := by
    have hfib9 : Nat.fib 9 = 34 := by decide
    rw [hfib9] at hf9
    have h34 : (34 : ZMod p) = 1 := by simpa using hf9
    have h33 : ((33 : ℕ) : ZMod p) = 0 := by
      calc ((33 : ℕ) : ZMod p) = (34 : ZMod p) - 1 := by norm_num
        _ = 1 - 1 := by rw [h34]
        _ = 0 := sub_self 1
    exact (ZMod.natCast_eq_zero_iff 33 p).mp h33
  have hd3 : p ∣ 3 := by
    have hgcd : p ∣ Nat.gcd 21 33 := Nat.dvd_gcd hd21 hd33
    simpa [show Nat.gcd 21 33 = 3 by decide] using hgcd
  exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd3

/-- **Theorem 3A (UNCONDITIONAL — Zero Wall–Sun–Sun Assumption!)**:
No even power `p^(2e)` (`e ≥ 1`) of ANY odd prime `p` lies in `A111035`,
even if `p` were a Wall–Sun–Sun prime! -/
theorem theorem3_unconditional_odd_prime_even_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) : ¬ InA111035 (p ^ (2 * e)) := by
  intro hA
  have hpos : 0 < p ^ (2 * e) := pow_pos hp.pos _
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hodd : Odd (p ^ (2 * e)) := hp_odd.pow
  have hmem : p ∈ (p ^ (2 * e)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_pow_self p (by omega), hpos.ne'⟩
  have hch := (theorem4_odd_two_channel hpos hodd).mp hA p hmem
  have hfac : (p ^ (2 * e)).factorization p = 2 * e := by
    rw [Nat.Prime.factorization_pow hp]; simp
  rw [hfac] at hch
  have hpi_p_dvd : pisanoPeriod p ∣ pisanoPeriod (p ^ (2 * e)) :=
    pisanoPeriod_dvd_of_dvd (dvd_pow_self p (by omega))
  have hch_p : pisanoPeriod p ∣ p ^ (2 * e) + 1 ∨ pisanoPeriod p ∣ p ^ (2 * e) + 3 := by
    rcases hch with h1 | h3
    · exact Or.inl (dvd_trans hpi_p_dvd h1)
    · exact Or.inr (dvd_trans hpi_p_dvd h3)
  by_cases hp3 : p = 3
  · subst hp3
    rw [pisanoPeriod_three] at hch_p
    have hsq : 3 ^ (2 * e) = (3 ^ e) ^ 2 := by rw [← pow_mul, mul_comm]
    have h3odd : Odd (3 ^ e) := (by decide : Odd 3).pow
    obtain ⟨t, ht⟩ := h3odd
    have hmod8 : 3 ^ (2 * e) % 8 = 1 := by
      rw [hsq, ht]
      have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
      have hev : 2 ∣ t * (t + 1) := Nat.even_mul_succ_self t |>.two_dvd
      obtain ⟨s, hs⟩ := hev
      omega
    rcases hch_p with h1 | h3 <;> omega
  · by_cases hp5 : p = 5
    · subst hp5
      exact corollary4_1_five_not_dvd_odd hodd hA (dvd_pow_self 5 (by omega))
    · have hbound := pisanoPeriod_prime_dvd_sub_or_add hp hp2 hp5
      have hsub_dvd : p - 1 ∣ p ^ (2 * e) - 1 := by
        have h := Nat.sub_dvd_pow_sub_pow p 1 (2 * e)
        simpa using h
      have hadd_dvd : p + 1 ∣ p ^ (2 * e) - 1 := by
        have h1 : p ^ 2 - 1 ∣ (p ^ 2) ^ e - 1 ^ e := Nat.sub_dvd_pow_sub_pow (p ^ 2) 1 e
        have h2 : p + 1 ∣ p ^ 2 - 1 := by
          refine ⟨p - 1, ?_⟩
          have hp1 : 1 ≤ p := hp.pos
          zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
          ring
        have h3 : (p ^ 2) ^ e = p ^ (2 * e) := by rw [← pow_mul]
        rw [h3, one_pow] at h1
        exact dvd_trans h2 h1
      have hpi_dvd_2sub : pisanoPeriod p ∣ 2 * (p ^ (2 * e) - 1) := by
        rcases hbound with hsub | hadd
        · exact dvd_trans hsub (dvd_mul_of_dvd_right hsub_dvd 2)
        · exact dvd_trans hadd (Nat.mul_dvd_mul_left 2 hadd_dvd)
      have h1le : 1 ≤ p ^ (2 * e) := hpos
      have hpi8 : pisanoPeriod p ∣ 8 := by
        rcases hch_p with h1 | h3
        · have h2add : pisanoPeriod p ∣ 2 * (p ^ (2 * e) + 1) := dvd_mul_of_dvd_right h1 2
          have hdiff : pisanoPeriod p ∣ 2 * (p ^ (2 * e) + 1) - 2 * (p ^ (2 * e) - 1) :=
            Nat.dvd_sub h2add hpi_dvd_2sub
          have heq4 : 2 * (p ^ (2 * e) + 1) - 2 * (p ^ (2 * e) - 1) = 4 := by omega
          rw [heq4] at hdiff
          exact dvd_trans hdiff (by decide : 4 ∣ 8)
        · have h2add : pisanoPeriod p ∣ 2 * (p ^ (2 * e) + 3) := dvd_mul_of_dvd_right h3 2
          have hdiff : pisanoPeriod p ∣ 2 * (p ^ (2 * e) + 3) - 2 * (p ^ (2 * e) - 1) :=
            Nat.dvd_sub h2add hpi_dvd_2sub
          have heq8 : 2 * (p ^ (2 * e) + 3) - 2 * (p ^ (2 * e) - 1) = 8 := by omega
          rwa [heq8] at hdiff
      exact hp3 (eq_three_of_pisanoPeriod_dvd_eight hp hpi8)

/-- Helper: if `k` is odd and `3 ∣ k`, then `k² ∉ A111035` unconditionally. -/
lemma not_inA111035_odd_sq_of_three_dvd {k : ℕ} (hodd : Odd k) (h3 : 3 ∣ k) :
    ¬ InA111035 (k ^ 2) := by
  intro hA
  have hpos : 0 < k ^ 2 := hA.1
  have hodd2 : Odd (k ^ 2) := hodd.pow
  have h3sq : 3 ∣ k ^ 2 := dvd_trans h3 (dvd_pow_self k (by decide))
  have hmem : 3 ∈ (k ^ 2).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3sq, hpos.ne'⟩
  have hch := (theorem4_odd_two_channel hpos hodd2).mp hA 3 hmem
  have ha1 : 1 ≤ (k ^ 2).factorization 3 := one_le_factorization_of_mem_primeFactors hmem
  have h8 : 8 ∣ pisanoPeriod (3 ^ (k ^ 2).factorization 3) := by
    rw [pisanoPeriod_three_pow ha1]; exact dvd_mul_right _ _
  obtain ⟨t, rfl⟩ := hodd
  have hev : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
  obtain ⟨s, hs⟩ := hev
  have hmod8 : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    omega
  rcases hch with h1 | h3'
  · have : 8 ∣ (2 * t + 1) ^ 2 + 1 := dvd_trans h8 h1; omega
  · have : 8 ∣ (2 * t + 1) ^ 2 + 3 := dvd_trans h8 h3'; omega

/-- **Theorem 3B (Strengthened Flagship Structure Theorem for Odd Squares)**:
If `k > 1` is odd and `k² ∈ A111035`, then EVERY prime factor `p ∣ k` MUST be a
Wall–Sun–Sun prime AND `k` MUST have at least TWO distinct prime factors (`2 ≤ ω(k)`). -/
theorem theorem3_odd_square_forces_two_wss_primes {k : ℕ} (hk : 1 < k) (hodd : Odd k)
    (hA : InA111035 (k ^ 2)) :
    (∀ p ∈ k.primeFactors, IsWallSunSunPrime p) ∧ 2 ≤ k.primeFactors.card := by
  have hkpos : 0 < k := by omega
  have hpos2 : 0 < k ^ 2 := by nlinarith
  have hodd2 : Odd (k ^ 2) := hodd.pow
  have hall_wss : ∀ p ∈ k.primeFactors, IsWallSunSunPrime p := by
    intro p hp
    by_contra hnwss
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_k : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    by_cases hp3 : p = 3
    · subst hp3
      exact not_inA111035_odd_sq_of_three_dvd hodd hp_dvd_k hA
    · have hp_mem2 : p ∈ (k ^ 2).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd_k (dvd_pow_self k (by decide)),
          hpos2.ne'⟩
      have hch := (theorem4_odd_two_channel hpos2 hodd2).mp hA p hp_mem2
      have hfac_ge2 : 2 ≤ (k ^ 2).factorization p := by
        have h1 : 1 ≤ k.factorization p := one_le_factorization_of_mem_primeFactors hp
        rw [Nat.factorization_pow]; simp; omega
      have hp_dvd_pi : p ∣ pisanoPeriod (p ^ (k ^ 2).factorization p) := by
        have h1 : pisanoPeriod (p ^ 2) ∣ pisanoPeriod (p ^ (k ^ 2).factorization p) :=
          pisanoPeriod_dvd_of_dvd (pow_dvd_pow p hfac_ge2)
        rw [pisanoPeriod_prime_sq_of_not_wss hp_prime hnwss] at h1
        exact dvd_trans (dvd_mul_right p _) h1
      have hp_dvd_ksq : p ∣ k ^ 2 := dvd_trans hp_dvd_k (dvd_pow_self k (by decide))
      rcases hch with h1 | h3
      · have hp1 : p ∣ 1 := (Nat.dvd_add_right hp_dvd_ksq).mp (dvd_trans hp_dvd_pi h1)
        exact hp_prime.not_dvd_one hp1
      · have hp3' : p ∣ 3 := (Nat.dvd_add_right hp_dvd_ksq).mp (dvd_trans hp_dvd_pi h3)
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp hp3')
  refine ⟨hall_wss, ?_⟩
  by_contra hlt2
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hkpos.ne'⟩
  have hcard1 : k.primeFactors.card = 1 := by
    have hpos_card : 0 < k.primeFactors.card := Finset.card_pos.mpr ⟨p, hmem⟩
    omega
  have hsing : k.primeFactors = {p} := by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
    have hqp : p = q := Finset.mem_singleton.mp (hq ▸ hmem)
    rw [hq, hqp]
  have hk_eq : k = p ^ k.factorization p := by
    have hprod : ∏ q ∈ k.primeFactors, q ^ k.factorization q = k :=
      Nat.prod_factorization_pow_eq_self hkpos.ne'
    rw [hsing, Finset.prod_singleton] at hprod
    exact hprod.symm
  have he1 : 1 ≤ k.factorization p := one_le_factorization_of_mem_primeFactors hmem
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
  have hksq : k ^ 2 = p ^ (2 * k.factorization p) := by
    conv_lhs => rw [hk_eq]
    rw [← pow_mul, mul_comm]
  rw [hksq] at hA
  exact theorem3_unconditional_odd_prime_even_pow hp_prime hp2 he1 hA

/-- **Theorem 3(ii) (Flagship: No Odd Square `> 1` in `A111035` Free of Wall–Sun–Sun Factors)**:
If `k > 1` is odd and no prime factor of `k` is a Wall–Sun–Sun prime (in fact, even if at least
one prime factor of `k` is not Wall–Sun–Sun), then `k² ∉ A111035`. -/
theorem theorem3_ii_no_odd_square_in_A111035 {k : ℕ} (hk : 1 < k) (hodd : Odd k)
    (hno_wss : ∀ p ∈ k.primeFactors, ¬ IsWallSunSunPrime p) :
    ¬ InA111035 (k ^ 2) := by
  intro hA
  have hall := (theorem3_odd_square_forces_two_wss_primes hk hodd hA).1
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
  exact hno_wss p hmem (hall p hmem)

/-- **Corollary 3 (Mirror of the Square-Pair Family Is Dead)**:
No `(even, odd)` consecutive pair of the form `(k² - 1, k²)` with odd `k > 1`
(free of Wall–Sun–Sun prime factors) exists in `A111035`. -/
theorem corollary3_mirror_square_pair_dead {k : ℕ} (hk : 1 < k) (hodd : Odd k)
    (hno_wss : ∀ p ∈ k.primeFactors, ¬ IsWallSunSunPrime p) :
    ¬ (InA111035 (k ^ 2 - 1) ∧ InA111035 (k ^ 2)) :=
  fun h => theorem3_ii_no_odd_square_in_A111035 hk hodd hno_wss h.2

/-! ## Section 7: Theorem 5 (Pair Asymmetry & Complete Mod-24 Triple Gateway Classification) -/

/-- Complete residue classification of even members of `A111035` modulo `24`:
every even `m ∈ A111035` satisfies `m % 24 ∈ {0, 2, 14}`. -/
theorem even_inA111035_mod_24 {m : ℕ} (heven : Even m) (hA : InA111035 m) :
    m % 24 = 0 ∨ m % 24 = 2 ∨ m % 24 = 14 := by
  have hm : 0 < m := hA.1
  have h2m : 2 ∣ m := even_iff_two_dvd.mp heven
  have hmem2 : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, hm.ne'⟩
  have ha1 : 1 ≤ m.factorization 2 := one_le_factorization_of_mem_primeFactors hmem2
  -- Step 1: if `3 ∣ m`, then `F_{m+2} ≡ 1 (mod 3)` with `m + 2` even forces `8 ∣ m`.
  have h3_imp_8 : 3 ∣ m → 8 ∣ m := by
    intro h3m
    have hmem3 : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3m, hm.ne'⟩
    have hb1 : 1 ≤ m.factorization 3 := one_le_factorization_of_mem_primeFactors hmem3
    have hF3_pow := (inA111035_iff_prime_pow hm).mp hA 3 hmem3
    have h3_dvd_pow : 3 ∣ 3 ^ m.factorization 3 := dvd_pow_self 3 (by omega)
    have hF3 : (Int.fib ((m : ℤ) + 2) : ZMod 3) = 1 := by
      have hcast := congr_arg (ZMod.castHom h3_dvd_pow (ZMod 3)) hF3_pow
      have hcomp : (ZMod.castHom h3_dvd_pow (ZMod 3)).comp
          (Int.castRingHom (ZMod (3 ^ m.factorization 3))) = Int.castRingHom (ZMod 3) :=
        Subsingleton.elim _ _
      have h1 := RingHom.congr_fun hcomp (Int.fib ((m : ℤ) + 2))
      simpa [map_one] using h1.symm.trans hcast
    have hmod8 : (pisanoPeriod 3 : ℤ) ∣ ((m : ℤ) + 2) - (((m + 2) % 8 : ℕ) : ℤ) := by
      rw [pisanoPeriod_three]
      exact ⟨((m + 2) / 8 : ℕ), by omega⟩
    rw [fib_mod_eq_of_pisanoPeriod_dvd hmod8] at hF3
    have hlt : (m + 2) % 8 < 8 := Nat.mod_lt _ (by decide)
    have hmeven : (m + 2) % 2 = 0 := by obtain ⟨t, rfl⟩ := heven; omega
    have hmod2 : ((m + 2) % 8) % 2 = 0 := by omega
    set r := (m + 2) % 8
    have hr2 : r = 2 := by
      interval_cases r <;> first | rfl | exact absurd hmod2 (by decide) |
        exact absurd hF3 (by decide)
    omega
  -- Step 2: check `4 ∣ m` vs `m % 4 = 2`.
  by_cases h4 : 4 ∣ m
  · left
    have ha2 : 2 ≤ m.factorization 2 := by
      have : 2 ^ 2 ∣ m := by simpa using h4
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp this
    have hF2 := (inA111035_iff_prime_pow hm).mp hA 2 hmem2
    have hpi_even : Even (pisanoPeriod (2 ^ m.factorization 2)) := by
      rw [pisanoPeriod_two_pow ha1]
      exact ⟨3 * 2 ^ (m.factorization 2 - 2), by
        have : m.factorization 2 - 1 = (m.factorization 2 - 2) + 1 := by omega
        rw [this, pow_succ]; ring⟩
    have h2pi : (2 : ℤ) ∣ (pisanoPeriod (2 ^ m.factorization 2) : ℤ) := by
      obtain ⟨t, ht⟩ := hpi_even; exact ⟨t, by rw [ht]; push_cast; ring⟩
    rcases (theorem2_complete_root_classification_two ha1 ((m : ℤ) + 2)).mp hF2
      with h1 | hm1 | h2
    · exfalso
      have : (2 : ℤ) ∣ (m : ℤ) + 1 :=
        dvd_trans h2pi (by simpa [show (m : ℤ) + 2 - 1 = m + 1 by ring] using h1)
      obtain ⟨t, rfl⟩ := heven; omega
    · exfalso
      have : (2 : ℤ) ∣ (m : ℤ) + 3 :=
        dvd_trans h2pi (by simpa [show (m : ℤ) + 2 + 1 = m + 3 by ring] using hm1)
      obtain ⟨t, rfl⟩ := heven; omega
    · have hpi_m : pisanoPeriod (2 ^ m.factorization 2) ∣ m :=
        Int.ofNat_dvd.mp (by simpa [show (m : ℤ) + 2 - 2 = m by ring] using h2)
      rw [pisanoPeriod_two_pow ha1] at hpi_m
      have h3m : 3 ∣ m := dvd_trans (dvd_mul_right 3 _) hpi_m
      have h8m : 8 ∣ m := h3_imp_8 h3m
      omega
  · -- `m % 4 = 2`
    have hnot3 : ¬ 3 ∣ m := fun h3 => h4 (dvd_trans (by decide : 4 ∣ 8) (h3_imp_8 h3))
    have hF2_pow := (inA111035_iff_prime_pow hm).mp hA 2 hmem2
    have h2_dvd_pow : 2 ∣ 2 ^ m.factorization 2 := dvd_pow_self 2 (by omega)
    have hF2 : (Int.fib ((m : ℤ) + 2) : ZMod 2) = 1 := by
      have hcast := congr_arg (ZMod.castHom h2_dvd_pow (ZMod 2)) hF2_pow
      have hcomp : (ZMod.castHom h2_dvd_pow (ZMod 2)).comp
          (Int.castRingHom (ZMod (2 ^ m.factorization 2))) = Int.castRingHom (ZMod 2) :=
        Subsingleton.elim _ _
      have h1 := RingHom.congr_fun hcomp (Int.fib ((m : ℤ) + 2))
      simpa [map_one] using h1.symm.trans hcast
    have hmod3_ne1 : m % 3 ≠ 1 := by
      intro hm3
      have h3_dvd : (pisanoPeriod 2 : ℤ) ∣ ((m : ℤ) + 2) - 0 := by
        rw [pisanoPeriod_two, sub_zero]
        exact ⟨((m + 2) / 3 : ℕ), by omega⟩
      rw [fib_mod_eq_of_pisanoPeriod_dvd h3_dvd] at hF2
      revert hF2; decide
    have hm4 : m % 4 = 2 := by obtain ⟨t, rfl⟩ := heven; omega
    omega

/-- **Theorem 5(a) (`(odd, even)` Single-Modulus Coincidence Sufficiency)**:
If `M > 1` is even and the single modulus `M` simultaneously absorbs the Pisano periods of every
prime power of `M` (Channel 2) and every prime power of `M - 1` (Channel A), then
`(M - 1, M)` is a consecutive `(odd, even)` pair in `A111035`. -/
theorem theorem5a_oddeven_single_modulus_coincidence {M : ℕ} (hM : 1 < M) (heven : Even M)
    (hEvenSide : ∀ ℓ ∈ M.primeFactors, pisanoPeriod (ℓ ^ M.factorization ℓ) ∣ M)
    (hOddSide : ∀ p ∈ (M - 1).primeFactors, pisanoPeriod (p ^ (M - 1).factorization p) ∣ M) :
    InA111035 (M - 1) ∧ InA111035 M := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < M - 1 := by omega
    have hodd : Odd (M - 1) := by obtain ⟨t, rfl⟩ := heven; exact ⟨t - 1, by omega⟩
    rw [theorem4_odd_two_channel hpos hodd]
    intro p hp
    left
    have hadd : M - 1 + 1 = M := by omega
    rw [hadd]
    exact hOddSide p hp
  · rw [inA111035_iff_prime_pow (by omega)]
    intro ℓ hℓ
    have hdvd : (pisanoPeriod (ℓ ^ M.factorization ℓ) : ℤ) ∣ ((M : ℤ) + 2) - 2 := by
      simpa [show (M : ℤ) + 2 - 2 = M by ring] using Int.ofNat_dvd.mpr (hEvenSide ℓ hℓ)
    have h := fib_mod_eq_of_pisanoPeriod_dvd hdvd
    simpa using h

/-- Sharpened Class-0 version of Theorem 5(a): when `24 ∣ M`, primes `2` and `3` are automatic,
so only primes `ℓ ≥ 5` dividing `M` and primes `p` dividing `M - 1` need `π(q^a) ∣ M`. -/
theorem theorem5a_oddeven_class0_single_modulus {M : ℕ} (hM : 0 < M) (h24 : 24 ∣ M)
    (hEvenSide : ∀ ℓ ∈ M.primeFactors, 5 ≤ ℓ → pisanoPeriod (ℓ ^ M.factorization ℓ) ∣ M)
    (hOddSide : ∀ p ∈ (M - 1).primeFactors, pisanoPeriod (p ^ (M - 1).factorization p) ∣ M) :
    InA111035 (M - 1) ∧ InA111035 M := by
  have hMgt1 : 1 < M := by
    have := Nat.le_of_dvd hM h24; omega
  have heven : Even M := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 24) h24)
  refine ⟨?_, ?_⟩
  · have hpos : 0 < M - 1 := by omega
    have hodd : Odd (M - 1) := by obtain ⟨t, rfl⟩ := heven; exact ⟨t - 1, by omega⟩
    rw [theorem4_odd_two_channel hpos hodd]
    intro p hp
    left
    rw [show M - 1 + 1 = M by omega]
    exact hOddSide p hp
  · rw [inA111035_iff_prime_pow hM]
    obtain ⟨hauto2, hauto3⟩ := corollary2_2_class0_automatic_two_three hM h24
    intro ℓ hℓ
    have hℓ_prime := Nat.prime_of_mem_primeFactors hℓ
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2; exact hauto2
    · by_cases hℓ3 : ℓ = 3
      · subst hℓ3; exact hauto3
      · have hℓ5 : 5 ≤ ℓ := by
          have hge := hℓ_prime.two_le
          have hne4 : ℓ ≠ 4 := fun h => by subst h; exact absurd hℓ_prime (by decide)
          omega
        have hdvd : (pisanoPeriod (ℓ ^ M.factorization ℓ) : ℤ) ∣ ((M : ℤ) + 2) - 2 := by
          simpa [show (M : ℤ) + 2 - 2 = M by ring] using Int.ofNat_dvd.mpr (hEvenSide ℓ hℓ hℓ5)
        simpa using fib_mod_eq_of_pisanoPeriod_dvd hdvd

/-- **Theorem 5(b) (`(even, odd)` Structural Disjoint-Modulus Asymmetry)**:
For any consecutive `(even, odd)` pair `(M, M + 1)` in `A111035`:
1. The reference moduli `{M}` and `{M + 2, M + 4}` satisfy `gcd(M, M + 2) = 2` and
   `gcd(M, M + 4) ∣ 4`.
2. **NO** prime power `p^a ∥ M + 1` can EVER have `π(p^a) ∣ M`.
3. **NO** channel-2 prime power `ℓ^b ∥ M` (`π(ℓ^b) ∣ M`) can EVER have `π(ℓ^b) ∣ M + 2`
   or `π(ℓ^b) ∣ M + 4`. -/
theorem theorem5b_evenodd_disjoint_moduli_asymmetry {M : ℕ} (heven : Even M)
    (hPair : InA111035 M ∧ InA111035 (M + 1)) :
    (Nat.gcd M (M + 2) = 2 ∧ Nat.gcd M (M + 4) ∣ 4) ∧
    (∀ p ∈ (M + 1).primeFactors, ¬ pisanoPeriod (p ^ (M + 1).factorization p) ∣ M) ∧
    (∀ ℓ ∈ M.primeFactors, pisanoPeriod (ℓ ^ M.factorization ℓ) ∣ M →
      ¬ pisanoPeriod (ℓ ^ M.factorization ℓ) ∣ M + 2 ∧
      ¬ pisanoPeriod (ℓ ^ M.factorization ℓ) ∣ M + 4) := by
  have hgcd2 : Nat.gcd M (M + 2) = 2 := by
    have h1 : Nat.gcd M (M + 2) ∣ 2 := by
      have h := Nat.dvd_sub (Nat.gcd_dvd_right M (M + 2)) (Nat.gcd_dvd_left M (M + 2))
      simpa [show M + 2 - M = 2 by omega] using h
    have h2 : 2 ∣ Nat.gcd M (M + 2) :=
      Nat.dvd_gcd (even_iff_two_dvd.mp heven)
        (dvd_add (even_iff_two_dvd.mp heven) dvd_rfl)
    exact dvd_antisymm h1 h2
  have hgcd4 : Nat.gcd M (M + 4) ∣ 4 := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_right M (M + 4)) (Nat.gcd_dvd_left M (M + 4))
    simpa [show M + 4 - M = 4 by omega] using h
  refine ⟨⟨hgcd2, hgcd4⟩, ?_, ?_⟩
  · intro p hp hpiM
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have ha1 := one_le_factorization_of_mem_primeFactors hp
    have hodd : Odd (M + 1) := by obtain ⟨t, rfl⟩ := heven; exact ⟨t, by ring⟩
    have hch := (theorem4_odd_two_channel (by omega) hodd).mp hPair.2 p hp
    have hnot4 := pisanoPeriod_prime_pow_not_dvd_four hp_prime ha1
    rcases hch with h2 | h4
    · have h2' : pisanoPeriod (p ^ (M + 1).factorization p) ∣ 2 := by
        rw [← hgcd2]
        exact Nat.dvd_gcd hpiM (by simpa [show M + 1 + 1 = M + 2 by omega] using h2)
      exact hnot4 (dvd_trans h2' (by decide : 2 ∣ 4))
    · have h4' : pisanoPeriod (p ^ (M + 1).factorization p) ∣ 4 :=
        dvd_trans (Nat.dvd_gcd hpiM (by simpa [show M + 1 + 3 = M + 4 by omega] using h4)) hgcd4
      exact hnot4 h4'
  · intro ℓ hℓ hpiM
    have hℓ_prime := Nat.prime_of_mem_primeFactors hℓ
    have hb1 := one_le_factorization_of_mem_primeFactors hℓ
    have hnot4 := pisanoPeriod_prime_pow_not_dvd_four hℓ_prime hb1
    refine ⟨?_, ?_⟩
    · intro h2
      have h2' : pisanoPeriod (ℓ ^ M.factorization ℓ) ∣ 2 := by
        rw [← hgcd2]; exact Nat.dvd_gcd hpiM h2
      exact hnot4 (dvd_trans h2' (by decide : 2 ∣ 4))
    · intro h4
      exact hnot4 (dvd_trans (Nat.dvd_gcd hpiM h4) hgcd4)

/-- **Theorem 5(c) (Complete Mod-24 Triple & Gateway Classification — Mandal–Mohan Thm 1.24
Re-derived from Scratch + Channel Constraints)**:
Any consecutive triple `(n, n + 1, n + 2)` in `A111035` must satisfy
`n % 24 ∈ {23, 0, 13}`, and therefore forces an `(even, odd)` gateway pair `(e, e + 1)`
with `e ∈ {n, n + 1}` such that EITHER:
- `e % 24 = 0` (`e + 1` is a narrowest class-1 member: `3 ∤ z(p)`, `z(p) % 4 ≠ 0` for all
  `p ∣ e + 1`, and `7, 19, 31, 61 ∤ e + 1`), OR
- `e % 24 = 14` (`e` is class-14 with `7 ∤ e`, and `e + 1` is class-15 with `9 ∤ e + 1` and
  `8 ∣ e + 2`). -/
theorem theorem5c_triple_gateway_classification {n : ℕ}
    (hTriple : InA111035 n ∧ InA111035 (n + 1) ∧ InA111035 (n + 2)) :
    (n % 24 = 23 ∨ n % 24 = 0 ∨ n % 24 = 13) ∧
    ∃ e : ℕ, (e = n ∨ e = n + 1) ∧ Even e ∧ InA111035 e ∧ InA111035 (e + 1) ∧
      ((e % 24 = 0 ∧
        (∀ p ∈ (e + 1).primeFactors, ¬ 3 ∣ entryPoint p ∧ entryPoint p % 4 ≠ 0) ∧
        ¬ 7 ∣ e + 1 ∧ ¬ 19 ∣ e + 1 ∧ ¬ 31 ∣ e + 1 ∧ ¬ 61 ∣ e + 1) ∨
       (e % 24 = 14 ∧ ¬ 7 ∣ e ∧ ¬ 9 ∣ e + 1 ∧ 8 ∣ e + 2)) := by
  obtain ⟨hn0, hn1, hn2⟩ := hTriple
  rcases Nat.even_or_odd n with heven | hodd
  · -- `n` even ⇒ both `n` and `n + 2` are even in `A111035` ⇒ `n % 24 = 0`!
    have hmod_n := even_inA111035_mod_24 heven hn0
    have hmod_n2 := even_inA111035_mod_24 (by obtain ⟨t, rfl⟩ := heven; exact ⟨t + 1, by ring⟩) hn2
    have hn_eq0 : n % 24 = 0 := by omega
    refine ⟨Or.inr (Or.inl hn_eq0), n, Or.inl rfl, heven, hn0, hn1, Or.inl ?_⟩
    have hmod1 : (n + 1) % 24 = 1 := by omega
    refine ⟨hn_eq0, fun p hp => ?_, ?_⟩
    · have hc := corollary4_1_class1_prime_constraints hmod1 hn1 hp
      exact ⟨hc.1, hc.2.1⟩
    · exact corollary4_1_class1_forbidden_primes hmod1 hn1
  · -- `n` odd ⇒ `n + 1` is even in `A111035` ⇒ `(n + 1) % 24 ∈ {0, 2, 14}`; `2` killed by class 3!
    have heven1 : Even (n + 1) := by obtain ⟨t, rfl⟩ := hodd; exact ⟨t + 1, by ring⟩
    have hmod_n1 := even_inA111035_mod_24 heven1 hn1
    rcases hmod_n1 with h0 | h2 | h14
    · have hn23 : n % 24 = 23 := by omega
      have hmod1 : (n + 1 + 1) % 24 = 1 := by omega
      refine ⟨Or.inl hn23, n + 1, Or.inr rfl, heven1, hn1, hn2, Or.inl ?_⟩
      refine ⟨h0, fun p hp => ?_, ?_⟩
      · have hc := corollary4_1_class1_prime_constraints hmod1 hn2 hp
        exact ⟨hc.1, hc.2.1⟩
      · exact corollary4_1_class1_forbidden_primes hmod1 hn2
    · exfalso
      exact corollary4_1_odd_class_3_empty (m := n + 2) (by omega) hn2
    · have hn13 : n % 24 = 13 := by omega
      have hmod15 : (n + 1 + 1) % 24 = 15 := by omega
      have h14_mod4 : (n + 1) % 4 = 2 := by omega
      refine ⟨Or.inr (Or.inr hn13), n + 1, Or.inr rfl, heven1, hn1, hn2, Or.inr ?_⟩
      have hnot7 := (corollary2_3_class2_14_anatomy h14_mod4 hn1).2
      have h15 := corollary4_1_odd_class_15_forced hmod15 hn2
      exact ⟨h14, hnot7, h15.1, by simpa [show n + 1 + 2 = n + 1 + 1 + 1 by omega] using h15.2⟩

/-! ## Section 8: Pure-Kernel Channel-Certified Witnesses (Zero `native_decide`) -/

/-- `1 ∈ A111035`. -/
theorem witness_one : InA111035 1 := by
  rw [inA111035_iff_dvd_fib_sub_one]; decide

/-- `24 ∈ A111035` (smallest Class-0 member, certified purely by Corollary 2.2!). -/
theorem witness_twentyfour : InA111035 24 := by
  rw [inA111035_iff_prime_pow (by decide)]
  obtain ⟨h2, h3⟩ := corollary2_2_class0_automatic_two_three (m := 24) (by decide) dvd_rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hle : p ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := hprime.two_le
  have hcases : p = 2 ∨ p = 3 := by
    interval_cases p <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hprime (by decide) |
        exact absurd hdvd (by decide)
  rcases hcases with rfl | rfl
  · exact h2
  · exact h3

/-- Kernel-friendly primality test by trial division up to `√p` (zero recursion blowup). -/
private lemma prime_of_trial_div {p : ℕ} (hp2 : 2 ≤ p)
    (hdiv : ∀ d : ℕ, 2 ≤ d → d * d ≤ p → ¬ d ∣ p) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun m hm2 hmp hdvd => ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : 2 ≤ q := by nlinarith
  rcases le_total m q with hmq | hqm
  · exact hdiv m hm2 (by nlinarith) ⟨q, hq⟩
  · exact hdiv q hq2 (by nlinarith) ⟨m, by rw [hq, mul_comm]⟩

/-- Helper to certify prime-power factorization of a squarefree product of two primes. -/
private lemma primeFactors_mul_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q).primeFactors = {p, q} ∧
      (p * q).factorization p = 1 ∧ (p * q).factorization q = 1 := by
  have hne : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have hp_not_q : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hq_not_p : ¬ q ∣ p := fun h => hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  refine ⟨?_, ?_, ?_⟩
  · ext r
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hdvd, _⟩
      rcases hr.dvd_mul.mp hdvd with h1 | h2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp h1)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h2)
    · rintro (rfl | rfl)
      · exact ⟨hp, dvd_mul_right _ _, hne⟩
      · exact ⟨hq, dvd_mul_left _ _, hne⟩
  · rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hp_not_q, add_zero]
  · rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_not_p, hq.factorization_self, zero_add]

/-- **Smallest Nontrivial Class-1 Member**: `30049 = 151 * 199 ∈ A111035`
(`F_{30051}` has 6,280 decimal digits; certified in pure kernel via Theorem 4 + `π(151) ∣ 50`,
`π(199) ∣ 22` — zero `native_decide`!). -/
theorem witness_class1_30049 : InA111035 30049 := by
  have h151 : Nat.Prime 151 := prime_of_trial_div (by decide) fun d hd hsq => by
    have hle : d ≤ 12 := by nlinarith
    interval_cases d <;> decide
  have h199 : Nat.Prime 199 := prime_of_trial_div (by decide) fun d hd hsq => by
    have hle : d ≤ 14 := by nlinarith
    interval_cases d <;> decide
  have hpi151 : pisanoPeriod 151 ∣ 50 :=
    (pisanoPeriod_dvd_iff_fibModPair (by decide)).mpr (by decide)
  have hpi199 : pisanoPeriod 199 ∣ 22 :=
    (pisanoPeriod_dvd_iff_fibModPair (by decide)).mpr (by decide)
  obtain ⟨hpf, hf151, hf199⟩ := primeFactors_mul_two_primes h151 h199 (by decide)
  have heq : (30049 : ℕ) = 151 * 199 := by decide
  rw [theorem4_odd_two_channel (by decide) (by decide)]
  rw [heq, hpf]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · left
    rw [hf151, pow_one]
    exact dvd_trans hpi151 (by decide : 50 ∣ 151 * 199 + 1)
  · right
    rw [hf199, pow_one]
    exact dvd_trans hpi199 (by decide : 22 ∣ 151 * 199 + 3)

/-- **Smallest Consecutive Square-Family `(odd, even)` Pair**: `(11663, 108²) = (107·109, 2⁴·3⁶)`
lies in `A111035`, certified purely by Theorem 5(a) (contrast with Theorem 3: the odd-`λ` mirror
never exists!). -/
theorem witness_square_pair_11663_11664 : InA111035 11663 ∧ InA111035 (108 ^ 2) := by
  have h107 : Nat.Prime 107 := prime_of_trial_div (by decide) fun d hd hsq => by
    have hle : d ≤ 10 := by nlinarith
    interval_cases d <;> decide
  have h109 : Nat.Prime 109 := prime_of_trial_div (by decide) fun d hd hsq => by
    have hle : d ≤ 10 := by nlinarith
    interval_cases d <;> decide
  have hpi107 : pisanoPeriod 107 ∣ 72 :=
    (pisanoPeriod_dvd_iff_fibModPair (by decide)).mpr (by decide)
  have hpi109 : pisanoPeriod 109 ∣ 108 :=
    (pisanoPeriod_dvd_iff_fibModPair (by decide)).mpr (by decide)
  obtain ⟨hpf, hf107, hf109⟩ := primeFactors_mul_two_primes h107 h109 (by decide)
  have hM : (108 ^ 2 : ℕ) = 11664 := by decide
  have hsub : (11664 : ℕ) - 1 = 11663 := by decide
  rw [hM, ← hsub]
  refine theorem5a_oddeven_class0_single_modulus (by decide) (by decide) ?_ ?_
  · intro ℓ hℓ hℓ5
    exfalso
    have hprime := Nat.prime_of_mem_primeFactors hℓ
    have hdvd0 : ℓ ∣ 11664 := Nat.dvd_of_mem_primeFactors hℓ
    have hdvd : ℓ ∣ 2 ^ 4 * 3 ^ 6 := by
      rwa [show (11664 : ℕ) = 2 ^ 4 * 3 ^ 6 by decide] at hdvd0
    rcases hprime.dvd_mul.mp hdvd with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h2)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp (hprime.dvd_of_dvd_pow h3)
      omega
  · rw [hsub, show (11663 : ℕ) = 107 * 109 by decide, hpf]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [hf107, pow_one]; exact dvd_trans hpi107 (by decide)
    · rw [hf109, pow_one]; exact dvd_trans hpi109 (by decide)

/-- **Smallest Consecutive `(odd, even)` Pair in `A111035`**: `(6479, 6480) = (11·19·31, 2⁴·3⁴·5)`,
certified purely by Theorem 5(a) (zero `native_decide`!). -/
theorem witness_oddeven_pair_6479_6480 : InA111035 6479 ∧ InA111035 6480 := by
  have hpi11 : pisanoPeriod 11 ∣ 10 := (pisanoPeriod_dvd_iff_fibModPair (by decide)).mpr (by decide)
  have hpi19 : pisanoPeriod 19 ∣ 18 := (pisanoPeriod_dvd_iff_fibModPair (by decide)).mpr (by decide)
  have hpi31 : pisanoPeriod 31 ∣ 30 := (pisanoPeriod_dvd_iff_fibModPair (by decide)).mpr (by decide)
  have hsub : (6480 : ℕ) - 1 = 6479 := by decide
  rw [← hsub]
  refine theorem5a_oddeven_class0_single_modulus (by decide) (by decide) ?_ ?_
  · intro ℓ hℓ hℓ5
    have hprime := Nat.prime_of_mem_primeFactors hℓ
    have hdvd : ℓ ∣ 2 ^ 4 * 3 ^ 4 * 5 := by
      simpa [show (6480 : ℕ) = 2 ^ 4 * 3 ^ 4 * 5 by decide] using Nat.dvd_of_mem_primeFactors hℓ
    have hℓ_eq : ℓ = 5 := by
      rcases hprime.dvd_mul.mp hdvd with h23 | h5
      · rcases hprime.dvd_mul.mp h23 with h2 | h3
        · have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h2)
          omega
        · have := (Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp (hprime.dvd_of_dvd_pow h3)
          omega
      · exact (Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp h5
    subst hℓ_eq
    have hfac5 : (6480 : ℕ).factorization 5 = 1 := by
      have h1 : 5 ^ 1 ∣ 6480 := by decide
      have h2 : ¬ 5 ^ 2 ∣ 6480 := by decide
      have hge := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by decide)).mp h1
      have hlt : ¬ 2 ≤ (6480 : ℕ).factorization 5 := fun h =>
        h2 ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by decide)).mpr h)
      omega
    rw [hfac5, pow_one, pisanoPeriod_five]
    decide
  · rw [hsub]
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ 11 * 19 * 31 := by
      simpa [show (6479 : ℕ) = 11 * 19 * 31 by decide] using Nat.dvd_of_mem_primeFactors hp
    have hcases : p = 11 ∨ p = 19 ∨ p = 31 := by
      rcases hprime.dvd_mul.mp hdvd with h1119 | h31
      · rcases hprime.dvd_mul.mp h1119 with h11 | h19
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp h11)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp h19))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp h31))
    rcases hcases with rfl | rfl | rfl
    · have hfac : (6479 : ℕ).factorization 11 = 1 := by
        have hge := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by decide)).mp
          (by decide : 11 ^ 1 ∣ 6479)
        have hlt : ¬ 2 ≤ (6479 : ℕ).factorization 11 := fun h =>
          (by decide : ¬ 11 ^ 2 ∣ 6479)
            ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by decide)).mpr h)
        omega
      rw [hfac, pow_one]; exact dvd_trans hpi11 (by decide)
    · have hfac : (6479 : ℕ).factorization 19 = 1 := by
        have hge := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by decide)).mp
          (by decide : 19 ^ 1 ∣ 6479)
        have hlt : ¬ 2 ≤ (6479 : ℕ).factorization 19 := fun h =>
          (by decide : ¬ 19 ^ 2 ∣ 6479)
            ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by decide)).mpr h)
        omega
      rw [hfac, pow_one]; exact dvd_trans hpi19 (by decide)
    · have hfac : (6479 : ℕ).factorization 31 = 1 := by
        have hge := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by decide)).mp
          (by decide : 31 ^ 1 ∣ 6479)
        have hlt : ¬ 2 ≤ (6479 : ℕ).factorization 31 := fun h =>
          (by decide : ¬ 31 ^ 2 ∣ 6479)
            ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by decide)).mpr h)
        omega
      rw [hfac, pow_one]; exact dvd_trans hpi31 (by decide)

end FibonacciMeansA111035
