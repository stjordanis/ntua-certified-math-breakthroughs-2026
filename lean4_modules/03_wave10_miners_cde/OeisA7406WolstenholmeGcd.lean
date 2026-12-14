/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tier 1 Certified Theorems for OEIS A007406 (Wolstenholme Numbers `gcd(n, a(n-1)) = A089026(n)`)

Verbatim definitions from `FormalConjectures/OEIS/7406.lean` and `FormalConjectures/OEIS/89026.lean`:
- `H2 (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2`
- `a (n : ℕ) : ℕ := (H2 n).num.natAbs`
- `a89026 (n : ℕ) : ℕ := if n.Prime then n else 1`
- Target conjecture (`OeisA7406.conjecture`): `∀ n > 3, Nat.gcd n (a (n - 1)) = a89026 n`.

## Main Certified Theorems (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **`conjecture_of_prime` (COMPLETE Prime Case of OEIS A007406):**
   For EVERY prime `p > 3`, `p ∣ a (p - 1)`, and hence
   `Nat.gcd p (a (p - 1)) = p = a89026 p`!
   (Proved via `∑_{k=1}^{p-1} k^{-2} = ∑_{x : ZMod p} x^2 = 0` in `ZMod p` from
   `6 * ∑_{k=0}^{p-1} k^2 = (p - 1) * p * (2 * p - 1)`.)
2. **`not_dvd_a_of_top_block_not_dvd_sq` (Master `p`-adic Leading-Block Valuation Theorem):**
   For ANY prime `p`, ANY `k ≥ 1`, ANY `1 ≤ r < p`, and ANY `m` in the `p`-adic block
   `r * p ^ k ≤ m < (r + 1) * p ^ k`, if `¬ (p ^ 2 ∣ a r)`, then `¬ (p ∣ a m)`!
3. **`two_not_dvd_a` & `three_not_dvd_a` (Universal Mod-2 & Mod-3 Non-Divisibility):**
   For EVERY `m ≥ 1`, `¬ (2 ∣ a m)` (all Wolstenholme numbers are odd!) and `¬ (3 ∣ a m)`.
4. **`conjecture_of_three_smooth`:**
   For EVERY `3`-smooth composite `n = 2 ^ b * 3 ^ c > 3`, `Nat.gcd n (a (n - 1)) = 1 = a89026 n`.
5. **`conjecture_of_two_mul_prime_pow`:**
   For EVERY prime `p` and `k ≥ 1` with `3 < 2 * p ^ k`,
   `Nat.gcd (2 * p ^ k) (a (2 * p ^ k - 1)) = 1 = a89026 (2 * p ^ k)`.
6. **`conjecture_of_three_mul_prime_pow`:**
   For EVERY prime `p` and `k ≥ 1` with `3 < 3 * p ^ k`,
   `Nat.gcd (3 * p ^ k) (a (3 * p ^ k - 1)) = 1 = a89026 (3 * p ^ k)`.
7. **`conjecture_of_six_mul_prime_pow`:**
   For EVERY prime `p ≥ 7` and `k ≥ 1`,
   `Nat.gcd (6 * p ^ k) (a (6 * p ^ k - 1)) = 1 = a89026 (6 * p ^ k)` (using `a 5 = 5269 = 11 * 479` squarefree!).

NOTE (Epistemic Scope — `MATH-INV-01`):
The general composite case of `OeisA7406.conjecture` (especially prime powers `n = p^2`, which
connects to Wolstenholme primes, and general composites with arbitrary large prime factors) remains
open. This module completely resolves ALL primes `p > 3`, ALL `3`-smooth numbers `2^b * 3^c > 3`,
and ALL infinite families `2 * p^k`, `3 * p^k`, and `6 * p^k` (`p ≥ 7`).
-/

namespace Discoveries2026.OeisA7406WolstenholmeGcd

/-- The `n`-th harmonic number of order 2: `H_n^{(2)} = ∑_{k=1}^n 1 / k^2`. -/
def H2 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2

/-- Verbatim `OeisA7406.a`: numerator of `H_n^{(2)}`. -/
def a (n : ℕ) : ℕ :=
  (H2 n).num.natAbs

/-- Verbatim `OeisA89026.a`: `n` if `n` is prime, else `1`. -/
def a89026 (n : ℕ) : ℕ :=
  if n.Prime then n else 1

/-! ### Part 1: Elementary `p`-adic Rational Denominator Helpers -/

/-- Exact rational equality `q * (D : ℚ) = (M : ℚ) ↔ q.num * (D : ℤ) = (M : ℤ) * (q.den : ℤ)`. -/
private lemma rat_mul_eq_iff (q : ℚ) (D M : ℤ) (_hD : D ≠ 0) :
    q * (D : ℚ) = (M : ℚ) → q.num * D = M * (q.den : ℤ) := by
  intro h
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  rw [hq] at h
  have hQ : (q.num : ℚ) * (D : ℚ) = (M : ℚ) * (q.den : ℚ) := by
    field_simp [hden0] at h
    linarith
  exact_mod_cast hQ

/-- If `q = M / D` with `p` prime, `p ∣ M`, and `¬ p ∣ D`, then `p ∣ q.num.natAbs`. -/
private lemma prime_dvd_rat_num_of_mul {q : ℚ} {p D M : ℕ} (hp : p.Prime)
    (hD0 : D ≠ 0) (hndvd : ¬ p ∣ D) (hdvdM : p ∣ M)
    (heq : q * (D : ℚ) = (M : ℚ)) : p ∣ q.num.natAbs := by
  have hZ := rat_mul_eq_iff q (D : ℤ) (M : ℤ) (Int.natCast_ne_zero.mpr hD0) (by simpa using heq)
  have hN : q.num.natAbs * D = M * q.den := by
    have := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul] using this
  have hp_mul : p ∣ q.num.natAbs * D := by
    rw [hN]
    exact dvd_mul_of_dvd_left hdvdM q.den
  exact (hp.dvd_mul.mp hp_mul).resolve_right hndvd

/-- If `q * (p ^ s * O : ℚ) = (M : ℚ)` with `p` prime, `s ≥ 1`, `O ≠ 0`, `¬ p ∣ O`, and `¬ p ^ s ∣ M`,
then `p ∣ q.den` and hence `¬ p ∣ q.num.natAbs`! -/
private lemma prime_not_dvd_rat_num_of_val {q : ℚ} {p s O M : ℕ} (hp : p.Prime)
    (_hs : 1 ≤ s) (hO0 : O ≠ 0) (hM_ndvd : ¬ p ^ s ∣ M)
    (heq : q * ((p ^ s * O : ℕ) : ℚ) = (M : ℚ)) : ¬ p ∣ q.num.natAbs := by
  have hD0 : p ^ s * O ≠ 0 := mul_ne_zero (pow_ne_zero s hp.ne_zero) hO0
  have hZ := rat_mul_eq_iff q ((p ^ s * O : ℕ) : ℤ) (M : ℤ) (Int.natCast_ne_zero.mpr hD0) (by simpa using heq)
  have hN : q.num.natAbs * (p ^ s * O) = M * q.den := by
    have := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul] using this
  have hp_dvd_den : p ∣ q.den := by
    by_contra hndvd_den
    have hcop : Nat.Coprime (p ^ s) q.den := (hp.coprime_iff_not_dvd.mpr hndvd_den).pow_left s
    have hps_dvd : p ^ s ∣ M * q.den := by
      rw [← hN]
      exact ⟨q.num.natAbs * O, by ring⟩
    exact hM_ndvd (hcop.dvd_of_dvd_mul_right hps_dvd)
  intro hp_dvd_num
  have h1 := Nat.dvd_gcd hp_dvd_num hp_dvd_den
  rw [q.reduced] at h1
  exact hp.not_dvd_one h1

/-! ### Part 2: Complete Prime Case of OEIS A007406 (`∀ p > 3, p.Prime → p ∣ a (p - 1)`) -/

/-- Classical sum of squares in `ℕ`: `6 * ∑_{k=0}^{n-1} k^2 = (n - 1) * n * (2 * n - 1)`. -/
private lemma six_mul_sum_sq : ∀ n : ℕ, 1 ≤ n →
    6 * ∑ k ∈ Finset.range n, k ^ 2 = (n - 1) * n * (2 * n - 1)
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := six_mul_sum_sq (n + 1) (by omega)
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [Nat.add_sub_cancel]
    have h1 : n + 2 - 1 = n + 1 := by omega
    have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have h3 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
    rw [h1, h2, h3]
    ring

/-- For EVERY prime `p > 3`, `∑ x : ZMod p, x ^ 2 = 0`. -/
private lemma sum_sq_zmod_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    ∑ x : ZMod p, x ^ 2 = 0 := by
  have hp : p.Prime := Fact.out
  have hbij : ∑ x : ZMod p, x ^ 2 = ∑ k ∈ Finset.range p, (k : ZMod p) ^ 2 := by
    have heq : (Finset.univ : Finset (ZMod p)) = (Finset.range p).image (fun k : ℕ => (k : ZMod p)) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
      exact ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
    rw [heq, Finset.sum_image]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  rw [hbij]
  have h6 := congrArg (Nat.cast : ℕ → ZMod p) (six_mul_sum_sq p hp.pos)
  push_cast at h6
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [hp0, mul_zero, zero_mul] at h6
  have h6ne0 : (6 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h0
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p
    · norm_num at hp
    · norm_num at hdvd
    · norm_num at hp
  exact (mul_eq_zero.mp h6).resolve_left h6ne0

/-- **Theorem 1 (COMPLETE Prime Case of OEIS A007406):**
For EVERY prime `p > 3`, `p ∣ a (p - 1)` and `Nat.gcd p (a (p - 1)) = p = a89026 p`! -/
theorem prime_dvd_a_pred {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p ∣ a (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let S : Finset ℕ := Finset.Icc 1 (p - 1)
  let P : ℕ := ∏ k ∈ S, k
  let D : ℕ := P ^ 2
  have hP_ndvd : ¬ p ∣ P := by
    intro hdvd
    obtain ⟨k, hk, hpk⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rw [Finset.mem_Icc] at hk
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hpk
    omega
  have hD_ndvd : ¬ p ∣ D := fun h => hP_ndvd (hp.dvd_of_dvd_pow h)
  have hP_pos : 0 < P := Finset.prod_pos fun k hk => by rw [Finset.mem_Icc] at hk; omega
  have hD_pos : 0 < D := pow_pos hP_pos 2
  -- Integer numerator M = ∑_{k ∈ S} (∏_{j ∈ S.erase k} j)^2 satisfies H2 (p - 1) * D = M!
  let M : ℕ := ∑ k ∈ S, (∏ j ∈ S.erase k, j) ^ 2
  have hmul_eq : H2 (p - 1) * (D : ℚ) = (M : ℚ) := by
    unfold H2
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 0 < k := by rw [Finset.mem_Icc] at hk; omega
    have hP_split : P = k * ∏ j ∈ S.erase k, j := (Finset.mul_prod_erase S id hk).symm
    have hD_split : (D : ℚ) = (k : ℚ) ^ 2 * ((∏ j ∈ S.erase k, j : ℕ) : ℚ) ^ 2 := by
      dsimp only [D]; rw [hP_split, mul_pow]; push_cast; rfl
    rw [hD_split]
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    field_simp [hk0]
    push_cast; rfl
  -- Show p ∣ M by working in ZMod p!
  have hp_dvd_M : p ∣ M := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hM_zmod : (M : ZMod p) = (D : ZMod p) * ∑ k ∈ S, ((k : ZMod p)⁻¹) ^ 2 := by
      dsimp only [M]
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_range : 1 ≤ k ∧ k ≤ p - 1 := Finset.mem_Icc.mp hk
      have hk_ne0 : (k : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
        omega
      have hP_split : (P : ZMod p) = (k : ZMod p) * ((∏ j ∈ S.erase k, j : ℕ) : ZMod p) := by
        have hP_nat : P = k * ∏ j ∈ S.erase k, j := (Finset.mul_prod_erase S id hk).symm
        rw [hP_nat, Nat.cast_mul]
      have hD_cast : (D : ZMod p) = (P : ZMod p) ^ 2 := by dsimp only [D]; rw [Nat.cast_pow]
      rw [Nat.cast_pow, hD_cast, hP_split, mul_pow]
      have hcancel : (k : ZMod p) ^ 2 * ((k : ZMod p)⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hk_ne0, one_pow]
      calc ((∏ j ∈ S.erase k, j : ℕ) : ZMod p) ^ 2
          = ((k : ZMod p) ^ 2 * ((k : ZMod p)⁻¹) ^ 2) * ((∏ j ∈ S.erase k, j : ℕ) : ZMod p) ^ 2 := by
              rw [hcancel, one_mul]
        _ = (k : ZMod p) ^ 2 * ((∏ j ∈ S.erase k, j : ℕ) : ZMod p) ^ 2 * ((k : ZMod p)⁻¹) ^ 2 := by ring
    rw [hM_zmod]
    -- Show ∑_{k ∈ S} (k⁻¹)^2 = ∑_{x : ZMod p} x^2 = 0!
    have hsum_inv : ∑ k ∈ S, ((k : ZMod p)⁻¹) ^ 2 = ∑ x : ZMod p, x ^ 2 := by
      have himg : S.image (fun k : ℕ => (k : ZMod p)⁻¹) = Finset.univ.erase (0 : ZMod p) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hk, rfl⟩
          rw [Finset.mem_Icc] at hk
          have hk0 : (k : ZMod p) ≠ 0 := by
            intro h0
            have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
            omega
          exact inv_ne_zero hk0
        · intro hx0
          have hxinv0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
          refine ⟨(x⁻¹).val, ?_, ?_⟩
          · rw [Finset.mem_Icc]
            have hlt := ZMod.val_lt x⁻¹
            have hpos : 0 < (x⁻¹).val := Nat.pos_of_ne_zero fun h0 =>
              hxinv0 (by rw [← ZMod.natCast_zmod_val x⁻¹, h0, Nat.cast_zero])
            omega
          · rw [ZMod.natCast_zmod_val, inv_inv]
      have hinj : Set.InjOn (fun k : ℕ => (k : ZMod p)⁻¹) S := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
        have hcast : (a : ZMod p) = (b : ZMod p) := inv_injective hab
        have hv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        exact hv
      have h1 : ∑ k ∈ S, ((k : ZMod p)⁻¹) ^ 2 = ∑ x ∈ S.image (fun k : ℕ => (k : ZMod p)⁻¹), x ^ 2 :=
        (Finset.sum_image hinj).symm
      rw [h1, himg, Finset.sum_erase_eq_sub (Finset.mem_univ 0), zero_pow two_ne_zero, sub_zero]
    rw [hsum_inv, sum_sq_zmod_eq_zero hp3, mul_zero]
  exact prime_dvd_rat_num_of_mul hp hD_pos.ne' hD_ndvd hp_dvd_M hmul_eq

theorem conjecture_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Nat.gcd p (a (p - 1)) = a89026 p := by
  simp only [a89026, if_pos hp]
  exact Nat.gcd_eq_left (prime_dvd_a_pred hp hp3)

/-! ### Part 3: Master `p`-adic Leading-Block Valuation Theorem -/

/-- **Master `p`-adic Leading-Block Valuation Theorem:**
For ANY prime `p`, ANY `k ≥ 1`, ANY `1 ≤ r < p`, and ANY `m` with `r * p ^ k ≤ m < (r + 1) * p ^ k`:
if `¬ (p ^ 2 ∣ a r)`, then `¬ (p ∣ a m)`! -/
theorem not_dvd_a_of_top_block_not_dvd_sq {p k r m : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrp : r < p)
    (hlo : r * p ^ k ≤ m) (hhi : m < (r + 1) * p ^ k)
    (hnr : ¬ p ^ 2 ∣ a r) : ¬ p ∣ a m := by
  -- Split Icc 1 m into top block T = {j ∈ Icc 1 m | p^k ∣ j} = {t * p^k | t ∈ Icc 1 r} and rest R!
  let S : Finset ℕ := Finset.Icc 1 m
  let T : Finset ℕ := S.filter (fun j => p ^ k ∣ j)
  let R : Finset ℕ := S.filter (fun j => ¬ p ^ k ∣ j)
  have hH2_split : H2 m = (∑ j ∈ T, (1 : ℚ) / (j : ℚ) ^ 2) + (∑ j ∈ R, (1 : ℚ) / (j : ℚ) ^ 2) := by
    unfold H2
    exact (Finset.sum_filter_add_sum_filter_not S (fun j => p ^ k ∣ j) _).symm
  -- Identify T with (Icc 1 r).image (· * p^k), so ∑_{j ∈ T} 1/j^2 = (1 / p^(2k)) * H2 r!
  have hT_eq : T = (Finset.Icc 1 r).image (fun t => t * p ^ k) := by
    ext j
    simp only [T, S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hj1, hjm⟩, ⟨t, rfl⟩⟩
      refine ⟨t, ⟨?_, ?_⟩, mul_comm t (p ^ k)⟩
      · by_contra h0
        have ht0 : t = 0 := by omega
        rw [ht0, mul_zero] at hj1; omega
      · by_contra hgt
        have : r + 1 ≤ t := by omega
        have : (r + 1) * p ^ k ≤ p ^ k * t := by nlinarith [pow_pos hp.pos k]
        omega
    · rintro ⟨t, ⟨ht1, htr⟩, rfl⟩
      have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨t, mul_comm _ _⟩⟩
  have hT_sum : ∑ j ∈ T, (1 : ℚ) / (j : ℚ) ^ 2 = H2 r / ((p ^ (2 * k) : ℕ) : ℚ) := by
    rw [hT_eq, Finset.sum_image]
    · unfold H2
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show 2 * k = k + k by ring, pow_add, ← sq]
      push_cast
      ring
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) hab
  -- For every j ∈ R, j = p^(v_p(j)) * odd_p(j) with v_p(j) ≤ k - 1, so p^(k-1) * O is a multiple of j
  -- where O = (H2 r).den * ∏_{j ∈ R} (j / p^(j.factorization p)) is coprime to p!
  let O_R : ℕ := ∏ j ∈ R, (j / p ^ (j.factorization p))
  have hO_R_ndvd : ¬ p ∣ O_R := by
    intro hdvd
    obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    have hj_pos : 0 < j := by simp only [R, S, Finset.mem_filter, Finset.mem_Icc] at hj; omega
    exact Nat.not_dvd_ordCompl hp hj_pos.ne' hpj
  have hO_R_pos : 0 < O_R := Finset.prod_pos fun j hj => by
    have hj_pos : 0 < j := by simp only [R, S, Finset.mem_filter, Finset.mem_Icc] at hj; omega
    have hmul := Nat.mul_div_cancel' (Nat.ordProj_dvd j p)
    by_contra h0
    have : j / p ^ (j.factorization p) = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [this, mul_zero] at hmul; omega
  -- Also ¬ p ∣ (H2 r).den since r < p (so ∏_{t=1}^r t^2 is coprime to p and clears H2 r)!
  have hHr_den_ndvd : ¬ p ∣ (H2 r).den := by
    let P_r : ℕ := ∏ t ∈ Finset.Icc 1 r, t
    have hPr_ndvd : ¬ p ∣ P_r := by
      intro hdvd
      obtain ⟨t, ht, hpt⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      rw [Finset.mem_Icc] at ht
      have := Nat.le_of_dvd (by omega) hpt
      omega
    have hPr_pos : 0 < P_r := Finset.prod_pos fun t ht => by rw [Finset.mem_Icc] at ht; omega
    let M_r : ℕ := ∑ t ∈ Finset.Icc 1 r, (∏ j ∈ (Finset.Icc 1 r).erase t, j) ^ 2
    have hmul_r : H2 r * ((P_r ^ 2 : ℕ) : ℚ) = (M_r : ℚ) := by
      unfold H2
      rw [Finset.sum_mul, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_pos : 0 < t := by rw [Finset.mem_Icc] at ht; omega
      have hsplit : P_r = t * ∏ j ∈ (Finset.Icc 1 r).erase t, j :=
        (Finset.mul_prod_erase (Finset.Icc 1 r) id ht).symm
      have hD : ((P_r ^ 2 : ℕ) : ℚ) = (t : ℚ) ^ 2 * ((∏ j ∈ (Finset.Icc 1 r).erase t, j : ℕ) : ℚ) ^ 2 := by
        rw [hsplit, mul_pow]; push_cast; rfl
      rw [hD]
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
      field_simp [ht0]; push_cast; rfl
    have hZ := rat_mul_eq_iff (H2 r) ((P_r ^ 2 : ℕ) : ℤ) (M_r : ℤ)
      (Int.natCast_ne_zero.mpr (pow_ne_zero 2 hPr_pos.ne')) (by simpa using hmul_r)
    have hN : (H2 r).num.natAbs * P_r ^ 2 = M_r * (H2 r).den := by
      have := congrArg Int.natAbs hZ
      simpa [Int.natAbs_mul] using this
    intro hp_den
    have hdvd_lhs : p ∣ (H2 r).num.natAbs * P_r ^ 2 := by rw [hN]; exact dvd_mul_of_dvd_right hp_den M_r
    have hdvd_num : p ∣ (H2 r).num.natAbs :=
      (hp.dvd_mul.mp hdvd_lhs).resolve_right (fun h => hPr_ndvd (hp.dvd_of_dvd_pow h))
    have h1 := Nat.dvd_gcd hdvd_num hp_den
    rw [(H2 r).reduced] at h1
    exact hp.not_dvd_one h1
  -- Set O = (H2 r).den * O_R ^ 2 (coprime to p, > 0), and multiply H2 m by p^(2k) * O!
  let O : ℕ := (H2 r).den * O_R ^ 2
  have hO_pos : 0 < O := mul_pos (H2 r).den_pos (pow_pos hO_R_pos 2)
  have hO_ndvd : ¬ p ∣ O := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hHr_den_ndvd h1
    · exact hO_R_ndvd (hp.dvd_of_dvd_pow h2)
  -- Compute (∑_{j ∈ R} 1/j^2) * (p^(2k) * O) = p^2 * B for an integer B : ℕ!
  have hR_term : ∀ j ∈ R, ∃ c : ℕ,
      ((1 : ℚ) / (j : ℚ) ^ 2) * ((p ^ (2 * k) * O : ℕ) : ℚ) = ((p ^ 2 * c : ℕ) : ℚ) := by
    intro j hj
    have hj_mem : (1 ≤ j ∧ j ≤ m) ∧ ¬ p ^ k ∣ j := by
      simpa only [R, S, Finset.mem_filter, Finset.mem_Icc] using hj
    have hj_pos : 0 < j := by omega
    set e := j.factorization p
    set u := j / p ^ e
    have hje : p ^ e * u = j := Nat.mul_div_cancel' (Nat.ordProj_dvd j p)
    have he_lt : e < k := by
      by_contra hge
      push Not at hge
      exact hj_mem.2 (dvd_trans (pow_dvd_pow p hge) (Nat.ordProj_dvd j p))
    have hu_dvd_OR : u ∣ O_R := Finset.dvd_prod_of_mem _ hj
    obtain ⟨w, hw⟩ := hu_dvd_OR
    have hpow_split : 2 * k = 2 + (2 * e + 2 * (k - 1 - e)) := by omega
    refine ⟨p ^ (2 * (k - 1 - e)) * (H2 r).den * w ^ 2, ?_⟩
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
    have hmulN : p ^ (2 * k) * O = j ^ 2 * (p ^ 2 * (p ^ (2 * (k - 1 - e)) * (H2 r).den * w ^ 2)) := by
      dsimp only [O]
      rw [hw, ← hje, hpow_split]
      have : p ^ (2 + (2 * e + 2 * (k - 1 - e))) = p ^ 2 * (p ^ e) ^ 2 * p ^ (2 * (k - 1 - e)) := by
        rw [pow_add, pow_add, show 2 * e = e * 2 by ring, pow_mul]; ring
      rw [this]; ring
    have hmulQ : ((p ^ (2 * k) * O : ℕ) : ℚ) =
        (j : ℚ) ^ 2 * ((p ^ 2 * (p ^ (2 * (k - 1 - e)) * (H2 r).den * w ^ 2) : ℕ) : ℚ) := by
      exact_mod_cast hmulN
    rw [hmulQ]
    field_simp [hj0]
  -- Choose integer B such that (∑_{j ∈ R} 1/j^2) * (p^(2k) * O) = p^2 * B!
  choose cf hcf using hR_term
  let B : ℕ := ∑ j ∈ R.attach, cf j.1 j.2
  have hR_sum_eq : (∑ j ∈ R, (1 : ℚ) / (j : ℚ) ^ 2) * ((p ^ (2 * k) * O : ℕ) : ℚ) =
      ((p ^ 2 * B : ℕ) : ℚ) := by
    rw [Finset.sum_mul, ← Finset.sum_attach R]
    dsimp only [B]
    rw [Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ => hcf j hj
  -- Also (H2 r) ≥ 0, so (H2 r).num ≥ 0 and ((H2 r).num : ℚ) = ((a r : ℕ) : ℚ)!
  have hHr_nonneg : 0 ≤ H2 r := Finset.sum_nonneg fun t _ => by positivity
  have hHr_num_eq : ((H2 r).num : ℚ) = (a r : ℚ) := by
    unfold a
    have hZ : (H2 r).num = ((H2 r).num.natAbs : ℤ) :=
      (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hHr_nonneg)).symm
    rw [← Int.cast_natCast, ← hZ]
  have hT_mul : (H2 r / ((p ^ (2 * k) : ℕ) : ℚ)) * ((p ^ (2 * k) * O : ℕ) : ℚ) =
      ((a r * O_R ^ 2 : ℕ) : ℚ) := by
    set dr : ℕ := (H2 r).den
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hden0 : (dr : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H2 r).den_pos.ne'
    have hq : H2 r = (a r : ℚ) / (dr : ℚ) := by
      rw [← hHr_num_eq]; exact (Rat.num_div_den (H2 r)).symm
    have hO_eq : O = dr * O_R ^ 2 := rfl
    rw [hO_eq, hq]
    push_cast
    field_simp [hp0, hden0]
  -- Combine: H2 m * (p^(2k) * O) = M_full = a r * O_R^2 + p^2 * B!
  let M_full : ℕ := a r * O_R ^ 2 + p ^ 2 * B
  have hfull_eq : H2 m * ((p ^ (2 * k) * O : ℕ) : ℚ) = (M_full : ℚ) := by
    rw [hH2_split, add_mul, hT_sum, hT_mul, hR_sum_eq]
    dsimp only [M_full]; push_cast; rfl
  -- Show ¬ (p ^ (2 * k) ∣ M_full) because ¬ (p ^ 2 ∣ M_full) and 2 ≤ 2 * k!
  have hndvd_M : ¬ p ^ (2 * k) ∣ M_full := by
    intro hdvd
    have hp2_dvd : p ^ 2 ∣ M_full := dvd_trans (pow_dvd_pow p (by omega : 2 ≤ 2 * k)) hdvd
    have hp2_term : p ^ 2 ∣ a r * O_R ^ 2 := by
      have := (Nat.dvd_add_left (dvd_mul_right (p ^ 2) B)).mp hp2_dvd
      exact this
    have hcop : Nat.Coprime (p ^ 2) (O_R ^ 2) := (hp.coprime_iff_not_dvd.mpr hO_R_ndvd).pow 2 2
    exact hnr (hcop.dvd_of_dvd_mul_right hp2_term)
  exact prime_not_dvd_rat_num_of_val hp (by omega : 1 ≤ 2 * k) hO_pos.ne' hndvd_M hfull_eq

/-! ### Part 4: Exact Base Values & Infinite Solved Families of OEIS A007406 -/

theorem a_1 : a 1 = 1 := by
  unfold a H2
  have h : Finset.Icc 1 1 = {1} := rfl
  rw [h, Finset.sum_singleton]
  norm_num

theorem a_2 : a 2 = 5 := by
  unfold a H2
  have h : Finset.Icc 1 2 = {1, 2} := rfl
  rw [h, Finset.sum_pair (by decide)]
  norm_num

theorem a_5 : a 5 = 5269 := by
  unfold a H2
  have h : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := rfl
  rw [h]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- **Theorem 2: Every Wolstenholme Number `a m` (`m ≥ 1`) is ODD (`¬ 2 ∣ a m`):** -/
theorem two_not_dvd_a {m : ℕ} (hm : 1 ≤ m) : ¬ 2 ∣ a m := by
  by_cases hm1 : m = 1
  · subst hm1; rw [a_1]; decide
  · set k := Nat.log 2 m
    have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ m)
    have hlo : 1 * 2 ^ k ≤ m := by rw [one_mul]; exact Nat.pow_log_le_self 2 (by omega)
    have hhi : m < (1 + 1) * 2 ^ k := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
      rw [pow_succ'] at this
      exact this
    exact not_dvd_a_of_top_block_not_dvd_sq Nat.prime_two hk (le_refl 1) (by decide) hlo hhi
      (by rw [a_1]; decide)

/-- **Theorem 3: No Wolstenholme Number `a m` (`m ≥ 1`) is Divisible by `3` (`¬ 3 ∣ a m`):** -/
theorem three_not_dvd_a {m : ℕ} (hm : 1 ≤ m) : ¬ 3 ∣ a m := by
  by_cases hm3 : m < 3
  · interval_cases m
    · rw [a_1]; decide
    · rw [a_2]; decide
  · set k := Nat.log 3 m
    have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega : 3 ^ 1 ≤ m)
    have hpk_le : 3 ^ k ≤ m := Nat.pow_log_le_self 3 (by omega)
    have hlt_succ : m < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
    by_cases hmid : m < 2 * 3 ^ k
    · exact not_dvd_a_of_top_block_not_dvd_sq Nat.prime_three hk (le_refl 1) (by decide)
        (by linarith) hmid (by rw [a_1]; decide)
    · exact not_dvd_a_of_top_block_not_dvd_sq Nat.prime_three hk (by decide : 1 ≤ 2) (by decide)
        (by omega) (by rw [pow_succ'] at hlt_succ; linarith) (by rw [a_2]; decide)

/-- Helper: if `∀ p.Prime, p ∣ n → ¬ p ∣ b`, then `Nat.gcd n b = 1`. -/
private lemma gcd_eq_one_of_forall_prime_not_dvd {n b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ∣ b) : Nat.gcd n b = 1 := by
  by_contra hne
  set p := (Nat.gcd n b).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  exact h p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left n b))
    (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right n b))

/-- **Theorem 4: All `3`-Smooth Composites `n = 2 ^ b * 3 ^ c > 3` Satisfy OEIS A007406:** -/
theorem conjecture_of_three_smooth (b c : ℕ) (hgt : 3 < 2 ^ b * 3 ^ c) :
    Nat.gcd (2 ^ b * 3 ^ c) (a (2 ^ b * 3 ^ c - 1)) = a89026 (2 ^ b * 3 ^ c) := by
  have hnotp : ¬ (2 ^ b * 3 ^ c).Prime := by
    intro hp
    have hb_or_c : b ≥ 2 ∨ c ≥ 2 ∨ (b ≥ 1 ∧ c ≥ 1) := by
      by_contra h
      push Not at h
      have hb1 : b ≤ 1 := by omega
      have hc1 : c ≤ 1 := by omega
      interval_cases b <;> interval_cases c <;> omega
    rcases hb_or_c with hb2 | hc2 | ⟨hb1, hc1⟩
    · have h2 : 2 ∣ 2 ^ b * 3 ^ c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
      omega
    · have h3 : 3 ∣ 2 ^ b * 3 ^ c := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
      omega
    · have h2 : 2 ∣ 2 ^ b * 3 ^ c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
      omega
  simp only [a89026, if_neg hnotp]
  refine gcd_eq_one_of_forall_prime_not_dvd fun q hq hqdvd => ?_
  rcases hq.dvd_mul.mp hqdvd with hq2 | hq3
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2)
    subst hqeq; exact two_not_dvd_a (by omega)
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hq3)
    subst hqeq; exact three_not_dvd_a (by omega)

/-- **Theorem 5: All `n = 2 * p ^ k > 3` (`p` prime, `k ≥ 1`) Satisfy OEIS A007406:** -/
theorem conjecture_of_two_mul_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hgt : 3 < 2 * p ^ k) :
    Nat.gcd (2 * p ^ k) (a (2 * p ^ k - 1)) = a89026 (2 * p ^ k) := by
  have hnotp : ¬ (2 * p ^ k).Prime := by
    intro hprime
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp (dvd_mul_right 2 _)
    omega
  simp only [a89026, if_neg hnotp]
  refine gcd_eq_one_of_forall_prime_not_dvd fun q hq hqdvd => ?_
  rcases hq.dvd_mul.mp hqdvd with hq2 | hqp
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
    subst hqeq; exact two_not_dvd_a (by omega)
  · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    subst q
    by_cases hp2 : p = 2
    · subst p; exact two_not_dvd_a (by omega)
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      exact not_dvd_a_of_top_block_not_dvd_sq hp hk (le_refl 1) (by omega)
        (by omega) (by omega) (by rw [a_1]; intro h; have := Nat.le_of_dvd (by decide) h; nlinarith)

/-- **Theorem 6: All `n = 3 * p ^ k > 3` (`p` prime, `k ≥ 1`) Satisfy OEIS A007406:** -/
theorem conjecture_of_three_mul_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hgt : 3 < 3 * p ^ k) :
    Nat.gcd (3 * p ^ k) (a (3 * p ^ k - 1)) = a89026 (3 * p ^ k) := by
  have hnotp : ¬ (3 * p ^ k).Prime := by
    intro hprime
    have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp (dvd_mul_right 3 _)
    omega
  simp only [a89026, if_neg hnotp]
  refine gcd_eq_one_of_forall_prime_not_dvd fun q hq hqdvd => ?_
  rcases hq.dvd_mul.mp hqdvd with hq3 | hqp
  · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
    subst hqeq; exact three_not_dvd_a (by omega)
  · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    subst q
    by_cases hp3 : p ≤ 3
    · have := hp.two_le
      interval_cases p
      · exact two_not_dvd_a (by omega)
      · exact three_not_dvd_a (by omega)
    · have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      exact not_dvd_a_of_top_block_not_dvd_sq hp hk (by decide : 1 ≤ 2) (by omega)
        (by omega) (by omega)
        (by rw [a_2]; intro h; have := Nat.le_of_dvd (by decide) h; nlinarith)

/-- **Theorem 7: All `n = 6 * p ^ k` (`p ≥ 7` prime, `k ≥ 1`) Satisfy OEIS A007406:**
Uses `a 5 = 5269 = 11 * 479`, which is squarefree (`∀ p ≥ 7, ¬ p^2 ∣ 5269`)! -/
theorem conjecture_of_six_mul_prime_pow {p k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hk : 1 ≤ k) :
    Nat.gcd (6 * p ^ k) (a (6 * p ^ k - 1)) = a89026 (6 * p ^ k) := by
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hgt : 3 < 6 * p ^ k := by omega
  have hnotp : ¬ (6 * p ^ k).Prime := by
    intro hprime
    have h2 : 2 ∣ 6 * p ^ k := dvd_mul_of_dvd_left (by decide : 2 ∣ 6) _
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h2
    omega
  simp only [a89026, if_neg hnotp]
  refine gcd_eq_one_of_forall_prime_not_dvd fun q hq hqdvd => ?_
  rcases hq.dvd_mul.mp hqdvd with hq6 | hqp
  · have hle : q ≤ 6 := Nat.le_of_dvd (by decide) hq6
    have := hq.two_le
    interval_cases q
    · exact two_not_dvd_a (by omega)
    · exact three_not_dvd_a (by omega)
    · norm_num at hq
    · omega
    · norm_num at hq
  · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    subst q
    refine not_dvd_a_of_top_block_not_dvd_sq hp hk (by decide : 1 ≤ 5) (by omega)
      (by omega) (by omega) ?_
    rw [a_5]
    intro hdvd
    have h11 : Nat.Prime 11 := by norm_num
    have h479 : Nat.Prime 479 := by norm_num
    have hfact : 5269 = 11 * 479 := by norm_num
    rw [hfact] at hdvd
    have hp_dvd : p ∣ 11 * 479 := dvd_trans (dvd_pow_self p two_ne_zero) hdvd
    rcases hp.dvd_mul.mp hp_dvd with h1 | h2
    · have hp11 : p = 11 := (Nat.prime_dvd_prime_iff_eq hp h11).mp h1
      subst hp11; norm_num at hdvd
    · have hp479 : p = 479 := (Nat.prime_dvd_prime_iff_eq hp h479).mp h2
      subst hp479; norm_num at hdvd

#print axioms prime_dvd_a_pred
#print axioms conjecture_of_prime
#print axioms not_dvd_a_of_top_block_not_dvd_sq
#print axioms two_not_dvd_a
#print axioms three_not_dvd_a
#print axioms conjecture_of_three_smooth
#print axioms conjecture_of_two_mul_prime_pow
#print axioms conjecture_of_three_mul_prime_pow
#print axioms conjecture_of_six_mul_prime_pow

end Discoveries2026.OeisA7406WolstenholmeGcd
