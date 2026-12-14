/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tier 1 Certified Proof of Bang's Theorem (Base 2) & All Known Infinite Families of Erdős Problem 479 (`GPO-11`)

Verbatim target conjecture from `FormalConjectures/ErdosProblems/479.lean`:
- `erdos_479`: `∀ k : ℤ, k ≠ 1 → { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite`
- `erdos_479.variants.neg_two_pow`: `∀ i ≥ 1, { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ i) [ZMOD (n : ℤ)] }.Infinite`

## Main Certified Theorems (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **`bang_theorem_base_two` (Self-Contained Proof of Bang's 1886 Theorem for Base 2):**
   For EVERY `m ≥ 2` with `m ≠ 6`, there exists a prime `p` such that
   `orderOf (2 : ZMod p) = m` (proved from scratch via cyclotomic polynomials `Φ_m(2)`,
   `Φ_{dp}(X) ∣ ∑_{j=0}^{p-1} X^{dj}`, mod-`p^2` non-divisibility `p^2 ∤ Φ_m(2)`,
   and the exact inequality `X^p - 1 > p * (X + 1)`).
2. **`erdos_479_one_unique`:**
   Explains the exact exclusion `k ≠ 1`: for `n > 0`, `(2 : ℤ) ^ n ≡ 1 [ZMOD n] ↔ n = 1`.
3. **`erdos_479_zero` (`k = 0`):**
   `{ n : ℕ | (2 : ℤ) ^ n ≡ 0 [ZMOD (n : ℤ)] }.Infinite` (via `n = 2^m`).
4. **`erdos_479_neg_one` (`k = -1`):**
   `{ n : ℕ | (2 : ℤ) ^ n ≡ -1 [ZMOD (n : ℤ)] }.Infinite` (via `n = 3^m` and mod-3 LTE lifting).
5. **`erdos_479_two_pow` (`k = 2^i`, `∀ i ≥ 1`):**
   `∀ i ≥ 1, { n : ℕ | (2 : ℤ) ^ n ≡ 2 ^ i [ZMOD (n : ℤ)] }.Infinite`
   (for `i = 1` via all odd primes by Fermat's Little Theorem; for `i ≥ 2` via Bang's theorem
   lifting `n ↦ n * p` with `orderOf (2 : ZMod p) = n - i`).
6. **`erdos_479_neg_two_pow` (`k = -2^i`, `∀ i ≥ 1`, verbatim `erdos_479.variants.neg_two_pow`):**
   `∀ i ≥ 1, { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ i) [ZMOD (n : ℤ)] }.Infinite`
   (via Bang's theorem lifting `n ↦ n * p` with `orderOf (2 : ZMod p) = 2 * (n - i)`).

NOTE (Epistemic Scope — `MATH-INV-01`):
The general conjecture `erdos_479` for arbitrary fixed `k ∉ {0, -1} ∪ {±2^i | i ≥ 1}` (such as
`k = 3`) remains a genuinely open problem in number theory. This module certifies Bang's theorem
and ALL four classical/2025 solved infinite families (`k = 0`, `k = -1`, `k = 2^i`, `k = -2^i`),
as well as the exact `k = 1` obstruction.
-/

open Polynomial

namespace Discoveries2026.Erdos479BangLiftingFamilies

/-! ### Part 1: Self-Contained Proof of Bang's Theorem for Base 2 -/

/-- Exact congruence `(1 + p * t)^j ≡ 1 + j * p * t [ZMOD p^2]`. -/
private lemma one_add_mul_pow_modEq_sq (p t : ℤ) :
    ∀ j : ℕ, (1 + p * t) ^ j ≡ 1 + (j : ℤ) * p * t [ZMOD p ^ 2]
  | 0 => by simp [Int.ModEq.refl]
  | j + 1 => by
    have ih := one_add_mul_pow_modEq_sq p t j
    rw [Int.modEq_iff_dvd] at ih ⊢
    obtain ⟨q, hq⟩ := ih
    have hstep : (1 + p * t) ^ j = 1 + (j : ℤ) * p * t - p ^ 2 * q := by linarith
    refine ⟨q * (1 + p * t) - (j : ℤ) * t ^ 2, ?_⟩
    rw [pow_succ, hstep]
    push_cast
    ring

/-- For any odd prime `p` and any `A : ℤ` with `(p : ℤ) ∣ A - 1`, we have
`∑_{j=0}^{p-1} A^j ≡ p [ZMOD p^2]`, and hence `¬ (p : ℤ) ^ 2 ∣ ∑_{j=0}^{p-1} A^j`. -/
private lemma geom_sum_not_dvd_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {A : ℤ}
    (hA : (p : ℤ) ∣ A - 1) :
    ¬ ((p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range p, A ^ j) := by
  obtain ⟨t, ht⟩ := hA
  have hAeq : A = 1 + (p : ℤ) * t := by linarith
  have hsum_mod : (∑ j ∈ Finset.range p, A ^ j) ≡
      ∑ j ∈ Finset.range p, (1 + (j : ℤ) * (p : ℤ) * t) [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [hAeq]
    exact Int.modEq_iff_dvd.mp (one_add_mul_pow_modEq_sq (p : ℤ) t j)
  have hsum_val : (∑ j ∈ Finset.range p, (1 + (j : ℤ) * (p : ℤ) * t)) =
      (p : ℤ) + (p : ℤ) * t * ((p * (p - 1) / 2 : ℕ) : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    have hpull : (∑ j ∈ Finset.range p, (j : ℤ) * (p : ℤ) * t) =
        (p : ℤ) * t * ∑ j ∈ Finset.range p, (j : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, ← Nat.cast_sum, Finset.sum_range_id]
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  have htri : p * (p - 1) / 2 = p * k := by
    rw [show p - 1 = 2 * k by omega, show p * (2 * k) = 2 * (p * k) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hmod_p : (∑ j ∈ Finset.range p, A ^ j) ≡ (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    refine hsum_mod.trans ?_
    rw [hsum_val, htri, Int.modEq_iff_dvd]
    refine ⟨-(t * (k : ℤ)), ?_⟩
    push_cast; ring
  intro hdvd
  have hp2_dvd_p : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
    have hdiff : (p : ℤ) ^ 2 ∣ (p : ℤ) - ∑ j ∈ Finset.range p, A ^ j :=
      Int.modEq_iff_dvd.mp hmod_p
    have : (p : ℤ) = ((p : ℤ) - ∑ j ∈ Finset.range p, A ^ j) + ∑ j ∈ Finset.range p, A ^ j := by ring
    conv_rhs => rw [this]
    exact dvd_add hdiff hdvd
  have hp2_dvd_pN : p ^ 2 ∣ p := by
    have h := Int.natAbs_dvd_natAbs.mpr hp2_dvd_p
    simpa [Int.natAbs_pow] using h
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp2_dvd_pN
  have h2le : 2 ≤ p := hp.two_le
  nlinarith

/-- Polynomial divisibility `cyclotomic (d * p) ℤ ∣ ∑ j ∈ range p, (X ^ d) ^ j` for `0 < d` and
prime `p`. -/
private lemma cyclotomic_mul_prime_dvd_geom_sum {d p : ℕ} (hd : 0 < d) (hp : p.Prime) :
    cyclotomic (d * p) ℤ ∣ ∑ j ∈ Finset.range p, (Polynomial.X ^ d : ℤ[X]) ^ j := by
  have hne : (Polynomial.X ^ d - 1 : ℤ[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval 0) h0
    simp [zero_pow hd.ne'] at h1
  have hdvd_full : (Polynomial.X ^ d - 1 : ℤ[X]) * cyclotomic (d * p) ℤ ∣
      Polynomial.X ^ (d * p) - 1 := by
    have hdp : 0 < d * p := mul_pos hd hp.pos
    rw [← prod_cyclotomic_eq_X_pow_sub_one hd ℤ, ← prod_cyclotomic_eq_X_pow_sub_one hdp ℤ]
    have hsub : d.divisors ⊆ (d * p).divisors :=
      Nat.divisors_subset_of_dvd hdp.ne' (dvd_mul_right d p)
    have hnotmem : d * p ∉ d.divisors := by
      rw [Nat.mem_divisors]
      intro ⟨hdvd, _⟩
      have hle : d * p ≤ d := Nat.le_of_dvd hd hdvd
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hsub' : insert (d * p) d.divisors ⊆ (d * p).divisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxd
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hdp.ne'⟩
      · exact hsub hxd
    have hins : ∏ i ∈ insert (d * p) d.divisors, cyclotomic i ℤ =
        cyclotomic (d * p) ℤ * ∏ i ∈ d.divisors, cyclotomic i ℤ := Finset.prod_insert hnotmem
    rw [mul_comm, ← hins]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub'
  have hgeom : (Polynomial.X ^ (d * p) - 1 : ℤ[X]) =
      (Polynomial.X ^ d - 1 : ℤ[X]) * ∑ j ∈ Finset.range p, (Polynomial.X ^ d : ℤ[X]) ^ j := by
    rw [pow_mul, mul_comm, geom_sum_mul]
  rw [hgeom] at hdvd_full
  exact (mul_dvd_mul_iff_left hne).mp hdvd_full

/-- Iterated `cyclotomic_expand_eq_cyclotomic`: for `a ≥ 1`, `p` prime, `¬ p ∣ d`,
`(cyclotomic (d * p ^ a) ℤ).eval x = (cyclotomic (d * p) ℤ).eval (x ^ (p ^ (a - 1)))`. -/
private lemma eval_cyclotomic_mul_prime_pow {d p : ℕ} (hp : p.Prime) (x : ℤ) :
    ∀ a : ℕ, 1 ≤ a →
      (cyclotomic (d * p ^ a) ℤ).eval x =
        (cyclotomic (d * p) ℤ).eval (x ^ (p ^ (a - 1)))
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | a + 2, _ => by
    have hdiv : p ∣ d * p ^ (a + 1) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) d
    have hexp : expand ℤ p (cyclotomic (d * p ^ (a + 1)) ℤ) = cyclotomic (d * p ^ (a + 2)) ℤ := by
      rw [cyclotomic_expand_eq_cyclotomic hp hdiv ℤ, mul_assoc, ← pow_succ]
    rw [← hexp, expand_eval, eval_cyclotomic_mul_prime_pow hp (x ^ p) (a + 1) (by omega),
      ← pow_mul, show p * p ^ (a + 1 - 1) = p ^ (a + 2 - 1) by
        rw [show a + 1 - 1 = a by omega, show a + 2 - 1 = a + 1 by omega, pow_succ']]

/-- Key real inequality for Bang's theorem: for every `X ≥ 2` and `p ≥ 5`,
`p * (X + 1) < X ^ p - 1`. -/
private lemma bang_ineq_ge_five {X : ℝ} (hX : 2 ≤ X) :
    ∀ p : ℕ, 5 ≤ p → (p : ℝ) * (X + 1) < X ^ p - 1 := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base =>
    have hpoly : X ^ 5 - 1 - 5 * (X + 1) =
        (X - 2) * (X ^ 4 + 2 * X ^ 3 + 4 * X ^ 2 + 8 * X + 11) + 16 := by ring
    have hfac : 0 ≤ (X - 2) * (X ^ 4 + 2 * X ^ 3 + 4 * X ^ 2 + 8 * X + 11) := by
      apply mul_nonneg (by linarith)
      have hX0 : 0 ≤ X := by linarith
      positivity
    push_cast
    linarith
  | succ k hk ih =>
    have h1 : (k : ℝ) * (X + 1) < X ^ k - 1 := ih
    have h2 : X ^ (k + 1) - 1 = X * (X ^ k - 1) + (X - 1) := by rw [pow_succ']; ring
    have hstep : X * ((k : ℝ) * (X + 1)) < X * (X ^ k - 1) :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    have hstep2 : 2 * ((k : ℝ) * (X + 1)) ≤ X * ((k : ℝ) * (X + 1)) :=
      mul_le_mul_of_nonneg_right hX (by positivity)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hstep3 : ((k : ℝ) + 1) * (X + 1) ≤ 2 * ((k : ℝ) * (X + 1)) := by nlinarith
    push_cast
    linarith

/-- **Bang's Theorem for Base 2 (1886) — Self-Contained Certified Proof:**
For EVERY integer `m ≥ 2` with `m ≠ 6`, there exists a prime `p` such that `2` has exact
multiplicative order `m` modulo `p` (i.e. `orderOf (2 : ZMod p) = m`). -/
theorem bang_theorem_base_two (m : ℕ) (hm2 : 2 ≤ m) (hm6 : m ≠ 6) :
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m := by
  -- Small cases m ∈ {2, 3, 4, 5}: concrete primes 3, 7, 5, 31!
  by_cases hm7 : m < 7
  · have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · refine ⟨3, by norm_num, ?_⟩
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
      intro q hq hq2
      have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
      subst this; decide
    · refine ⟨7, by norm_num, ?_⟩
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
      intro q hq hq3
      have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
      subst this; decide
    · refine ⟨5, by norm_num, ?_⟩
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
      intro q hq hq4
      have : q = 2 := by
        have := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hq4)
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
      subst this; decide
    · refine ⟨31, by norm_num, ?_⟩
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
      intro q hq hq5
      have : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq5
      subst this; decide
  -- Main case: m ≥ 7!
  push Not at hm7
  by_contra hno
  push Not at hno
  -- Φ_m(2) > 1 in ℤ!
  have hΦ_pos : 0 < (cyclotomic m ℤ).eval 2 := cyclotomic_pos' m (by norm_num)
  have hΦ_gt1 : 1 < ((cyclotomic m ℤ).eval 2).natAbs := by
    have hlt := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := m) (q := 2) (by omega) (by decide)
    simpa using hlt
  -- Key lemma: EVERY prime p dividing Φ_m(2) satisfies p ∣ m, p ≠ 2, and m = p^a * d with d ∣ p - 1, d < p, p^2 ∤ Φ_m(2)!
  have hprime_prop : ∀ p : ℕ, p.Prime → p ∣ ((cyclotomic m ℤ).eval 2).natAbs →
      p ∣ m ∧ p ≠ 2 ∧ m / p ^ (m.factorization p) < p ∧
      ¬ (p ^ 2 ∣ ((cyclotomic m ℤ).eval 2).natAbs) := by
    intro p hp hpdvd
    have : Fact p.Prime := ⟨hp⟩
    -- (2 : ZMod p) is a root of cyclotomic m (ZMod p)!
    have hroot : (cyclotomic m (ZMod p)).IsRoot (2 : ZMod p) := by
      rw [IsRoot.def, ← map_cyclotomic_int m (ZMod p)]
      have hev := eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic m ℤ) 2
      simp only [Int.coe_castRingHom, Int.cast_ofNat] at hev
      rw [hev]
      have hZdvd : (p : ℤ) ∣ (cyclotomic m ℤ).eval 2 := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact hpdvd
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hZdvd
    let a := m.factorization p
    let d := m / p ^ a
    have hm_ne : m ≠ 0 := by omega
    have hmd : p ^ a * d = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    have hndvd_d : ¬ p ∣ d := Nat.not_dvd_ordCompl hp hm_ne
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      rw [hd0, mul_zero] at hmd; omega
    have : NeZero (d : ZMod p) := ⟨(ZMod.natCast_eq_zero_iff d p).not.mpr hndvd_d⟩
    rw [← hmd] at hroot
    have hprim : IsPrimitiveRoot (2 : ZMod p) d :=
      (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (m := d) (k := a) (p := p)).mp hroot
    have hord : orderOf (2 : ZMod p) = d := hprim.eq_orderOf.symm
    have h2ne0 : (2 : ZMod p) ≠ 0 := hprim.ne_zero hd_pos.ne'
    have hp2 : p ≠ 2 := by
      intro h; subst h
      have h20 : (2 : ZMod 2) = 0 := rfl
      exact h2ne0 h20
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      rw [ha0, pow_zero, one_mul] at hmd
      exact hno p hp (hord.trans hmd)
    have hpm : p ∣ m := by
      rw [← hmd]
      exact dvd_mul_of_dvd_left (dvd_pow_self p ha_pos.ne') d
    -- d = orderOf (2 : ZMod p) divides p - 1, so d < p!
    have hd_dvd_pred : d ∣ p - 1 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne0)
    have hd_lt_p : d < p := by
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd_dvd_pred
      omega
    -- Show ¬ (p^2 ∣ Φ_m(2)) via Φ_{d * p}(X) ∣ ∑_{j=0}^{p-1} (X^d)^j where X = 2^(p^(a-1))!
    have hnot_sq : ¬ (p ^ 2 ∣ ((cyclotomic m ℤ).eval 2).natAbs) := by
      intro hsq
      have hsqZ : (p : ℤ) ^ 2 ∣ (cyclotomic m ℤ).eval 2 := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]; exact hsq
      have hmeq : m = d * p ^ a := by rw [← hmd, mul_comm]
      rw [hmeq, eval_cyclotomic_mul_prime_pow hp 2 a ha_pos] at hsqZ
      set B : ℤ := 2 ^ (p ^ (a - 1))
      have hdvd_poly := cyclotomic_mul_prime_dvd_geom_sum hd_pos hp
      obtain ⟨Q, hQ⟩ := hdvd_poly
      have hdiv_geom : (cyclotomic (d * p) ℤ).eval B ∣ ∑ j ∈ Finset.range p, (B ^ d) ^ j := by
        refine ⟨Q.eval B, ?_⟩
        have hev := congrArg (Polynomial.eval B) hQ
        simpa [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_mul] using hev
      have hA_dvd : (p : ℤ) ∣ B ^ d - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h2d : (2 : ZMod p) ^ d = 1 := hprim.pow_eq_one
        have hBd : ((B ^ d : ℤ) : ZMod p) = 1 := by
          dsimp only [B]
          push_cast
          rw [← pow_mul, mul_comm (p ^ (a - 1)) d, pow_mul, h2d, one_pow]
        simp [hBd]
      exact geom_sum_not_dvd_sq hp hp2 hA_dvd (dvd_trans hsqZ hdiv_geom)
    exact ⟨hpm, hp2, hd_lt_p, hnot_sq⟩
  -- Pick a prime factor p of Φ_m(2); show it is the UNIQUE prime factor of Φ_m(2)!
  set N := ((cyclotomic m ℤ).eval 2).natAbs
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ N := Nat.minFac_dvd N
  obtain ⟨hpm, hp2, hd_lt_p, hnot_sq⟩ := hprime_prop p hp hpdvd
  -- Any prime q ∣ N must equal p (since q ∣ m = p^a * d and d < p, while symmetrically d_q < q!)
  have huniq : ∀ q : ℕ, q.Prime → q ∣ N → q = p := by
    intro q hq hqdvd
    obtain ⟨hqm, _, hdq_lt_q, _⟩ := hprime_prop q hq hqdvd
    by_contra hne
    have hqd : q ∣ m / p ^ (m.factorization p) := by
      have hcop : Nat.Coprime q (p ^ (m.factorization p)) :=
        (hq.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))).pow_right _
      have hmul : p ^ (m.factorization p) * (m / p ^ (m.factorization p)) = m :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      rw [← hmul] at hqm
      exact hcop.dvd_of_dvd_mul_left hqm
    have hpdq : p ∣ m / q ^ (m.factorization q) := by
      have hcop : Nat.Coprime p (q ^ (m.factorization q)) :=
        (hp.coprime_iff_not_dvd.mpr (fun h => Ne.symm hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).pow_right _
      have hmul : q ^ (m.factorization q) * (m / q ^ (m.factorization q)) = m :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m q)
      rw [← hmul] at hpm
      exact hcop.dvd_of_dvd_mul_left hpm
    have hdp_pos : 0 < m / p ^ (m.factorization p) := by
      have hmul : p ^ (m.factorization p) * (m / p ^ (m.factorization p)) = m :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      by_contra h0
      have : m / p ^ (m.factorization p) = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      rw [this, mul_zero] at hmul; omega
    have hdq_pos : 0 < m / q ^ (m.factorization q) := by
      have hmul : q ^ (m.factorization q) * (m / q ^ (m.factorization q)) = m :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m q)
      by_contra h0
      have : m / q ^ (m.factorization q) = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      rw [this, mul_zero] at hmul; omega
    have hq_le : q ≤ m / p ^ (m.factorization p) := Nat.le_of_dvd hdp_pos hqd
    have hp_le : p ≤ m / q ^ (m.factorization q) := Nat.le_of_dvd hdq_pos hpdq
    omega
  -- Therefore N = p (since p ∣ N, p^2 ∤ N, and no other prime divides N)!
  have hNp : N = p := by
    obtain ⟨r, hr⟩ := hpdvd
    have hr1 : r = 1 := by
      by_contra hrne
      have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; omega
      set q := r.minFac
      have hq : q.Prime := Nat.minFac_prime hrne
      have hqr : q ∣ r := Nat.minFac_dvd r
      have hqN : q ∣ N := dvd_trans hqr (hr ▸ dvd_mul_left r p)
      have hqp : q = p := huniq q hq hqN
      rw [hqp] at hqr
      obtain ⟨s, hs⟩ := hqr
      apply hnot_sq
      exact ⟨s, by rw [hr, hs]; ring⟩
    rw [hr, hr1, mul_one]
  -- Hence (cyclotomic m ℤ).eval 2 = (p : ℤ)!
  have hΦ_eq_p : (cyclotomic m ℤ).eval 2 = (p : ℤ) := by
    have h := Int.natAbs_of_nonneg hΦ_pos.le
    omega
  -- Now compare Φ_d(X^p) = p * Φ_d(X) where X = 2^(p^(a-1))!
  set a := m.factorization p
  set d := m / p ^ a
  have hmd : m = d * p ^ a := by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpm
  have hndvd_d : ¬ p ∣ d := Nat.not_dvd_ordCompl hp (by omega)
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [this, zero_mul] at hmd; omega
  set Xn : ℕ := 2 ^ (p ^ (a - 1))
  have hXn_ge2 : 2 ≤ Xn := by
    have hpow_pos : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ hp.pos
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hpow_pos)
  have hX_ge2 : (2 : ℝ) ≤ (Xn : ℝ) := by exact_mod_cast hXn_ge2
  have hX_gt1 : (1 : ℝ) < (Xn : ℝ) := by linarith
  have hXp_gt1 : (1 : ℝ) < (Xn : ℝ) ^ p := one_lt_pow₀ hX_gt1 hp.ne_zero
  -- Exact identity in ℝ: (cyclotomic d ℝ).eval (X^p) = p * (cyclotomic d ℝ).eval X!
  have hΦ_rel_Z : (cyclotomic d ℤ).eval ((Xn : ℤ) ^ p) = (p : ℤ) * (cyclotomic d ℤ).eval (Xn : ℤ) := by
    have hexp := congrArg (Polynomial.eval (Xn : ℤ)) (cyclotomic_expand_eq_cyclotomic_mul hp hndvd_d ℤ)
    rw [expand_eval, eval_mul] at hexp
    have hm_eval : (cyclotomic (d * p) ℤ).eval (Xn : ℤ) = (p : ℤ) := by
      have h1 := eval_cyclotomic_mul_prime_pow (d := d) hp 2 a ha_pos
      rw [← hmd, hΦ_eq_p] at h1
      simpa [Xn] using h1.symm
    rw [hm_eval] at hexp
    exact hexp
  have hΦ_rel_R : (cyclotomic d ℝ).eval ((Xn : ℝ) ^ p) = (p : ℝ) * (cyclotomic d ℝ).eval (Xn : ℝ) := by
    have hcast := congrArg (Int.cast : ℤ → ℝ) hΦ_rel_Z
    have hmap : ∀ y : ℤ, (((cyclotomic d ℤ).eval y : ℤ) : ℝ) = (cyclotomic d ℝ).eval (y : ℝ) := fun y => by
      have h := Polynomial.eval_map (Int.castRingHom ℝ) (p := cyclotomic d ℤ) (x := (y : ℝ))
      rw [map_cyclotomic_int d ℝ] at h
      rw [h, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hmap, Int.cast_mul, Int.cast_natCast, hmap] at hcast
    push_cast at hcast
    exact hcast
  -- Bounds in ℝ: (X^p - 1)^φ(d) ≤ p * (X + 1)^φ(d) ≤ (p * (X + 1))^φ(d) ⇒ X^p - 1 ≤ p * (X + 1)!
  have hlo : ((Xn : ℝ) ^ p - 1) ^ d.totient ≤ (cyclotomic d ℝ).eval ((Xn : ℝ) ^ p) :=
    sub_one_pow_totient_le_cyclotomic_eval hXp_gt1 d
  have hhi : (cyclotomic d ℝ).eval (Xn : ℝ) ≤ ((Xn : ℝ) + 1) ^ d.totient :=
    cyclotomic_eval_le_add_one_pow_totient hX_gt1 d
  have htot_pos : 1 ≤ d.totient := Nat.totient_pos.mpr hd_pos
  have hp_le_pow : (p : ℝ) ≤ (p : ℝ) ^ d.totient := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ d.totient := pow_le_pow_right₀ hp1 htot_pos
  have hpow_le : ((Xn : ℝ) ^ p - 1) ^ d.totient ≤ ((p : ℝ) * ((Xn : ℝ) + 1)) ^ d.totient := by
    rw [mul_pow]
    calc ((Xn : ℝ) ^ p - 1) ^ d.totient
        ≤ (p : ℝ) * (cyclotomic d ℝ).eval (Xn : ℝ) := by linarith [hlo, hΦ_rel_R]
      _ ≤ (p : ℝ) * ((Xn : ℝ) + 1) ^ d.totient :=
          mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg p)
      _ ≤ (p : ℝ) ^ d.totient * ((Xn : ℝ) + 1) ^ d.totient :=
          mul_le_mul_of_nonneg_right hp_le_pow (by positivity)
  have hmain_le : (Xn : ℝ) ^ p - 1 ≤ (p : ℝ) * ((Xn : ℝ) + 1) := by
    by_contra hgt
    push Not at hgt
    have htot_ne : d.totient ≠ 0 := by omega
    have hstrict := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ (p : ℝ) * ((Xn : ℝ) + 1)) htot_ne
    linarith
  -- Contradiction in ALL cases (p ≥ 5 vs p = 3, a ≥ 2 vs p = 3, a = 1)!
  by_cases hp5 : 5 ≤ p
  · exact not_lt.mpr hmain_le (bang_ineq_ge_five hX_ge2 p hp5)
  · have hp3 : p = 3 := by
      have := hp.two_le
      have h4 : ¬ Nat.Prime 4 := by norm_num
      have hp4 : p ≠ 4 := fun h => h4 (h ▸ hp)
      omega
    by_cases ha2 : 2 ≤ a
    · have hX8 : (8 : ℝ) ≤ (Xn : ℝ) := by
        have h1 : 3 ≤ 3 ^ (a - 1) := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 8 ≤ Xn := by
          dsimp only [Xn]
          rw [hp3]
          exact le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) h1)
        exact_mod_cast h2
      rw [hp3] at hmain_le
      have : (Xn : ℝ) ^ 3 - 1 - 3 * ((Xn : ℝ) + 1) =
          ((Xn : ℝ) - 8) * ((Xn : ℝ) ^ 2 + 8 * (Xn : ℝ) + 61) + 484 := by ring
      have hpos : 0 ≤ ((Xn : ℝ) - 8) * ((Xn : ℝ) ^ 2 + 8 * (Xn : ℝ) + 61) := by
        apply mul_nonneg (by linarith); positivity
      push_cast at hmain_le
      linarith
    · have ha1 : a = 1 := by omega
      rw [ha1, pow_one, hp3] at hmd
      rw [hp3] at hd_lt_p
      omega

/-! ### Part 2: Exact `k = 1` Obstruction & Classical Families (`k = 0`, `k = -1`) -/

/-- **Exact Exclusion of `k = 1` in Erdős Problem 479:**
For `n > 0`, `2 ^ n ≡ 1 [ZMOD n] ↔ n = 1`! -/
theorem erdos_479_one_unique (n : ℕ) (hn : 0 < n) :
    (2 : ℤ) ^ n ≡ 1 [ZMOD (n : ℤ)] ↔ n = 1 := by
  constructor
  · intro h
    by_contra hne1
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have : Fact p.Prime := ⟨hp⟩
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hp_dvd : (p : ℤ) ∣ (2 : ℤ) ^ n - 1 :=
      dvd_trans (Int.ofNat_dvd.mpr hpn) (Int.modEq_iff_dvd.mp h.symm)
    have h2n : (2 : ZMod p) ^ n = 1 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne'] at h2n
      exact zero_ne_one h2n
    have hord_n : orderOf (2 : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one h2n
    have hord_p1 : orderOf (2 : ZMod p) ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne0)
    have hcop : Nat.Coprime n (p - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set q := (Nat.gcd n (p - 1)).minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hqn : q ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hqp1 : q ∣ p - 1 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hq_le : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqp1
      have hp_le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hord1 : orderOf (2 : ZMod p) = 1 := by
      have hg : orderOf (2 : ZMod p) ∣ Nat.gcd n (p - 1) := Nat.dvd_gcd hord_n hord_p1
      rw [hcop.gcd_eq_one] at hg
      exact Nat.eq_one_of_dvd_one hg
    have h2eq1 : (2 : ZMod p) = 1 := by
      have := pow_orderOf_eq_one (2 : ZMod p)
      rwa [hord1, pow_one] at this
    have h10 : (1 : ZMod p) = 0 := by
      have : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h2eq1
      norm_num at this
    exact one_ne_zero h10
  · rintro rfl
    simp [Int.modEq_iff_dvd]

/-- **Erdős Problem 479 for `k = 0`:**
Infinitely many `n` satisfy `2 ^ n ≡ 0 [ZMOD n]` (witnessed by `n = 2 ^ m`). -/
theorem erdos_479_zero :
    { n : ℕ | (2 : ℤ) ^ n ≡ 0 [ZMOD (n : ℤ)] }.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ => 2 ^ (m + 1))
    (fun a b hab => by
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) hab
      omega)
    (fun m => ?_)
  show (2 : ℤ) ^ (2 ^ (m + 1)) ≡ 0 [ZMOD ((2 ^ (m + 1) : ℕ) : ℤ)]
  rw [Int.modEq_zero_iff_dvd]
  have hle : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self).le
  exact_mod_cast Nat.pow_dvd_pow 2 hle

/-- **Erdős Problem 479 for `k = -1`:**
Infinitely many `n` satisfy `2 ^ n ≡ -1 [ZMOD n]` (witnessed by `n = 3 ^ (m + 1)` via mod-3 LTE). -/
theorem erdos_479_neg_one :
    { n : ℕ | (2 : ℤ) ^ n ≡ -1 [ZMOD (n : ℤ)] }.Infinite := by
  have h3pow : ∀ m : ℕ, ((3 ^ (m + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (3 ^ (m + 1)) + 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      set a : ℤ := (2 : ℤ) ^ (3 ^ (m + 1))
      have hcube : (2 : ℤ) ^ (3 ^ (m + 2)) + 1 = (a + 1) * (a ^ 2 - a + 1) := by
        have : (2 : ℤ) ^ (3 ^ (m + 2)) = a ^ 3 := by
          dsimp only [a]; rw [← pow_mul, ← pow_succ]
        rw [this]; ring
      rw [hcube]
      have h3_dvd_ap1 : (3 : ℤ) ∣ a + 1 :=
        dvd_trans (by exact_mod_cast dvd_pow_self 3 (Nat.succ_ne_zero m)) ih
      obtain ⟨k, hk⟩ := h3_dvd_ap1
      have h3_dvd_quad : (3 : ℤ) ∣ a ^ 2 - a + 1 := by
        refine ⟨3 * k ^ 2 - 3 * k + 1, ?_⟩
        have ha : a = 3 * k - 1 := by linarith
        rw [ha]; ring
      have hmul : ((3 ^ (m + 1) : ℕ) : ℤ) * 3 ∣ (a + 1) * (a ^ 2 - a + 1) :=
        mul_dvd_mul ih h3_dvd_quad
      simpa [pow_succ] using hmul
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ => 3 ^ (m + 1))
    (fun a b hab => by
      have := Nat.pow_right_injective (by decide : 2 ≤ 3) hab
      omega)
    (fun m => ?_)
  show (2 : ℤ) ^ (3 ^ (m + 1)) ≡ -1 [ZMOD ((3 ^ (m + 1) : ℕ) : ℤ)]
  rw [Int.modEq_iff_dvd]
  have h := h3pow m
  have : (-1 : ℤ) - (2 : ℤ) ^ (3 ^ (m + 1)) = -((2 : ℤ) ^ (3 ^ (m + 1)) + 1) := by ring
  rw [this]
  exact dvd_neg.mpr h

/-! ### Part 3: Bang Lifting for `k = -2 ^ i` (`erdos_479.variants.neg_two_pow`) and `k = 2 ^ i` -/

/-- Elementary integer divisibility `a - 1 ∣ a ^ k - 1`. -/
private lemma sub_one_dvd_pow_sub_one (a : ℤ) (k : ℕ) : a - 1 ∣ a ^ k - 1 := by
  simpa using sub_dvd_pow_sub_pow a 1 k

/-- **Lifting Step for `k = -2^i`:**
Given `n ≥ 2 * i` (`i ≥ 1`) with `n - i ≠ 3` and `n ∣ 2^n + 2^i`, Bang's theorem produces a
prime `p > n` such that `n * p ∣ 2^(n * p) + 2^i`! -/
private lemma lift_neg_two_pow {i n : ℕ} (hi : 1 ≤ i) (hn : 2 * i ≤ n) (hne3 : n - i ≠ 3)
    (hdvd : (n : ℤ) ∣ (2 : ℤ) ^ n + (2 : ℤ) ^ i) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (n * p : ℤ) ∣ (2 : ℤ) ^ (n * p) + (2 : ℤ) ^ i := by
  have hm2 : 2 ≤ 2 * (n - i) := by omega
  have hm6 : 2 * (n - i) ≠ 6 := by omega
  obtain ⟨p, hp, hord⟩ := bang_theorem_base_two (2 * (n - i)) hm2 hm6
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := pow_orderOf_eq_one (2 : ZMod p)
    rw [hord, h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  -- 2 * (n - i) ∣ p - 1, hence p > n!
  have hord_dvd : 2 * (n - i) ∣ p - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne0)
  have hle_p1 : 2 * (n - i) ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hord_dvd
  have hnp_lt : n < p := by omega
  have hcop : Nat.Coprime n p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hnp_lt)).symm
  -- 1. Divisibility by n: n ∣ 2^n + 2^i ∣ 2^(n*p) - 2^n!
  have hdvd_n : (n : ℤ) ∣ (2 : ℤ) ^ (n * p) + (2 : ℤ) ^ i := by
    have hsplit : (2 : ℤ) ^ n + (2 : ℤ) ^ i = (2 : ℤ) ^ i * ((2 : ℤ) ^ (n - i) + 1) := by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le (by omega : i ≤ n)]
    have hdiff_eq : (2 : ℤ) ^ (n * p) - (2 : ℤ) ^ n = (2 : ℤ) ^ n * ((2 : ℤ) ^ (n * (p - 1)) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, show n + n * (p - 1) = n * p by
        cases p with
        | zero => omega
        | succ p' => simp only [Nat.add_sub_cancel]; ring]
    obtain ⟨q, hq⟩ := hord_dvd
    have h2ni_dvd : (2 : ℤ) ^ (2 * (n - i)) - 1 ∣ (2 : ℤ) ^ (n * (p - 1)) - 1 := by
      have hexp : n * (p - 1) = (2 * (n - i)) * (n * q) := by rw [hq]; ring
      rw [hexp]
      conv_rhs => rw [pow_mul]
      exact sub_one_dvd_pow_sub_one ((2 : ℤ) ^ (2 * (n - i))) (n * q)
    have hfac1 : (2 : ℤ) ^ (n - i) + 1 ∣ (2 : ℤ) ^ (2 * (n - i)) - 1 := by
      refine ⟨(2 : ℤ) ^ (n - i) - 1, ?_⟩
      rw [show 2 * (n - i) = (n - i) + (n - i) by ring, pow_add]; ring
    have hfac2 : (2 : ℤ) ^ i ∣ (2 : ℤ) ^ n := pow_dvd_pow 2 (by omega)
    have hdvd_diff : (2 : ℤ) ^ n + (2 : ℤ) ^ i ∣ (2 : ℤ) ^ (n * p) - (2 : ℤ) ^ n := by
      rw [hsplit, hdiff_eq]
      exact mul_dvd_mul hfac2 (dvd_trans hfac1 h2ni_dvd)
    have hn_diff : (n : ℤ) ∣ (2 : ℤ) ^ (n * p) - (2 : ℤ) ^ n := dvd_trans hdvd hdvd_diff
    have : (2 : ℤ) ^ (n * p) + (2 : ℤ) ^ i =
        ((2 : ℤ) ^ (n * p) - (2 : ℤ) ^ n) + ((2 : ℤ) ^ n + (2 : ℤ) ^ i) := by ring
    rw [this]
    exact dvd_add hn_diff hdvd
  -- 2. Divisibility by p: 2^(n*p) ≡ 2^n [MOD p] and 2^(n - i) = -1 in ZMod p!
  have hdvd_p : (p : ℤ) ∣ (2 : ℤ) ^ (n * p) + (2 : ℤ) ^ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hflt : (2 : ZMod p) ^ p = 2 := by
      have := ZMod.pow_card (2 : ZMod p)
      exact this
    have h2np : (2 : ZMod p) ^ (n * p) = (2 : ZMod p) ^ n := by
      rw [mul_comm, pow_mul, hflt]
    rw [h2np]
    have h2ni_sq : ((2 : ZMod p) ^ (n - i)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm (n - i) 2, ← hord, pow_orderOf_eq_one]
    have h2ni_ne1 : (2 : ZMod p) ^ (n - i) ≠ 1 := by
      intro h1
      have hdvd_ord := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd_ord
      have := Nat.le_of_dvd (by omega) hdvd_ord
      omega
    have h2ni_neg1 : (2 : ZMod p) ^ (n - i) + 1 = 0 := by
      have hprod : ((2 : ZMod p) ^ (n - i) - 1) * ((2 : ZMod p) ^ (n - i) + 1) = 0 := by
        have : ((2 : ZMod p) ^ (n - i) - 1) * ((2 : ZMod p) ^ (n - i) + 1) =
            ((2 : ZMod p) ^ (n - i)) ^ 2 - 1 := by ring
        rw [this, h2ni_sq, sub_self]
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr h2ni_ne1)
    have hsplitZ : (2 : ZMod p) ^ n + (2 : ZMod p) ^ i =
        (2 : ZMod p) ^ i * ((2 : ZMod p) ^ (n - i) + 1) := by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le (by omega : i ≤ n)]
    rw [hsplitZ, h2ni_neg1, mul_zero]
  -- Combine coprime n and p!
  refine ⟨p, hp, hnp_lt, ?_⟩
  have hcopZ : IsCoprime (n : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  exact hcopZ.mul_dvd hdvd_n hdvd_p

/-- **Erdős Problem 479 for `k = -2 ^ i` (`∀ i ≥ 1`, verbatim `erdos_479.variants.neg_two_pow`):**
For EVERY `i ≥ 1`, there are infinitely many `n : ℕ` with `2 ^ n ≡ -(2 ^ i) [ZMOD n]`. -/
theorem erdos_479_neg_two_pow :
    ∀ i ≥ 1, { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ i) [ZMOD (n : ℤ)] }.Infinite := by
  intro i hi
  -- Show the stronger invariant set S = {n | 2*i ≤ n ∧ n - i ≠ 3 ∧ (n : ℤ) ∣ 2^n + 2^i} is infinite!
  have hex_seed : ∃ n₀ : ℕ, 2 * i ≤ n₀ ∧ n₀ - i ≠ 3 ∧ (n₀ : ℤ) ∣ (2 : ℤ) ^ n₀ + (2 : ℤ) ^ i := by
    refine ⟨2 ^ i, ?_, ?_, ?_⟩
    · induction i, hi using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ]; omega
    · by_cases hi3 : i ≤ 3
      · interval_cases i <;> decide
      · have hgt : i + 4 ≤ 2 ^ i := by
          have hi4 : 4 ≤ i := by omega
          induction i, hi4 using Nat.le_induction with
          | base => decide
          | succ k hk ih => rw [pow_succ]; omega
        omega
    · have hi_le : i ≤ 2 ^ i := (Nat.lt_two_pow_self).le
      have hsplit : (2 : ℤ) ^ (2 ^ i) + (2 : ℤ) ^ i =
          (2 : ℤ) ^ i * ((2 : ℤ) ^ (2 ^ i - i) + 1) := by
        rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hi_le]
      rw [hsplit]
      exact dvd_mul_right _ _
  -- Build a strictly increasing sequence f : ℕ → ℕ of solutions!
  have hstep : ∀ n : ℕ, 2 * i ≤ n → n - i ≠ 3 → (n : ℤ) ∣ (2 : ℤ) ^ n + (2 : ℤ) ^ i →
      ∃ n' : ℕ, n < n' ∧ 2 * i ≤ n' ∧ n' - i ≠ 3 ∧ (n' : ℤ) ∣ (2 : ℤ) ^ n' + (2 : ℤ) ^ i := by
    intro n hn hne3 hdvd
    obtain ⟨p, hp, hnp_lt, hdvd'⟩ := lift_neg_two_pow hi hn hne3 hdvd
    refine ⟨n * p, ?_, ?_, ?_, by exact_mod_cast hdvd'⟩
    · have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    · have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    · -- Since n ≥ 2*i ≥ 2 and p > n ≥ 2, p ≥ 3, so n * p ≥ 3 * n ≥ 2 * i + 4 > i + 3!
      have hp3 : 3 ≤ p := by omega
      have h3n : 3 * n ≤ n * p := by nlinarith
      omega
  -- Construct strictly increasing witness via Nat.rec!
  let Good (n : ℕ) : Prop := 2 * i ≤ n ∧ n - i ≠ 3 ∧ (n : ℤ) ∣ (2 : ℤ) ^ n + (2 : ℤ) ^ i
  let seq : ℕ → { n : ℕ // Good n } := Nat.rec
    ⟨Classical.choose hex_seed, Classical.choose_spec hex_seed⟩
    (fun _ cur =>
      let h := hstep cur.1 cur.2.1 cur.2.2.1 cur.2.2.2
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
  have hstrict : StrictMono (fun k => (seq k).1) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact (Classical.choose_spec (hstep (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2)).1
  refine Set.infinite_of_injective_forall_mem hstrict.injective fun k => ?_
  show (2 : ℤ) ^ (seq k).1 ≡ -(2 ^ i) [ZMOD ((seq k).1 : ℤ)]
  rw [Int.modEq_iff_dvd]
  have hd := (seq k).2.2.2
  have : -(2 : ℤ) ^ i - (2 : ℤ) ^ (seq k).1 = -((2 : ℤ) ^ (seq k).1 + (2 : ℤ) ^ i) := by ring
  rw [this]
  exact dvd_neg.mpr hd

/-- **Lifting Step for `k = 2^i` (`i ≥ 2`):**
Given EVEN `n ≥ 2 * i` with `n - i ≥ 2`, `n - i ≠ 6`, and `n ∣ 2^n - 2^i`, Bang's theorem
produces an odd prime `p` with `p ∤ n` such that `n * p ∣ 2^(n * p) - 2^i`! -/
private lemma lift_two_pow {i n : ℕ} (hi : 2 ≤ i) (hn : 2 * i ≤ n) (heven : 2 ∣ n)
    (hne6 : n - i ≠ 6) (hdvd : (n : ℤ) ∣ (2 : ℤ) ^ n - (2 : ℤ) ^ i) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ n ∧ (n * p : ℤ) ∣ (2 : ℤ) ^ (n * p) - (2 : ℤ) ^ i := by
  have hm2 : 2 ≤ n - i := by omega
  obtain ⟨p, hp, hord⟩ := bang_theorem_base_two (n - i) hm2 hne6
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := pow_orderOf_eq_one (2 : ZMod p)
    rw [hord, h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  have hp2 : p ≠ 2 := by
    intro h; subst h
    have h20 : (2 : ZMod 2) = 0 := rfl
    exact h2ne0 h20
  have hord_dvd : n - i ∣ p - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne0)
  have hle_p1 : n - i ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hord_dvd
  -- Because 2 ∣ n and p is odd, if p ∣ n then 2 * p ≤ n, contradicting 2 * (p - 1) ≥ 2 * (n - i) ≥ n!
  have hp_ndvd : ¬ p ∣ n := by
    intro hpn
    have h2p : 2 * p ∣ n :=
      (hp.coprime_iff_not_dvd.mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm.mul_dvd_of_dvd_of_dvd heven hpn
    have h2ple : 2 * p ≤ n := Nat.le_of_dvd (by omega) h2p
    omega
  have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
  -- 1. Divisibility by n: n ∣ 2^n - 2^i = 2^i * (2^(n-i) - 1) ∣ 2^n * (2^(n*(p-1)) - 1) = 2^(n*p) - 2^n!
  have hdvd_n : (n : ℤ) ∣ (2 : ℤ) ^ (n * p) - (2 : ℤ) ^ i := by
    have hsplit : (2 : ℤ) ^ n - (2 : ℤ) ^ i = (2 : ℤ) ^ i * ((2 : ℤ) ^ (n - i) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (by omega : i ≤ n)]
    have hdiff_eq : (2 : ℤ) ^ (n * p) - (2 : ℤ) ^ n = (2 : ℤ) ^ n * ((2 : ℤ) ^ (n * (p - 1)) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, show n + n * (p - 1) = n * p by
        cases p with
        | zero => omega
        | succ p' => simp only [Nat.add_sub_cancel]; ring]
    obtain ⟨q, hq⟩ := hord_dvd
    have hni_dvd : (2 : ℤ) ^ (n - i) - 1 ∣ (2 : ℤ) ^ (n * (p - 1)) - 1 := by
      have hexp : n * (p - 1) = (n - i) * (n * q) := by rw [hq]; ring
      rw [hexp, pow_mul]
      exact sub_one_dvd_pow_sub_one ((2 : ℤ) ^ (n - i)) (n * q)
    have hfac2 : (2 : ℤ) ^ i ∣ (2 : ℤ) ^ n := pow_dvd_pow 2 (by omega)
    have hdvd_diff : (2 : ℤ) ^ n - (2 : ℤ) ^ i ∣ (2 : ℤ) ^ (n * p) - (2 : ℤ) ^ n := by
      rw [hsplit, hdiff_eq]
      exact mul_dvd_mul hfac2 hni_dvd
    have hn_diff : (n : ℤ) ∣ (2 : ℤ) ^ (n * p) - (2 : ℤ) ^ n := dvd_trans hdvd hdvd_diff
    have : (2 : ℤ) ^ (n * p) - (2 : ℤ) ^ i =
        ((2 : ℤ) ^ (n * p) - (2 : ℤ) ^ n) + ((2 : ℤ) ^ n - (2 : ℤ) ^ i) := by ring
    rw [this]
    exact dvd_add hn_diff hdvd
  -- 2. Divisibility by p: 2^(n*p) ≡ 2^n [MOD p] and 2^(n - i) = 1 in ZMod p!
  have hdvd_p : (p : ℤ) ∣ (2 : ℤ) ^ (n * p) - (2 : ℤ) ^ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hflt : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
    have h2np : (2 : ZMod p) ^ (n * p) = (2 : ZMod p) ^ n := by
      rw [mul_comm, pow_mul, hflt]
    rw [h2np]
    have h2ni_one : (2 : ZMod p) ^ (n - i) = 1 := by
      rw [← hord, pow_orderOf_eq_one]
    have hsplitZ : (2 : ZMod p) ^ n - (2 : ZMod p) ^ i =
        (2 : ZMod p) ^ i * ((2 : ZMod p) ^ (n - i) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (by omega : i ≤ n)]
    rw [hsplitZ, h2ni_one, sub_self, mul_zero]
  refine ⟨p, hp, hp2, hp_ndvd, ?_⟩
  have hcopZ : IsCoprime (n : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  exact hcopZ.mul_dvd hdvd_n hdvd_p

/-- **Erdős Problem 479 for `k = 2 ^ i` (`∀ i ≥ 1`):**
For EVERY `i ≥ 1`, there are infinitely many `n : ℕ` with `2 ^ n ≡ 2 ^ i [ZMOD n]`. -/
theorem erdos_479_two_pow :
    ∀ i ≥ 1, { n : ℕ | (2 : ℤ) ^ n ≡ 2 ^ i [ZMOD (n : ℤ)] }.Infinite := by
  intro i hi
  by_cases hi1 : i = 1
  · -- For i = 1 (k = 2), EVERY prime p satisfies 2^p ≡ 2 [ZMOD p] by Fermat's Little Theorem!
    subst hi1
    refine Set.Infinite.mono ?_ Nat.infinite_setOfPred_prime
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    show (2 : ℤ) ^ p ≡ 2 ^ 1 [ZMOD (p : ℤ)]
    rw [pow_one, Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]
  · have hi2 : 2 ≤ i := by omega
    -- Seed n₀ = 2^i satisfies 2*i ≤ n₀, 2 ∣ n₀, n₀ - i ≠ 6, and n₀ ∣ 2^n₀ - 2^i!
    have hex_seed : ∃ n₀ : ℕ,
        2 * i ≤ n₀ ∧ 2 ∣ n₀ ∧ n₀ - i ≠ 6 ∧ (n₀ : ℤ) ∣ (2 : ℤ) ^ n₀ - (2 : ℤ) ^ i := by
      refine ⟨2 ^ i, ?_, ?_, ?_, ?_⟩
      · induction i, hi2 using Nat.le_induction with
        | base => decide
        | succ k hk ih => rw [pow_succ]; omega
      · exact dvd_pow_self 2 (by omega)
      · by_cases hi4 : i ≤ 4
        · interval_cases i <;> decide
        · have hgt : i + 7 ≤ 2 ^ i := by
            have hi5 : 5 ≤ i := by omega
            induction i, hi5 using Nat.le_induction with
            | base => decide
            | succ k hk ih => rw [pow_succ]; omega
          omega
      · have hi_le : i ≤ 2 ^ i := (Nat.lt_two_pow_self).le
        have hsplit : (2 : ℤ) ^ (2 ^ i) - (2 : ℤ) ^ i =
            (2 : ℤ) ^ i * ((2 : ℤ) ^ (2 ^ i - i) - 1) := by
          rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hi_le]
        rw [hsplit]
        exact dvd_mul_right _ _
    have hstep : ∀ n : ℕ, 2 * i ≤ n → 2 ∣ n → n - i ≠ 6 → (n : ℤ) ∣ (2 : ℤ) ^ n - (2 : ℤ) ^ i →
        ∃ n' : ℕ, n < n' ∧ 2 * i ≤ n' ∧ 2 ∣ n' ∧ n' - i ≠ 6 ∧
          (n' : ℤ) ∣ (2 : ℤ) ^ n' - (2 : ℤ) ^ i := by
      intro n hn heven hne6 hdvd
      obtain ⟨p, hp, hp2, _, hdvd'⟩ := lift_two_pow hi2 hn heven hne6 hdvd
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      refine ⟨n * p, ?_, ?_, dvd_mul_of_dvd_left heven p, ?_, by exact_mod_cast hdvd'⟩
      · nlinarith
      · nlinarith
      · -- Check n * p - i ≠ 6: since n ≥ 2*i ≥ 4 and p ≥ 3, n * p ≥ 3 * n ≥ 6 * i ≥ i + 10 > i + 6!
        have h3n : 3 * n ≤ n * p := by nlinarith
        omega
    let Good (n : ℕ) : Prop :=
      2 * i ≤ n ∧ 2 ∣ n ∧ n - i ≠ 6 ∧ (n : ℤ) ∣ (2 : ℤ) ^ n - (2 : ℤ) ^ i
    let seq : ℕ → { n : ℕ // Good n } := Nat.rec
      ⟨Classical.choose hex_seed, Classical.choose_spec hex_seed⟩
      (fun _ cur =>
        let h := hstep cur.1 cur.2.1 cur.2.2.1 cur.2.2.2.1 cur.2.2.2.2
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
    have hstrict : StrictMono (fun k => (seq k).1) := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      exact (Classical.choose_spec
        (hstep (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2.1 (seq k).2.2.2.2)).1
    refine Set.infinite_of_injective_forall_mem hstrict.injective fun k => ?_
    show (2 : ℤ) ^ (seq k).1 ≡ 2 ^ i [ZMOD ((seq k).1 : ℤ)]
    rw [Int.modEq_iff_dvd]
    have hd := (seq k).2.2.2.2
    have : (2 : ℤ) ^ i - (2 : ℤ) ^ (seq k).1 = -((2 : ℤ) ^ (seq k).1 - (2 : ℤ) ^ i) := by ring
    rw [this]
    exact dvd_neg.mpr hd

#print axioms bang_theorem_base_two
#print axioms erdos_479_one_unique
#print axioms erdos_479_zero
#print axioms erdos_479_neg_one
#print axioms erdos_479_neg_two_pow
#print axioms erdos_479_two_pow

end Discoveries2026.Erdos479BangLiftingFamilies
