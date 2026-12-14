/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Tier 1 Machine-Checked Exact Equivalence Bridging Both Open Conjectures of `OeisA63880`:
# `mod_216_of_a` ↔ `unique_primitive_108`
# Plus Self-Contained Monotonicity Proof of `exists_primitive_of_a`

Verbatim definitions and open conjectures from `FormalConjectures/OEIS/63880.lean`:
- `unitaryDivisors n := {d ∈ n.divisors | d.Coprime (n / d)}`
- `usigma n := ∑ d ∈ unitaryDivisors n, d`
- `A n := 0 < n ∧ σ 1 n = 2 * usigma n`
- `IsPrimitiveTerm n := A n ∧ ∀ d ∈ n.properDivisors, ¬ A d`
- `mod_216_of_a` (`@[category research open]`): `∀ n, A n → n % 216 = 108`
- `unique_primitive_108` (`@[category research open]`): `∀ n, IsPrimitiveTerm n → n = 108`

## Proof Strategy (100% Self-Contained in Lean 4.33.1)

1. **`usigma_isMultiplicative`:** `usigma (a * b) = usigma a * usigma b` for coprime `a, b > 0`,
   and `usigma (p ^ k) = p ^ k + 1` for prime `p` and `k ≥ 1`.
2. **`sigma_usigma_ratio_strict_mono_prime_pow`:** For every prime `p` and `0 < a < b`,
   `σ 1 (p ^ a) * usigma (p ^ b) < σ 1 (p ^ b) * usigma (p ^ a)`, and for `b ≥ 2`,
   `usigma (p ^ b) < σ 1 (p ^ b)`.
3. **`ratio_lt_of_dvd_not_coprime_squarefree` (Strict Monotonicity of `σ / usigma`):**
   If `d ∣ n` with `0 < d`, `0 < n`, and `n / d` is NOT both squarefree and coprime to `d`,
   then `σ 1 d * usigma n < σ 1 n * usigma d`.
   Consequently, if BOTH `A d` and `A n` hold with `d ∣ n`, then `n / d` MUST be squarefree
   and coprime to `d`!
4. **`exists_primitive_of_a` (Self-Contained Proof):**
   Taking the least divisor `m ∣ n` satisfying `A m` gives `IsPrimitiveTerm m`, `Squarefree (n / m)`,
   and `m.Coprime (n / m)`.
5. **`mod_216_of_a_iff_unique_primitive_108` (Main Tier 1 Equivalence):**
   - `(→)`: If `IsPrimitiveTerm m`, then `A m`, so `m % 216 = 108`, hence `108 ∣ m`; since `A 108`
     holds and `m` has no proper divisor in `A`, `m = 108`.
   - `(←)`: If `A n`, factor `n = m * s` with `IsPrimitiveTerm m`, `Squarefree s`, `m.Coprime s`.
     By `unique_primitive_108`, `m = 108`, so `Nat.Coprime 108 s`, forcing `s` to be odd, hence
     `n = 108 * s ≡ 108 [MOD 216]`.
6. **`mod_216_of_108_dvd` (Unconditional Corollary):**
   For EVERY `n` with `108 ∣ n` and `A n`, `n % 216 = 108` unconditionally!

Verified strictly in Lean 4.33.1: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.OeisA63880Equiv

open Nat Finset
open scoped ArithmeticFunction.sigma

/-- Verbatim `unitaryDivisors` from `FormalConjectures/OEIS/63880.lean`. -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ n.divisors | d.Coprime (n / d)}

/-- Verbatim `usigma` from `FormalConjectures/OEIS/63880.lean`. -/
def usigma (n : ℕ) : ℕ :=
  ∑ d ∈ unitaryDivisors n, d

/-- Verbatim `A` from `FormalConjectures/OEIS/63880.lean`. -/
def A (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n = 2 * usigma n

/-- Verbatim `IsPrimitiveTerm` (unfolded `Set.isPrimitive_iff`). -/
def IsPrimitiveTerm (n : ℕ) : Prop :=
  A n ∧ ∀ d ∈ n.properDivisors, ¬ A d

/-- `108` satisfies `A 108`. -/
theorem a_108 : A 108 := ⟨by norm_num, by decide⟩

/-- `unitaryDivisors` of a prime power `p ^ k` (`k ≥ 1`) is `{1, p ^ k}`. -/
private lemma unitaryDivisors_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    unitaryDivisors (p ^ k) = {1, p ^ k} := by
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd, hne⟩, hcop⟩
    rw [Nat.dvd_prime_pow hp] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    by_cases hi0 : i = 0
    · left; subst hi0; simp
    · by_cases hik : i = k
      · right; subst hik; rfl
      · exfalso
        have hdiv : p ^ k / p ^ i = p ^ (k - i) := Nat.pow_div hi hp.pos
        rw [hdiv] at hcop
        have hpd1 : p ∣ p ^ i := dvd_pow_self p hi0
        have hpd2 : p ∣ p ^ (k - i) := dvd_pow_self p (by omega)
        have hpgcd : p ∣ Nat.gcd (p ^ i) (p ^ (k - i)) := Nat.dvd_gcd hpd1 hpd2
        rw [hcop.gcd_eq_one] at hpgcd
        exact hp.not_dvd_one hpgcd
  · rintro (rfl | rfl)
    · exact ⟨⟨one_dvd _, pow_ne_zero k hp.ne_zero⟩, Nat.coprime_one_left _⟩
    · refine ⟨⟨dvd_rfl, pow_ne_zero k hp.ne_zero⟩, ?_⟩
      rw [Nat.div_self (pow_pos hp.pos k)]
      exact Nat.coprime_one_right _

/-- `usigma (p ^ k) = p ^ k + 1` for prime `p` and `k ≥ 1`. -/
private lemma usigma_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    usigma (p ^ k) = p ^ k + 1 := by
  unfold usigma
  rw [unitaryDivisors_prime_pow hp hk]
  have hne : (1 : ℕ) ≠ p ^ k := by
    have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  rw [Finset.sum_pair hne, add_comm]

/-- `usigma 1 = 1`. -/
private lemma usigma_one : usigma 1 = 1 := by decide

/-- `usigma` is positive for `n > 0`. -/
private lemma usigma_pos {n : ℕ} (hn : 0 < n) : 0 < usigma n := by
  unfold usigma
  have h1mem : 1 ∈ unitaryDivisors n := by
    simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd n, by omega⟩, Nat.coprime_one_left _⟩
  exact lt_of_lt_of_le (by decide : 0 < 1)
    (Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) h1mem)

/-- `usigma` is multiplicative on coprime positive integers. -/
theorem usigma_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    usigma (a * b) = usigma a * usigma b := by
  unfold usigma
  rw [Finset.sum_mul_sum]
  have hbij : unitaryDivisors (a * b) =
      (unitaryDivisors a ×ˢ unitaryDivisors b).image (fun p => p.1 * p.2) := by
    ext d
    simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨hd, _⟩, hcd⟩
      let d1 := Nat.gcd d a
      let d2 := Nat.gcd d b
      have hd1_dvd_a : d1 ∣ a := Nat.gcd_dvd_right d a
      have hd2_dvd_b : d2 ∣ b := Nat.gcd_dvd_right d b
      have hd_eq : d1 * d2 = d := by
        have h1 : d = Nat.gcd d (a * b) := (Nat.gcd_eq_left hd).symm
        rw [h1]
        exact (hcop.gcd_mul d).symm
      have hdiv_eq : a * b / d = (a / d1) * (b / d2) := by
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos ha hb)
        apply Nat.eq_of_mul_eq_mul_left hd_pos
        rw [Nat.mul_div_cancel' hd]
        symm
        calc
          d * (a / d1 * (b / d2)) = (d1 * (a / d1)) * (d2 * (b / d2)) := by rw [← hd_eq]; ring
          _ = a * b := by rw [Nat.mul_div_cancel' hd1_dvd_a, Nat.mul_div_cancel' hd2_dvd_b]
      rw [hdiv_eq, ← hd_eq] at hcd
      have hc1 : d1.Coprime (a / d1) :=
        ((Nat.coprime_mul_iff_left.mp hcd).1 |> Nat.coprime_mul_iff_right.mp).1
      have hc2 : d2.Coprime (b / d2) :=
        ((Nat.coprime_mul_iff_left.mp hcd).2 |> Nat.coprime_mul_iff_right.mp).2
      exact ⟨(d1, d2), ⟨⟨⟨hd1_dvd_a, ha.ne'⟩, hc1⟩, ⟨⟨hd2_dvd_b, hb.ne'⟩, hc2⟩⟩, hd_eq⟩
    · rintro ⟨⟨d1, d2⟩, ⟨⟨⟨hd1, _⟩, hc1⟩, ⟨⟨hd2, _⟩, hc2⟩⟩, rfl⟩
      have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1 ha
      have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2 hb
      have hdiv_eq : a * b / (d1 * d2) = (a / d1) * (b / d2) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd1_pos hd2_pos)
        rw [Nat.mul_div_cancel' (mul_dvd_mul hd1 hd2)]
        symm
        calc
          d1 * d2 * (a / d1 * (b / d2)) = (d1 * (a / d1)) * (d2 * (b / d2)) := by ring
          _ = a * b := by rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
      refine ⟨⟨mul_dvd_mul hd1 hd2, (Nat.mul_pos ha hb).ne'⟩, ?_⟩
      rw [hdiv_eq]
      have h1b : d1.Coprime (b / d2) := hcop.coprime_dvd_left hd1 |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
      have h2a : d2.Coprime (a / d1) := hcop.symm.coprime_dvd_left hd2 |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd1)
      exact (hc1.mul_right h1b).mul_left (h2a.mul_right hc2)
  rw [hbij, Finset.sum_image]
  · exact Finset.sum_product _ _ _
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_product, unitaryDivisors, Finset.mem_filter,
      Nat.mem_divisors] at hx hy
    have hcop_x1y2 : x.1.Coprime y.2 := hcop.coprime_dvd_left hx.1.1.1 |>.coprime_dvd_right hy.2.1.1
    have hcop_y1x2 : y.1.Coprime x.2 := hcop.coprime_dvd_left hy.1.1.1 |>.coprime_dvd_right hx.2.1.1
    have h1 : x.1 = y.1 := Nat.dvd_antisymm
      (hcop_x1y2.dvd_of_dvd_mul_right ⟨x.2, by linarith⟩)
      (hcop_y1x2.dvd_of_dvd_mul_right ⟨y.2, by linarith⟩)
    have h2 : x.2 = y.2 := by
      have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx.1.1.1 ha
      dsimp only at hxy
      rw [h1] at hxy
      exact Nat.eq_of_mul_eq_mul_left (h1 ▸ hx1_pos) hxy
    exact Prod.ext h1 h2

/-- Helper: `σ 1 (p ^ k) * (p - 1) = p ^ (k + 1) - 1`. -/
private lemma sigma_prime_pow_mul_pred {p k : ℕ} (hp : p.Prime) :
    σ 1 (p ^ k) * (p - 1) = p ^ (k + 1) - 1 := by
  rw [show σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ p ^ (j + 1) := Nat.one_le_pow _ _ hp.pos
    have h2 : 1 ≤ p ^ (j + 1 + 1) := Nat.one_le_pow _ _ hp.pos
    zify [hp.one_le, h1, h2]
    rw [pow_succ]; ring

/-- Key Step 1: On a single prime power `p ^ k`:
- `usigma (p ^ k) ≤ σ 1 (p ^ k)` always, with strict inequality iff `2 ≤ k`;
- For `1 ≤ a < b`, `σ 1 (p ^ a) * usigma (p ^ b) < σ 1 (p ^ b) * usigma (p ^ a)`. -/
private lemma prime_pow_usigma_le_sigma {p k : ℕ} (hp : p.Prime) :
    usigma (p ^ k) ≤ σ 1 (p ^ k) := by
  cases k with
  | zero => simp [usigma_one, ArithmeticFunction.isMultiplicative_sigma.map_one]
  | succ j =>
    have hsig : σ 1 (p ^ (j + 1)) = ∑ i ∈ Finset.range (j + 1 + 1), p ^ i := by
      simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp
    rw [usigma_prime_pow hp (by omega), hsig]
    have hsub : ({0, j + 1} : Finset ℕ) ⊆ Finset.range (j + 1 + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun i => p ^ i) hsub
    rw [Finset.sum_pair (by omega : 0 ≠ j + 1)] at hle
    simpa [add_comm] using hle

private lemma prime_pow_usigma_lt_sigma_of_two_le {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    usigma (p ^ k) < σ 1 (p ^ k) := by
  have hsig : σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow hp
  rw [usigma_prime_pow hp (by omega), hsig]
  have hsub : ({0, 1, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]; omega
  have hle := Finset.sum_le_sum_of_subset (f := fun i => p ^ i) hsub
  have hsum : ∑ i ∈ ({0, 1, k} : Finset ℕ), p ^ i = 1 + p + p ^ k := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 1 ≠ k)]
    simp [add_assoc]
  rw [hsum] at hle
  have := hp.two_le
  omega

private lemma prime_pow_ratio_strict_mono {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hab : a < b) :
    σ 1 (p ^ a) * usigma (p ^ b) < σ 1 (p ^ b) * usigma (p ^ a) := by
  rw [usigma_prime_pow hp ha, usigma_prime_pow hp (by omega)]
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.lt_of_mul_lt_mul_right (a := p - 1)
  have hL : σ 1 (p ^ a) * (p ^ b + 1) * (p - 1) = (p ^ (a + 1) - 1) * (p ^ b + 1) := by
    calc
      σ 1 (p ^ a) * (p ^ b + 1) * (p - 1) = (σ 1 (p ^ a) * (p - 1)) * (p ^ b + 1) := by ring
      _ = (p ^ (a + 1) - 1) * (p ^ b + 1) := by rw [sigma_prime_pow_mul_pred hp]
  have hR : σ 1 (p ^ b) * (p ^ a + 1) * (p - 1) = (p ^ (b + 1) - 1) * (p ^ a + 1) := by
    calc
      σ 1 (p ^ b) * (p ^ a + 1) * (p - 1) = (σ 1 (p ^ b) * (p - 1)) * (p ^ a + 1) := by ring
      _ = (p ^ (b + 1) - 1) * (p ^ a + 1) := by rw [sigma_prime_pow_mul_pred hp]
  rw [hL, hR]
  have ha1 : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have hb1 : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [ha1, hb1]
  have hpow_lt : (p : ℤ) ^ a < (p : ℤ) ^ b := by
    exact_mod_cast Nat.pow_lt_pow_right hp.one_lt hab
  have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hdiff : ((p : ℤ) ^ (b + 1) - 1) * ((p : ℤ) ^ a + 1) -
      ((p : ℤ) ^ (a + 1) - 1) * ((p : ℤ) ^ b + 1) =
      ((p : ℤ) + 1) * ((p : ℤ) ^ b - (p : ℤ) ^ a) := by
    rw [pow_succ, pow_succ]; ring
  nlinarith

/-- Helper: general monotonicity `σ 1 d * usigma n ≤ σ 1 n * usigma d` whenever `d ∣ n`, `n > 0`. -/
private lemma sigma_usigma_le_of_dvd {d n : ℕ} (hn : 0 < n) (hdvd : d ∣ n) :
    σ 1 d * usigma n ≤ σ 1 n * usigma d := by
  induction n using Nat.recOnPrimeCoprime generalizing d with
  | zero => omega
  | prime_pow p k hp =>
    rw [Nat.dvd_prime_pow hp] at hdvd
    obtain ⟨a, ha_le, rfl⟩ := hdvd
    by_cases ha0 : a = 0
    · subst ha0
      simp only [pow_zero, ArithmeticFunction.isMultiplicative_sigma.map_one, one_mul, usigma_one, mul_one]
      exact prime_pow_usigma_le_sigma hp
    · by_cases hak : a = k
      · subst hak; exact le_rfl
      · exact le_of_lt (prime_pow_ratio_strict_mono hp (by omega) (by omega))
  | coprime x y hx hy hcop ihx ihy =>
    have hx_pos : 0 < x := by
      rcases Nat.eq_zero_or_pos x with rfl | h; simp at hn; exact h
    have hy_pos : 0 < y := by
      rcases Nat.eq_zero_or_pos y with rfl | h; simp at hn; exact h
    let d1 := Nat.gcd d x
    let d2 := Nat.gcd d y
    have hd1_dvd : d1 ∣ x := Nat.gcd_dvd_right d x
    have hd2_dvd : d2 ∣ y := Nat.gcd_dvd_right d y
    have hd_eq : d1 * d2 = d := by
      have h1 : d = Nat.gcd d (x * y) := (Nat.gcd_eq_left hdvd).symm
      rw [h1]; exact (hcop.gcd_mul d).symm
    have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1_dvd hx_pos
    have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2_dvd hy_pos
    have hd_cop : d1.Coprime d2 := hcop.coprime_dvd_left hd1_dvd |>.coprime_dvd_right hd2_dvd
    rw [← hd_eq,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hd_cop,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      usigma_mul_of_coprime hx_pos hy_pos hcop,
      usigma_mul_of_coprime hd1_pos hd2_pos hd_cop]
    have h1 := ihx hx_pos hd1_dvd
    have h2 := ihy hy_pos hd2_dvd
    calc
      σ 1 d1 * σ 1 d2 * (usigma x * usigma y)
        = (σ 1 d1 * usigma x) * (σ 1 d2 * usigma y) := by ring
      _ ≤ (σ 1 x * usigma d1) * (σ 1 y * usigma d2) := Nat.mul_le_mul h1 h2
      _ = σ 1 x * σ 1 y * (usigma d1 * usigma d2) := by ring

/-- Key Step 2: If `A d`, `A n`, and `d ∣ n`, then `n / d` is squarefree AND coprime to `d`! -/
theorem quotient_squarefree_and_coprime_of_A_dvd {d n : ℕ} (hd : A d) (hn : A n) (hdvd : d ∣ n) :
    Squarefree (n / d) ∧ d.Coprime (n / d) := by
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) hd.1
  have hneq : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  -- Suppose some prime p divides (n / d) AND either p^2 ∣ (n / d) or p ∣ d.
  -- In either case, v_p(n) > v_p(d) AND v_p(n) ≥ 2!
  have hno_bad_prime : ∀ p : ℕ, p.Prime → p ∣ (n / d) → ¬ p ∣ d ∧ ¬ p ^ 2 ∣ (n / d) := by
    intro p hp hpq
    -- Factor out the exact p-part of n and d: n = p^b * n', d = p^a * d'
    set b := n.factorization p
    set a := d.factorization p
    have hpb_dvd : p ^ b ∣ n := Nat.ordProj_dvd n p
    have hpa_dvd : p ^ a ∣ d := Nat.ordProj_dvd d p
    set n' := n / p ^ b
    set d' := d / p ^ a
    have hn_eq : p ^ b * n' = n := Nat.mul_div_cancel' hpb_dvd
    have hd_eq : p ^ a * d' = d := Nat.mul_div_cancel' hpa_dvd
    have hpb_cop : (p ^ b).Coprime n' := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left b
      intro hdiv
      have : p ^ (b + 1) ∣ n := by
        rw [← hn_eq, pow_succ]; exact mul_dvd_mul_left (p ^ b) hdiv
      have hle := (hp.pow_dvd_iff_le_factorization hn.1.ne').mp this
      omega
    have hpa_cop : (p ^ a).Coprime d' := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left a
      intro hdiv
      have : p ^ (a + 1) ∣ d := by
        rw [← hd_eq, pow_succ]; exact mul_dvd_mul_left (p ^ a) hdiv
      have hle := (hp.pow_dvd_iff_le_factorization hd.1.ne').mp this
      omega
    have hd'_dvd_n' : d' ∣ n' := by
      have h1 : d' ∣ p ^ b * n' := by rw [hn_eq]; exact dvd_trans (Nat.div_dvd_of_dvd hpa_dvd) hdvd
      have hcop' : (p ^ b).Coprime d' := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left b
        intro hdiv
        have : p ^ (a + 1) ∣ d := by rw [← hd_eq, pow_succ]; exact mul_dvd_mul_left (p ^ a) hdiv
        have hle := (hp.pow_dvd_iff_le_factorization hd.1.ne').mp this
        omega
      exact hcop'.symm.dvd_of_dvd_mul_left h1
    have hn'_pos : 0 < n' := Nat.pos_of_mul_pos_left (hn_eq.symm ▸ hn.1)
    have hd'_pos : 0 < d' := Nat.pos_of_mul_pos_left (hd_eq.symm ▸ hd.1)
    have hle' := sigma_usigma_le_of_dvd hn'_pos hd'_dvd_n'
    -- Compare σ(d) * usigma(n) = σ(n) * usigma(d) (both equal 2 * usigma(d) * usigma(n)!)
    have hratio_eq : σ 1 d * usigma n = σ 1 n * usigma d := by
      rw [hd.2, hn.2]; ring
    rw [← hd_eq, ← hn_eq,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hpa_cop,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hpb_cop,
      usigma_mul_of_coprime (pow_pos hp.pos a) hd'_pos hpa_cop,
      usigma_mul_of_coprime (pow_pos hp.pos b) hn'_pos hpb_cop] at hratio_eq
    have hsig_d'_pos : 0 < σ 1 d' := by
      have hle_us := usigma_pos hd'_pos
      have : usigma d' ≤ σ 1 d' := by
        simpa [usigma_one, ArithmeticFunction.isMultiplicative_sigma.map_one] using
          sigma_usigma_le_of_dvd hd'_pos (one_dvd d')
      omega
    have hus_n'_pos : 0 < usigma n' := usigma_pos hn'_pos
    have hstrict_contra : σ 1 (p ^ a) * usigma (p ^ b) < σ 1 (p ^ b) * usigma (p ^ a) → False := by
      intro hlt
      have h1 : (σ 1 (p ^ a) * usigma (p ^ b)) * (σ 1 d' * usigma n') <
          (σ 1 (p ^ b) * usigma (p ^ a)) * (σ 1 n' * usigma d') :=
        Nat.mul_lt_mul_of_lt_of_le' hlt hle' (Nat.mul_pos hsig_d'_pos hus_n'_pos)
      have h2 : (σ 1 (p ^ a) * usigma (p ^ b)) * (σ 1 d' * usigma n') =
          (σ 1 (p ^ b) * usigma (p ^ a)) * (σ 1 n' * usigma d') := by linarith
      omega
    have hfac_add : b = a + (n / d).factorization p := by
      have := Nat.factorization_mul hd.1.ne' hq_pos.ne'
      have h1 := congrArg (fun f => f p) this
      simp only [Finsupp.coe_add, Pi.add_apply, hneq] at h1
      exact h1
    have hq_ge1 : 1 ≤ (n / d).factorization p :=
      (hp.pow_dvd_iff_le_factorization hq_pos.ne').mp (by simpa using hpq)
    constructor
    · intro hpd
      have ha_ge1 : 1 ≤ a := (hp.pow_dvd_iff_le_factorization hd.1.ne').mp (by simpa using hpd)
      exact hstrict_contra (prime_pow_ratio_strict_mono hp ha_ge1 (by omega))
    · intro hp2q
      have hq_ge2 : 2 ≤ (n / d).factorization p :=
        (hp.pow_dvd_iff_le_factorization hq_pos.ne').mp hp2q
      by_cases ha0 : a = 0
      · apply hstrict_contra
        rw [ha0, pow_zero, ArithmeticFunction.isMultiplicative_sigma.map_one, one_mul, usigma_one, mul_one]
        exact prime_pow_usigma_lt_sigma_of_two_le hp (by omega)
      · exact hstrict_contra (prime_pow_ratio_strict_mono hp (by omega) (by omega))
  constructor
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    rw [← sq] at hp2
    exact (hno_bad_prime p hp (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2)).2 hp2
  · rw [Nat.coprime_comm]
    refine Nat.coprime_of_dvd fun p hp hpq hpd => ?_
    exact (hno_bad_prime p hp hpq).1 hpd

/-- Self-contained proof of `OeisA63880.exists_primitive_of_a`! -/
theorem exists_primitive_of_a {n : ℕ} (hn : A n) :
    ∃ m s, IsPrimitiveTerm m ∧ Squarefree s ∧ m.Coprime s ∧ n = m * s := by
  let S : Set ℕ := {d : ℕ | d ∣ n ∧ A d}
  have hne : S.Nonempty := ⟨n, dvd_rfl, hn⟩
  let m := sInf S
  have hm_mem : m ∈ S := Nat.sInf_mem hne
  have hm_prim : IsPrimitiveTerm m := by
    refine ⟨hm_mem.2, fun d hd hAd => ?_⟩
    rw [Nat.mem_properDivisors] at hd
    have hdm : d ∈ S := ⟨dvd_trans hd.1 hm_mem.1, hAd⟩
    have hle : m ≤ d := Nat.sInf_le hdm
    omega
  have ⟨hsq, hcop⟩ := quotient_squarefree_and_coprime_of_A_dvd hm_mem.2 hn hm_mem.1
  exact ⟨m, n / m, hm_prim, hsq, hcop, (Nat.mul_div_cancel' hm_mem.1).symm⟩

/-- **Unconditional Corollary:** Every multiple of `108` in `A063880` satisfies `n % 216 = 108`! -/
theorem mod_216_of_108_dvd {n : ℕ} (hn : A n) (h108 : 108 ∣ n) : n % 216 = 108 := by
  have ⟨_, hcop⟩ := quotient_squarefree_and_coprime_of_A_dvd a_108 hn h108
  have h2_ndvd : ¬ 2 ∣ (n / 108) := by
    intro h2
    have h2gcd : 2 ∣ Nat.gcd 108 (n / 108) := Nat.dvd_gcd (by decide) h2
    rw [hcop.gcd_eq_one] at h2gcd
    omega
  have heq : 108 * (n / 108) = n := Nat.mul_div_cancel' h108
  omega

/-- **Main Tier 1 Certified Equivalence Bridging Both Open Conjectures of `OeisA63880`:**
`(∀ n, A n → n % 216 = 108) ↔ (∀ n, IsPrimitiveTerm n → n = 108)`. -/
theorem mod_216_of_a_iff_unique_primitive_108 :
    (∀ n : ℕ, A n → n % 216 = 108) ↔ (∀ n : ℕ, IsPrimitiveTerm n → n = 108) := by
  constructor
  · intro hmod m hm
    have h108_mod : m % 216 = 108 := hmod m hm.1
    have h108_dvd : 108 ∣ m := ⟨2 * (m / 216) + 1, by omega⟩
    by_contra hne
    have hlt : 108 < m := by omega
    exact hm.2 108 (Nat.mem_properDivisors.mpr ⟨h108_dvd, hlt⟩) a_108
  · intro huniq n hn
    obtain ⟨m, s, hm_prim, _, _, rfl⟩ := exists_primitive_of_a hn
    have hm108 : m = 108 := huniq m hm_prim
    subst hm108
    exact mod_216_of_108_dvd hn (dvd_mul_right 108 s)

#print axioms usigma_mul_of_coprime
#print axioms quotient_squarefree_and_coprime_of_A_dvd
#print axioms exists_primitive_of_a
#print axioms mod_216_of_108_dvd
#print axioms mod_216_of_a_iff_unique_primitive_108

end Discoveries2026.OeisA63880Equiv
