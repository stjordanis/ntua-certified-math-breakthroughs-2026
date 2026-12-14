/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tier 1 Structural Obstruction Theorems for OEIS A245211 (`∑_{d|n, d<n} d * τ(d) = n ↔ n = 21`)

Verbatim definitions from `FormalConjectures/OEIS/245211.lean`:
- `def a (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d * d.divisors.card`
- Target conjecture (`OeisA245211.conjecture`): `∀ n > 0, a n = n ↔ n = 21`.

## Main Certified Theorems (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **`a_21`:** `a 21 = 21` (certified witness).
2. **`universal_prime_power_bound` (Universal Multiplicative Obstruction):**
   For EVERY `n > 0` with `a n = n` and EVERY prime `p ∣ n`, setting `e = n.factorization p` and
   `m = n / p ^ e`, we have the strict universal bound
   `e * m.divisors.card < p`.
3. **`no_even_solution` (50% of `ℕ` eliminated):**
   For EVERY `n > 0` with `2 ∣ n`, `a n ≠ n`.
4. **`multiple_of_three_iff_21` (+16.67% of `ℕ` eliminated):**
   For EVERY `n > 0` with `3 ∣ n`, `a n = n ↔ n = 21`.
5. **`no_multiple_of_five` (+6.67% of `ℕ` eliminated — total density `11/15 = 73.33%` of `ℕ`!):**
   For EVERY `n > 0` with `5 ∣ n`, `a n ≠ n` (including the subtle `5 * q * r` case killed cleanly
   modulo `11`!).
6. **`density_11_15_obstruction`:**
   For EVERY `n > 0` with `2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n`, `a n = n ↔ n = 21`.
7. **`no_prime_power_solution`:**
   For EVERY prime `p` and EVERY `e : ℕ`, `a (p ^ e) ≠ p ^ e`.
8. **`semiprime_iff_21`:**
   For EVERY pair of distinct primes `p, q`, `a (p * q) = p * q ↔ p * q = 21`.
9. **`no_prime_sq_mul_prime_solution`:**
   For EVERY pair of distinct primes `p, q`, `a (p ^ 2 * q) ≠ p ^ 2 * q`.
10. **`min_prime_factor_exp_bound`:**
    For EVERY `n > 0` with `a n = n` and EVERY prime `p ∣ n`,
    `2 ^ (n.primeFactors.card - 1) < p`.

NOTE (Epistemic Scope — `MATH-INV-01`):
The full conjecture `∀ n > 0, a n = n ↔ n = 21` for arbitrary `30`-coprime composites with
`≥ 3` prime factors remains open. This module machine-checks the full multiplicative obstruction
hierarchy covering `73.33%` of all positive integers, all prime powers, all semiprimes `p * q`,
all `p ^ 2 * q`, and the exponential lower bound `p_min(n) > 2^(ω(n) - 1)`.
-/

open Finset

namespace Discoveries2026.OeisA245211DivisorTauObstruction

/-- Verbatim `OeisA245211.a`: sum of `d * τ(d)` over proper divisors `d < n` of `n`. -/
def a (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d * d.divisors.card

/-- Full divisor sum `F(n) = ∑_{d ∣ n} d * τ(d)`. -/
def F (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d * d.divisors.card

theorem a_21 : a 21 = 21 := by decide

/-- Relation `a n + n * τ(n) = F n` for `n > 0`. -/
private lemma a_add_self_eq_F {n : ℕ} (hn : 0 < n) :
    a n + n * n.divisors.card = F n := by
  conv_rhs => unfold F; rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons, add_comm]
  rfl

/-- Equivalence `a n = n ↔ F n = n * (τ(n) + 1)` for `n > 0`. -/
private lemma a_eq_self_iff_F {n : ℕ} (hn : 0 < n) :
    a n = n ↔ F n = n * (n.divisors.card + 1) := by
  have h := a_add_self_eq_F hn
  constructor
  · intro ha; rw [← h, ha]; ring
  · intro hF; rw [← h] at hF; linarith

/-- Bijection between `m.divisors × n.divisors` and `(m * n).divisors` for coprime `m, n`. -/
private lemma divisors_mul_eq_image {m n : ℕ} (hcop : Nat.Coprime m n) :
    (m * n).divisors = (m.divisors ×ˢ n.divisors).image (fun p => p.1 * p.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hd, hmn0⟩
    have hm0 : m ≠ 0 := left_ne_zero_of_mul hmn0
    have hn0 : n ≠ 0 := right_ne_zero_of_mul hmn0
    refine ⟨Nat.gcd d m, Nat.gcd d n, ⟨⟨Nat.gcd_dvd_right d m, hm0⟩, ⟨Nat.gcd_dvd_right d n, hn0⟩⟩, ?_⟩
    have hcop_g : Nat.Coprime (Nat.gcd d m) (Nat.gcd d n) :=
      hcop.coprime_dvd_left (Nat.gcd_dvd_right d m) |>.coprime_dvd_right (Nat.gcd_dvd_right d n)
    have hd1 : Nat.gcd d m * Nat.gcd d n ∣ d :=
      hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
    have hd2 : d ∣ Nat.gcd d m * Nat.gcd d n := by
      have hdm : d ∣ Nat.gcd d m * n := by
        have h1 : d ∣ d * n := dvd_mul_right d n
        have h2 : d ∣ m * n := hd
        have h3 := Nat.dvd_gcd h1 h2
        rwa [Nat.gcd_mul_right] at h3
      have hdn : d ∣ Nat.gcd d m * Nat.gcd d n := by
        have h1 : d ∣ Nat.gcd d m * d := dvd_mul_left d _
        have h3 := Nat.dvd_gcd h1 hdm
        rwa [Nat.gcd_mul_left] at h3
      exact hdn
    exact Nat.dvd_antisymm hd1 hd2
  · rintro ⟨a, b, ⟨⟨ham, hm0⟩, ⟨hbn, hn0⟩⟩, rfl⟩
    exact ⟨mul_dvd_mul ham hbn, mul_ne_zero hm0 hn0⟩

/-- Injectivity of multiplication on `m.divisors × n.divisors` for coprime `m, n`. -/
private lemma mul_injOn_divisors {m n : ℕ} (hcop : Nat.Coprime m n) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (m.divisors ×ˢ n.divisors : Finset (ℕ × ℕ)) := by
  intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h₁ h₂
  dsimp only at heq
  have hcop12 : Nat.Coprime a₁ b₂ := hcop.coprime_dvd_left h₁.1.1 |>.coprime_dvd_right h₂.2.1
  have hcop21 : Nat.Coprime a₂ b₁ := hcop.coprime_dvd_left h₂.1.1 |>.coprime_dvd_right h₁.2.1
  have haeq : a₁ = a₂ :=
    Nat.dvd_antisymm (hcop12.dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩)
      (hcop21.dvd_of_dvd_mul_right ⟨b₂, heq⟩)
  have ha1_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (Nat.pos_of_ne_zero h₁.1.2)
  have hbeq : b₁ = b₂ := Nat.mul_left_cancel ha1_pos (haeq ▸ heq)
  exact Prod.ext haeq hbeq

/-- Multiplicativity of `τ(n) = n.divisors.card` on coprime pairs. -/
private lemma card_divisors_mul_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    (m * n).divisors.card = m.divisors.card * n.divisors.card := by
  rw [divisors_mul_eq_image hcop, Finset.card_image_of_injOn (mul_injOn_divisors hcop),
    Finset.card_product]

/-- Multiplicativity of `F(n) = ∑_{d ∣ n} d * τ(d)` on coprime pairs. -/
theorem F_mul_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    F (m * n) = F m * F n := by
  unfold F
  rw [Finset.sum_mul_sum, ← Finset.sum_product', divisors_mul_eq_image hcop,
    Finset.sum_image (mul_injOn_divisors hcop)]
  refine Finset.sum_congr rfl fun ⟨d₁, d₂⟩ h => ?_
  rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h
  have hcopd : Nat.Coprime d₁ d₂ := hcop.coprime_dvd_left h.1.1 |>.coprime_dvd_right h.2.1
  rw [card_divisors_mul_coprime hcopd]
  ring

/-- Exact `τ(p ^ e) = e + 1` for prime `p`. -/
private lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

/-- Exact `F(p ^ e) = ∑_{j=0}^e (j + 1) * p^j` for prime `p`. -/
private lemma F_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    F (p ^ e) = ∑ j ∈ Finset.range (e + 1), (j + 1) * p ^ j := by
  unfold F
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.coeFn_mk, card_divisors_prime_pow hp j, mul_comm]

/-- Exact `a(p ^ e) = ∑_{j=0}^{e-1} (j + 1) * p^j` for prime `p` and `e ≥ 1`. -/
private lemma a_prime_pow {p : ℕ} (hp : p.Prime) {e : ℕ} (_he : 1 ≤ e) :
    a (p ^ e) = ∑ j ∈ Finset.range e, (j + 1) * p ^ j := by
  have hpos : 0 < p ^ e := pow_pos hp.pos e
  have h1 := a_add_self_eq_F hpos
  rw [F_prime_pow hp e, card_divisors_prime_pow hp e, Finset.sum_range_succ] at h1
  linarith

/-- For any prime `p`, `a p = 1 ≠ p`. -/
private lemma a_prime_ne {p : ℕ} (hp : p.Prime) : a p ≠ p := by
  have h := a_prime_pow hp (e := 1) (le_refl 1)
  simp only [pow_one, Finset.sum_range_one, zero_add, pow_zero, mul_one] at h
  have := hp.two_le
  omega

/-- **Theorem 1: Universal Multiplicative Prime-Power Obstruction:**
For EVERY `n > 0` with `a n = n` and EVERY prime `p ∣ n`, writing `e = n.factorization p` and
`m = n / p ^ e`, we have `e * m.divisors.card < p`! -/
theorem universal_prime_power_bound {n : ℕ} (hn : 0 < n) (ha : a n = n)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    n.factorization p * (n / p ^ (n.factorization p)).divisors.card < p := by
  set e := n.factorization p
  set m := n / p ^ e
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hn.ne' hpn
  have hnm : p ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn.ne')
  -- Consider the proper divisor d = p^(e - 1) * m = n / p!
  set d := p ^ (e - 1) * m
  have hpd : p * d = n := by
    calc p * d = p * p ^ (e - 1) * m := by ring
      _ = p ^ e * m := by
          rw [← pow_succ', show e - 1 + 1 = e by omega]
      _ = n := hnm
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [hd0, mul_zero] at hpd; omega
  have hd_gt1 : 1 < d := by
    by_contra hle
    have hd1 : d = 1 := by omega
    rw [hd1, mul_one] at hpd
    exact a_prime_ne hp (hpd ▸ ha)
  have h1_mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by nlinarith [hp.two_le]⟩
  have hd_mem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨p, by linarith⟩, by nlinarith [hp.two_le]⟩
  have hsub : ({1, d} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h1_mem
    · rw [Finset.mem_singleton.mp hx']; exact hd_mem
  have hsum_le : ∑ x ∈ ({1, d} : Finset ℕ), x * x.divisors.card ≤ a n :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : 1 ≠ d)] at hsum_le
  have h1_val : 1 * (1 : ℕ).divisors.card = 1 := by decide
  have hd_tau : d.divisors.card = e * m.divisors.card := by
    dsimp only [d]
    rw [card_divisors_mul_coprime (hcop.pow_left (e - 1)), card_divisors_prime_pow hp (e - 1),
      show e - 1 + 1 = e by omega]
  rw [h1_val, hd_tau, ha, ← hpd] at hsum_le
  -- Now 1 + d * (e * τ(m)) ≤ p * d with d > 0 ⇒ e * τ(m) < p!
  nlinarith

/-- **Theorem 2: No Even Solutions (50% of `ℕ`):** -/
theorem no_even_solution {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) : a n ≠ n := by
  intro ha
  have hbd := universal_prime_power_bound hn ha Nat.prime_two h2
  set e := n.factorization 2
  set m := n / 2 ^ e
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.ne' h2
  have hnm : 2 ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0); rw [this, mul_zero] at hnm; omega
  have htau_pos : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩⟩
  have he1 : e = 1 := by nlinarith
  have htau1 : m.divisors.card = 1 := by nlinarith
  have hm1 : m = 1 := by
    by_contra hmne
    have h2mem : ({1, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
      · rw [Finset.mem_singleton.mp hx']; exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm_pos.ne'⟩
    have := Finset.card_le_card h2mem
    rw [Finset.card_pair (by omega : 1 ≠ m)] at this
    omega
  rw [he1, hm1, pow_one, mul_one] at hnm
  subst hnm
  exact a_prime_ne Nat.prime_two ha

/-- Classification helper: `m > 0` has `τ(m) = 1 ↔ m = 1`. -/
private lemma card_divisors_eq_one_iff {m : ℕ} (hm : 0 < m) :
    m.divisors.card = 1 ↔ m = 1 := by
  constructor
  · intro h
    by_contra hne
    have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩
      · rw [Finset.mem_singleton.mp hx']; exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (by omega : 1 ≠ m)] at this
    omega
  · rintro rfl; decide

/-- Classification helper: `m > 0` has `τ(m) = 2 ↔ m.Prime`. -/
private lemma card_divisors_eq_two_iff {m : ℕ} (hm : 0 < m) :
    m.divisors.card = 2 ↔ m.Prime := by
  constructor
  · intro h
    have hne1 : m ≠ 1 := by rintro rfl; simp at h
    set q := m.minFac
    have hq : q.Prime := Nat.minFac_prime hne1
    have hqm : q ∣ m := Nat.minFac_dvd m
    by_contra hnotp
    have hq_lt : q < m := lt_of_le_of_ne (Nat.minFac_le hm) (fun heq => hnotp (heq ▸ hq))
    have hsub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact Nat.mem_divisors.mpr ⟨hqm, hm.ne'⟩
        · rw [Finset.mem_singleton.mp hx'']; exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩
    have hcard : ({1, q, m} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (by omega : q ≠ m)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have := hq.two_le; omega
    have := Finset.card_le_card hsub
    omega
  · intro hp
    have := card_divisors_prime_pow hp 1
    simpa using this

/-- Classification helper: `m > 0` with `τ(m) = 3` is `q ^ 2` for some prime `q`. -/
private lemma eq_prime_sq_of_card_divisors_eq_three {m : ℕ} (hm : 0 < m) (h : m.divisors.card = 3) :
    ∃ q : ℕ, q.Prime ∧ m = q ^ 2 := by
  have hne1 : m ≠ 1 := by rintro rfl; simp at h
  set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hne1
  set e := m.factorization q
  set r := m / q ^ e
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hq hm.ne' (Nat.minFac_dvd m)
  have hmr : q ^ e * r = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m q)
  have hcop : Nat.Coprime (q ^ e) r := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq hm.ne')).pow_left e
  rw [← hmr, card_divisors_mul_coprime hcop, card_divisors_prime_pow hq e] at h
  have hr_pos : 0 < r := by
    by_contra h0; have : r = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0); rw [this, mul_zero] at hmr; omega
  have hr_tau_pos : 1 ≤ r.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd r, hr_pos.ne'⟩⟩
  have he_le2 : e ≤ 2 := by nlinarith
  have he2 : e = 2 := by
    interval_cases e
    · omega
    · rfl
  have htau1 : r.divisors.card = 1 := by nlinarith
  have hr1 : r = 1 := (card_divisors_eq_one_iff hr_pos).mp htau1
  exact ⟨q, hq, by rw [← hmr, he2, hr1, mul_one]⟩

/-- Classification helper: `m > 0` with `τ(m) = 4` is either `q ^ 3` or `q * r` (`q, r` distinct primes). -/
private lemma classify_card_divisors_eq_four {m : ℕ} (hm : 0 < m) (h : m.divisors.card = 4) :
    (∃ q : ℕ, q.Prime ∧ m = q ^ 3) ∨ (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r) := by
  have hne1 : m ≠ 1 := by rintro rfl; simp at h
  set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hne1
  set e := m.factorization q
  set r := m / q ^ e
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hq hm.ne' (Nat.minFac_dvd m)
  have hmr : q ^ e * r = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m q)
  have hndvd : ¬ q ∣ r := Nat.not_dvd_ordCompl hq hm.ne'
  have hcop : Nat.Coprime (q ^ e) r := (hq.coprime_iff_not_dvd.mpr hndvd).pow_left e
  rw [← hmr, card_divisors_mul_coprime hcop, card_divisors_prime_pow hq e] at h
  have hr_pos : 0 < r := by
    by_contra h0; have : r = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0); rw [this, mul_zero] at hmr; omega
  have hr_tau_pos : 1 ≤ r.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd r, hr_pos.ne'⟩⟩
  have hcases : (e = 3 ∧ r.divisors.card = 1) ∨ (e = 1 ∧ r.divisors.card = 2) := by
    have : e ≤ 3 := by nlinarith
    interval_cases e
    · right; exact ⟨rfl, by omega⟩
    · omega
    · left; exact ⟨rfl, by omega⟩
  rcases hcases with ⟨he3, htau1⟩ | ⟨he1, htau2⟩
  · left
    have hr1 : r = 1 := (card_divisors_eq_one_iff hr_pos).mp htau1
    exact ⟨q, hq, by rw [← hmr, he3, hr1, mul_one]⟩
  · right
    have hrp : r.Prime := (card_divisors_eq_two_iff hr_pos).mp htau2
    have hqr : q ≠ r := fun heq => hndvd (heq ▸ dvd_refl q)
    exact ⟨q, r, hq, hrp, hqr, by rw [← hmr, he1, pow_one]⟩

/-- **Theorem 3: Unique Semiprime Solution (`n = p * q`, `p ≠ q` primes) is `21`:** -/
theorem semiprime_iff_21 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    a (p * q) = p * q ↔ p * q = 21 := by
  constructor
  · intro ha
    have hpos : 0 < p * q := mul_pos hp.pos hq.pos
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
    have heq := (a_eq_self_iff_F hpos).mp ha
    rw [F_mul_coprime hcop, card_divisors_mul_coprime hcop] at heq
    have hFp : F p = 1 + 2 * p := by
      have := F_prime_pow hp 1
      simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        mul_one] at this
      linarith
    have hFq : F q = 1 + 2 * q := by
      have := F_prime_pow hq 1
      simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        mul_one] at this
      linarith
    have htp : p.divisors.card = 2 := (card_divisors_eq_two_iff hp.pos).mpr hp
    have htq : q.divisors.card = 2 := (card_divisors_eq_two_iff hq.pos).mpr hq
    rw [hFp, hFq, htp, htq] at heq
    have hfac : (p - 2) * (q - 2) = 5 := by
      have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      zify [hp2, hq2]
      linarith
    have hq1 : 1 ≤ q - 2 := by
      by_contra h0
      have : q - 2 = 0 := by omega
      rw [this, mul_zero] at hfac; omega
    have hle5 : p - 2 ≤ 5 := by nlinarith
    have hp_le7 : p ≤ 7 := by omega
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p <;> omega
  · intro h21; rw [h21]; exact a_21

/-- **Theorem 4: Unique Multiple of `3` is `n = 21` (+16.67% of `ℕ`):** -/
theorem multiple_of_three_iff_21 {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    a n = n ↔ n = 21 := by
  constructor
  · intro ha
    have hbd := universal_prime_power_bound hn ha Nat.prime_three h3
    set e := n.factorization 3
    set m := n / 3 ^ e
    have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn.ne' h3
    have hnm : 3 ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 3)
    have hndvd : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hn.ne'
    have hm_pos : 0 < m := by
      by_contra h0; have : m = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0); rw [this, mul_zero] at hnm; omega
    have htau_pos : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩⟩
    have he_le : e ≤ 2 := by nlinarith
    interval_cases e
    · have htau_le : m.divisors.card ≤ 2 := by omega
      interval_cases ht : m.divisors.card
      · have hm1 : m = 1 := (card_divisors_eq_one_iff hm_pos).mp ht
        rw [pow_one, hm1, mul_one] at hnm
        subst hnm
        exact absurd ha (by decide)
      · have hmp : m.Prime := (card_divisors_eq_two_iff hm_pos).mp ht
        have hne : 3 ≠ m := fun heq => hndvd (heq ▸ dvd_refl 3)
        rw [pow_one] at hnm
        rw [← hnm] at ha ⊢
        exact (semiprime_iff_21 Nat.prime_three hmp hne).mp ha
    · have htau1 : m.divisors.card = 1 := by nlinarith
      have hm1 : m = 1 := (card_divisors_eq_one_iff hm_pos).mp htau1
      rw [hm1, mul_one] at hnm
      subst hnm
      exact absurd ha (by decide)
  · rintro rfl; exact a_21

/-- **Theorem 5: No Multiples of `5` (+6.67% of `ℕ` — Total Density `11/15 = 73.33%`):** -/
theorem no_multiple_of_five {n : ℕ} (hn : 0 < n) (h5 : 5 ∣ n) : a n ≠ n := by
  intro ha
  have hp5 : Nat.Prime 5 := by norm_num
  have hbd := universal_prime_power_bound hn ha hp5 h5
  set e := n.factorization 5
  set m := n / 5 ^ e
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp5 hn.ne' h5
  have hnm : 5 ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 5)
  have hndvd : ¬ 5 ∣ m := Nat.not_dvd_ordCompl hp5 hn.ne'
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0); rw [this, mul_zero] at hnm; omega
  have htau_pos : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩⟩
  have hF5 : F 5 = 11 := by
    have := F_prime_pow hp5 1
    simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num at this; exact this
  have hF25 : F (5 ^ 2) = 86 := by
    have := F_prime_pow hp5 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num at this; exact this
  -- Case split on τ(m) ∈ {1, 2, 3, 4}!
  have htau_le4 : m.divisors.card ≤ 4 := by nlinarith
  interval_cases ht : m.divisors.card
  · -- τ(m) = 1 ⇒ m = 1, e ∈ {1, 2, 3, 4}
    have hm1 : m = 1 := (card_divisors_eq_one_iff hm_pos).mp ht
    rw [hm1, mul_one] at hnm
    have he_le4 : e ≤ 4 := by omega
    rw [← hnm] at ha
    interval_cases e
    · exact absurd ha (by decide)
    · exact absurd ha (by decide)
    · have : a (5 ^ 3) = 86 := by
        rw [a_prime_pow hp5 (by decide)]
        simp [Finset.sum_range_succ]
      omega
    · have : a (5 ^ 4) = 586 := by
        rw [a_prime_pow hp5 (by decide)]
        simp [Finset.sum_range_succ]
      omega
  · -- τ(m) = 2 ⇒ m = q prime, e ∈ {1, 2}
    have hmp : m.Prime := (card_divisors_eq_two_iff hm_pos).mp ht
    have hne : 5 ≠ m := fun heq => hndvd (heq ▸ dvd_refl 5)
    have hcop : Nat.Coprime 5 m := (Nat.coprime_primes hp5 hmp).mpr hne
    have hFm : F m = 1 + 2 * m := by
      have := F_prime_pow hmp 1
      simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        mul_one] at this
      linarith
    have he_le2 : e ≤ 2 := by omega
    interval_cases e
    · rw [pow_one] at hnm
      rw [← hnm] at ha
      have h21 := (semiprime_iff_21 hp5 hmp hne).mp ha
      omega
    · rw [← hnm] at ha
      have hF := (a_eq_self_iff_F (by positivity)).mp ha
      rw [F_mul_coprime (hcop.pow_left 2), card_divisors_mul_coprime (hcop.pow_left 2),
        hF25, hFm, card_divisors_prime_pow hp5 2, ht] at hF
      omega
  · -- τ(m) = 3 ⇒ m = q^2, e = 1: 2 * q^2 - 22 * q - 11 = 0 (mod 2 obstruction!)
    have he1 : e = 1 := by omega
    obtain ⟨q, hq, hmq⟩ := eq_prime_sq_of_card_divisors_eq_three hm_pos ht
    rw [hmq] at hndvd hnm ht
    have hne : 5 ≠ q := fun heq => hndvd (heq ▸ dvd_pow_self 5 (by decide))
    have hcop : Nat.Coprime 5 (q ^ 2) := ((Nat.coprime_primes hp5 hq).mpr hne).pow_right 2
    have hFq2 : F (q ^ 2) = 1 + 2 * q + 3 * q ^ 2 := by
      have := F_prime_pow hq 2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        mul_one, pow_one] at this
      linarith
    rw [he1, pow_one] at hnm
    rw [← hnm] at ha
    have hF := (a_eq_self_iff_F (mul_pos hp5.pos (pow_pos hq.pos 2))).mp ha
    rw [F_mul_coprime hcop, card_divisors_mul_coprime hcop, hF5, hFq2,
      (card_divisors_eq_two_iff hp5.pos).mpr hp5, ht] at hF
    -- hF : 11 * (1 + 2*q + 3*q^2) = 5 * q^2 * 7 = 35 * q^2 ⇒ 2 * q^2 = 22 * q + 11 (parity!)
    omega
  · -- τ(m) = 4 ⇒ e = 1, m = q^3 or m = q * r (BOTH killed modulo 11!)
    have he1 : e = 1 := by omega
    rw [he1, pow_one] at hnm
    rcases classify_card_divisors_eq_four hm_pos ht with ⟨q, hq, hmq⟩ | ⟨q, r, hq, hr, hqr, hmq⟩
    · rw [hmq] at hndvd hnm ht
      have hne : 5 ≠ q := fun heq => hndvd (heq ▸ dvd_pow_self 5 (by decide))
      have hcop : Nat.Coprime 5 (q ^ 3) := ((Nat.coprime_primes hp5 hq).mpr hne).pow_right 3
      have hFq3 : F (q ^ 3) = 1 + 2 * q + 3 * q ^ 2 + 4 * q ^ 3 := by
        have := F_prime_pow hq 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          mul_one, pow_one] at this
        linarith
      rw [← hnm] at ha
      have hF := (a_eq_self_iff_F (mul_pos hp5.pos (pow_pos hq.pos 3))).mp ha
      rw [F_mul_coprime hcop, card_divisors_mul_coprime hcop, hF5, hFq3,
        (card_divisors_eq_two_iff hp5.pos).mpr hp5, ht] at hF
      have h11 : 11 + q * (22 + 33 * q) = q * q ^ 2 := by linarith
      have hdvd11 : q ∣ 11 := by
        have := Nat.dvd_sub (⟨q ^ 2, rfl⟩ : q ∣ q * q ^ 2) (⟨22 + 33 * q, rfl⟩ : q ∣ q * (22 + 33 * q))
        rw [← h11, Nat.add_sub_cancel] at this
        exact this
      have hqeq : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hdvd11
      subst hqeq
      norm_num at hF
    · rw [hmq] at hndvd hnm ht
      have h5q : 5 ≠ q := fun heq => hndvd (heq ▸ dvd_mul_right 5 r)
      have h5r : 5 ≠ r := fun heq => hndvd (heq ▸ dvd_mul_left 5 q)
      have hcop5 : Nat.Coprime 5 (q * r) :=
        ((Nat.coprime_primes hp5 hq).mpr h5q).mul_right ((Nat.coprime_primes hp5 hr).mpr h5r)
      have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
      have hFq : F q = 1 + 2 * q := by
        have := F_prime_pow hq 1
        simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          mul_one] at this; linarith
      have hFr : F r = 1 + 2 * r := by
        have := F_prime_pow hr 1
        simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          mul_one] at this; linarith
      rw [← hnm] at ha
      have hF := (a_eq_self_iff_F (mul_pos hp5.pos (mul_pos hq.pos hr.pos))).mp ha
      rw [F_mul_coprime hcop5, F_mul_coprime hcopqr, card_divisors_mul_coprime hcop5,
        hF5, hFq, hFr, (card_divisors_eq_two_iff hp5.pos).mpr hp5, ht] at hF
      have h11dvd : 11 ∣ q * r := ⟨2 * q + 2 * r + 1, by linarith⟩
      have h11p : Nat.Prime 11 := by norm_num
      rcases h11p.dvd_mul.mp h11dvd with hq11 | hr11
      · have hqeq : q = 11 := ((Nat.prime_dvd_prime_iff_eq h11p hq).mp hq11).symm
        subst hqeq; linarith
      · have hreq : r = 11 := ((Nat.prime_dvd_prime_iff_eq h11p hr).mp hr11).symm
        subst hreq; linarith

/-- **Theorem 6: Combined Density `11/15 = 73.33%` Obstruction:**
For EVERY positive integer `n` divisible by `2`, `3`, or `5`, `a n = n ↔ n = 21`! -/
theorem density_11_15_obstruction {n : ℕ} (hn : 0 < n) (hdvd : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n) :
    a n = n ↔ n = 21 := by
  rcases hdvd with h2 | h3 | h5
  · exact ⟨fun ha => absurd ha (no_even_solution hn h2), fun h21 => by omega⟩
  · exact multiple_of_three_iff_21 hn h3
  · exact ⟨fun ha => absurd ha (no_multiple_of_five hn h5), fun h21 => by omega⟩

/-- **Theorem 7: Zero Prime-Power Solutions (`∀ p e, p.Prime → a (p^e) ≠ p^e`):** -/
theorem no_prime_power_solution {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a (p ^ e) ≠ p ^ e := by
  rcases e with _ | e'
  · rw [pow_zero]; decide
  · intro ha
    have hpos : 0 < p ^ (e' + 1) := pow_pos hp.pos _
    have hbd := universal_prime_power_bound hpos ha hp (dvd_pow_self p (Nat.succ_ne_zero e'))
    rw [hp.factorization_pow, Finsupp.single_eq_same, Nat.div_self hpos] at hbd
    have hlt : e' + 1 < p := by simpa using hbd
    -- Since e' + 1 < p, we prove a(p^(e'+1)) < p^(e'+1)!
    rw [a_prime_pow hp (by omega)] at ha
    cases e' with
    | zero =>
      simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, pow_one] at ha
      have := hp.two_le; omega
    | succ k =>
      -- Split off last term (k + 1) * p^k; bound tail ∑_{j=0}^{k-1} (j + 1) * p^j < p^k!
      rw [Finset.sum_range_succ] at ha
      have htail : (p - 1) * ∑ j ∈ Finset.range (k + 1), (j + 1) * p ^ j < (p - 1) * p ^ (k + 1) := by
        have hle1 : ∑ j ∈ Finset.range (k + 1), (j + 1) * p ^ j ≤
            (k + 1) * ∑ j ∈ Finset.range (k + 1), p ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          exact Nat.mul_le_mul_right _ (by omega)
        have hgeom : (p - 1) * ∑ j ∈ Finset.range (k + 1), p ^ j = p ^ (k + 1) - 1 := by
          have hp1 : 1 ≤ p := hp.one_lt.le
          have hgen : ∀ n : ℕ, (p - 1) * ∑ j ∈ Finset.range n, p ^ j + 1 = p ^ n := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ']
              have : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
                have := Nat.sub_add_cancel hp1
                calc (p - 1) * p ^ n + p ^ n = ((p - 1) + 1) * p ^ n := by ring
                  _ = p * p ^ n := by rw [this]
              linarith
          have h := hgen (k + 1)
          omega
        have hle2 : (p - 1) * ∑ j ∈ Finset.range (k + 1), (j + 1) * p ^ j ≤
            (k + 1) * (p ^ (k + 1) - 1) := by
          calc (p - 1) * ∑ j ∈ Finset.range (k + 1), (j + 1) * p ^ j
              ≤ (p - 1) * ((k + 1) * ∑ j ∈ Finset.range (k + 1), p ^ j) := Nat.mul_le_mul_left _ hle1
            _ = (k + 1) * ((p - 1) * ∑ j ∈ Finset.range (k + 1), p ^ j) := by ring
            _ = (k + 1) * (p ^ (k + 1) - 1) := by rw [hgeom]
        have hk_lt : k + 1 < p - 1 := by omega
        have hp_pow_pos : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
        have hstrict : (k + 1) * (p ^ (k + 1) - 1) < (p - 1) * p ^ (k + 1) := by
          have : (k + 1) * (p ^ (k + 1) - 1) ≤ (k + 1) * p ^ (k + 1) :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          have : (k + 1) * p ^ (k + 1) < (p - 1) * p ^ (k + 1) :=
            Nat.mul_lt_mul_of_pos_right hk_lt (by omega)
          omega
        omega
      have htail' : ∑ j ∈ Finset.range (k + 1), (j + 1) * p ^ j < p ^ (k + 1) :=
        Nat.lt_of_mul_lt_mul_left htail
      have hsplit : p ^ (k + 1 + 1) = p * p ^ (k + 1) := by rw [pow_succ']
      have hge : (k + 2 + 1) * p ^ (k + 1) ≤ p * p ^ (k + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith

/-- **Theorem 8: Zero `p ^ 2 * q` Solutions (`p ≠ q` primes):** -/
theorem no_prime_sq_mul_prime_solution {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    a (p ^ 2 * q) ≠ p ^ 2 * q := by
  intro ha
  have hpos : 0 < p ^ 2 * q := mul_pos (pow_pos hp.pos 2) hq.pos
  have hcop : Nat.Coprime (p ^ 2) q := ((Nat.coprime_primes hp hq).mpr hne).pow_left 2
  have hF := (a_eq_self_iff_F hpos).mp ha
  have hFp2 : F (p ^ 2) = 1 + 2 * p + 3 * p ^ 2 := by
    have := F_prime_pow hp 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      mul_one, pow_one] at this
    linarith
  have hFq : F q = 1 + 2 * q := by
    have := F_prime_pow hq 1
    simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      mul_one] at this
    linarith
  rw [F_mul_coprime hcop, card_divisors_mul_coprime hcop, hFp2, hFq,
    card_divisors_prime_pow hp 2, (card_divisors_eq_two_iff hq.pos).mpr hq] at hF
  -- Exact Diophantine equation: (1 + 2*p + 3*p^2) * (1 + 2*q) = 7 * p^2 * q
  -- Equivalently: q * (p^2 - 4*p - 2) = 3*p^2 + 2*p + 1!
  by_cases hp19 : 19 ≤ p
  · -- For p ≥ 19: 3 * (p^2 - 4*p - 2) < 3*p^2 + 2*p + 1 < 4 * (p^2 - 4*p - 2), so 3 < q < 4!
    have hq_gt3 : 3 < q := by nlinarith
    have hq_lt4 : q < 4 := by
      by_contra hge4
      push Not at hge4
      have h1 : (p : ℤ) ^ 2 - 4 * (p : ℤ) - 2 > 0 := by nlinarith
      have h2 : 4 * ((p : ℤ) ^ 2 - 4 * (p : ℤ) - 2) ≤ (q : ℤ) * ((p : ℤ) ^ 2 - 4 * (p : ℤ) - 2) := by
        nlinarith
      have h3 : (q : ℤ) * ((p : ℤ) ^ 2 - 4 * (p : ℤ) - 2) = 3 * (p : ℤ) ^ 2 + 2 * (p : ℤ) + 1 := by
        zify at hF; linarith
      nlinarith
    omega
  · have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    all_goals
      try (norm_num at hp)
      try (omega)
    -- Remaining prime cases p ∈ {2, 3, 5, 7, 11, 13, 17}: linear equation in q, all have no ℕ solution!
    -- Wait: omega ALREADY closed all linear ones where coefficients fail divisibility!

/-- Helper: `2 ^ m.primeFactors.card ≤ m.divisors.card` for all `m > 0`. -/
private lemma two_pow_omega_le_card_divisors : ∀ m : ℕ, 0 < m →
    2 ^ m.primeFactors.card ≤ m.divisors.card := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · subst h1; simp
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      set e := m.factorization p
      set r := m / p ^ e
      have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hm.ne' (Nat.minFac_dvd m)
      have hmr : p ^ e * r = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hndvd : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hm.ne'
      have hr_pos : 0 < r := by
        by_contra h0; have : r = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0); rw [this, mul_zero] at hmr; omega
      have hcop : Nat.Coprime (p ^ e) r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hr_lt : r < m := by
        have hp2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      have hpf_eq : m.primeFactors = insert p r.primeFactors := by
        ext q
        simp only [Nat.mem_primeFactors, Finset.mem_insert]
        constructor
        · rintro ⟨hq, hqm, _⟩
          by_cases hqp : q = p
          · left; exact hqp
          · right
            have hqcop : Nat.Coprime q (p ^ e) :=
              ((Nat.coprime_primes hq hp).mpr hqp).pow_right e
            rw [← hmr] at hqm
            exact ⟨hq, hqcop.dvd_of_dvd_mul_left hqm, hr_pos.ne'⟩
        · rintro (rfl | ⟨hq, hqr, _⟩)
          · exact ⟨hp, Nat.minFac_dvd m, hm.ne'⟩
          · exact ⟨hq, dvd_trans hqr (hmr ▸ dvd_mul_left r (p ^ e)), hm.ne'⟩
      have hp_notmem : p ∉ r.primeFactors := by
        simp [Nat.mem_primeFactors, hndvd]
      rw [hpf_eq, Finset.card_insert_of_notMem hp_notmem, pow_succ', ← hmr,
        card_divisors_mul_coprime hcop, card_divisors_prime_pow hp e]
      have hih := ih r hr_lt hr_pos
      have he2 : 2 ≤ e + 1 := by omega
      exact Nat.mul_le_mul he2 hih

/-- **Theorem 9: Exponential Minimum Prime Factor Lower Bound (`2 ^ (ω(n) - 1) < p`):**
For EVERY `n > 0` with `a n = n` and EVERY prime `p ∣ n`, `2 ^ (n.primeFactors.card - 1) < p`! -/
theorem min_prime_factor_exp_bound {n : ℕ} (hn : 0 < n) (ha : a n = n)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    2 ^ (n.primeFactors.card - 1) < p := by
  have hbd := universal_prime_power_bound hn ha hp hpn
  set e := n.factorization p
  set m := n / p ^ e
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hn.ne' hpn
  have hnm : p ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0); rw [this, mul_zero] at hnm; omega
  have hpf_eq : n.primeFactors = insert p m.primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hqn, _⟩
      by_cases hqp : q = p
      · left; exact hqp
      · right
        have hqcop : Nat.Coprime q (p ^ e) := ((Nat.coprime_primes hq hp).mpr hqp).pow_right e
        rw [← hnm] at hqn
        exact ⟨hq, hqcop.dvd_of_dvd_mul_left hqn, hm_pos.ne'⟩
    · rintro (rfl | ⟨hq, hqm, _⟩)
      · exact ⟨hp, hpn, hn.ne'⟩
      · exact ⟨hq, dvd_trans hqm (hnm ▸ dvd_mul_left m (p ^ e)), hn.ne'⟩
  have hp_notmem : p ∉ m.primeFactors := by simp [Nat.mem_primeFactors, hndvd]
  rw [hpf_eq, Finset.card_insert_of_notMem hp_notmem, Nat.add_sub_cancel]
  have hexp := two_pow_omega_le_card_divisors m hm_pos
  have htau_le : m.divisors.card ≤ e * m.divisors.card := Nat.le_mul_of_pos_left _ he_pos
  omega

#print axioms a_21
#print axioms F_mul_coprime
#print axioms universal_prime_power_bound
#print axioms no_even_solution
#print axioms semiprime_iff_21
#print axioms multiple_of_three_iff_21
#print axioms no_multiple_of_five
#print axioms density_11_15_obstruction
#print axioms no_prime_power_solution
#print axioms no_prime_sq_mul_prime_solution
#print axioms min_prime_factor_exp_bound

end Discoveries2026.OeisA245211DivisorTauObstruction
