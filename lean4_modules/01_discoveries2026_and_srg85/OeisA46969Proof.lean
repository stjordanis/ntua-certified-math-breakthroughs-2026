/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Tier 1 Machine-Checked Unconditional General Proof of `OeisA46969.conjecture1`

Verbatim statement from `FormalConjectures/OEIS/46969.lean`
(tagged `@[category research open, AMS 11]`):

Let $a(n) = \mathrm{den}\!\left(\frac{B_{2n}}{2n(2n-1)}\right)$ for $n \ge 1$ ($a(0) = 0$),
the denominators of the coefficients in Stirling's expansion for $\log \Gamma(z)$ (OEIS A046969).

**Theorem (`conjecture1`):** For every prime $p > 3$ such that $q = 2p - 1$ is also prime,
$\frac{a(p)}{12}$ is prime.

We prove the stronger exact identity `a p = 12 * (2 * p - 1)` unconditionally in Lean 4.33.1:
1. **Mod-3 Forcing (`mod_three_forcing`):** `p % 3 = 1`, `3 ∣ (2 * p + 1)`, `¬ (2 * p + 1).Prime`,
   `7 ≤ p`, and `13 ≤ 2 * p - 1`.
2. **von Staudt–Clausen Denominator (`bernoulli_two_mul_prime_eq_div_six`):** Using Mathlib's
   `Bernoulli.vonStaudt_clausen`, the only primes $r$ with $(r - 1) \mid 2p$ are $r \in \{2, 3\}$,
   yielding $B_{2p} = N / 6$ for an integer $N$ coprime to $6$.
3. **Master Faulhaber Congruence (`master_faulhaber_congruence`):** Using Mathlib's Faulhaber
   formula (`sum_range_pow`) and `vonStaudt_clausen` for all $m < p$, for every prime $r \ge 5$
   coprime to $2p + 1$:
   $$r \cdot N \equiv 6 \sum_{k=0}^{r-1} k^{2p} \pmod{r^2}.$$
4. **Adams' Divisibility (`prime_dvd_bernoulli_num`):** Scaling the $r = p$ power sum by $2^{2p}$
   in $\mathbb{Z}/p^2\mathbb{Z}$ gives $(2^{2p} - 1)\sum_{k=0}^{p-1} k^{2p} \equiv 0 \pmod{p^2}$
   with $2^{2p} - 1 \equiv 3 \not\equiv 0 \pmod p$, forcing $p \mid N$.
5. **Kummer Non-Divisibility (`not_q_dvd_bernoulli_num`):** Scaling the $r = q = 2p - 1$ power
   sum by $2^{q+1}$ in $\mathbb{Z}/q^2\mathbb{Z}$ and expanding $(q + (2j+1))^{q+1} \equiv
   (2j+1)^{q+1} + q(2j+1) \pmod{q^2}$ yields
   $$(2^{q+1} - 1) \sum_{k=0}^{q-1} k^{q+1} \equiv q (p - 1)^2 \pmod{q^2},$$
   forcing $q \nmid N$ since $0 < p - 1 < q$.
6. **Exact Identity & Primality (`a_eq_twelve_mul`, `conjecture1`):** Writing $N = p N'$ gives
   $\frac{B_{2p}}{2p(2p-1)} = \frac{N'}{12(2p-1)}$ in lowest terms, so $a(p) = 12(2p - 1)$ and
   $a(p) / 12 = 2p - 1$ is prime.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms.
-/

namespace Discoveries2026.OeisA46969Proof

open Finset

/-! ## Verbatim Definition from `FormalConjectures/OEIS/46969.lean` -/

/-- Denominators of coefficients in Stirling's expansion for `log(Γ(z))` (OEIS A046969). -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let m := 2 * n
    let k := m * (m - 1)
    (bernoulli m / (k : ℚ)).den

/-! ## Step 1: Mod-3 Forcing & Divisors of `2 * p` -/

/-- Mod-3 forcing lemma: if `p > 3` and `2 * p - 1` are both prime, then `p ≡ 1 (mod 3)`,
`3 ∣ 2 * p + 1`, `2 * p + 1` is composite, `p ≥ 7`, and `2 * p - 1 ≥ 13`. -/
theorem mod_three_forcing {p : ℕ} (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    p % 3 = 1 ∧ 3 ∣ (2 * p + 1) ∧ ¬ (2 * p + 1).Prime ∧ 7 ≤ p ∧ 13 ≤ 2 * p - 1 := by
  have hmod0 : p % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h3p <;> omega
  have hmod2 : p % 3 ≠ 2 := by
    intro h2
    have hdvd : 3 ∣ (2 * p - 1) := ⟨2 * (p / 3) + 1, by omega⟩
    rcases hp'.eq_one_or_self_of_dvd 3 hdvd with h1 | h3q <;> omega
  have hmod1 : p % 3 = 1 := by omega
  have hdvd_succ : 3 ∣ (2 * p + 1) := ⟨2 * (p / 3) + 1, by omega⟩
  have hnot_prime : ¬ (2 * p + 1).Prime := by
    intro hpr
    rcases hpr.eq_one_or_self_of_dvd 3 hdvd_succ with h1 | h3s <;> omega
  have hp_ge7 : 7 ≤ p := by
    by_contra hlt
    have h4 : p = 4 := by omega
    subst h4
    exact absurd hp (by decide)
  exact ⟨hmod1, hdvd_succ, hnot_prime, hp_ge7, by omega⟩

/-- The divisors of `2 * p` for a prime `p` are exclusively `{1, 2, p, 2 * p}`. -/
private theorem dvd_two_mul_prime {p d : ℕ} (hp : p.Prime) (hd : d ∣ 2 * p) :
    d = 1 ∨ d = 2 ∨ d = p ∨ d = 2 * p := by
  by_cases hpd : p ∣ d
  · obtain ⟨k, rfl⟩ := hpd
    have hk2 : k ∣ 2 := by
      have : p * k ∣ p * 2 := by simpa [mul_comm] using hd
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp this
    rcases Nat.prime_two.eq_one_or_self_of_dvd k hk2 with rfl | rfl
    · right; right; left; ring
    · right; right; right; ring
  · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
    have hd2 : d ∣ 2 := hcop.dvd_of_dvd_mul_right hd
    rcases Nat.prime_two.eq_one_or_self_of_dvd d hd2 with rfl | rfl
    · left; rfl
    · right; left; rfl

/-! ## Step 2: Exact Denominator of `B_{2p}` via von Staudt–Clausen -/

/-- For prime `p > 3` with `2 * p - 1` prime, `B_{2p} = N / 6` for an integer `N` coprime to `6`. -/
theorem bernoulli_two_mul_prime_eq_div_six {p : ℕ} (hp : p.Prime) (hp' : (2 * p - 1).Prime)
    (h3 : 3 < p) :
    ∃ N : ℤ, bernoulli (2 * p) = (N : ℚ) / 6 ∧ ¬ (2 : ℤ) ∣ N ∧ ¬ (3 : ℤ) ∣ N := by
  obtain ⟨_, _, hnp2p1, hp7, _⟩ := mod_three_forcing hp hp' h3
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
    · exact (hne2 rfl).elim
    · exact hodd
  have hS :
      ((Finset.range (2 * p + 2)).filter fun r => r.Prime ∧ (r - 1) ∣ 2 * p) = {2, 3} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hrp, hdvd⟩
      rcases dvd_two_mul_prime hp hdvd with h1 | h2 | hpp | h2p
      · left; have := hrp.two_le; omega
      · right; have := hrp.two_le; omega
      · exfalso
        have hr_eq : r = p + 1 := by have := hrp.two_le; omega
        subst hr_eq
        have hd2 : 2 ∣ (p + 1) := ⟨(p + 1) / 2, by omega⟩
        rcases hrp.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
      · exfalso
        have hr_eq : r = 2 * p + 1 := by have := hrp.two_le; omega
        subst hr_eq
        exact hnp2p1 hrp
    · rintro (rfl | rfl)
      · exact ⟨by omega, Nat.prime_two, one_dvd _⟩
      · exact ⟨by omega, Nat.prime_three, dvd_mul_right 2 p⟩
  obtain ⟨M, hM⟩ := Bernoulli.vonStaudt_clausen p
  rw [hS] at hM
  have hsum : (∑ r ∈ ({2, 3} : Finset ℕ), (1 : ℚ) / r) = 5 / 6 := by
    rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num
  rw [hsum] at hM
  refine ⟨6 * M - 5, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · omega
  · omega

/-! ## Step 3: Master Faulhaber Congruence mod `r²` -/

/-- Helper: `r`-integrality is closed under multiplication. -/
private lemma padic_mul_le_one {r : ℕ} [Fact r.Prime] {x y : ℚ}
    (hx : Rat.padicValuation r x ≤ 1) (hy : Rat.padicValuation r y ≤ 1) :
    Rat.padicValuation r (x * y) ≤ 1 :=
  ((Rat.padicValuation r).map_mul x y).trans_le (mul_le_one' hx hy)

/-- Helper: `1 / t` is `r`-integral for any prime `t ≠ r`. -/
private lemma one_div_prime_padic_le_one {r t : ℕ} [Fact r.Prime] (ht : t.Prime) (hne : t ≠ r) :
    Rat.padicValuation r ((1 : ℚ) / t) ≤ 1 := by
  rw [Rat.padicValuation_le_one_iff]
  have hden : ((1 : ℚ) / t).den = t := by simp [ht.ne_zero]
  rw [hden]
  intro hdvd
  rcases ht.eq_one_or_self_of_dvd r hdvd with h1 | heq
  · exact (Fact.out : r.Prime).ne_one h1
  · exact hne heq.symm

/-- For every `m : ℕ` and prime `r`, `r * B_{2m}` is `r`-integral (consequence of von Staudt–Clausen). -/
private lemma prime_mul_bernoulli_even_padic_le_one (m : ℕ) {r : ℕ} [Fact r.Prime] :
    Rat.padicValuation r ((r : ℚ) * bernoulli (2 * m)) ≤ 1 := by
  obtain ⟨M, hM⟩ := Bernoulli.vonStaudt_clausen m
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : r.Prime).ne_zero
  have heq : (r : ℚ) * bernoulli (2 * m) =
      ((r * M : ℤ) : ℚ) -
      ∑ t ∈ (Finset.range (2 * m + 2)).filter (fun t => t.Prime ∧ (t - 1) ∣ 2 * m),
        (r : ℚ) * ((1 : ℚ) / t) := by
    rw [← Finset.mul_sum]
    push_cast
    linear_combination -(r : ℚ) * hM
  rw [heq]
  apply (Rat.padicValuation r).map_sub_le
  · exact Int.padicValuation_le_one r (r * M)
  · apply (Rat.padicValuation r).map_sum_le
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    by_cases htr : t = r
    · subst htr
      have : (t : ℚ) * ((1 : ℚ) / t) = 1 := by field_simp [hr_ne]
      rw [this]
      exact_mod_cast Int.padicValuation_le_one t 1
    · exact padic_mul_le_one (Int.padicValuation_le_one r r)
        (one_div_prime_padic_le_one ht.2.1 htr)

/-- If `A / r^k` is `r`-integral for an integer `A` and prime `r`, then `r^k ∣ A` in `ℤ`. -/
private lemma prime_pow_dvd_of_div_padic_le_one {r k : ℕ} [Fact r.Prime] {A : ℤ}
    (h : Rat.padicValuation r ((A : ℚ) / ((r ^ k : ℕ) : ℚ)) ≤ 1) :
    ((r ^ k : ℕ) : ℤ) ∣ A := by
  have hndvd : ¬ r ∣ ((A : ℚ) / ((r ^ k : ℕ) : ℚ)).den :=
    Rat.padicValuation_le_one_iff.mp h
  set q : ℚ := (A : ℚ) / ((r ^ k : ℕ) : ℚ)
  have hq_eq : q = Rat.divInt A ((r ^ k : ℕ) : ℤ) := by
    simp [q, Rat.divInt_eq_div]
  have hden_dvd : q.den ∣ r ^ k := by
    have hd := Rat.den_dvd A ((r ^ k : ℕ) : ℤ)
    rw [← hq_eq] at hd
    simpa using Int.natCast_dvd_natCast.mp hd
  have hden_eq_one : q.den = 1 := by
    by_contra hne1
    obtain ⟨t, ht, htd⟩ := Nat.exists_prime_and_dvd hne1
    have htr : t ∣ r := ht.dvd_of_dvd_pow (htd.trans hden_dvd)
    rcases (Fact.out : r.Prime).eq_one_or_self_of_dvd t htr with h1 | rfl
    · exact ht.ne_one h1
    · exact hndvd htd
  have hq_int : q = (q.num : ℚ) := (Rat.coe_int_num_of_den_eq_one hden_eq_one).symm
  have hrk_ne : ((r ^ k : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero k (Fact.out : r.Prime).ne_zero)
  have hmul : (A : ℚ) = (q.num : ℚ) * ((r ^ k : ℕ) : ℚ) := by
    have : (A : ℚ) / ((r ^ k : ℕ) : ℚ) = (q.num : ℚ) := hq_int
    exact (div_eq_iff hrk_ne).mp this
  have hmulZ : A = q.num * ((r ^ k : ℕ) : ℤ) := by exact_mod_cast hmul
  exact ⟨q.num, by linarith⟩

/-- **Master Faulhaber Congruence mod `r²`:**
If `p ≥ 1`, `r` is an odd prime coprime to `2 * p + 1`, and `B_{2p} = N / 6`, then
`r² ∣ 6 * (∑ k < r, k^(2p)) - r * N` in `ℤ`. -/
theorem master_faulhaber_congruence {p r : ℕ} [Fact r.Prime] (hp1 : 1 ≤ p) (hr_odd : r ≠ 2)
    (hcop : Nat.Coprime (2 * p + 1) r) {N : ℤ} (hB : bernoulli (2 * p) = (N : ℚ) / 6) :
    ((r ^ 2 : ℕ) : ℤ) ∣ (6 * (∑ k ∈ Finset.range r, (k : ℤ) ^ (2 * p)) - (r : ℤ) * N) := by
  have hr_prime : r.Prime := Fact.out
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_prime.ne_zero
  have hr2_ne : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 hr_prime.ne_zero)
  have h2p1_ne : ((2 * p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  -- Start from Mathlib's Faulhaber identity `sum_range_pow r (2 * p)`.
  have hfaul := sum_range_pow r (2 * p)
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right, show 2 * p + 1 - 2 * p = 1 by omega,
    pow_one] at hfaul
  have hmul_faul :
      ((2 * p + 1 : ℕ) : ℚ) * (∑ k ∈ Finset.range r, (k : ℚ) ^ (2 * p)) =
        (∑ i ∈ Finset.range (2 * p),
          bernoulli i * ((2 * p + 1).choose i : ℚ) * (r : ℚ) ^ (2 * p + 1 - i)) +
        ((2 * p + 1 : ℕ) : ℚ) * (r : ℚ) * bernoulli (2 * p) := by
    have hfaul' := congrArg (fun x => ((2 * p + 1 : ℕ) : ℚ) * x) hfaul
    rw [hfaul', mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      push_cast
      field_simp [h2p1_ne]
    · push_cast
      field_simp [h2p1_ne]
  -- Show the remainder sum divided by `r²` is `r`-integral.
  have hrem_padic :
      Rat.padicValuation r
        ((∑ i ∈ Finset.range (2 * p),
          bernoulli i * ((2 * p + 1).choose i : ℚ) * (r : ℚ) ^ (2 * p + 1 - i)) /
          ((r ^ 2 : ℕ) : ℚ)) ≤ 1 := by
    rw [Finset.sum_div]
    apply (Rat.padicValuation r).map_sum_le
    intro i hi
    rw [Finset.mem_range] at hi
    rcases i with _ | _ | i
    · -- `i = 0`
      simp only [bernoulli_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
      have hexp : (r : ℚ) ^ (2 * p + 1) / ((r ^ 2 : ℕ) : ℚ) = ((r ^ (2 * p - 1) : ℕ) : ℚ) := by
        push_cast
        rw [div_eq_iff (pow_ne_zero 2 hr_ne), ← pow_add, show 2 * p - 1 + 2 = 2 * p + 1 by omega]
      rw [hexp]
      exact Int.padicValuation_le_one r (r ^ (2 * p - 1) : ℕ)
    · -- `i = 1`
      simp only [zero_add, bernoulli_one, Nat.choose_one_right]
      have hexp :
          (-1 / 2 : ℚ) * ((2 * p + 1 : ℕ) : ℚ) * (r : ℚ) ^ (2 * p + 1 - 1) / ((r ^ 2 : ℕ) : ℚ) =
            -((1 : ℚ) / 2) * (((2 * p + 1) * r ^ (2 * p - 2) : ℕ) : ℚ) := by
        rw [show 2 * p + 1 - 1 = (2 * p - 2) + 2 by omega, pow_add]
        push_cast
        field_simp [hr_ne]
      rw [hexp, neg_mul, Valuation.map_neg]
      exact padic_mul_le_one
        (one_div_prime_padic_le_one Nat.prime_two (Ne.symm hr_odd))
        (Int.padicValuation_le_one r ((2 * p + 1) * r ^ (2 * p - 2) : ℕ))
    · -- `i + 2`
      rcases Nat.even_or_odd (i + 2) with ⟨m, hm⟩ | hodd
      · have hm_eq : i + 2 = 2 * m := by omega
        have hm_lt : m < p := by omega
        rw [hm_eq]
        have hexp :
            bernoulli (2 * m) * (((2 * p + 1).choose (2 * m) : ℕ) : ℚ) *
              (r : ℚ) ^ (2 * p + 1 - 2 * m) / ((r ^ 2 : ℕ) : ℚ) =
            ((r : ℚ) * bernoulli (2 * m)) *
              ((((2 * p + 1).choose (2 * m) * r ^ (2 * p - 2 - 2 * m) : ℕ) : ℚ)) := by
          push_cast
          rw [show 2 * p + 1 - 2 * m = (2 * p - 2 - 2 * m) + 1 + 2 by omega, pow_add, pow_add,
            pow_one]
          field_simp [hr_ne]
        rw [hexp]
        exact padic_mul_le_one (prime_mul_bernoulli_even_padic_le_one m)
          (Int.padicValuation_le_one r (((2 * p + 1).choose (2 * m) * r ^ (2 * p - 2 - 2 * m) : ℕ)))
      · rw [bernoulli_eq_zero_of_odd hodd (by omega), zero_mul, zero_mul, zero_div, map_zero]
        exact zero_le_one
  -- Relate the remainder sum to `6 * (2p + 1) * sum - (2p + 1) * r * N`.
  let D : ℤ := 6 * (∑ k ∈ Finset.range r, (k : ℤ) ^ (2 * p)) - (r : ℤ) * N
  have hrat_eq :
      ((((2 * p + 1 : ℕ) : ℤ) * D : ℤ) : ℚ) / ((r ^ 2 : ℕ) : ℚ) =
        6 * ((∑ i ∈ Finset.range (2 * p),
          bernoulli i * ((2 * p + 1).choose i : ℚ) * (r : ℚ) ^ (2 * p + 1 - i)) /
          ((r ^ 2 : ℕ) : ℚ)) := by
    have hD_cast :
        ((((2 * p + 1 : ℕ) : ℤ) * D : ℤ) : ℚ) =
          6 * (∑ i ∈ Finset.range (2 * p),
            bernoulli i * ((2 * p + 1).choose i : ℚ) * (r : ℚ) ^ (2 * p + 1 - i)) := by
      simp only [D]
      rw [hB] at hmul_faul
      push_cast at hmul_faul ⊢
      linarith
    rw [hD_cast, mul_div_assoc]
  have hpadic_D : Rat.padicValuation r (((((2 * p + 1 : ℕ) : ℤ) * D : ℤ) : ℚ) / ((r ^ 2 : ℕ) : ℚ)) ≤ 1 := by
    rw [hrat_eq]
    exact padic_mul_le_one (Int.padicValuation_le_one r 6) hrem_padic
  have hdvd_mul : ((r ^ 2 : ℕ) : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) * D :=
    prime_pow_dvd_of_div_padic_le_one hpadic_D
  have hcop_pow : Nat.Coprime (2 * p + 1) (r ^ 2) := hcop.pow_right 2
  have hcopZ : IsCoprime ((2 * p + 1 : ℕ) : ℤ) ((r ^ 2 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop_pow
  exact hcopZ.symm.dvd_of_dvd_mul_left hdvd_mul

/-! ## Step 4: Adams' Divisibility `p ∣ N` -/

/-- For any `a, b` in `ZMod (p^2)`, `(a + p * b)^(2 * p) = a^(2 * p)`. -/
private lemma add_mul_prime_pow_two_mul_prime {p : ℕ} (a b : ZMod (p ^ 2)) :
    (a + (p : ZMod (p ^ 2)) * b) ^ (2 * p) = a ^ (2 * p) := by
  have hp2_zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ 2)
  rw [add_comm, add_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hne0
    rw [Finset.mem_range] at hj
    rcases j with _ | _ | j
    · exact (hne0 rfl).elim
    · -- `j = 1`
      simp only [zero_add, pow_one, Nat.choose_one_right]
      have h2p : ((2 * p : ℕ) : ZMod (p ^ 2)) = 2 * (p : ZMod (p ^ 2)) := by push_cast; ring
      rw [h2p]
      calc
        ((p : ZMod (p ^ 2)) * b) * a ^ (2 * p - 1) * (2 * (p : ZMod (p ^ 2)))
          = 2 * a ^ (2 * p - 1) * b * ((p : ZMod (p ^ 2)) ^ 2) := by ring
        _ = 0 := by rw [hp2_zero, mul_zero]
    · -- `j + 2 ≥ 2`
      rw [show j + 1 + 1 = j + 2 from rfl, mul_pow, pow_add, hp2_zero, mul_zero, zero_mul,
        zero_mul, zero_mul]
  · intro h0
    simp at h0

/-- For odd prime `p > 3`, `p² ∣ ∑ k < p, k^(2 * p)`. -/
private lemma prime_sq_dvd_sum_pow_two_mul_prime {p : ℕ} [Fact p.Prime] (h3 : 3 < p) :
    p ^ 2 ∣ ∑ k ∈ Finset.range p, k ^ (2 * p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  let S : ℕ := ∑ k ∈ Finset.range p, k ^ (2 * p)
  -- `k ↦ 2 * k % p` is a bijection on `Finset.range p` with explicit inverse `y ↦ ((p+1)/2) * y % p`.
  let inv2 : ℕ := (p + 1) / 2
  have h2inv : 2 * inv2 = p + 1 := by omega
  have hbij :
      (∑ k ∈ Finset.range p, ((2 * k % p : ℕ) : ZMod (p ^ 2)) ^ (2 * p)) =
        ∑ k ∈ Finset.range p, (k : ZMod (p ^ 2)) ^ (2 * p) := by
    refine Finset.sum_bij' (fun k _ => 2 * k % p) (fun y _ => inv2 * y % p) ?_ ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    · intro y _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    · intro k hk
      have hkp : k < p := Finset.mem_range.mp hk
      calc
        inv2 * (2 * k % p) % p = inv2 * (2 * k) % p := by rw [Nat.mul_mod_mod]
        _ = (2 * inv2) * k % p := by ring_nf
        _ = (p + 1) * k % p := by rw [h2inv]
        _ = (p * k + k) % p := by ring_nf
        _ = k % p := by rw [Nat.mul_add_mod_self_left]
        _ = k := Nat.mod_eq_of_lt hkp
    · intro y hy
      have hyp : y < p := Finset.mem_range.mp hy
      calc
        2 * (inv2 * y % p) % p = 2 * (inv2 * y) % p := by rw [Nat.mul_mod_mod]
        _ = (2 * inv2) * y % p := by ring_nf
        _ = (p + 1) * y % p := by rw [h2inv]
        _ = (p * y + y) % p := by ring_nf
        _ = y % p := by rw [Nat.mul_add_mod_self_left]
        _ = y := Nat.mod_eq_of_lt hyp
    · intro k _
      rfl
  have hscale :
      ((2 ^ (2 * p) : ℕ) : ZMod (p ^ 2)) * (S : ZMod (p ^ 2)) = (S : ZMod (p ^ 2)) := by
    simp only [S, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range p, (2 : ZMod (p ^ 2)) ^ (2 * p) * (k : ZMod (p ^ 2)) ^ (2 * p)
        = ∑ k ∈ Finset.range p, ((2 * k : ℕ) : ZMod (p ^ 2)) ^ (2 * p) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← mul_pow]; push_cast; rfl
      _ = ∑ k ∈ Finset.range p, ((2 * k % p : ℕ) : ZMod (p ^ 2)) ^ (2 * p) := by
          apply Finset.sum_congr rfl
          intro k _
          have hdiv : 2 * k = 2 * k % p + p * (2 * k / p) := (Nat.mod_add_div (2 * k) p).symm
          conv_lhs => rw [hdiv]
          push_cast
          exact add_mul_prime_pow_two_mul_prime _ _
      _ = ∑ k ∈ Finset.range p, (k : ZMod (p ^ 2)) ^ (2 * p) := hbij
  have h1le : 1 ≤ 2 ^ (2 * p) := Nat.one_le_pow _ 2 (by decide)
  have hzero : (((2 ^ (2 * p) - 1) * S : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one, sub_mul, one_mul, hscale, sub_self]
  have hdvd_prod : p ^ 2 ∣ (2 ^ (2 * p) - 1) * S :=
    (ZMod.natCast_eq_zero_iff _ _).mp hzero
  -- Show `¬ p ∣ (2^(2*p) - 1)` using Fermat's Little Theorem in `ZMod p`.
  have hndvd : ¬ p ∣ (2 ^ (2 * p) - 1) := by
    intro hdvd
    have hz : ((2 ^ (2 * p) - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    have hflt : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
    have hpow2 : (2 : ZMod p) ^ (2 * p) = 4 := by
      rw [mul_comm, pow_mul, hflt]
      norm_num
    rw [hpow2] at hz
    have h3zero : ((3 : ℕ) : ZMod p) = 0 := by
      have : (4 : ZMod p) - 1 = ((3 : ℕ) : ZMod p) := by norm_num
      rwa [← this]
    have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3zero
    have hle3 : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
    omega
  have hcop : Nat.Coprime (2 ^ (2 * p) - 1) (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right 2
  exact hcop.symm.dvd_of_dvd_mul_left hdvd_prod

/-- **Adams' Divisibility Theorem for `B_{2p}`:** `p ∣ N` where `B_{2p} = N / 6`. -/
theorem prime_dvd_bernoulli_num {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    {N : ℤ} (hB : bernoulli (2 * p) = (N : ℚ) / 6) : (p : ℤ) ∣ N := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime (2 * p + 1) p := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    have : Nat.gcd p (2 * p + 1) = Nat.gcd p 1 := by
      rw [add_comm, Nat.gcd_add_mul_right_right]
    simp [this]
  have hmaster := master_faulhaber_congruence (r := p) (by omega) (by omega) hcop hB
  have hS_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ (∑ k ∈ Finset.range p, (k : ℤ) ^ (2 * p)) := by
    have hnat := prime_sq_dvd_sum_pow_two_mul_prime (p := p) h3
    exact_mod_cast hnat
  have hp2_dvd_pN : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) * N := by
    have h6S : ((p ^ 2 : ℕ) : ℤ) ∣ 6 * (∑ k ∈ Finset.range p, (k : ℤ) ^ (2 * p)) :=
      dvd_mul_of_dvd_right hS_dvd 6
    have hsub := dvd_sub h6S hmaster
    simpa using hsub
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp2_eq : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := by push_cast; ring
  rw [hp2_eq] at hp2_dvd_pN
  exact (mul_dvd_mul_iff_left hp_ne).mp hp2_dvd_pN

/-! ## Step 5: Kummer Non-Divisibility `¬ (2 * p - 1) ∣ N` -/

/-- Sum of first `m` odd integers equals `m²`. -/
private lemma sum_range_odd (m : ℕ) : ∑ j ∈ Finset.range m, (2 * j + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Splitting `∑ i ∈ range (2 * m + 1), g i` into even and odd indices. -/
private lemma sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1), g i =
      (∑ k ∈ Finset.range (m + 1), g (2 * k)) + ∑ j ∈ Finset.range m, g (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k => g (2 * k)) (m + 1),
      Finset.sum_range_succ (fun j => g (2 * j + 1)) m]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    ac_rfl

/-- Binomial expansion modulo `q²`: for prime `q`, `(q + x)^(q + 1) ≡ x^(q + 1) + q * x (mod q²)`. -/
private lemma add_prime_pow_succ_zmod_sq {q : ℕ} [Fact q.Prime] (x : ℕ) :
    ((q + x : ℕ) : ZMod (q ^ 2)) ^ (q + 1) =
      (x : ZMod (q ^ 2)) ^ (q + 1) + (q : ZMod (q ^ 2)) * (x : ZMod (q ^ 2)) := by
  have hq2_zero : ((q : ZMod (q ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (q ^ 2)
  have hflt_sq : (q : ZMod (q ^ 2)) * (x : ZMod (q ^ 2)) ^ q =
      (q : ZMod (q ^ 2)) * (x : ZMod (q ^ 2)) := by
    have hflt : ((x ^ q : ℕ) : ZMod q) = (x : ZMod q) := by
      simp [ZMod.pow_card]
    have hle : x ≤ x ^ q := Nat.le_self_pow (Fact.out : q.Prime).ne_zero x
    have hsub0 : ((x ^ q - x : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hle, hflt, sub_self]
    have hdvd : q ∣ (x ^ q - x) := (ZMod.natCast_eq_zero_iff _ _).mp hsub0
    have hdvd2 : q ^ 2 ∣ q * (x ^ q - x) := by
      rw [sq]
      exact mul_dvd_mul_left q hdvd
    have hz2 : ((q * (x ^ q - x) : ℕ) : ZMod (q ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
    rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow, mul_sub] at hz2
    exact sub_eq_zero.mp hz2
  rw [Nat.cast_add, add_pow]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, Nat.sub_zero, pow_zero, one_mul, mul_one, Nat.choose_zero_right,
    Nat.cast_one, Nat.choose_one_right, pow_one, Nat.add_sub_cancel]
  have htail :
      ∑ k ∈ Finset.range q,
        (q : ZMod (q ^ 2)) ^ (k + 2) * (x : ZMod (q ^ 2)) ^ (q + 1 - (k + 2)) *
          (((q + 1).choose (k + 2) : ℕ) : ZMod (q ^ 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [pow_add, hq2_zero, mul_zero, zero_mul, zero_mul]
  rw [htail, zero_add]
  have hmid :
      (q : ZMod (q ^ 2)) * (x : ZMod (q ^ 2)) ^ q * ((q + 1 : ℕ) : ZMod (q ^ 2)) =
        (q : ZMod (q ^ 2)) * (x : ZMod (q ^ 2)) := by
    calc
      (q : ZMod (q ^ 2)) * (x : ZMod (q ^ 2)) ^ q * ((q + 1 : ℕ) : ZMod (q ^ 2))
        = (x : ZMod (q ^ 2)) ^ q * ((q : ZMod (q ^ 2)) ^ 2) +
          (q : ZMod (q ^ 2)) * (x : ZMod (q ^ 2)) ^ q := by push_cast; ring
      _ = (q : ZMod (q ^ 2)) * (x : ZMod (q ^ 2)) ^ q := by rw [hq2_zero, mul_zero, zero_add]
      _ = (q : ZMod (q ^ 2)) * (x : ZMod (q ^ 2)) := hflt_sq
  rw [hmid, add_comm]

/-- **Kummer Power-Sum Identity mod `q²`:**
For prime `q = 2 * p - 1` (`p ≥ 2`),
`2^(q+1) * S_q ≡ S_q + q * (p - 1)² (mod q²)` where `S_q = ∑ k < q, k^(q+1)`. -/
private lemma kummer_power_sum_identity {p : ℕ} (hp2 : 2 ≤ p) [Fact (2 * p - 1).Prime] :
    let q := 2 * p - 1
    ((2 : ZMod (q ^ 2)) ^ (q + 1)) * (∑ k ∈ Finset.range q, (k : ZMod (q ^ 2)) ^ (q + 1)) =
      (∑ k ∈ Finset.range q, (k : ZMod (q ^ 2)) ^ (q + 1)) +
        (q : ZMod (q ^ 2)) * (((p - 1) ^ 2 : ℕ) : ZMod (q ^ 2)) := by
  intro q
  let m := p - 1
  have hq_eq : q = 2 * m + 1 := by omega
  have hq_split : q = (m + 1) + m := by omega
  rw [Finset.mul_sum]
  have hlhs_rewrite :
      (∑ k ∈ Finset.range q, (2 : ZMod (q ^ 2)) ^ (q + 1) * (k : ZMod (q ^ 2)) ^ (q + 1)) =
        ∑ k ∈ Finset.range q, ((2 * k : ℕ) : ZMod (q ^ 2)) ^ (q + 1) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_pow]; push_cast; rfl
  have hrange_split : Finset.range q = Finset.range ((m + 1) + m) := congrArg Finset.range hq_split
  rw [hlhs_rewrite]
  have hlhs_add :
      (∑ k ∈ Finset.range q, ((2 * k : ℕ) : ZMod (q ^ 2)) ^ (q + 1)) =
        (∑ k ∈ Finset.range (m + 1), ((2 * k : ℕ) : ZMod (q ^ 2)) ^ (q + 1)) +
        (∑ j ∈ Finset.range m, ((2 * (m + 1 + j) : ℕ) : ZMod (q ^ 2)) ^ (q + 1)) := by
    rw [hrange_split, Finset.sum_range_add]
  rw [hlhs_add]
  have hsecond :
      (∑ j ∈ Finset.range m, ((2 * (m + 1 + j) : ℕ) : ZMod (q ^ 2)) ^ (q + 1)) =
        (∑ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ZMod (q ^ 2)) ^ (q + 1)) +
          (q : ZMod (q ^ 2)) * (((m ^ 2 : ℕ) : ZMod (q ^ 2))) := by
    have hstep :
        (∑ j ∈ Finset.range m, ((2 * (m + 1 + j) : ℕ) : ZMod (q ^ 2)) ^ (q + 1)) =
          ∑ j ∈ Finset.range m,
            (((2 * j + 1 : ℕ) : ZMod (q ^ 2)) ^ (q + 1) +
              (q : ZMod (q ^ 2)) * ((2 * j + 1 : ℕ) : ZMod (q ^ 2))) := by
      apply Finset.sum_congr rfl
      intro j _
      have harg : 2 * (m + 1 + j) = q + (2 * j + 1) := by omega
      rw [harg]
      exact add_prime_pow_succ_zmod_sq (q := q) (2 * j + 1)
    rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [← Nat.cast_sum, sum_range_odd]
  rw [hsecond, ← add_assoc]
  congr 1
  have hrange_eq : Finset.range q = Finset.range (2 * m + 1) := congrArg Finset.range hq_eq
  rw [hrange_eq, sum_range_two_mul_add_one (fun i => (i : ZMod (q ^ 2)) ^ (q + 1)) m]

/-- **Kummer Non-Divisibility for `B_{2p}`:** `¬ (2 * p - 1) ∣ N` where `B_{2p} = N / 6`. -/
theorem not_q_dvd_bernoulli_num {p : ℕ} (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p)
    {N : ℤ} (hB : bernoulli (2 * p) = (N : ℚ) / 6) : ¬ ((2 * p - 1 : ℕ) : ℤ) ∣ N := by
  obtain ⟨_, _, _, hp7, hq13⟩ := mod_three_forcing hp hp' h3
  let q := 2 * p - 1
  have : Fact q.Prime := ⟨hp'⟩
  have h2p_eq : 2 * p = q + 1 := by omega
  have hcop : Nat.Coprime (2 * p + 1) q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    have : 2 * p + 1 = q + 2 := by omega
    rw [this, Nat.gcd_self_add_right]
    exact (hp'.coprime_iff_not_dvd.mpr fun hdvd => by
      have := Nat.le_of_dvd (by decide) hdvd; omega)
  have hmaster := master_faulhaber_congruence (r := q) (by omega) (by omega) hcop hB
  intro hqN
  have hq2_qN : ((q ^ 2 : ℕ) : ℤ) ∣ (q : ℤ) * N := by
    rw [show ((q ^ 2 : ℕ) : ℤ) = (q : ℤ) * (q : ℤ) by push_cast; ring]
    exact mul_dvd_mul_left (q : ℤ) hqN
  have hq2_6S : ((q ^ 2 : ℕ) : ℤ) ∣ 6 * (∑ k ∈ Finset.range q, (k : ℤ) ^ (2 * p)) := by
    have hadd := dvd_add hmaster hq2_qN
    simpa using hadd
  have hcop6 : Nat.Coprime 6 (q ^ 2) := by
    have hcop6q : Nat.Coprime 6 q := by
      rw [Nat.coprime_comm]
      exact hp'.coprime_iff_not_dvd.mpr fun hdvd => by
        have := Nat.le_of_dvd (by decide) hdvd; omega
    exact hcop6q.pow_right 2
  have hcop6Z : IsCoprime (6 : ℤ) ((q ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr hcop6
  have hq2_S : ((q ^ 2 : ℕ) : ℤ) ∣ ∑ k ∈ Finset.range q, (k : ℤ) ^ (2 * p) :=
    hcop6Z.symm.dvd_of_dvd_mul_left hq2_6S
  have hq2_S_nat : q ^ 2 ∣ ∑ k ∈ Finset.range q, k ^ (q + 1) := by
    rw [h2p_eq] at hq2_S
    exact_mod_cast hq2_S
  have hS_zero : (∑ k ∈ Finset.range q, (k : ZMod (q ^ 2)) ^ (q + 1)) = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hq2_S_nat
    simpa [Nat.cast_sum, Nat.cast_pow] using hz
  have hid := kummer_power_sum_identity (p := p) (by omega)
  change ((2 : ZMod (q ^ 2)) ^ (q + 1)) * (∑ k ∈ Finset.range q, (k : ZMod (q ^ 2)) ^ (q + 1)) =
      (∑ k ∈ Finset.range q, (k : ZMod (q ^ 2)) ^ (q + 1)) +
        (q : ZMod (q ^ 2)) * (((p - 1) ^ 2 : ℕ) : ZMod (q ^ 2)) at hid
  rw [hS_zero, mul_zero, zero_add] at hid
  have hqm_zero : ((q * (p - 1) ^ 2 : ℕ) : ZMod (q ^ 2)) = 0 := by
    rw [Nat.cast_mul]
    exact hid.symm
  have hq2_qm : q ^ 2 ∣ q * (p - 1) ^ 2 := (ZMod.natCast_eq_zero_iff _ _).mp hqm_zero
  have hq_m2 : q ∣ (p - 1) ^ 2 := by
    rw [sq] at hq2_qm
    exact (mul_dvd_mul_iff_left hp'.ne_zero).mp hq2_qm
  have hq_m : q ∣ (p - 1) := hp'.dvd_of_dvd_pow hq_m2
  have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hq_m
  omega

/-! ## Step 6: Exact Formula `a(p) = 12 * (2 * p - 1)` and Tier 1 Proof of `conjecture1` -/

/-- If `Nat.Coprime z.natAbs d` and `0 < d`, then the reduced denominator of `(z : ℚ) / d` is `d`. -/
private lemma rat_div_den_eq_of_coprime {z : ℤ} {d : ℕ} (hd : 0 < d)
    (hcop : Nat.Coprime z.natAbs d) : ((z : ℚ) / (d : ℚ)).den = d := by
  let r : ℚ := { num := z, den := d, den_nz := hd.ne', reduced := hcop }
  have hr : (z : ℚ) / (d : ℚ) = r := by
    simpa [r] using Rat.num_div_den r
  rw [hr]

/--
**Stronger Exact Identity (`OeisA46969`):**
For every prime `p > 3` such that `2 * p - 1` is also prime,
`a p = 12 * (2 * p - 1)`.
-/
theorem a_eq_twelve_mul {p : ℕ} (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    a p = 12 * (2 * p - 1) := by
  obtain ⟨_, _, _, hp7, hq13⟩ := mod_three_forcing hp hp' h3
  obtain ⟨N, hB, hn2, hn3⟩ := bernoulli_two_mul_prime_eq_div_six hp hp' h3
  have hpN : (p : ℤ) ∣ N := prime_dvd_bernoulli_num hp h3 hB
  have hnqN : ¬ ((2 * p - 1 : ℕ) : ℤ) ∣ N := not_q_dvd_bernoulli_num hp hp' h3 hB
  obtain ⟨N', rfl⟩ := hpN
  have hn2' : ¬ (2 : ℤ) ∣ N' := fun h => hn2 (dvd_mul_of_dvd_right h (p : ℤ))
  have hn3' : ¬ (3 : ℤ) ∣ N' := fun h => hn3 (dvd_mul_of_dvd_right h (p : ℤ))
  have hnq' : ¬ ((2 * p - 1 : ℕ) : ℤ) ∣ N' := fun h => hnqN (dvd_mul_of_dvd_right h (p : ℤ))
  have hcop2 : Nat.Coprime N'.natAbs 2 := by
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h => hn2' (Int.natCast_dvd.mpr h)
  have hcop3 : Nat.Coprime N'.natAbs 3 := by
    rw [Nat.coprime_comm]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr fun h => hn3' (Int.natCast_dvd.mpr h)
  have hcopq : Nat.Coprime N'.natAbs (2 * p - 1) := by
    rw [Nat.coprime_comm]
    exact hp'.coprime_iff_not_dvd.mpr fun h => hnq' (Int.natCast_dvd.mpr h)
  have hcop12q : Nat.Coprime N'.natAbs (12 * (2 * p - 1)) := by
    have h12 : 12 = 2 * 2 * 3 := by norm_num
    rw [h12]
    exact ((hcop2.mul_right hcop2).mul_right hcop3).mul_right hcopq
  unfold a
  rw [if_neg (by omega : p ≠ 0)]
  dsimp only
  have hfrac :
      bernoulli (2 * p) / ((2 * p * (2 * p - 1) : ℕ) : ℚ) =
        (N' : ℚ) / ((12 * (2 * p - 1) : ℕ) : ℚ) := by
    rw [hB]
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hqQ : ((2 * p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne_zero
    push_cast
    field_simp [hpQ, hqQ]
    ring
  rw [hfrac]
  exact rat_div_den_eq_of_coprime (by omega) hcop12q

/--
**Tier 1 Machine-Checked General Proof of `OeisA46969.conjecture1`:**
For every prime `p > 3` such that `2 * p - 1` is also prime, `(a p / 12).Prime`.
-/
theorem conjecture1 (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    (a p / 12).Prime := by
  rw [a_eq_twelve_mul hp hp' h3, Nat.mul_div_cancel_left _ (by decide : 0 < 12)]
  exact hp'

/-! ## Concrete Kernel-Checked Instances for `p ∈ {7, 19, 31, 37}` -/

theorem instance_p7 : a 7 = 156 ∧ (a 7 / 12).Prime :=
  ⟨a_eq_twelve_mul (by decide) (by decide) (by decide),
   conjecture1 7 (by decide) (by decide) (by decide)⟩

theorem instance_p19 : a 19 = 444 ∧ (a 19 / 12).Prime :=
  ⟨a_eq_twelve_mul (by decide) (by decide) (by decide),
   conjecture1 19 (by decide) (by decide) (by decide)⟩

theorem instance_p31 : a 31 = 732 ∧ (a 31 / 12).Prime :=
  ⟨a_eq_twelve_mul (by decide) (by decide) (by decide),
   conjecture1 31 (by decide) (by decide) (by decide)⟩

theorem instance_p37 : a 37 = 876 ∧ (a 37 / 12).Prime :=
  ⟨a_eq_twelve_mul (by decide) (by decide) (by decide),
   conjecture1 37 (by decide) (by decide) (by decide)⟩

#print axioms mod_three_forcing
#print axioms bernoulli_two_mul_prime_eq_div_six
#print axioms master_faulhaber_congruence
#print axioms prime_dvd_bernoulli_num
#print axioms not_q_dvd_bernoulli_num
#print axioms a_eq_twelve_mul
#print axioms conjecture1
#print axioms instance_p7
#print axioms instance_p19
#print axioms instance_p31
#print axioms instance_p37

end Discoveries2026.OeisA46969Proof
