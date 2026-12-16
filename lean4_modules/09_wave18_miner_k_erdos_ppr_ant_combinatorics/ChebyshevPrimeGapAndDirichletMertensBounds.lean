/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave-18 Module #133: Erdős–Chebyshev Primorial & $\vartheta/\psi/\pi$ Bounds and Prime Gaps

Machine-checked Lean 4.33.1 formalization of the classical Erdős (1932) & Chebyshev analytic
prime-distribution bounds and arbitrarily large composite runs, complementing `#101
PrimeGapConjectureHierarchy.lean` and `#108 MobiusMertensDirichletHyperbola.lean`.

## Main Machine-Checked Theorems
1. **`centralBinom_lower_bound` & `choose_two_mul_add_one_le_four_pow`:**
   Exact binomial bounds $\frac{4^n}{2n + 1} \le \binom{2n}{n} \le 4^n$ and
   $\binom{2m + 1}{m} \le 4^m$ for all $m, n \in \mathbb{N}$.
2. **`prod_primes_Ioc_dvd_choose_odd` & `primorial_le_four_pow_pred` (Erdős 1932):**
   Every odd-interval prime product $\prod_{m + 1 < p \le 2m + 1} p$ divides $\binom{2m + 1}{m}$,
   yielding by strong induction the sharp unconditional primorial bound
   $$\prod_{p \le N,\; p\text{ prime}} p \le 4^{N - 1} \qquad (\forall N \ge 1)$$
   and **Chebyshev's First Function Upper Bound (`chebyshev_theta_upper_bound`):**
   $\vartheta(N) = \sum_{p \le N} \log p \le (N - 1) \log 4$.
3. **`factorization_centralBinom_le_log` & `prime_pow_factorization_centralBinom_le`:**
   Using Legendre's exact factorial $p$-adic valuation formula, every prime $p$ satisfies
   $$v_p\!\left(\binom{2n}{n}\right) \le \lfloor \log_p(2n) \rfloor, \qquad
     p^{v_p(\binom{2n}{n})} \le 2n.$$
4. **`centralBinom_le_chebyshev_psi_prod` & `chebyshev_psi_and_pi_lower_bound`:**
   Unconditional lower bounds for Chebyshev's second function $\psi(2n)$ and prime counting
   $\pi(2n)$ for EVERY $n \ge 1$:
   $$\psi(2n) \ge n \log 4 - \log(2n + 1), \quad \pi(2n) \log(2n) \ge n \log 4 - \log(2n + 1).$$
5. **`exists_arbitrarily_large_composite_run`:**
   For every $k \ge 1$, the $k$ consecutive integers $(k + 1)! + 2, \dots, (k + 1)! + (k + 1)$
   are all composite, witnessing arbitrarily large prime gaps.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 2 (Unconditional Chebyshev $\vartheta / \psi / \pi$ Analytic Prime-Distribution Bounds &
  Prime-Gap Construction):**
  The Riemann Hypothesis, Legendre's Conjecture, and Cramér's Prime-Gap Conjecture remain
  strictly open.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave18.ChebyshevPrimeGapAndDirichletMertensBounds

open Nat Finset

/-! ## Section 1: Exact Central & Odd-Middle Binomial Bounds -/

/-- Exact central binomial lower bound: `4^n ≤ (2 * n + 1) * (2 * n).choose n`. -/
theorem centralBinom_lower_bound (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 4 ^ n := by
    rw [Nat.sum_range_choose (2 * n)]
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul]
  have hle : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k ≤
      ∑ _k ∈ Finset.range (2 * n + 1), (2 * n).choose n := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hm := Nat.choose_le_middle k (2 * n)
    simpa [Nat.mul_div_right n (by decide : 0 < 2)] using hm
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  exact hle

/-- Exact odd-middle binomial upper bound: `(2 * m + 1).choose m ≤ 4 ^ m`. -/
theorem choose_two_mul_add_one_le_four_pow (m : ℕ) :
    (2 * m + 1).choose m ≤ 4 ^ m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k = 2 * 4 ^ m := by
    rw [Nat.sum_range_choose (2 * m + 1), pow_succ, mul_comm (2 ^ (2 * m)) 2]
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul]
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rwa [hsub] at h
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    simp only [mem_range]
    omega
  have h2le : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k := by
    have hne : m ≠ m + 1 := by omega
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset hsub
  rw [hsymm, hsum] at h2le
  omega

/-! ## Section 2: Erdős (1932) Primorial & Chebyshev `ϑ(N)` Upper Bound -/

/-- The primorial `N# = ∏_{p ≤ N, p prime} p`. -/
def primorial (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p

/-- Chebyshev's first function `ϑ(N) = ∑_{p ≤ N, p prime} log p`. -/
noncomputable def chebyshevTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)

/-- Pairwise coprime natural numbers whose individual elements divide `M` have their product
dividing `M`. -/
lemma nat_coprime_finset_prod {a : ℕ} {s : Finset ℕ} (h : ∀ x ∈ s, Nat.Coprime a x) :
    Nat.Coprime a (∏ x ∈ s, x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (mem_insert_self b t)).mul_right
      (ih fun x hx => h x (mem_insert_of_mem hx))

lemma finset_prod_dvd_of_pairwise_coprime {S : Finset ℕ} {M : ℕ}
    (hcop : (S : Set ℕ).Pairwise fun a b => Nat.Coprime a b)
    (hdvd : ∀ x ∈ S, x ∣ M) :
    ∏ x ∈ S, x ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs_cop : (s : Set ℕ).Pairwise fun x y => Nat.Coprime x y :=
      hcop.mono (Finset.subset_insert a s)
    have hs_dvd : ∏ x ∈ s, x ∣ M := ih hs_cop (fun x hx => hdvd x (mem_insert_of_mem hx))
    have ha_dvd : a ∣ M := hdvd a (mem_insert_self a s)
    have ha_cop : Nat.Coprime a (∏ x ∈ s, x) :=
      nat_coprime_finset_prod fun x hx =>
        hcop (mem_insert_self a s) (mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- Every prime in `(m + 1, 2m + 1]` divides `(2m + 1).choose m`, hence their product divides it. -/
theorem prod_primes_Ioc_dvd_choose_odd (m : ℕ) :
    ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ∣ (2 * m + 1).choose m := by
  have hcop : ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime : Set ℕ).Pairwise
      (fun a b => Nat.Coprime a b) := by
    intro a ha b hb hne
    have hpa : a.Prime := (mem_filter.mp ha).2
    have hpb : b.Prime := (mem_filter.mp hb).2
    exact (Nat.coprime_primes hpa hpb).mpr hne
  refine finset_prod_dvd_of_pairwise_coprime hcop fun p hp => ?_
  simp only [mem_filter, mem_Ioc] at hp
  have hp_prime : p.Prime := hp.2
  have h1 : m + 1 < p := hp.1.1
  have h2 : p ≤ 2 * m + 1 := hp.1.2
  have hdvd_num : p ∣ (2 * m + 1)! := (Nat.Prime.dvd_factorial hp_prime).mpr h2
  have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub] at hfac
  rw [← hfac] at hdvd_num
  have hndvd_m : ¬ p ∣ m ! := by
    rw [Nat.Prime.dvd_factorial hp_prime]; omega
  have hndvd_m1 : ¬ p ∣ (m + 1)! := by
    rw [Nat.Prime.dvd_factorial hp_prime]; omega
  rcases hp_prime.dvd_mul.mp hdvd_num with hleft | hright
  · rcases hp_prime.dvd_mul.mp hleft with hch | hm
    · exact hch
    · exact absurd hm hndvd_m
  · exact absurd hright hndvd_m1

/-- **Erdős (1932) Primorial Upper Bound:** For EVERY `N ≥ 1`, `primorial N ≤ 4 ^ (N - 1)`. -/
theorem primorial_le_four_pow_pred : ∀ N : ℕ, 1 ≤ N → primorial N ≤ 4 ^ (N - 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    rcases le_or_gt N 2 with hN2 | hNgt2
    · interval_cases N
      · -- N = 1
        have h1 : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
          ext p
          simp only [mem_filter, mem_Icc, Finset.notMem_empty, iff_false, not_and]
          intro h hp
          have hp1 : p = 1 := by omega
          rw [hp1] at hp
          exact Nat.not_prime_one hp
        unfold primorial
        rw [h1]
        simp
      · -- N = 2
        have h2 : (Finset.Icc 1 2).filter Nat.Prime = {2} := by
          ext p; simp only [mem_filter, mem_Icc, mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩; have := hp.two_le; omega
          · rintro rfl; exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
        simp [primorial, h2]
    · -- `N ≥ 3`: split on parity of `N`
      by_cases heven : N % 2 = 0
      · -- `N ≥ 4` even: `N` is composite, so `primorial N = primorial (N - 1)`
        have hnotprime : ¬ N.Prime := by
          intro hp
          have h2dvd : 2 ∣ N := Nat.dvd_of_mod_eq_zero heven
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
          omega
        have hset_eq : (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 1 (N - 1)).filter Nat.Prime := by
          ext p
          simp only [mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hgt
            have : p = N := by omega
            subst this; exact hnotprime hp
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by omega⟩, hp⟩
        have hprim_eq : primorial N = primorial (N - 1) := by simp [primorial, hset_eq]
        rw [hprim_eq]
        have hih := ih (N - 1) (by omega) (by omega)
        calc
          primorial (N - 1) ≤ 4 ^ (N - 1 - 1) := hih
          _ ≤ 4 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      · -- `N = 2 * m + 1` odd (`m ≥ 1`): split at `m + 1`!
        set m := N / 2
        have hN_eq : N = 2 * m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        have hsplit : (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
              (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2
          omega
        have hprod_split : primorial (2 * m + 1) =
            primorial (m + 1) * ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p := by
          unfold primorial
          rw [hsplit, Finset.prod_union hdisj]
        have hih : primorial (m + 1) ≤ 4 ^ m := by
          have := ih (m + 1) (by omega) (by omega)
          simpa using this
        have hdvd := prod_primes_Ioc_dvd_choose_odd m
        have hch_pos : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
        have hIoc_le : ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ≤ 4 ^ m :=
          le_trans (Nat.le_of_dvd hch_pos hdvd) (choose_two_mul_add_one_le_four_pow m)
        rw [hN_eq, hprod_split]
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub]
        calc
          primorial (m + 1) * ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p
            ≤ 4 ^ m * 4 ^ m := Nat.mul_le_mul hih hIoc_le
          _ = 4 ^ (2 * m) := by rw [← pow_add, two_mul]

/-- **Chebyshev's First Function Upper Bound (`ϑ(N) ≤ (N - 1) log 4`):**
For every `N ≥ 1`, `chebyshevTheta N ≤ (N - 1 : ℕ) * Real.log 4`. -/
theorem chebyshev_theta_upper_bound {N : ℕ} (hN : 1 ≤ N) :
    chebyshevTheta N ≤ ((N - 1 : ℕ) : ℝ) * Real.log 4 := by
  have hprim := primorial_le_four_pow_pred N hN
  have hprim_pos : 0 < primorial N := by
    unfold primorial
    exact Finset.prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have hlog_prod : Real.log (primorial N : ℝ) = chebyshevTheta N := by
    unfold primorial chebyshevTheta
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.ne_zero
  rw [← hlog_prod]
  have hle_r : (primorial N : ℝ) ≤ ((4 ^ (N - 1) : ℕ) : ℝ) := by exact_mod_cast hprim
  have hlog_le : Real.log (primorial N : ℝ) ≤ Real.log ((4 ^ (N - 1) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hprim_pos) hle_r
  have hpow_log : Real.log ((4 ^ (N - 1) : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) * Real.log 4 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  linarith

/-! ## Section 3: Kummer–Legendre Valuation Bound & Chebyshev `ψ(2n)` / `π(2n)` Lower Bounds -/

/-- Elementary floor-doubling inequality: `2 * (n / d) ≤ (2 * n) / d ≤ 2 * (n / d) + 1`. -/
lemma two_mul_div_le_and_le_add_one (n d : ℕ) (hd : 0 < d) :
    2 * (n / d) ≤ (2 * n) / d ∧ (2 * n) / d ≤ 2 * (n / d) + 1 := by
  have hdm := Nat.div_add_mod n d
  have hmod : n % d < d := Nat.mod_lt n hd
  have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by linarith
  constructor
  · have hle : d * (2 * (n / d)) ≤ 2 * n := by omega
    exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
  · have hlt : 2 * n < d * (2 * (n / d) + 2) := by nlinarith
    have hlt_div : (2 * n) / d < 2 * (n / d) + 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
    omega

/-- **Kummer–Legendre Central Binomial Valuation Bound:**
For every prime `p` and every `n ≥ 1`, `v_p((2n).choose n) ≤ Nat.log p (2 * n)`. -/
theorem factorization_centralBinom_le_log {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ((2 * n).choose n).factorization p ≤ Nat.log p (2 * n) := by
  have : Fact p.Prime := ⟨hp⟩
  have hch_ne : (2 * n).choose n ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hfac_n_ne : n ! ≠ 0 := Nat.factorial_ne_zero n
  have hfac_2n_ne : (2 * n)! ≠ 0 := Nat.factorial_ne_zero (2 * n)
  have hrel := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hrel
  have hv_rel : ((2 * n).choose n).factorization p + 2 * (n !).factorization p =
      ((2 * n)!).factorization p := by
    have h1 := congrArg (fun x => x.factorization p) hrel
    rw [Nat.factorization_mul (mul_ne_zero hch_ne hfac_n_ne) hfac_n_ne,
      Nat.factorization_mul hch_ne hfac_n_ne, Finsupp.add_apply, Finsupp.add_apply] at h1
    omega
  -- Express factorial valuations via Legendre's formula (`padicValNat_factorial`)
  have hpadic_eq : ∀ m : ℕ, m ≠ 0 → m.factorization p = padicValNat p m := fun m hm => by
    rw [Nat.factorization_def m hp]
  rw [hpadic_eq _ hfac_n_ne, hpadic_eq _ hfac_2n_ne] at hv_rel
  set k := Nat.log p (2 * n)
  have hlog_2n : Nat.log p (2 * n) < k + 1 := Nat.lt_succ_self k
  have hlog_n : Nat.log p n < k + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega : n ≤ 2 * n))
  have hleg_2n := padicValNat_factorial (p := p) hlog_2n
  have hleg_n := padicValNat_factorial (p := p) hlog_n
  rw [hleg_2n, hleg_n] at hv_rel
  have hsum_bound : ∑ i ∈ Finset.Ico 1 (k + 1), (2 * n) / p ^ i ≤
      2 * ∑ i ∈ Finset.Ico 1 (k + 1), n / p ^ i + k := by
    rw [Finset.mul_sum]
    have hcard : (Finset.Ico 1 (k + 1)).card = k := by simp
    have hadd : 2 * ∑ i ∈ Finset.Ico 1 (k + 1), n / p ^ i + k =
        ∑ i ∈ Finset.Ico 1 (k + 1), (2 * (n / p ^ i) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul, mul_one, ← Finset.mul_sum]
    rw [← Finset.mul_sum, hadd]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (two_mul_div_le_and_le_add_one n (p ^ i) (pow_pos hp.pos i)).2
  omega

/-- Consequence: `p ^ (v_p((2n).choose n)) ≤ 2 * n` for every prime `p` and `n ≥ 1`. -/
theorem prime_pow_factorization_centralBinom_le {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    p ^ (((2 * n).choose n).factorization p) ≤ 2 * n := by
  calc
    p ^ (((2 * n).choose n).factorization p)
      ≤ p ^ (Nat.log p (2 * n)) := Nat.pow_le_pow_right hp.pos (factorization_centralBinom_le_log hp hn)
    _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)

/-- Chebyshev's second function `ψ(N) = ∑_{p ≤ N, p prime} ⌊log_p N⌋ * log p`. -/
noncomputable def chebyshevPsi (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((Nat.log p N : ℕ) : ℝ) * Real.log (p : ℝ)

/-- Prime-counting function `π(N) = #{p ≤ N | p prime}`. -/
def primeCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter Nat.Prime).card

/-- Multiplicative Chebyshev bound:
`4^n ≤ (2n + 1) * ∏_{p ≤ 2n, p prime} p ^ (Nat.log p (2n)) ≤ (2n + 1) * (2n) ^ π(2n)`. -/
theorem centralBinom_le_chebyshev_psi_prod {n : ℕ} (hn : 1 ≤ n) :
    4 ^ n ≤ (2 * n + 1) * ∏ p ∈ (Finset.Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (2 * n)) ∧
    ∏ p ∈ (Finset.Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (2 * n)) ≤
      (2 * n) ^ (primeCount (2 * n)) := by
  have hch_ne : (2 * n).choose n ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  -- Every prime factor `p` of `(2n).choose n` divides `(2n)!`, hence `p ≤ 2n`.
  have hsupp_sub : ((2 * n).choose n).primeFactors ⊆ (Finset.Icc 1 (2 * n)).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have hdvd_fac : p ∣ (2 * n)! := by
      have hrel := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      rw [← hrel]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp.2.1 _) _
    have hle : p ≤ 2 * n := (Nat.Prime.dvd_factorial hp.1).mp hdvd_fac
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1.one_le, hle⟩, hp.1⟩
  have hprod_ch : (2 * n).choose n ≤
      ∏ p ∈ (Finset.Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (2 * n)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hch_ne]
    rw [Finsupp.prod]
    have hsupp_eq : ((2 * n).choose n).factorization.support = ((2 * n).choose n).primeFactors :=
      Nat.support_factorization _
    rw [hsupp_eq]
    calc
      ∏ p ∈ ((2 * n).choose n).primeFactors, p ^ (((2 * n).choose n).factorization p)
        ≤ ∏ p ∈ ((2 * n).choose n).primeFactors, p ^ (Nat.log p (2 * n)) := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
          exact Nat.pow_le_pow_right hprime.pos (factorization_centralBinom_le_log hprime hn)
      _ ≤ ∏ p ∈ (Finset.Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (2 * n)) :=
          Finset.prod_le_prod_of_subset_of_one_le' hsupp_sub fun p hp _ =>
            Nat.one_le_pow _ _ (mem_filter.mp hp).2.pos
  constructor
  · exact le_trans (centralBinom_lower_bound n) (Nat.mul_le_mul_left (2 * n + 1) hprod_ch)
  · calc
      ∏ p ∈ (Finset.Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (2 * n))
        ≤ ∏ _p ∈ (Finset.Icc 1 (2 * n)).filter Nat.Prime, (2 * n) :=
          Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p (by omega)
      _ = (2 * n) ^ (primeCount (2 * n)) := by simp [primeCount, Finset.prod_const]

/-- **Chebyshev's `ψ(2n)` and `π(2n)` Unconditional Lower Bounds:**
For EVERY `n ≥ 1`:
1. `n * Real.log 4 - Real.log (2 * n + 1) ≤ chebyshevPsi (2 * n)`
2. `n * Real.log 4 - Real.log (2 * n + 1) ≤ (primeCount (2 * n) : ℝ) * Real.log (2 * n)`. -/
theorem chebyshev_psi_and_pi_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log 4 - Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ chebyshevPsi (2 * n) ∧
    (n : ℝ) * Real.log 4 - Real.log ((2 * n + 1 : ℕ) : ℝ) ≤
      (primeCount (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := centralBinom_le_chebyshev_psi_prod hn
  set P := ∏ p ∈ (Finset.Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (2 * n))
  have hP_pos : 0 < P :=
    Finset.prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  have hlogP : Real.log (P : ℝ) = chebyshevPsi (2 * n) := by
    unfold chebyshevPsi
    dsimp only [P]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)
  have h4pos : (0 : ℝ) < ((4 ^ n : ℕ) : ℝ) := by positivity
  have h1_r : ((4 ^ n : ℕ) : ℝ) ≤ (((2 * n + 1) * P : ℕ) : ℝ) := by exact_mod_cast h1
  have hlog1 := Real.log_le_log h4pos h1_r
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    hlogP] at hlog1
  have hpsi : (n : ℝ) * Real.log 4 - Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ chebyshevPsi (2 * n) := by
    have h4eq : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4eq] at hlog1
    linarith
  have h2_r : (P : ℝ) ≤ (((2 * n) ^ (primeCount (2 * n)) : ℕ) : ℝ) := by exact_mod_cast h2
  have hlog2 := Real.log_le_log (by exact_mod_cast hP_pos) h2_r
  rw [hlogP, Nat.cast_pow, Real.log_pow] at hlog2
  exact ⟨hpsi, le_trans hpsi hlog2⟩

/-! ## Section 4: Arbitrarily Large Prime Gaps (Factorial Composite Runs) -/

/-- **Arbitrarily Large Composite Runs / Prime Gaps:**
For every `k ≥ 1`, all `k` consecutive integers `(k + 1)! + 2, ..., (k + 1)! + (k + 1)` are
composite (non-prime). -/
theorem exists_arbitrarily_large_composite_run (k : ℕ) :
    ∃ M : ℕ, ∀ j : ℕ, j < k → ¬ (M + j).Prime := by
  refine ⟨(k + 1)! + 2, fun j hj hprime => ?_⟩
  set d := j + 2
  have hd_ge2 : 2 ≤ d := by omega
  have hd_le : d ≤ k + 1 := by omega
  have hd_dvd_fac : d ∣ (k + 1)! := Nat.dvd_factorial (by omega) hd_le
  have hd_dvd_sum : d ∣ (k + 1)! + 2 + j := by
    have heq : (k + 1)! + 2 + j = (k + 1)! + d := by omega
    rw [heq]
    exact dvd_add hd_dvd_fac (dvd_refl d)
  have hd_eq : d = 1 ∨ d = (k + 1)! + 2 + j := hprime.eq_one_or_self_of_dvd d hd_dvd_sum
  rcases hd_eq with h1 | h2
  · omega
  · have hfac_ge : k + 1 ≤ (k + 1)! := Nat.self_le_factorial (k + 1)
    omega

/-! ## Section 5: Kernel Axiom Audit -/

#print axioms centralBinom_lower_bound
#print axioms choose_two_mul_add_one_le_four_pow
#print axioms prod_primes_Ioc_dvd_choose_odd
#print axioms primorial_le_four_pow_pred
#print axioms chebyshev_theta_upper_bound
#print axioms factorization_centralBinom_le_log
#print axioms prime_pow_factorization_centralBinom_le
#print axioms centralBinom_le_chebyshev_psi_prod
#print axioms chebyshev_psi_and_pi_lower_bound
#print axioms exists_arbitrarily_large_composite_run

end Wave18.ChebyshevPrimeGapAndDirichletMertensBounds
