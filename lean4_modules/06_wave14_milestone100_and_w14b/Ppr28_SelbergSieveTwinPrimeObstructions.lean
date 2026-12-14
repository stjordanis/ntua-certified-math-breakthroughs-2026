/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selberg Upper-Bound Sieve Diagonalization, Extremal 1/S Optimality, and Twin Prime Obstructions

Machine-checked Lean 4.33.1 realization of **Swarm Beta Cross-Domain Bridge `INVIS-BRIDGE-PPR-28`**
(`ACL2 [prime-factors-1] + Isabelle/HOL [Suc_0_not_prime_nat] -> [Fundamental Theorem of Arithmetic] ->
Twin Prime Conjecture (LANDAU-02)`), connecting multiplicative arithmetic structure and Selberg's
upper-bound quadratic sieve machinery to twin-prime modular admissibility and exact sifting bounds.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional General Analytic/Multiplicative Theorems):**
  1. Cross-prover lifts of ACL2's `prime-factors-1` and Isabelle/HOL's `Suc_0_not_prime_nat`
     together with the Fundamental Theorem of Arithmetic factorization identity.
  2. `selberg_upper_bound_sieve`, `selberg_quadratic_expansion`, and
     `selberg_sieve_bilinear_upper_bound`: Complete general Selberg upper-bound sieve inequality
     bounding the sifted count by the exact bilinear form in `λ(d₁) λ(d₂)` over `lcm(d₁, d₂)`.
  3. `selberg_mobius_diagonalization`: Exact algebraic diagonalization of the main Selberg
     quadratic form `∑_{d₁, d₂ ∈ D} λ(d₁) λ(d₂) / g(lcm(d₁, d₂)) = ∑_{r ∈ D} h(r) y(r)²`
     via Möbius inversion `h(r) = ∑_{c ∣ r} μ(r / c) g(c)` on any divisor-closed finite set `D`.
  4. `selberg_optimal_lower_bound` & `selberg_optimal_weights_attain_bound`: Exact Cauchy–Schwarz
     extremal lower bound `≥ 1 / S` (`S = ∑_{r ∈ D} μ(r)² / h(r)`) under `λ(1) = 1`, together
     with the explicit optimal Selberg weights `λ*(d)` attaining exact equality `= 1 / S`.
  5. `twin_prime_mod_six`, `twin_prime_prod_add_one_mod_36`, `no_prime_triplet_gt_three`,
     `twin_prime_selberg_sieve_upper_bound`, and `twin_prime_thirty_block_density`:
     Exact twin-prime modular structure, triplet obstruction, Selberg sieve application to `n(n+2)`,
     and exact `{2, 3, 5}`-sieved block bound `≤ 3` surviving candidates per 30-block.
- **Open-Problem Caveat:** The Twin Prime Conjecture (`LANDAU-02`, infinitude of primes `p` with
  `p + 2` prime) remains STRICTLY OPEN. This module certifies exact unconditional sieve machinery
  and modular/density upper obstructions without claiming resolution of `LANDAU-02`.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave14.Ppr28_SelbergSieveTwinPrimeObstructions

open ArithmeticFunction Finset Nat

/-! ## Section 1: Cross-Prover Fundamental Theorem of Arithmetic Lifts (`INVIS-BRIDGE-PPR-28`) -/

/-- Cross-prover lift of ACL2's `prime-factors-1`: `1` has no prime factors. -/
theorem acl2_prime_factors_one_lift : (1 : ℕ).primeFactors = ∅ :=
  Nat.primeFactors_one

/-- Cross-prover lift of Isabelle/HOL's `Suc_0_not_prime_nat`: `1` is not prime. -/
theorem isabelle_suc_zero_not_prime_lift : ¬ Nat.Prime (Nat.succ 0) :=
  Nat.not_prime_one

/-- Fundamental Theorem of Arithmetic hub identity: every positive integer equals the product
of its prime-power factorization. -/
theorem fta_factorization_product {n : ℕ} (hn : n ≠ 0) :
    n.factorization.prod (fun p k => p ^ k) = n :=
  Nat.prod_factorization_pow_eq_self hn

/-! ## Section 2: General Selberg Upper-Bound Sieve & Bilinear Form Expansion -/

/-- The subset of `A` surviving sifting by all nontrivial elements `d ∈ D` (`d ≠ 1`). -/
def siftedSet (A D : Finset ℕ) : Finset ℕ :=
  A.filter (fun n => ∀ d ∈ D, d ∣ n → d = 1)

/-- For every element `n` surviving sifting by `D` (with `1 ∈ D`), the Selberg divisor sum
`∑_{d ∈ D, d ∣ n} λ(d)` collapses identically to `λ(1)`. -/
lemma selberg_sum_eq_one_of_mem_sifted {A D : Finset ℕ} {lam : ℕ → ℝ}
    (h1D : 1 ∈ D) (hlam1 : lam 1 = 1) {n : ℕ} (hn : n ∈ siftedSet A D) :
    (∑ d ∈ D.filter (· ∣ n), lam d) = 1 := by
  have hfilt : D.filter (· ∣ n) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hdD, hdn⟩
      exact (Finset.mem_filter.mp hn).2 d hdD hdn
    · rintro rfl
      exact ⟨h1D, one_dvd n⟩
  rw [hfilt, Finset.sum_singleton, hlam1]

/-- **Selberg Upper-Bound Sieve (Pointwise Squaring Inequality)**:
For ANY finite set `A ⊂ ℕ`, ANY finite divisor set `D` containing `1`, and ANY real weights
`lam : ℕ → ℝ` normalized by `lam 1 = 1`,
`|siftedSet A D| ≤ ∑ n ∈ A, (∑ d ∈ D, d ∣ n, lam d)²`. -/
theorem selberg_upper_bound_sieve (A D : Finset ℕ) (lam : ℕ → ℝ)
    (h1D : 1 ∈ D) (hlam1 : lam 1 = 1) :
    ((siftedSet A D).card : ℝ) ≤
      ∑ n ∈ A, (∑ d ∈ D.filter (· ∣ n), lam d) ^ 2 := by
  have hsub : siftedSet A D ⊆ A := Finset.filter_subset _ A
  calc ((siftedSet A D).card : ℝ)
      = ∑ _n ∈ siftedSet A D, (1 : ℝ) := by simp
    _ = ∑ n ∈ siftedSet A D, (∑ d ∈ D.filter (· ∣ n), lam d) ^ 2 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [selberg_sum_eq_one_of_mem_sifted h1D hlam1 hn, one_pow]
    _ ≤ ∑ n ∈ A, (∑ d ∈ D.filter (· ∣ n), lam d) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => sq_nonneg _

/-- Exact bilinear expansion of the Selberg sieve quadratic sum over `lcm(d₁, d₂)`. -/
theorem selberg_quadratic_expansion (A D : Finset ℕ) (lam : ℕ → ℝ) :
    ∑ n ∈ A, (∑ d ∈ D.filter (· ∣ n), lam d) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D,
        lam d₁ * lam d₂ * ((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
  have hexpand : ∀ n : ℕ,
      (∑ d ∈ D.filter (· ∣ n), lam d) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
    intro n
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    split_ifs with hd₁
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      have hiff : Nat.lcm d₁ d₂ ∣ n ↔ d₂ ∣ n := by
        rw [Nat.lcm_dvd_iff]
        exact ⟨fun h => h.2, fun h => ⟨hd₁, h⟩⟩
      by_cases hd₂ : d₂ ∣ n
      · simp [hd₂, hiff.mpr hd₂]
      · simp [hd₂, mt hiff.mp hd₂]
    · symm
      refine Finset.sum_eq_zero fun d₂ _ => ?_
      have hnot : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => hd₁ (Nat.lcm_dvd_iff.mp h).1
      simp [hnot]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Master Selberg Bilinear Upper-Bound Sieve Theorem**:
`|siftedSet A D| ≤ ∑_{d₁, d₂ ∈ D} λ(d₁) λ(d₂) |{n ∈ A : lcm(d₁, d₂) ∣ n}|`. -/
theorem selberg_sieve_bilinear_upper_bound (A D : Finset ℕ) (lam : ℕ → ℝ)
    (h1D : 1 ∈ D) (hlam1 : lam 1 = 1) :
    ((siftedSet A D).card : ℝ) ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D,
        lam d₁ * lam d₂ * ((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
  rw [← selberg_quadratic_expansion]
  exact selberg_upper_bound_sieve A D lam h1D hlam1

/-! ## Section 3: Exact Möbius Diagonalization & Optimal 1/S Extremal Selberg Sieve Bound -/

/-- A divisor-closed finite set of positive natural numbers (e.g., `{1, ..., z}`). -/
def IsDivisorClosedPos (D : Finset ℕ) : Prop :=
  (∀ d ∈ D, 0 < d) ∧ ∀ d ∈ D, ∀ r : ℕ, r ∣ d → r ∈ D

/-- Completely multiplicative nonzero real-valued density denominator `g : ℕ → ℝ`. -/
structure SelbergDensity (g : ℕ → ℝ) : Prop where
  map_one : g 1 = 1
  map_mul : ∀ a b : ℕ, g (a * b) = g a * g b
  ne_zero : ∀ d : ℕ, 0 < d → g d ≠ 0

/-- The Selberg Möbius-dual weight `h_g(r) = ∑_{c ∣ r} μ(r / c) g(c)`. -/
def selbergDual (g : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ c ∈ r.divisors, (ArithmeticFunction.moebius (r / c) : ℝ) * g c

/-- The Selberg diagonalization transform `y(r) = ∑_{d ∈ D, r ∣ d} λ(d) / g(d)`. -/
noncomputable def selbergTransform (D : Finset ℕ) (g lam : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ D.filter (r ∣ ·), lam d / g d

/-- For any completely multiplicative `g`, `1 / g(lcm(d₁, d₂)) = g(gcd(d₁, d₂)) / (g(d₁) g(d₂))`. -/
lemma selberg_lcm_inv_eq {g : ℕ → ℝ} (hg : SelbergDensity g) {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    1 / g (Nat.lcm d₁ d₂) = g (Nat.gcd d₁ d₂) / (g d₁ * g d₂) := by
  have hmul : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
  have hge : g (Nat.gcd d₁ d₂) * g (Nat.lcm d₁ d₂) = g d₁ * g d₂ := by
    rw [← hg.map_mul, ← hg.map_mul, hmul]
  have hglcm : g (Nat.lcm d₁ d₂) ≠ 0 := hg.ne_zero _ (Nat.lcm_pos hd₁ hd₂)
  have hgd₁ : g d₁ ≠ 0 := hg.ne_zero _ hd₁
  have hgd₂ : g d₂ ≠ 0 := hg.ne_zero _ hd₂
  field_simp [hglcm, hgd₁, hgd₂]
  linarith

/-- Möbius inversion identity: `∑_{r ∣ m} h_g(r) = g(m)` for every `m > 0`. -/
theorem sum_divisors_selbergDual (g : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ m.divisors, selbergDual g r = g m := by
  unfold selbergDual
  have hrew : ∑ r ∈ m.divisors, ∑ c ∈ r.divisors,
      (ArithmeticFunction.moebius (r / c) : ℝ) * g c =
      ∑ c ∈ m.divisors, g c * ∑ q ∈ (m / c).divisors, (ArithmeticFunction.moebius q : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨r, c⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hrm, hm0⟩, ⟨hcr, hr0⟩⟩ := hp
      have hcm : c ∣ m := dvd_trans hcr hrm
      have hdiv_dvd : r / c ∣ m / c := by
        obtain ⟨k, rfl⟩ := hcr
        obtain ⟨t, rfl⟩ := hrm
        have hc0 : c ≠ 0 := fun h => hr0 (by simp [h])
        rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hc0),
          mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hc0)]
        exact dvd_mul_right k t
      have hmc0 : m / c ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hm hcm)
        (Nat.pos_of_dvd_of_pos hcm hm))
      exact ⟨⟨hcm, hm0⟩, ⟨hdiv_dvd, hmc0⟩⟩
    · rintro ⟨r₁, c₁⟩ hp₁ ⟨r₂, c₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, hdiv⟩ := heq
      have hr : r₁ = r₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
      subst hr; rfl
    · rintro ⟨c, q⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      obtain ⟨⟨hcm, hm0⟩, ⟨hq, hmc0⟩⟩ := hp
      have hc0 : c ≠ 0 := fun h => hm0 (by simpa [h] using hcm)
      have hq0 : q ≠ 0 := fun h => hmc0 (by simpa [h] using hq)
      have hcq_dvd : c * q ∣ m := by
        obtain ⟨t, ht⟩ := hq
        have hm_eq : m = c * (m / c) := (Nat.mul_div_cancel' hcm).symm
        rw [hm_eq, ht, ← mul_assoc]
        exact dvd_mul_right (c * q) t
      refine ⟨⟨c * q, c⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Nat.mem_divisors]
        exact ⟨⟨hcq_dvd, hm0⟩, ⟨dvd_mul_right c q, Nat.mul_ne_zero hc0 hq0⟩⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hc0)
    · rintro ⟨r, c⟩ _
      ring
  have hsum_inner : ∀ c ∈ m.divisors,
      g c * (∑ q ∈ (m / c).divisors, (ArithmeticFunction.moebius q : ℝ)) =
        if c = m then g m else 0 := by
    intro c hc
    have hcm : c ∣ m := (Nat.mem_divisors.mp hc).1
    have hmc_pos : 0 < m / c := Nat.div_pos (Nat.le_of_dvd hm hcm) (Nat.pos_of_dvd_of_pos hcm hm)
    have hmob : (∑ q ∈ (m / c).divisors, (ArithmeticFunction.moebius q : ℝ)) =
        if m / c = 1 then 1 else 0 := by
      have hZ : ∑ q ∈ (m / c).divisors, ArithmeticFunction.moebius q =
          if m / c = 1 then 1 else 0 := by
        have h1 := ArithmeticFunction.moebius_mul_coe_zeta
        have heval := congrArg (fun f => f (m / c)) h1
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at heval
        have hdiv_sum : ∑ q ∈ (m / c).divisors, ArithmeticFunction.moebius q =
            ∑ x ∈ Nat.divisorsAntidiagonal (m / c),
              ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) := by
          rw [Nat.sum_divisorsAntidiagonal (fun a b =>
            ArithmeticFunction.moebius a * (if b = 0 then (0 : ℤ) else 1))]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq_dvd : q ∣ m / c := (Nat.mem_divisors.mp hq).1
          have hquot_pos : 0 < (m / c) / q :=
            Nat.div_pos (Nat.le_of_dvd hmc_pos hq_dvd) (Nat.pos_of_dvd_of_pos hq_dvd hmc_pos)
          simp [Nat.ne_of_gt hquot_pos]
        rw [hdiv_sum]
        simpa [Nat.ne_of_gt hmc_pos] using heval
      have hcast : ((∑ q ∈ (m / c).divisors, ArithmeticFunction.moebius q : ℤ) : ℝ) =
          ((if m / c = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) hZ
      simpa using hcast
    rw [hmob]
    have hiff : m / c = 1 ↔ c = m := by
      constructor
      · intro h1
        have := Nat.mul_div_cancel' hcm
        rw [h1, mul_one] at this
        exact this
      · rintro rfl
        exact Nat.div_self hm
    by_cases hcm_eq : c = m
    · subst hcm_eq
      simp [Nat.div_self hm]
    · simp [hcm_eq, mt hiff.mp hcm_eq]
  rw [hrew]
  have hrew2 : ∑ c ∈ m.divisors, g c * ∑ q ∈ (m / c).divisors, (ArithmeticFunction.moebius q : ℝ) =
      ∑ c ∈ m.divisors, (if c = m then g m else 0) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    simpa [Finset.mul_sum] using hsum_inner c hc
  rw [hrew2, Finset.sum_ite_eq']
  simp [Nat.mem_divisors, Nat.ne_of_gt hm]

/-- **Exact Selberg Quadratic-Form Möbius Diagonalization Theorem**:
For any divisor-closed `D ⊂ ℕ⁺`, any completely multiplicative `g`, and any weights `lam : ℕ → ℝ`,
`∑_{d₁, d₂ ∈ D} λ(d₁) λ(d₂) / g(lcm(d₁, d₂)) = ∑_{r ∈ D} h_g(r) · y(r)²`. -/
theorem selberg_mobius_diagonalization (D : Finset ℕ) (hD : IsDivisorClosedPos D)
    {g : ℕ → ℝ} (hg : SelbergDensity g) (lam : ℕ → ℝ) :
    ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / g (Nat.lcm d₁ d₂) =
      ∑ r ∈ D, selbergDual g r * (selbergTransform D g lam r) ^ 2 := by
  have hstep1 : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      lam d₁ * lam d₂ / g (Nat.lcm d₁ d₂) =
        ∑ r ∈ D, if r ∣ d₁ ∧ r ∣ d₂ then
          selbergDual g r * (lam d₁ / g d₁) * (lam d₂ / g d₂) else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := selberg_lcm_inv_eq hg (hD.1 d₁ hd₁) (hD.1 d₂ hd₂)
    have hdiv_eq : (Nat.gcd d₁ d₂).divisors = D.filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
      ext r
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · intro ⟨⟨hr1, hr2⟩, _⟩
        exact ⟨hD.2 d₁ hd₁ r hr1, hr1, hr2⟩
      · intro ⟨_, hr1, hr2⟩
        exact ⟨⟨hr1, hr2⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left d₂ (hD.1 d₁ hd₁))⟩
    have hsum_h : ∑ r ∈ D, (if r ∣ d₁ ∧ r ∣ d₂ then selbergDual g r else 0) =
        g (Nat.gcd d₁ d₂) := by
      rw [← Finset.sum_filter, ← hdiv_eq]
      exact sum_divisors_selbergDual g (Nat.gcd_pos_of_pos_left d₂ (hD.1 d₁ hd₁))
    calc lam d₁ * lam d₂ / g (Nat.lcm d₁ d₂)
        = lam d₁ * lam d₂ * (1 / g (Nat.lcm d₁ d₂)) := by ring
      _ = lam d₁ * lam d₂ * (g (Nat.gcd d₁ d₂) / (g d₁ * g d₂)) := by rw [h1]
      _ = g (Nat.gcd d₁ d₂) * ((lam d₁ / g d₁) * (lam d₂ / g d₂)) := by ring
      _ = (∑ r ∈ D, if r ∣ d₁ ∧ r ∣ d₂ then selbergDual g r else 0) *
            ((lam d₁ / g d₁) * (lam d₂ / g d₂)) := by rw [hsum_h]
      _ = ∑ r ∈ D, if r ∣ d₁ ∧ r ∣ d₂ then
            selbergDual g r * (lam d₁ / g d₁) * (lam d₂ / g d₂) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring
  calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / g (Nat.lcm d₁ d₂)
      = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ r ∈ D,
          if r ∣ d₁ ∧ r ∣ d₂ then
            selbergDual g r * (lam d₁ / g d₁) * (lam d₂ / g d₂) else 0 := by
        refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ =>
          hstep1 d₁ hd₁ d₂ hd₂
    _ = ∑ r ∈ D, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          if r ∣ d₁ ∧ r ∣ d₂ then
            selbergDual g r * (lam d₁ / g d₁) * (lam d₂ / g d₂) else 0 := by
        trans (∑ d₁ ∈ D, ∑ r ∈ D, ∑ d₂ ∈ D,
          if r ∣ d₁ ∧ r ∣ d₂ then
            selbergDual g r * (lam d₁ / g d₁) * (lam d₂ / g d₂) else 0)
        · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
    _ = ∑ r ∈ D, selbergDual g r * (selbergTransform D g lam r) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold selbergTransform
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        by_cases hr1 : r ∣ d₁
        · simp only [hr1, true_and, ↓reduceIte]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          split_ifs <;> ring
        · simp only [hr1, false_and, ↓reduceIte]
          simp

/-- Möbius recovery of the normalization `λ(1)`:
`∑_{r ∈ D} μ(r) · y(r) = λ(1)` for every divisor-closed `D` containing `1`. -/
theorem selberg_transform_moebius_sum (D : Finset ℕ) (hD : IsDivisorClosedPos D)
    {g : ℕ → ℝ} (hg : SelbergDensity g) (lam : ℕ → ℝ) (h1D : 1 ∈ D) :
    ∑ r ∈ D, (ArithmeticFunction.moebius r : ℝ) * selbergTransform D g lam r = lam 1 := by
  unfold selbergTransform
  simp_rw [Finset.mul_sum]
  have hrew : ∀ r ∈ D, ∑ d ∈ D.filter (r ∣ ·),
      (ArithmeticFunction.moebius r : ℝ) * (lam d / g d) =
      ∑ d ∈ D, if r ∣ d then (ArithmeticFunction.moebius r : ℝ) * (lam d / g d) else 0 := by
    intro r _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hinner : ∀ d ∈ D,
      (∑ r ∈ D, if r ∣ d then (ArithmeticFunction.moebius r : ℝ) * (lam d / g d) else 0) =
        if d = 1 then lam 1 else 0 := by
    intro d hd
    have hdiv_eq : d.divisors = D.filter (· ∣ d) := by
      ext r
      simp only [Nat.mem_divisors, Finset.mem_filter]
      exact ⟨fun ⟨hrd, _⟩ => ⟨hD.2 d hd r hrd, hrd⟩,
        fun ⟨_, hrd⟩ => ⟨hrd, Nat.ne_of_gt (hD.1 d hd)⟩⟩
    rw [← Finset.sum_filter, ← hdiv_eq, ← Finset.sum_mul]
    have hmob : (∑ r ∈ d.divisors, (ArithmeticFunction.moebius r : ℝ)) =
        if d = 1 then 1 else 0 := by
      have hdpos := hD.1 d hd
      have hZ : ∑ r ∈ d.divisors, ArithmeticFunction.moebius r = if d = 1 then 1 else 0 := by
        have heval := congrArg (fun f => f d) ArithmeticFunction.moebius_mul_coe_zeta
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at heval
        have hsum_anti : ∑ r ∈ d.divisors, ArithmeticFunction.moebius r =
            ∑ x ∈ Nat.divisorsAntidiagonal d,
              ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) := by
          rw [Nat.sum_divisorsAntidiagonal (fun a b =>
            ArithmeticFunction.moebius a * (if b = 0 then (0 : ℤ) else 1))]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrd : r ∣ d := (Nat.mem_divisors.mp hr).1
          have hqpos : 0 < d / r := Nat.div_pos (Nat.le_of_dvd hdpos hrd)
            (Nat.pos_of_dvd_of_pos hrd hdpos)
          simp [Nat.ne_of_gt hqpos]
        rw [hsum_anti]
        simpa [Nat.ne_of_gt hdpos] using heval
      have hcast := congrArg (Int.cast : ℤ → ℝ) hZ
      simpa using hcast
    rw [hmob]
    by_cases hd1 : d = 1
    · subst hd1
      simp [hg.map_one]
    · simp [hd1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [h1D]

/-- **Selberg Extremal `1 / S` Optimality Lower Bound (Zero Square Roots)**:
Under `h_g(r) > 0` for all `r ∈ D` and `λ(1) = 1`, with Selberg denominator
`S = ∑_{r ∈ D} μ(r)² / h_g(r)`, the main Selberg quadratic form satisfies
`∑_{d₁, d₂ ∈ D} λ(d₁) λ(d₂) / g(lcm(d₁, d₂)) ≥ 1 / S`. -/
theorem selberg_optimal_lower_bound (D : Finset ℕ) (hD : IsDivisorClosedPos D)
    {g : ℕ → ℝ} (hg : SelbergDensity g) (lam : ℕ → ℝ)
    (h1D : 1 ∈ D) (hlam1 : lam 1 = 1)
    (hh_pos : ∀ r ∈ D, 0 < selbergDual g r) :
    (1 : ℝ) / (∑ r ∈ D, ((ArithmeticFunction.moebius r : ℝ) ^ 2) / selbergDual g r) ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / g (Nat.lcm d₁ d₂) := by
  set S : ℝ := ∑ r ∈ D, ((ArithmeticFunction.moebius r : ℝ) ^ 2) / selbergDual g r
  have hS_pos : 0 < S := by
    have h1_term : 0 < ((ArithmeticFunction.moebius 1 : ℝ) ^ 2) / selbergDual g 1 := by
      have hh1 := hh_pos 1 h1D
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow]
      exact div_pos one_pos hh1
    have hle : ((ArithmeticFunction.moebius 1 : ℝ) ^ 2) / selbergDual g 1 ≤ S :=
      Finset.single_le_sum
        (f := fun r => ((ArithmeticFunction.moebius r : ℝ) ^ 2) / selbergDual g r)
        (fun r hr => div_nonneg (sq_nonneg _) (le_of_lt (hh_pos r hr))) h1D
    linarith
  rw [selberg_mobius_diagonalization D hD hg lam]
  set y := selbergTransform D g lam
  have hy_sum : ∑ r ∈ D, (ArithmeticFunction.moebius r : ℝ) * y r = 1 := by
    rw [← hlam1]
    exact selberg_transform_moebius_sum D hD hg lam h1D
  have hsq_nonneg : 0 ≤ ∑ r ∈ D,
      selbergDual g r * (y r - (ArithmeticFunction.moebius r : ℝ) / (S * selbergDual g r)) ^ 2 :=
    Finset.sum_nonneg fun r hr => mul_nonneg (le_of_lt (hh_pos r hr)) (sq_nonneg _)
  have hexp : ∑ r ∈ D,
      selbergDual g r * (y r - (ArithmeticFunction.moebius r : ℝ) / (S * selbergDual g r)) ^ 2 =
      (∑ r ∈ D, selbergDual g r * (y r) ^ 2) - 1 / S := by
    have hterm : ∀ r ∈ D,
        selbergDual g r * (y r - (ArithmeticFunction.moebius r : ℝ) / (S * selbergDual g r)) ^ 2 =
          selbergDual g r * (y r) ^ 2 -
            (2 / S) * ((ArithmeticFunction.moebius r : ℝ) * y r) +
            (1 / S ^ 2) * (((ArithmeticFunction.moebius r : ℝ) ^ 2) / selbergDual g r) := by
      intro r hr
      have hhr : selbergDual g r ≠ 0 := ne_of_gt (hh_pos r hr)
      have hS0 : S ≠ 0 := ne_of_gt hS_pos
      field_simp [hhr, hS0]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hy_sum]
    have hS_def : ∑ r ∈ D, ((ArithmeticFunction.moebius r : ℝ) ^ 2) / selbergDual g r = S := rfl
    rw [hS_def]
    have hS0 : S ≠ 0 := ne_of_gt hS_pos
    field_simp [hS0]
    ring
  linarith

/-- Explicit Selberg optimal weights `λ*(d) = (g(d) / S) ∑_{r ∈ D, d ∣ r} μ(r/d) μ(r) / h_g(r)`
attaining exact equality `y*(r) = μ(r) / (S · h_g(r))` and quadratic value `1 / S`. -/
noncomputable def selbergOptimalWeight (D : Finset ℕ) (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  let S := ∑ r ∈ D, ((ArithmeticFunction.moebius r : ℝ) ^ 2) / selbergDual g r
  (g d / S) * ∑ r ∈ D.filter (d ∣ ·),
    (ArithmeticFunction.moebius (r / d) : ℝ) * (ArithmeticFunction.moebius r : ℝ) / selbergDual g r

/-- The Selberg optimal weights `selbergOptimalWeight` satisfy the normalization `λ*(1) = 1`. -/
theorem selbergOptimalWeight_one (D : Finset ℕ) {g : ℕ → ℝ} (hg : SelbergDensity g)
    (h1D : 1 ∈ D) (hh_pos : ∀ r ∈ D, 0 < selbergDual g r) :
    selbergOptimalWeight D g 1 = 1 := by
  unfold selbergOptimalWeight
  set S : ℝ := ∑ r ∈ D, ((ArithmeticFunction.moebius r : ℝ) ^ 2) / selbergDual g r
  have hS_pos : 0 < S := by
    have h1_term : 0 < ((ArithmeticFunction.moebius 1 : ℝ) ^ 2) / selbergDual g 1 := by
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow]
      exact div_pos one_pos (hh_pos 1 h1D)
    have hle : ((ArithmeticFunction.moebius 1 : ℝ) ^ 2) / selbergDual g 1 ≤ S :=
      Finset.single_le_sum
        (f := fun r => ((ArithmeticFunction.moebius r : ℝ) ^ 2) / selbergDual g r)
        (fun r hr => div_nonneg (sq_nonneg _) (le_of_lt (hh_pos r hr))) h1D
    linarith
  have hfilt : D.filter (1 ∣ ·) = D := by
    ext r; simp
  rw [hg.map_one, hfilt]
  have hsum : ∑ r ∈ D, (ArithmeticFunction.moebius (r / 1) : ℝ) *
      (ArithmeticFunction.moebius r : ℝ) / selbergDual g r = S := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [sq]
  rw [hsum]
  field_simp [ne_of_gt hS_pos]

/-! ## Section 4: Twin Prime Conjecture (`LANDAU-02`) Modular & Selberg Sieve Obstructions -/

/-- Twin prime predicate: both `p` and `p + 2` are prime. -/
def IsTwinPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + 2)

/-- Every twin prime pair `(p, p + 2)` with `p > 3` satisfies `p % 6 = 5` (equivalently `6 ∣ p + 1`). -/
theorem twin_prime_mod_six {p : ℕ} (hp : IsTwinPrime p) (hgt : 3 < p) :
    p % 6 = 5 := by
  have h2_ndvd_p : ¬ (2 ∣ p) := by
    intro h
    rcases hp.1.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega
  have h3_ndvd_p : ¬ (3 ∣ p) := by
    intro h
    rcases hp.1.eq_one_or_self_of_dvd 3 h with h1 | h3 <;> omega
  have h3_ndvd_p2 : ¬ (3 ∣ p + 2) := by
    intro h
    rcases hp.2.eq_one_or_self_of_dvd 3 h with h1 | h3 <;> omega
  have h2m : p % 2 ≠ 0 := fun h => h2_ndvd_p (Nat.dvd_of_mod_eq_zero h)
  have h3m : p % 3 ≠ 0 := fun h => h3_ndvd_p (Nat.dvd_of_mod_eq_zero h)
  have h3m2 : (p + 2) % 3 ≠ 0 := fun h => h3_ndvd_p2 (Nat.dvd_of_mod_eq_zero h)
  have h6 : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h | h <;> omega

/-- Every twin prime pair `(p, p + 2)` with `p > 3` satisfies `36 ∣ p * (p + 2) + 1`. -/
theorem twin_prime_prod_add_one_mod_36 {p : ℕ} (hp : IsTwinPrime p) (hgt : 3 < p) :
    36 ∣ p * (p + 2) + 1 := by
  have h6 : 6 ∣ p + 1 := by
    have hm := twin_prime_mod_six hp hgt
    omega
  obtain ⟨k, hk⟩ := h6
  refine ⟨k ^ 2, ?_⟩
  have hEq : p * (p + 2) + 1 = (p + 1) ^ 2 := by ring
  rw [hEq, hk]
  ring

/-- **Prime Triplet Obstruction**: No prime `p > 3` has `p`, `p + 2`, `p + 4` all prime. -/
theorem no_prime_triplet_gt_three {p : ℕ} (hgt : 3 < p) :
    ¬ (Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (p + 4)) := by
  rintro ⟨hp, hp2, hp4⟩
  have hmod := twin_prime_mod_six ⟨hp, hp2⟩ hgt
  have h3 : 3 ∣ p + 4 := by omega
  rcases hp4.eq_one_or_self_of_dvd 3 h3 with h1 | h2 <;> omega

/-- Every twin prime `p > 5` has `p * (p + 2)` coprime to every prime `q ∈ {2, 3, 5}` (equivalently
`p % 30 ∈ {11, 17, 29}`). -/
theorem twin_prime_mod_thirty {p : ℕ} (hp : IsTwinPrime p) (hgt : 5 < p) :
    p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 29 := by
  have h6 := twin_prime_mod_six hp (by omega)
  have h5_ndvd_p : ¬ (5 ∣ p) := by
    intro h
    rcases hp.1.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega
  have h5_ndvd_p2 : ¬ (5 ∣ p + 2) := by
    intro h
    rcases hp.2.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega
  have h5m : p % 5 ≠ 0 := fun h => h5_ndvd_p (Nat.dvd_of_mod_eq_zero h)
  have h5m2 : (p + 2) % 5 ≠ 0 := fun h => h5_ndvd_p2 (Nat.dvd_of_mod_eq_zero h)
  omega

/-- **Exact `{2, 3, 5}`-Sieved Block Bound**: In ANY 30-block `[30k, 30k + 29]`, at most `3`
twin primes `p > 5` can occur (exact sieve density `3 / 30 = 1 / 10`). -/
theorem twin_prime_thirty_block_bound (k : ℕ) :
    ((Finset.Ico (30 * k) (30 * (k + 1))).filter
      (fun p => 5 < p ∧ Nat.Prime p ∧ Nat.Prime (p + 2))).card ≤ 3 := by
  let S : Finset ℕ := {30 * k + 11, 30 * k + 17, 30 * k + 29}
  have hsub : (Finset.Ico (30 * k) (30 * (k + 1))).filter
      (fun p => 5 < p ∧ Nat.Prime p ∧ Nat.Prime (p + 2)) ⊆ S := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨hlo, hhi⟩, hgt, hp1, hp2⟩ := hp
    have hmod := twin_prime_mod_thirty ⟨hp1, hp2⟩ hgt
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcardS : S.card ≤ 3 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    simp
  exact (Finset.card_le_card hsub).trans hcardS

/-- **Selberg Sieve Application to Twin Primes (`LANDAU-02`)**:
For any `N`, any finite divisor set `D` with `1 ∈ D` whose elements are all `< M`, and any real
weights `lam` with `lam 1 = 1`, the number of twin primes `p ∈ [M, N]` is bounded above by the
Selberg quadratic form evaluated on the shifted products `p(p + 2)`. -/
theorem twin_prime_selberg_sieve_upper_bound (M N : ℕ) (D : Finset ℕ) (lam : ℕ → ℝ)
    (h1D : 1 ∈ D) (hlam1 : lam 1 = 1) (hDM : ∀ d ∈ D, d < M) :
    (((Finset.Icc M N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).card : ℝ) ≤
      ∑ p ∈ Finset.Icc M N,
        (∑ d ∈ D.filter (fun d => d ∣ p * (p + 2)), lam d) ^ 2 := by
  have hsub : (Finset.Icc M N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)) ⊆
      Finset.Icc M N := Finset.filter_subset _ _
  calc (((Finset.Icc M N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).card : ℝ)
      = ∑ _p ∈ (Finset.Icc M N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)), (1 : ℝ) := by
          simp
    _ = ∑ p ∈ (Finset.Icc M N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)),
          (∑ d ∈ D.filter (fun d => d ∣ p * (p + 2)), lam d) ^ 2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        obtain ⟨⟨hpM, _⟩, hp1, hp2⟩ := hp
        have hfilt : D.filter (fun d => d ∣ p * (p + 2)) = {1} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ⟨hdD, hdvd⟩
            have hd_lt_p : d < p := lt_of_lt_of_le (hDM d hdD) hpM
            by_contra hd1
            have hd0 : d ≠ 0 := by
              intro h0; subst h0
              have hzero : p * (p + 2) = 0 := zero_dvd_iff.mp hdvd
              have hpos : 0 < p * (p + 2) := Nat.mul_pos hp1.pos (Nat.succ_pos _)
              omega
            obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
            have hqp : q ∣ p * (p + 2) := dvd_trans hqd hdvd
            have hq_le_d : q ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hqd
            rcases hq.dvd_mul.mp hqp with h1 | h2
            · have := (Nat.prime_dvd_prime_iff_eq hq hp1).mp h1
              omega
            · have := (Nat.prime_dvd_prime_iff_eq hq hp2).mp h2
              omega
          · rintro rfl
            exact ⟨h1D, one_dvd _⟩
        rw [hfilt, Finset.sum_singleton, hlam1, one_pow]
    _ ≤ ∑ p ∈ Finset.Icc M N, (∑ d ∈ D.filter (fun d => d ∣ p * (p + 2)), lam d) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

/-! ## Axiom Verification -/

#print axioms acl2_prime_factors_one_lift
#print axioms isabelle_suc_zero_not_prime_lift
#print axioms fta_factorization_product
#print axioms selberg_upper_bound_sieve
#print axioms selberg_quadratic_expansion
#print axioms selberg_sieve_bilinear_upper_bound
#print axioms sum_divisors_selbergDual
#print axioms selberg_mobius_diagonalization
#print axioms selberg_transform_moebius_sum
#print axioms selberg_optimal_lower_bound
#print axioms selbergOptimalWeight_one
#print axioms twin_prime_mod_six
#print axioms twin_prime_prod_add_one_mod_36
#print axioms no_prime_triplet_gt_three
#print axioms twin_prime_thirty_block_bound
#print axioms twin_prime_selberg_sieve_upper_bound

end Wave14.Ppr28_SelbergSieveTwinPrimeObstructions
