/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robin's Inequality, Lagarias's Inequality, and Superabundant / Colossally Abundant Structure

Machine-checked analytic and structural number theory theorems connecting Robin's RH criterion
`σ(n) < e^γ n log log n`, Lagarias's RH criterion `σ(n) ≤ H_n + e^{H_n} log H_n`,
square-root `ω(n)` divisor-sum ceilings, `S`-smooth effective finiteness, unconditional
non-abundant / prime-power / semiprime / perfect verification, and Alaoglu–Erdős (1944)
prime-exponent monotonicity for superabundant and colossally abundant numbers.

## Epistemic Classification (MATH-INV-01)
- **Tier 2: Certified Structural Lemmas & Unconditional Partial Results** toward the Riemann
  Hypothesis via Robin's (1984) and Lagarias's (2002) criteria.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave10.RobinLagariasRHBridge

open ArithmeticFunction Finset Nat Real

/-! ## Section 1: Core Definitions and Robin → Lagarias Analytic Bridge -/

/-- The right-hand side of Lagarias's (2002) RH criterion: `H_n + exp(H_n) * log(H_n)`. -/
noncomputable def lagariasRHS (n : ℕ) : ℝ :=
  (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)

/-- The right-hand side of Robin's (1984) RH criterion: `exp(γ) * n * log(log n)`. -/
noncomputable def robinRHS (n : ℕ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ))

/-- Lagarias's inequality at `n`: `σ₁(n) ≤ H_n + exp(H_n) * log(H_n)`. -/
def SatisfiesLagarias (n : ℕ) : Prop :=
  (ArithmeticFunction.sigma 1 n : ℝ) ≤ lagariasRHS n

/-- Robin's inequality at `n`: `σ₁(n) < exp(γ) * n * log(log n)`. -/
def SatisfiesRobin (n : ℕ) : Prop :=
  (ArithmeticFunction.sigma 1 n : ℝ) < robinRHS n

/-- A positive integer `n` is superabundant (Alaoglu–Erdős 1944) if `σ(m)/m < σ(n)/n`
for every `0 < m < n`. -/
def IsSuperabundant (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n →
    (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) <
      (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ)

/-- A positive integer `n` is colossally abundant with parameter `ε > 0` if `σ(m)/m^{1+ε}`
is maximized over all `m > 0` at `n`. -/
def IsColossallyAbundant (n : ℕ) (ε : ℝ) : Prop :=
  0 < n ∧ 0 < ε ∧ ∀ m : ℕ, 0 < m →
    (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) ^ (1 + ε) ≤
      (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

/-- Exact lower bound on the `n`-th harmonic number from Mathlib's `eulerMascheroniSeq'`:
`log n + γ < H_n` for every `n ≥ 1`. -/
theorem harmonic_gt_log_add_gamma {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) + Real.eulerMascheroniConstant < (harmonic n : ℝ) := by
  have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [Real.eulerMascheroniSeq', if_neg (by omega)] at hlt
  linarith

/-- Exact equality in Lagarias's inequality at `n = 1`: `σ₁(1) = H_1 + e^{H_1} log H_1 = 1`. -/
theorem lagarias_eq_at_one :
    (ArithmeticFunction.sigma 1 1 : ℝ) = lagariasRHS 1 := by
  unfold lagariasRHS
  have h1 : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic_succ, harmonic_zero]
  rw [h1, Real.log_one, mul_zero, add_zero]
  simp

/-- For every `n ≥ 3`, `1 < log n`. -/
lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) < Real.log (n : ℝ) := by
  have h3 : (Real.exp 1 : ℝ) < (n : ℝ) := by
    have hlt := Real.exp_one_lt_d9
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) h3

/-- **Exact Robin-to-Lagarias Comparison**:
For every `n ≥ 3`, `e^γ * n * log(log n) < e^{H_n} * log(H_n) < H_n + e^{H_n} * log(H_n)`. -/
theorem robin_rhs_lt_lagarias_rhs {n : ℕ} (hn : 3 ≤ n) :
    robinRHS n < lagariasRHS n := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hloglog_pos : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
  have hγ_pos : (0 : ℝ) < Real.eulerMascheroniConstant := by
    have := Real.one_half_lt_eulerMascheroniConstant; linarith
  have hH_gt : Real.log (n : ℝ) + Real.eulerMascheroniConstant < (harmonic n : ℝ) :=
    harmonic_gt_log_add_gamma hn1
  have hH_gt_log : Real.log (n : ℝ) < (harmonic n : ℝ) := by linarith
  have hH_pos : (0 : ℝ) < (harmonic n : ℝ) := by linarith
  have hexp_lt : Real.exp Real.eulerMascheroniConstant * (n : ℝ) < Real.exp (harmonic n : ℝ) := by
    calc Real.exp Real.eulerMascheroniConstant * (n : ℝ)
        = Real.exp Real.eulerMascheroniConstant * Real.exp (Real.log (n : ℝ)) := by
          rw [Real.exp_log hn_pos]
      _ = Real.exp (Real.log (n : ℝ) + Real.eulerMascheroniConstant) := by
          rw [add_comm, Real.exp_add]
      _ < Real.exp (harmonic n : ℝ) := Real.exp_lt_exp.mpr hH_gt
  have hlogH_gt : Real.log (Real.log (n : ℝ)) < Real.log (harmonic n : ℝ) :=
    Real.log_lt_log hlog_pos hH_gt_log
  have hprod_lt :
      Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) <
        Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
    have h1 : Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) <
        Real.exp (harmonic n : ℝ) * Real.log (Real.log (n : ℝ)) :=
      mul_lt_mul_of_pos_right hexp_lt hloglog_pos
    have h2 : Real.exp (harmonic n : ℝ) * Real.log (Real.log (n : ℝ)) <
        Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) :=
      mul_lt_mul_of_pos_left hlogH_gt (Real.exp_pos _)
    exact h1.trans h2
  unfold robinRHS lagariasRHS
  linarith

/-- **Robin Implies Strict Lagarias (`n ≥ 3`)**:
For every `n ≥ 3`, Robin's inequality strictly implies Lagarias's inequality. -/
theorem robin_implies_lagarias {n : ℕ} (hn : 3 ≤ n) (hR : SatisfiesRobin n) :
    (ArithmeticFunction.sigma 1 n : ℝ) < lagariasRHS n ∧ SatisfiesLagarias n := by
  have hlt := hR.trans (robin_rhs_lt_lagarias_rhs hn)
  exact ⟨hlt, hlt.le⟩

/-! ## Section 2: Sharp Square-Root `ω(n)` Divisor-Sum Ceilings & Unconditional Robin/Lagarias -/

/-- Exact prime-power divisor-sum identity:
`σ₁(p^k) / p^k = (p^{k+1} - 1) / (p^k (p - 1))`. -/
lemma sigma_prime_pow_div_eq {p k : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.sigma 1 (p ^ k) : ℝ) / ((p ^ k : ℕ) : ℝ) =
      ((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) ^ k * ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hsig : (ArithmeticFunction.sigma 1 (p ^ k) : ℝ) =
      ((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) - 1) := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hp]
    simp only [mul_one, Nat.cast_sum, Nat.cast_pow]
    rw [eq_div_iff hp_sub_pos.ne']
    exact geom_sum_mul (p : ℝ) (k + 1)
  rw [hsig, Nat.cast_pow, div_div, mul_comm ((p : ℝ) - 1)]

/-- Strict Euler-factor upper bound for prime powers:
`σ₁(p^k) / p^k < p / (p - 1)`. -/
lemma sigma_prime_pow_div_lt {p k : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.sigma 1 (p ^ k) : ℝ) / ((p ^ k : ℕ) : ℝ) <
      (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  rw [sigma_prime_pow_div_eq hp, div_lt_div_iff₀ (mul_pos hpk_pos hp_sub_pos) hp_sub_pos]
  have : ((p : ℝ) ^ (k + 1) - 1) * ((p : ℝ) - 1) =
      (p : ℝ) * ((p : ℝ) ^ k * ((p : ℝ) - 1)) - ((p : ℝ) - 1) := by ring
  linarith

/-- Global strict Euler-product ceiling `σ₁(n)/n < ∏_{p | n} p/(p-1)` for all `n > 1`. -/
lemma sigma_div_self_lt_euler_prod {n : ℕ} (hn : 1 < n) :
    (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) <
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hsig_prod : ArithmeticFunction.sigma 1 n =
      ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn0]
    exact Finset.prod_congr n.support_factorization fun _ _ => rfl
  have hn_prod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Nat.prod_primeFactors_pow_factorization hn0
  have h1 : (ArithmeticFunction.sigma 1 n : ℝ) =
      ((∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) : ℕ) : ℝ) :=
    congrArg Nat.cast hsig_prod
  have h2 : (n : ℝ) = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) :=
    congrArg Nat.cast hn_prod
  have hratio : (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) =
      ∏ p ∈ n.primeFactors,
        (ArithmeticFunction.sigma 1 (p ^ n.factorization p) : ℝ) /
          ((p ^ n.factorization p : ℕ) : ℝ) := by
    rw [h1, h2, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
  rw [hratio]
  refine Finset.prod_lt_prod_of_nonempty ?_ ?_ (Nat.nonempty_primeFactors.mpr hn)
  · intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hsig_pos : 0 < ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hpr]
      exact Finset.sum_pos (fun _ _ => pow_pos hpr.pos _) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hpk_pos : 0 < p ^ n.factorization p := pow_pos hpr.pos _
    exact div_pos (by exact_mod_cast hsig_pos) (by exact_mod_cast hpk_pos)
  · intro p hp
    exact sigma_prime_pow_div_lt (Nat.prime_of_mem_primeFactors hp)

/-- Antitonicity of `x ↦ x / (x - 1)` on `(1, ∞)`. -/
lemma div_sub_one_antitone {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    b / (b - 1) ≤ a / (a - 1) := by
  have ha0 : 0 < a - 1 := by linarith
  have hb0 : 0 < b - 1 := by linarith
  rw [div_le_div_iff₀ hb0 ha0]
  nlinarith

/-- Telescoping squared Wallis-type product bound:
`(∏_{j ∈ range m} (2j + 3) / (2j + 2)) ^ 2 ≤ 2 m + 1` for all `m : ℕ`. -/
lemma wallis_odd_prod_sq_le (m : ℕ) :
    (∏ j ∈ Finset.range m, ((2 * j + 3 : ℝ) / (2 * j + 2 : ℝ))) ^ 2 ≤ (2 * m + 1 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_pow]
    have hstep : (((2 * m + 3 : ℝ) / (2 * m + 2 : ℝ))) ^ 2 ≤
        (2 * m + 3 : ℝ) / (2 * m + 1 : ℝ) := by
      have h1 : (0 : ℝ) < 2 * m + 2 := by positivity
      have h2 : (0 : ℝ) < 2 * m + 1 := by positivity
      rw [div_pow, div_le_div_iff₀ (pow_pos h1 2) h2]
      nlinarith
    have hpos_rhs : (0 : ℝ) < 2 * m + 1 := by positivity
    calc (∏ j ∈ Finset.range m, ((2 * j + 3 : ℝ) / (2 * j + 2 : ℝ))) ^ 2 *
          ((2 * m + 3 : ℝ) / (2 * m + 2 : ℝ)) ^ 2
        ≤ (2 * m + 1 : ℝ) * ((2 * m + 3 : ℝ) / (2 * m + 1 : ℝ)) :=
          mul_le_mul ih hstep (sq_nonneg _) (by positivity)
      _ = 2 * (m + 1 : ℕ) + 1 := by
          field_simp [hpos_rhs.ne']
          push_cast; ring

/-- Strict monotonicity of odd primes: if `e : Fin k ↪o ℕ` enumerates primes and `e 0 ≥ 3`,
then `2 * i + 3 ≤ e i` for all `i : Fin k`. -/
lemma odd_prime_orderEmb_ge {k : ℕ} (e : Fin k ↪o ℕ)
    (hprime : ∀ i, (e i).Prime) (hk : 0 < k) (h0 : 3 ≤ e ⟨0, hk⟩) :
    ∀ i : Fin k, 2 * i.val + 3 ≤ e i := by
  intro ⟨i, hi⟩
  dsimp only
  induction i with
  | zero => exact h0
  | succ j ih =>
    have hj : j < k := by omega
    have hprev := ih hj
    have hlt : e ⟨j, hj⟩ < e ⟨j + 1, hi⟩ := e.strictMono (by show j < j + 1; omega)
    have hodd1 : Odd (e ⟨j, hj⟩) := (hprime ⟨j, hj⟩).odd_of_ne_two (by omega)
    have hodd2 : Odd (e ⟨j + 1, hi⟩) := (hprime ⟨j + 1, hi⟩).odd_of_ne_two (by omega)
    obtain ⟨a, ha⟩ := hodd1
    obtain ⟨b, hb⟩ := hodd2
    omega

/-- For any strictly increasing enumeration `e : Fin k ↪o ℕ` of primes, every index `i ≥ 1`
satisfies `2 * i + 1 ≤ e i`. -/
lemma prime_orderEmb_ge_of_pos {k : ℕ} (e : Fin k ↪o ℕ)
    (hprime : ∀ i, (e i).Prime) :
    ∀ i : Fin k, 1 ≤ i.val → 2 * i.val + 1 ≤ e i := by
  intro ⟨i, hi⟩ hi1
  dsimp only at hi1 ⊢
  induction i with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have h0 : 2 ≤ e ⟨0, by omega⟩ := (hprime ⟨0, by omega⟩).two_le
      have hlt : e ⟨0, by omega⟩ < e ⟨0 + 1, hi⟩ := e.strictMono (by show 0 < 0 + 1; omega)
      omega
    · have hj : j < k := by omega
      have hprev := ih hj hjpos
      have hlt : e ⟨j, hj⟩ < e ⟨j + 1, hi⟩ := e.strictMono (by show j < j + 1; omega)
      have hodd1 : Odd (e ⟨j, hj⟩) := (hprime ⟨j, hj⟩).odd_of_ne_two (by omega)
      have hodd2 : Odd (e ⟨j + 1, hi⟩) := (hprime ⟨j + 1, hi⟩).odd_of_ne_two (by omega)
      obtain ⟨a, ha⟩ := hodd1
      obtain ⟨b, hb⟩ := hodd2
      omega

/-- **Sharp Square-Root `ω(n)` Divisor-Sum Ceiling (All `n > 1`)**:
For every integer `n > 1` with `ω(n) = n.primeFactors.card` distinct prime factors,
$$\frac{\sigma_1(n)}{n} < 2 \sqrt{2 \omega(n) - 1}.$$ -/
theorem sigma_div_self_lt_two_sqrt_two_omega_sub_one {n : ℕ} (hn : 1 < n) :
    (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) <
      2 * Real.sqrt (2 * (n.primeFactors.card : ℝ) - 1) := by
  set S := n.primeFactors
  set k := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let e : Fin (m + 1) ↪o ℕ := S.orderEmbOfFin hm
  have hprime : ∀ i : Fin (m + 1), (e i).Prime := fun i =>
    Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem S hm i)
  have hmap : Finset.univ.map e.toEmbedding = S := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S hm i
    · intro hp
      have : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S hm]; exact hp
      exact Set.mem_range.mp this
  have hprod_eq : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) =
      ∏ i : Fin (m + 1), ((e i : ℝ) / ((e i : ℝ) - 1)) := by
    rw [← hmap, Finset.prod_map]
    rfl
  have hsplit : ∏ i : Fin (m + 1), ((e i : ℝ) / ((e i : ℝ) - 1)) =
      ((e 0 : ℝ) / ((e 0 : ℝ) - 1)) *
        ∏ j : Fin m, ((e j.succ : ℝ) / ((e j.succ : ℝ) - 1)) :=
    Fin.prod_univ_succ (fun i : Fin (m + 1) => (e i : ℝ) / ((e i : ℝ) - 1))
  have hfirst : (e 0 : ℝ) / ((e 0 : ℝ) - 1) ≤ 2 := by
    have h2 : (2 : ℝ) ≤ (e 0 : ℝ) := by exact_mod_cast (hprime 0).two_le
    calc (e 0 : ℝ) / ((e 0 : ℝ) - 1)
        ≤ (2 : ℝ) / ((2 : ℝ) - 1) := div_sub_one_antitone (by norm_num) h2
      _ = 2 := by norm_num
  have hrest :
      ∏ j : Fin m, ((e j.succ : ℝ) / ((e j.succ : ℝ) - 1)) ≤
        ∏ j ∈ Finset.range m, ((2 * j + 3 : ℝ) / (2 * j + 2 : ℝ)) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ => (2 * j + 3 : ℝ) / (2 * j + 2 : ℝ))]
    refine Finset.prod_le_prod ?_ ?_
    · intro j _
      have hgt1 : (1 : ℝ) < (e j.succ : ℝ) := by exact_mod_cast (hprime j.succ).one_lt
      exact div_nonneg (by linarith) (by linarith)
    · intro j _
      have hge_nat : 2 * j.succ.val + 1 ≤ e j.succ :=
        prime_orderEmb_ge_of_pos e hprime j.succ (by simp)
      have hge : (2 * (j.val : ℝ) + 3 : ℝ) ≤ (e j.succ : ℝ) := by
        have : 2 * j.val + 3 ≤ e j.succ := by simp [Fin.val_succ] at hge_nat; omega
        exact_mod_cast this
      have hgt1 : (1 : ℝ) < 2 * (j.val : ℝ) + 3 := by
        have h0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
        linarith
      have hstep := div_sub_one_antitone hgt1 hge
      have hden : (2 * (j.val : ℝ) + 3 : ℝ) - 1 = 2 * (j.val : ℝ) + 2 := by ring
      rwa [hden] at hstep
  have hwallis_sqrt :
      ∏ j ∈ Finset.range m, ((2 * j + 3 : ℝ) / (2 * j + 2 : ℝ)) ≤
        Real.sqrt (2 * (k : ℝ) - 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq := wallis_odd_prod_sq_le m
    have hk_eq : (2 * (k : ℝ) - 1) = (2 * m + 1 : ℝ) := by rw [hm]; push_cast; ring
    rw [hk_eq]
    exact hsq
  have heuler_le : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤ 2 * Real.sqrt (2 * (k : ℝ) - 1) := by
    rw [hprod_eq, hsplit]
    have hrest_nn : 0 ≤ ∏ j : Fin m, ((e j.succ : ℝ) / ((e j.succ : ℝ) - 1)) := by
      refine Finset.prod_nonneg fun j _ => ?_
      have hgt1 : (1 : ℝ) < (e j.succ : ℝ) := by exact_mod_cast (hprime j.succ).one_lt
      exact div_nonneg (by linarith) (by linarith)
    exact mul_le_mul hfirst (hrest.trans hwallis_sqrt) hrest_nn (by norm_num)
  exact (sigma_div_self_lt_euler_prod hn).trans_le heuler_le

/-- **Sharp Square-Root `ω(n)` Divisor-Sum Ceiling (Odd `n > 1`)**:
For every odd integer `n > 1` with `ω(n) = n.primeFactors.card` distinct prime factors,
$$\frac{\sigma_1(n)}{n} < \sqrt{2 \omega(n) + 1}.$$ -/
theorem sigma_div_self_odd_lt_sqrt_two_omega_add_one {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) <
      Real.sqrt (2 * (n.primeFactors.card : ℝ) + 1) := by
  set S := n.primeFactors
  set k := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  let e : Fin k ↪o ℕ := S.orderEmbOfFin rfl
  have hprime : ∀ i : Fin k, (e i).Prime := fun i =>
    Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem S rfl i)
  have hge3 : 3 ≤ e ⟨0, hk_pos⟩ := by
    have hmem : e ⟨0, hk_pos⟩ ∈ n.primeFactors := Finset.orderEmbOfFin_mem S rfl ⟨0, hk_pos⟩
    have hdvd : e ⟨0, hk_pos⟩ ∣ n := Nat.dvd_of_mem_primeFactors hmem
    have hne2 : e ⟨0, hk_pos⟩ ≠ 2 := by
      intro h2
      rw [h2] at hdvd
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
    have h2le := (hprime ⟨0, hk_pos⟩).two_le
    omega
  have hmap : Finset.univ.map e.toEmbedding = S := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl i
    · intro hp
      have : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S rfl]; exact hp
      exact Set.mem_range.mp this
  have hprod_eq : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) =
      ∏ i : Fin k, ((e i : ℝ) / ((e i : ℝ) - 1)) := by
    rw [← hmap, Finset.prod_map]; rfl
  have hbound :
      ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤
        ∏ j ∈ Finset.range k, ((2 * j + 3 : ℝ) / (2 * j + 2 : ℝ)) := by
    rw [hprod_eq, ← Fin.prod_univ_eq_prod_range (fun j : ℕ => (2 * j + 3 : ℝ) / (2 * j + 2 : ℝ))]
    refine Finset.prod_le_prod ?_ ?_
    · intro j _
      have hgt1 : (1 : ℝ) < (e j : ℝ) := by exact_mod_cast (hprime j).one_lt
      exact div_nonneg (by linarith) (by linarith)
    · intro j _
      have hge_nat : 2 * j.val + 3 ≤ e j :=
        odd_prime_orderEmb_ge e hprime hk_pos hge3 j
      have hge : (2 * (j.val : ℝ) + 3 : ℝ) ≤ (e j : ℝ) := by exact_mod_cast hge_nat
      have hgt1 : (1 : ℝ) < 2 * (j.val : ℝ) + 3 := by
        have h0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
        linarith
      have hstep := div_sub_one_antitone hgt1 hge
      have hden : (2 * (j.val : ℝ) + 3 : ℝ) - 1 = 2 * (j.val : ℝ) + 2 := by ring
      rwa [hden] at hstep
  have hsqrt : ∏ j ∈ Finset.range k, ((2 * j + 3 : ℝ) / (2 * j + 2 : ℝ)) ≤
      Real.sqrt (2 * (k : ℝ) + 1) :=
    Real.le_sqrt_of_sq_le (wallis_odd_prod_sq_le k)
  exact (sigma_div_self_lt_euler_prod hn).trans_le (hbound.trans hsqrt)

/-- **Unconditional Robin & Lagarias Inequality Beyond Hardy–Ramanujan Normal Order**:
Every integer `n ≥ 3` satisfying `2 √(2 ω(n) - 1) ≤ e^γ log(log n)` unconditionally satisfies
BOTH Robin's inequality and Lagarias's inequality. -/
theorem robin_and_lagarias_of_omega_bound {n : ℕ} (hn : 3 ≤ n)
    (hω : 2 * Real.sqrt (2 * (n.primeFactors.card : ℝ) - 1) ≤
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ))) :
    SatisfiesRobin n ∧ SatisfiesLagarias n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 := sigma_div_self_lt_two_sqrt_two_omega_sub_one (by omega : 1 < n)
  have hR : SatisfiesRobin n := by
    unfold SatisfiesRobin robinRHS
    rw [show Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ))) * (n : ℝ) by ring]
    exact (div_lt_iff₀ hn_pos).mp (h1.trans_le hω)
  exact ⟨hR, (robin_implies_lagarias hn hR).2⟩

/-- **Unconditional Robin & Lagarias Inequality for Odd Integers via `ω(n)`**. -/
theorem robin_and_lagarias_of_odd_omega_bound {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hω : Real.sqrt (2 * (n.primeFactors.card : ℝ) + 1) ≤
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ))) :
    SatisfiesRobin n ∧ SatisfiesLagarias n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 := sigma_div_self_odd_lt_sqrt_two_omega_add_one (by omega : 1 < n) hodd
  have hR : SatisfiesRobin n := by
    unfold SatisfiesRobin robinRHS
    rw [show Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ))) * (n : ℝ) by ring]
    exact (div_lt_iff₀ hn_pos).mp (h1.trans_le hω)
  exact ⟨hR, (robin_implies_lagarias hn hR).2⟩

/-- **Effective Finiteness of `S`-Smooth Counterexamples to Robin & Lagarias**:
For ANY finite set of primes `S`, every `S`-smooth integer `n ≥ 3` (`n.primeFactors ⊆ S`) with
`∏_{p ∈ S} p/(p-1) ≤ e^γ log(log n)` satisfies BOTH Robin's and Lagarias's inequalities. -/
theorem robin_and_lagarias_of_smooth {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : 3 ≤ n) (hsmooth : n.primeFactors ⊆ S)
    (hbound : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ))) :
    SatisfiesRobin n ∧ SatisfiesLagarias n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 := sigma_div_self_lt_euler_prod (by omega : 1 < n)
  have hsub_le : ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
      ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) := by
    have hsplit := Finset.prod_sdiff hsmooth (f := fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))
    rw [← hsplit]
    have hge1 : 1 ≤ ∏ p ∈ S \ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.one_le_prod fun p hp => ?_
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p (Finset.mem_sdiff.mp hp).1).one_lt
      have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      exact (le_div_iff₀ hsub).mpr (by linarith)
    have hnn : 0 ≤ ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      exact div_nonneg (by linarith) (by linarith)
    exact le_mul_of_one_le_left hnn hge1
  have hR : SatisfiesRobin n := by
    unfold SatisfiesRobin robinRHS
    rw [show Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ))) * (n : ℝ) by ring]
    exact (div_lt_iff₀ hn_pos).mp ((h1.trans_le hsub_le).trans_le hbound)
  exact ⟨hR, (robin_implies_lagarias hn hR).2⟩

/-! ## Section 3: Unconditional Non-Abundant, Prime-Power, Semiprime, and Perfect Verification -/

/-- Helper: `exp (p / q) < b` from `(2.7182818286)^p < b^q`. -/
private lemma exp_div_lt_of_pow {p q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 < b)
    (hpow : (2.7182818286 : ℝ) ^ p < b ^ q) :
    Real.exp ((p : ℝ) / (q : ℝ)) < b := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexp_pow : (Real.exp ((p : ℝ) / (q : ℝ))) ^ q = (Real.exp 1) ^ p := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; field_simp [hq_pos.ne']
  have hlt : (Real.exp ((p : ℝ) / (q : ℝ))) ^ q < b ^ q := by
    rw [hexp_pow]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa using hpow
    · exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hp.ne').trans hpow
  exact lt_of_pow_lt_pow_left₀ q hb.le hlt

/-- Helper: `b < exp (p / q)` from `b^q < (2.7182818283)^p`. -/
private lemma lt_exp_div_of_pow {p q : ℕ} (hq : 0 < q) {b : ℝ} (_hb : 0 ≤ b)
    (hpow : b ^ q < (2.7182818283 : ℝ) ^ p) :
    b < Real.exp ((p : ℝ) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexp_pow : (Real.exp ((p : ℝ) / (q : ℝ))) ^ q = (Real.exp 1) ^ p := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; field_simp [hq_pos.ne']
  have hlt : b ^ q < (Real.exp ((p : ℝ) / (q : ℝ))) ^ q := by
    rw [hexp_pow]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa using hpow
    · exact hpow.trans (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) hp.ne')
  exact lt_of_pow_lt_pow_left₀ q (Real.exp_pos _).le hlt

/-- Helper: lower bound `lagariasRHS n` from rational bounds on `H_n`, `log H_n`, and `exp H_n`. -/
private lemma lt_lagariasRHS_of_bounds {n : ℕ} {h a b c : ℝ}
    (hh_pos : 0 < h) (ha_nn : 0 ≤ a)
    (hh : h ≤ (harmonic n : ℝ))
    (ha : Real.exp a < h)
    (hb : b ≤ Real.exp h)
    (hc : c < h + b * a) :
    c < lagariasRHS n := by
  have hH_pos : 0 < (harmonic n : ℝ) := lt_of_lt_of_le hh_pos hh
  have hlog : a < Real.log (harmonic n : ℝ) :=
    (Real.lt_log_iff_exp_lt hH_pos).mpr (lt_of_lt_of_le ha hh)
  have hexp : b ≤ Real.exp (harmonic n : ℝ) := hb.trans (Real.exp_le_exp.mpr hh)
  have hmul : b * a ≤ Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) :=
    mul_le_mul hexp hlog.le ha_nn (Real.exp_pos _).le
  unfold lagariasRHS
  linarith

/-- Helper: lift rational lower bound `q ≤ harmonic n` to `ℝ`. -/
private lemma rat_le_harmonic_real {n : ℕ} {q : ℚ} (h : q ≤ harmonic n) :
    (q : ℝ) ≤ (harmonic n : ℝ) :=
  Rat.cast_le.mpr h

/-- Monotonicity of `harmonic n` as a real number. -/
lemma harmonic_mono : Monotone (fun n : ℕ => (harmonic n : ℝ)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [harmonic_succ, Rat.cast_add]
  have hnn : (0 : ℝ) ≤ (((((n + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)) := by positivity
  linarith

/-- `1.648 < exp (1 / 2) < exp γ`. -/
lemma exp_gamma_gt_1648 : (1.648 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
  have h1 : (1.648 : ℝ) < Real.exp ((1 : ℕ) / (2 : ℕ) : ℝ) :=
    lt_exp_div_of_pow (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.exp ((1 : ℕ) / (2 : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    Real.exp_lt_exp.mpr (by simpa using Real.one_half_lt_eulerMascheroniConstant)
  exact h1.trans h2

/-- `2 < exp γ * log (log n)` for all `n ≥ 30`. -/
lemma two_lt_exp_gamma_mul_log_log {n : ℕ} (hn : 30 ≤ n) :
    (2 : ℝ) < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) := by
  have hlog30 : (17 / 5 : ℝ) < Real.log (30 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := exp_div_lt_of_pow (p := 17) (q := 5) (by norm_num) (b := 30) (by norm_num) (by norm_num)
    simpa using this
  have hlogn : (17 / 5 : ℝ) < Real.log (n : ℝ) :=
    hlog30.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hloglog : (11 / 9 : ℝ) < Real.log (Real.log (n : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have h1 := exp_div_lt_of_pow (p := 11) (q := 9) (by norm_num) (b := 17 / 5) (by norm_num) (by norm_num)
    exact (by simpa using h1 : Real.exp (11 / 9 : ℝ) < 17 / 5).trans hlogn
  have heg := exp_gamma_gt_1648
  nlinarith

/-- **Unconditional Robin's Inequality for Non-Abundant Integers (`n ≥ 30`)**:
Every integer `n ≥ 30` with `σ₁(n) ≤ 2n` (every deficient or perfect number, every prime power,
every squarefree semiprime) unconditionally satisfies Robin's inequality. -/
theorem robin_of_nonabundant {n : ℕ} (hn : 30 ≤ n)
    (hnonab : ArithmeticFunction.sigma 1 n ≤ 2 * n) :
    SatisfiesRobin n := by
  unfold SatisfiesRobin robinRHS
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsig : (ArithmeticFunction.sigma 1 n : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnonab
  have h2 := two_lt_exp_gamma_mul_log_log hn
  nlinarith

/-- For every `n ≥ 17`, `2 * n < lagariasRHS n`. -/
lemma two_mul_lt_lagariasRHS_of_ge_17 {n : ℕ} (hn : 17 ≤ n) :
    2 * (n : ℝ) < lagariasRHS n := by
  have hH17 : (17 / 5 : ℝ) ≤ (harmonic 17 : ℝ) := by
    have hq : ((17 / 5 : ℚ) : ℝ) ≤ (harmonic 17 : ℝ) :=
      rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
    simpa using hq
  have hHn : (17 / 5 : ℝ) ≤ (harmonic n : ℝ) := hH17.trans (harmonic_mono hn)
  have hlogH : (11 / 9 : ℝ) < Real.log (harmonic n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have h1 := exp_div_lt_of_pow (p := 11) (q := 9) (by norm_num) (b := 17 / 5) (by norm_num) (by norm_num)
    exact (by simpa using h1 : Real.exp (11 / 9 : ℝ) < 17 / 5).trans_le hHn
  have hexpH : Real.exp Real.eulerMascheroniConstant * (n : ℝ) < Real.exp (harmonic n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc Real.exp Real.eulerMascheroniConstant * (n : ℝ)
        = Real.exp (Real.log (n : ℝ) + Real.eulerMascheroniConstant) := by
          rw [add_comm, Real.exp_add, Real.exp_log hn_pos]
      _ < Real.exp (harmonic n : ℝ) := Real.exp_lt_exp.mpr (harmonic_gt_log_add_gamma (by omega))
  have heg := exp_gamma_gt_1648
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp_gt : (1.648 : ℝ) * (n : ℝ) < Real.exp (harmonic n : ℝ) := by nlinarith
  unfold lagariasRHS
  nlinarith

/-- For every `n ∈ [11, 16]`, `2 * n < lagariasRHS n`. -/
lemma two_mul_lt_lagariasRHS_of_11_to_16 {n : ℕ} (hlo : 11 ≤ n) (hhi : n ≤ 16) :
    2 * (n : ℝ) < lagariasRHS n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexpH : (1.648 : ℝ) * (n : ℝ) < Real.exp (harmonic n : ℝ) := by
    have h1 : Real.exp Real.eulerMascheroniConstant * (n : ℝ) < Real.exp (harmonic n : ℝ) := by
      calc Real.exp Real.eulerMascheroniConstant * (n : ℝ)
          = Real.exp (Real.log (n : ℝ) + Real.eulerMascheroniConstant) := by
            rw [add_comm, Real.exp_add, Real.exp_log hn_pos]
        _ < Real.exp (harmonic n : ℝ) := Real.exp_lt_exp.mpr (harmonic_gt_log_add_gamma (by omega))
    have heg := exp_gamma_gt_1648
    nlinarith
  by_cases h15 : 15 ≤ n
  · have hH15 : (16 / 5 : ℝ) ≤ (harmonic 15 : ℝ) := by
      have hq : ((16 / 5 : ℚ) : ℝ) ≤ (harmonic 15 : ℝ) :=
        rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
      simpa using hq
    have hHn : (16 / 5 : ℝ) ≤ (harmonic n : ℝ) := hH15.trans (harmonic_mono h15)
    have hlogH : (8 / 7 : ℝ) < Real.log (harmonic n : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have h1 := exp_div_lt_of_pow (p := 8) (q := 7) (by norm_num) (b := 16 / 5) (by norm_num) (by norm_num)
      exact (by simpa using h1 : Real.exp (8 / 7 : ℝ) < 16 / 5).trans_le hHn
    have hmul : (1.648 : ℝ) * (n : ℝ) * (8 / 7 : ℝ) <
        Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) :=
      mul_lt_mul hexpH hlogH.le (by norm_num) (Real.exp_pos _).le
    have hn16 : (n : ℝ) ≤ 16 := by exact_mod_cast hhi
    unfold lagariasRHS
    linarith
  · have hH11 : (3 : ℝ) ≤ (harmonic 11 : ℝ) := by
      have hq : ((3 : ℚ) : ℝ) ≤ (harmonic 11 : ℝ) :=
        rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
      simpa using hq
    have hHn : (3 : ℝ) ≤ (harmonic n : ℝ) := hH11.trans (harmonic_mono hlo)
    have hlogH : (109 / 100 : ℝ) < Real.log (harmonic n : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have h1 := exp_div_lt_of_pow (p := 109) (q := 100) (by norm_num) (b := 3) (by norm_num) (by norm_num)
      exact (by simpa using h1 : Real.exp (109 / 100 : ℝ) < 3).trans_le hHn
    have hmul : (1.648 : ℝ) * (n : ℝ) * (109 / 100 : ℝ) <
        Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) :=
      mul_lt_mul hexpH hlogH.le (by norm_num) (Real.exp_pos _).le
    have hn14 : (n : ℝ) ≤ 14 := by exact_mod_cast (by omega : n ≤ 14)
    unfold lagariasRHS
    linarith

/-- For every `n ∈ [5, 10]`, `2 * n < lagariasRHS n`. -/
lemma two_mul_lt_lagariasRHS_of_5_to_10 {n : ℕ} (hlo : 5 ≤ n) (hhi : n ≤ 10) :
    2 * (n : ℝ) < lagariasRHS n := by
  have hcases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · refine lt_lagariasRHS_of_bounds (h := 137 / 60) (a := 4 / 5) (b := 97 / 10)
      (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · have hq : ((137 / 60 : ℚ) : ℝ) ≤ (harmonic 5 : ℝ) :=
        rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
      simpa using hq
    · simpa using exp_div_lt_of_pow (p := 4) (q := 5) (by norm_num) (b := 137 / 60) (by norm_num) (by norm_num)
    · exact (by
        have h := Real.sum_le_exp_of_nonneg (x := (137 / 60 : ℝ)) (by norm_num) 10
        simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at h
        norm_num at h ⊢; linarith)
  · refine lt_lagariasRHS_of_bounds (h := 49 / 20) (a := 8 / 9) (b := 114 / 10)
      (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · have hq : ((49 / 20 : ℚ) : ℝ) ≤ (harmonic 6 : ℝ) :=
        rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
      simpa using hq
    · simpa using exp_div_lt_of_pow (p := 8) (q := 9) (by norm_num) (b := 49 / 20) (by norm_num) (by norm_num)
    · exact (by
        have h := Real.sum_le_exp_of_nonneg (x := (49 / 20 : ℝ)) (by norm_num) 10
        simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at h
        norm_num at h ⊢; linarith)
  · refine lt_lagariasRHS_of_bounds (h := 259 / 100) (a := 9 / 10) (b := 13)
      (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · have hq : ((259 / 100 : ℚ) : ℝ) ≤ (harmonic 7 : ℝ) :=
        rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
      simpa using hq
    · simpa using exp_div_lt_of_pow (p := 9) (q := 10) (by norm_num) (b := 259 / 100) (by norm_num) (by norm_num)
    · exact (by
        have h := Real.sum_le_exp_of_nonneg (x := (259 / 100 : ℝ)) (by norm_num) 10
        simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at h
        norm_num at h ⊢; linarith)
  · refine lt_lagariasRHS_of_bounds (h := 271 / 100) (a := 19 / 20) (b := 29 / 2)
      (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · have hq : ((271 / 100 : ℚ) : ℝ) ≤ (harmonic 8 : ℝ) :=
        rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
      simpa using hq
    · simpa using exp_div_lt_of_pow (p := 19) (q := 20) (by norm_num) (b := 271 / 100) (by norm_num) (by norm_num)
    · exact (by
        have h := Real.sum_le_exp_of_nonneg (x := (271 / 100 : ℝ)) (by norm_num) 10
        simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at h
        norm_num at h ⊢; linarith)
  · refine lt_lagariasRHS_of_bounds (h := 282 / 100) (a := 1) (b := 16)
      (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · have hq : ((282 / 100 : ℚ) : ℝ) ≤ (harmonic 9 : ℝ) :=
        rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
      simpa using hq
    · have := Real.exp_one_lt_d9; linarith
    · exact (by
        have h := Real.sum_le_exp_of_nonneg (x := (282 / 100 : ℝ)) (by norm_num) 10
        simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at h
        norm_num at h ⊢; linarith)
  · refine lt_lagariasRHS_of_bounds (h := 292 / 100) (a := 1) (b := 18)
      (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)
    · have hq : ((292 / 100 : ℚ) : ℝ) ≤ (harmonic 10 : ℝ) :=
        rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
      simpa using hq
    · have := Real.exp_one_lt_d9; linarith
    · exact (by
        have h := Real.sum_le_exp_of_nonneg (x := (292 / 100 : ℝ)) (by norm_num) 11
        simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at h
        norm_num at h ⊢; linarith)

/-- **Unconditional Lagarias Inequality for ALL Non-Abundant Integers (`n ≥ 1`)**:
Every positive integer `n ≥ 1` with `σ₁(n) ≤ 2n` (ALL deficient numbers, ALL perfect numbers,
ALL prime powers, ALL squarefree semiprimes) satisfies Lagarias's inequality `σ₁(n) ≤ H_n + e^{H_n} log H_n`
with ZERO exceptions! -/
theorem lagarias_of_nonabundant {n : ℕ} (hn : 1 ≤ n)
    (hnonab : ArithmeticFunction.sigma 1 n ≤ 2 * n) :
    SatisfiesLagarias n := by
  by_cases h17 : 17 ≤ n
  · exact ((by exact_mod_cast hnonab : (ArithmeticFunction.sigma 1 n : ℝ) ≤ 2 * n).trans_lt
      (two_mul_lt_lagariasRHS_of_ge_17 h17)).le
  · by_cases h11 : 11 ≤ n
    · exact ((by exact_mod_cast hnonab : (ArithmeticFunction.sigma 1 n : ℝ) ≤ 2 * n).trans_lt
        (two_mul_lt_lagariasRHS_of_11_to_16 h11 (by omega))).le
    · by_cases h5 : 5 ≤ n
      · exact ((by exact_mod_cast hnonab : (ArithmeticFunction.sigma 1 n : ℝ) ≤ 2 * n).trans_lt
          (two_mul_lt_lagariasRHS_of_5_to_10 h5 (by omega))).le
      · have hsmall : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
        rcases hsmall with rfl | rfl | rfl | rfl
        · exact lagarias_eq_at_one.le
        · have hsig2 : (ArithmeticFunction.sigma 1 2 : ℝ) = 3 := by
            have : ArithmeticFunction.sigma 1 2 = 3 := by decide
            exact_mod_cast this
          unfold SatisfiesLagarias
          rw [hsig2]
          refine (lt_lagariasRHS_of_bounds (h := 3 / 2) (a := 2 / 5) (b := 4)
            (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)).le
          · have hq : ((3 / 2 : ℚ) : ℝ) ≤ (harmonic 2 : ℝ) :=
              rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
            simpa using hq
          · simpa using exp_div_lt_of_pow (p := 2) (q := 5) (by norm_num) (b := 3 / 2) (by norm_num) (by norm_num)
          · have h := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 6
            simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at h
            norm_num at h ⊢; linarith
        · have hsig3 : (ArithmeticFunction.sigma 1 3 : ℝ) = 4 := by
            have : ArithmeticFunction.sigma 1 3 = 4 := by decide
            exact_mod_cast this
          unfold SatisfiesLagarias
          rw [hsig3]
          refine (lt_lagariasRHS_of_bounds (h := 11 / 6) (a := 1 / 2) (b := 5)
            (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)).le
          · have hq : ((11 / 6 : ℚ) : ℝ) ≤ (harmonic 3 : ℝ) :=
              rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
            simpa using hq
          · simpa using exp_div_lt_of_pow (p := 1) (q := 2) (by norm_num) (b := 11 / 6) (by norm_num) (by norm_num)
          · have h := Real.sum_le_exp_of_nonneg (x := (11 / 6 : ℝ)) (by norm_num) 6
            simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at h
            norm_num at h ⊢; linarith
        · have hsig4 : (ArithmeticFunction.sigma 1 4 : ℝ) = 7 := by
            have : ArithmeticFunction.sigma 1 4 = 7 := by decide
            exact_mod_cast this
          unfold SatisfiesLagarias
          rw [hsig4]
          refine (lt_lagariasRHS_of_bounds (h := 25 / 12) (a := 7 / 10) (b := 75 / 10)
            (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num)).le
          · have hq : ((25 / 12 : ℚ) : ℝ) ≤ (harmonic 4 : ℝ) :=
              rat_le_harmonic_real (by simp only [harmonic_succ, harmonic_zero]; norm_num)
            simpa using hq
          · simpa using exp_div_lt_of_pow (p := 7) (q := 10) (by norm_num) (b := 25 / 12) (by norm_num) (by norm_num)
          · have h := Real.sum_le_exp_of_nonneg (x := (25 / 12 : ℝ)) (by norm_num) 8
            simp_rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ, Nat.factorial_zero] at h
            norm_num at h ⊢; linarith

/-- **Corollary (All Prime Powers Satisfy Lagarias Unconditionally)**:
For every prime `p` and every exponent `k : ℕ`, `SatisfiesLagarias (p ^ k)`. -/
theorem lagarias_of_prime_pow {p k : ℕ} (hp : p.Prime) :
    SatisfiesLagarias (p ^ k) := by
  have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  refine lagarias_of_nonabundant hpos ?_
  have hlt := sigma_prime_pow_div_lt (k := k) hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h2 : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
    calc (p : ℝ) / ((p : ℝ) - 1) ≤ (2 : ℝ) / ((2 : ℝ) - 1) := div_sub_one_antitone (by norm_num) hp2
      _ = 2 := by norm_num
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hpos
  have hreal : (ArithmeticFunction.sigma 1 (p ^ k) : ℝ) < 2 * ((p ^ k : ℕ) : ℝ) :=
    (div_lt_iff₀ hpk_pos).mp (hlt.trans_le h2)
  exact_mod_cast hreal.le

/-- **Corollary (All Squarefree Semiprimes Satisfy Lagarias Unconditionally)**:
For any two distinct primes `p ≠ q`, `SatisfiesLagarias (p * q)`. -/
theorem lagarias_of_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    SatisfiesLagarias (p * q) := by
  refine lagarias_of_nonabundant (Nat.mul_pos hp.pos hq.pos) ?_
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hsp : ArithmeticFunction.sigma 1 p = p + 1 := by
    have := ArithmeticFunction.sigma_apply_prime_pow hp (k := 1) (i := 1)
    simp [Finset.sum_range_succ] at this
    omega
  have hsq : ArithmeticFunction.sigma 1 q = q + 1 := by
    have := ArithmeticFunction.sigma_apply_prime_pow hq (k := 1) (i := 1)
    simp [Finset.sum_range_succ] at this
    omega
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hsp, hsq]
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq3 : 3 ≤ q := by omega
    nlinarith
  · have hp3 : 3 ≤ p := by omega
    nlinarith

/-- **Corollary (All Perfect Numbers Satisfy Lagarias Unconditionally)**:
Every perfect number `n` (`σ₁(n) = 2n`, `n > 0`) satisfies Lagarias's inequality. -/
theorem lagarias_of_perfect {n : ℕ} (hperf : Nat.Perfect n) :
    SatisfiesLagarias n := by
  have hsig : ArithmeticFunction.sigma 1 n = 2 * n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      hperf.1]
    ring
  exact lagarias_of_nonabundant hperf.2 hsig.le

/-! ## Section 4: Alaoglu–Erdős (1944) Theorem 1 — Prime-Exponent Monotonicity for Superabundant & Colossally Abundant Numbers -/

/-- Calculus positivity lemma: for integers `u ≥ 1`, `d ≥ 1`, the rational function
`x ↦ (1 - x^{u+d}) / (1 - x^u)` is strictly increasing on `(0, 1)`. -/
lemma strictMonoOn_one_sub_pow_div {u d : ℕ} (hu : 1 ≤ u) (hd : 1 ≤ d) :
    StrictMonoOn (fun x : ℝ => (1 - x ^ (u + d)) / (1 - x ^ u)) (Set.Ioo 0 1) := by
  let f : ℝ → ℝ := fun x => (1 - x ^ (u + d)) / (1 - x ^ u)
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuous_const.sub (continuous_pow (u + d))).continuousOn
    · exact (continuous_const.sub (continuous_pow u)).continuousOn
    · intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      have hpow : x ^ u < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
      linarith
  · intro x hx
    rw [interior_Ioo] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hpow_u : x ^ u < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
    have hden_pos : 0 < 1 - x ^ u := by linarith
    have hnum_deriv : HasDerivAt (fun t : ℝ => 1 - t ^ (u + d))
        (-((u + d : ℕ) : ℝ) * x ^ (u + d - 1)) x := by
      have h1 := (hasDerivAt_pow (u + d) x).const_sub 1
      rwa [← neg_mul] at h1
    have hden_deriv : HasDerivAt (fun t : ℝ => 1 - t ^ u)
        (-((u : ℕ) : ℝ) * x ^ (u - 1)) x := by
      have h1 := (hasDerivAt_pow u x).const_sub 1
      rwa [← neg_mul] at h1
    have hquot : HasDerivAt (fun t : ℝ => (1 - t ^ (u + d)) / (1 - t ^ u))
        ((-((u + d : ℕ) : ℝ) * x ^ (u + d - 1) * (1 - x ^ u) -
          (1 - x ^ (u + d)) * (-((u : ℕ) : ℝ) * x ^ (u - 1))) / (1 - x ^ u) ^ 2) x :=
      hnum_deriv.div hden_deriv hden_pos.ne'
    rw [hquot.deriv]
    refine div_pos ?_ (sq_pos_of_pos hden_pos)
    -- Numerator simplifies to x^{u-1} * (u * (1 - x^d) - d * x^d * (1 - x^u)) > 0
    have hpow_split : x ^ (u + d - 1) = x ^ (u - 1) * x ^ d := by
      rw [← pow_add]; congr 1; omega
    have hpow_ud : x ^ (u + d) = x ^ u * x ^ d := pow_add x u d
    have hnum_eq :
        -((u + d : ℕ) : ℝ) * x ^ (u + d - 1) * (1 - x ^ u) -
          (1 - x ^ (u + d)) * (-((u : ℕ) : ℝ) * x ^ (u - 1)) =
        x ^ (u - 1) * ((u : ℝ) * (1 - x ^ d) - (d : ℝ) * x ^ d * (1 - x ^ u)) := by
      rw [hpow_split, hpow_ud]; push_cast; ring
    rw [hnum_eq]
    refine mul_pos (pow_pos hx0 _) ?_
    have hgeom_d : 1 - x ^ d = (1 - x) * ∑ j ∈ Finset.range d, x ^ j := by
      have := mul_geom_sum x d; linarith
    have hgeom_u : 1 - x ^ u = (1 - x) * ∑ j ∈ Finset.range u, x ^ j := by
      have := mul_geom_sum x u; linarith
    rw [hgeom_d, hgeom_u]
    have h1mx : 0 < 1 - x := by linarith
    have hsum_d_gt : (d : ℝ) * x ^ d < ∑ j ∈ Finset.range d, x ^ j := by
      calc (d : ℝ) * x ^ d
          = ∑ _j ∈ Finset.range d, x ^ d := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ < ∑ j ∈ Finset.range d, x ^ j := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j hj => ?_
            exact pow_lt_pow_right_of_lt_one₀ hx0 hx1 (Finset.mem_range.mp hj)
    have hsum_u_le : ∑ j ∈ Finset.range u, x ^ j ≤ (u : ℝ) := by
      calc ∑ j ∈ Finset.range u, x ^ j
          ≤ ∑ _j ∈ Finset.range u, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => pow_le_one₀ hx0.le hx1.le
        _ = (u : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hxd_pos : 0 < x ^ d := pow_pos hx0 d
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hcore : (d : ℝ) * x ^ d * ∑ j ∈ Finset.range u, x ^ j <
        (u : ℝ) * ∑ j ∈ Finset.range d, x ^ j := by
      calc (d : ℝ) * x ^ d * ∑ j ∈ Finset.range u, x ^ j
          ≤ (d : ℝ) * x ^ d * (u : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_u_le (by positivity)
        _ = (u : ℝ) * ((d : ℝ) * x ^ d) := by ring
        _ < (u : ℝ) * ∑ j ∈ Finset.range d, x ^ j :=
            mul_lt_mul_of_pos_left hsum_d_gt hu_pos
    nlinarith

/-- Prime-exponent swap inequality: for primes `p < q` and exponents `a < b`,
`(σ(p^b)/p^b) * (σ(q^a)/q^a) > (σ(p^a)/p^a) * (σ(q^b)/q^b)`. -/
lemma sigma_ratio_swap_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hab : a < b) :
    ((ArithmeticFunction.sigma 1 (p ^ a) : ℝ) / ((p ^ a : ℕ) : ℝ)) *
      ((ArithmeticFunction.sigma 1 (q ^ b) : ℝ) / ((q ^ b : ℕ) : ℝ)) <
    ((ArithmeticFunction.sigma 1 (p ^ b) : ℝ) / ((p ^ b : ℕ) : ℝ)) *
      ((ArithmeticFunction.sigma 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hrewrite : ∀ (r : ℕ), r.Prime → ∀ k : ℕ,
      (ArithmeticFunction.sigma 1 (r ^ k) : ℝ) / ((r ^ k : ℕ) : ℝ) =
        ((r : ℝ) / ((r : ℝ) - 1)) * (1 - ((r : ℝ)⁻¹) ^ (k + 1)) := by
    intro r hr k
    rw [sigma_prime_pow_div_eq hr]
    have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr.one_lt
    have hr0 : (r : ℝ) ≠ 0 := by linarith
    have hrsub : (r : ℝ) - 1 ≠ 0 := by linarith
    rw [inv_pow]
    field_simp [hr0, hrsub]
    ring
  rw [hrewrite p hp a, hrewrite q hq b, hrewrite p hp b, hrewrite q hq a]
  set x : ℝ := (p : ℝ)⁻¹
  set y : ℝ := (q : ℝ)⁻¹
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hp_pos, inv_lt_one_of_one_lt₀ hp1⟩
  have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hq_pos, inv_lt_one_of_one_lt₀ hq1⟩
  have hyx : y < x := inv_strictAnti₀ hp_pos (by exact_mod_cast hpq)
  have hmono := strictMonoOn_one_sub_pow_div (u := a + 1) (d := b - a) (by omega) (by omega)
    hy_mem hx_mem hyx
  have hadd : a + 1 + (b - a) = b + 1 := by omega
  rw [hadd] at hmono
  have h1mx : 0 < 1 - x ^ (a + 1) := by
    have : x ^ (a + 1) < 1 := pow_lt_one₀ hx_mem.1.le hx_mem.2 (by omega)
    linarith
  have h1my : 0 < 1 - y ^ (a + 1) := by
    have : y ^ (a + 1) < 1 := pow_lt_one₀ hy_mem.1.le hy_mem.2 (by omega)
    linarith
  have hcross : (1 - y ^ (b + 1)) * (1 - x ^ (a + 1)) < (1 - x ^ (b + 1)) * (1 - y ^ (a + 1)) :=
    (div_lt_div_iff₀ h1my h1mx).mp hmono
  have hfac_pos : 0 < ((p : ℝ) / ((p : ℝ) - 1)) * ((q : ℝ) / ((q : ℝ) - 1)) := by
    exact mul_pos (div_pos hp_pos (by linarith)) (div_pos hq_pos (by linarith))
  nlinarith

/-- Helper: constructing the swapped integer `m < n` with `σ(n)/n < σ(m)/m` whenever
primes `p < q` have `v_p(n) < v_q(n)`. -/
lemma exists_smaller_with_larger_sigma_ratio {n p q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hfac : n.factorization p < n.factorization q) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) <
        (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) := by
  set a := n.factorization p
  set b := n.factorization q
  have hne : p ≠ q := hpq.ne
  have hcop_pq : (p ^ a).Coprime (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow a b
  have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
  have hqb_dvd : q ^ b ∣ n := Nat.ordProj_dvd n q
  have hpq_dvd : p ^ a * q ^ b ∣ n := hcop_pq.mul_dvd_of_dvd_of_dvd hpa_dvd hqb_dvd
  obtain ⟨r, hr⟩ := hpq_dvd
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · simp at hr; omega
    · exact hpos
  have hr_not_dvd_p : ¬ p ∣ r := by
    intro hpr
    have hdvd : p ^ (a + 1) ∣ n := by
      rw [hr, pow_succ]
      obtain ⟨r', rfl⟩ := hpr
      exact ⟨q ^ b * r', by ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hn.ne').mp hdvd
    omega
  have hr_not_dvd_q : ¬ q ∣ r := by
    intro hqr
    have hdvd : q ^ (b + 1) ∣ n := by
      rw [hr, pow_succ]
      obtain ⟨r', rfl⟩ := hqr
      exact ⟨p ^ a * r', by ring⟩
    have hle := (hq.pow_dvd_iff_le_factorization hn.ne').mp hdvd
    omega
  have hcop_pr : ∀ k, (p ^ k).Coprime r := fun k =>
    (hp.coprime_iff_not_dvd.mpr hr_not_dvd_p).pow_left k
  have hcop_qr : ∀ k, (q ^ k).Coprime r := fun k =>
    (hq.coprime_iff_not_dvd.mpr hr_not_dvd_q).pow_left k
  let m := p ^ b * q ^ a * r
  have hm_pos : 0 < m := by
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos b) (pow_pos hq.pos a)) hr_pos
  have hm_lt : m < n := by
    rw [hr]
    have hpow_lt : p ^ (b - a) < q ^ (b - a) := Nat.pow_lt_pow_left hpq (by omega)
    have hmul_eq1 : p ^ b * q ^ a = p ^ a * q ^ a * p ^ (b - a) := by
      have : p ^ b = p ^ a * p ^ (b - a) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have hmul_eq2 : p ^ a * q ^ b = p ^ a * q ^ a * q ^ (b - a) := by
      have : q ^ b = q ^ a * q ^ (b - a) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have hbase_pos : 0 < p ^ a * q ^ a := Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos a)
    have h1 : p ^ b * q ^ a < p ^ a * q ^ b := by
      rw [hmul_eq1, hmul_eq2]
      exact Nat.mul_lt_mul_of_pos_left hpow_lt hbase_pos
    exact Nat.mul_lt_mul_of_pos_right h1 hr_pos
  have hsig_n : ArithmeticFunction.sigma 1 n =
      ArithmeticFunction.sigma 1 (p ^ a) * ArithmeticFunction.sigma 1 (q ^ b) *
        ArithmeticFunction.sigma 1 r := by
    rw [hr,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hcop_pr a).mul_left (hcop_qr b)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_pq]
  have hsig_m : ArithmeticFunction.sigma 1 m =
      ArithmeticFunction.sigma 1 (p ^ b) * ArithmeticFunction.sigma 1 (q ^ a) *
        ArithmeticFunction.sigma 1 r := by
    have hcop_pq' : (p ^ b).Coprime (q ^ a) :=
      ((Nat.coprime_primes hp hq).mpr hne).pow b a
    show ArithmeticFunction.sigma 1 (p ^ b * q ^ a * r) = _
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hcop_pr b).mul_left (hcop_qr a)),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_pq']
  have hsig_r_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 r : ℝ) := by
    have h1 : 1 ≤ ArithmeticFunction.sigma 1 r := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_divisors.mpr hr_pos.ne')
    exact_mod_cast h1
  have hr_pos_R : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hratio_n : (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) =
      (((ArithmeticFunction.sigma 1 (p ^ a) : ℝ) / ((p ^ a : ℕ) : ℝ)) *
        ((ArithmeticFunction.sigma 1 (q ^ b) : ℝ) / ((q ^ b : ℕ) : ℝ))) *
        ((ArithmeticFunction.sigma 1 r : ℝ) / (r : ℝ)) := by
    rw [hsig_n, hr]; push_cast; ring
  have hratio_m : (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) =
      (((ArithmeticFunction.sigma 1 (p ^ b) : ℝ) / ((p ^ b : ℕ) : ℝ)) *
        ((ArithmeticFunction.sigma 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ))) *
        ((ArithmeticFunction.sigma 1 r : ℝ) / (r : ℝ)) := by
    rw [hsig_m]; change ((_ * _ * _ : ℕ) : ℝ) / ((p ^ b * q ^ a * r : ℕ) : ℝ) = _; push_cast; ring
  refine ⟨m, hm_pos, hm_lt, ?_⟩
  rw [hratio_n, hratio_m]
  exact mul_lt_mul_of_pos_right (sigma_ratio_swap_lt hp hq hpq hfac) (div_pos hsig_r_pos hr_pos_R)

/-- **Alaoglu–Erdős (1944) Theorem 1 (Superabundant Numbers)**:
For EVERY superabundant number `n` and any two primes `p < q`,
`n.factorization q ≤ n.factorization p`. -/
theorem superabundant_exponent_antitone {n p q : ℕ}
    (hSA : IsSuperabundant n) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    n.factorization q ≤ n.factorization p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm_pos, hm_lt, hratio⟩ :=
    exists_smaller_with_larger_sigma_ratio hSA.1 hp hq hpq hlt
  exact absurd (hSA.2 m hm_pos hm_lt) (not_lt.mpr hratio.le)

/-- **Alaoglu–Erdős (1944) Theorem 1 (Colossally Abundant Numbers)**:
For EVERY colossally abundant number `n` (for any parameter `ε > 0`) and any two primes `p < q`,
`n.factorization q ≤ n.factorization p`. -/
theorem colossallyAbundant_exponent_antitone {n p q : ℕ} {ε : ℝ}
    (hCA : IsColossallyAbundant n ε) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    n.factorization q ≤ n.factorization p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm_pos, hm_lt, hratio⟩ :=
    exists_smaller_with_larger_sigma_ratio hCA.1 hp hq hpq hlt
  have hε := hCA.2.1
  have hm_pos_R : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hCA.1
  have hmn_R : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm_lt
  have hpow_lt : (m : ℝ) ^ ε < (n : ℝ) ^ ε := Real.rpow_lt_rpow hm_pos_R.le hmn_R hε
  have hinv_gt : ((n : ℝ) ^ ε)⁻¹ < ((m : ℝ) ^ ε)⁻¹ :=
    inv_strictAnti₀ (Real.rpow_pos_of_pos hm_pos_R ε) hpow_lt
  have hsig_n_nn : 0 ≤ (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) := by positivity
  have hca_eq : ∀ k : ℕ, 0 < k →
      (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) =
        ((ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ)) * ((k : ℝ) ^ ε)⁻¹ := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [Real.rpow_add hk_pos, Real.rpow_one, div_mul_eq_div_div, div_eq_mul_inv]
  have hstrict :
      (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε) <
        (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) ^ (1 + ε) := by
    rw [hca_eq n hCA.1, hca_eq m hm_pos]
    calc ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ)) * ((n : ℝ) ^ ε)⁻¹
        < ((ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ)) * ((n : ℝ) ^ ε)⁻¹ :=
          mul_lt_mul_of_pos_right hratio (inv_pos.mpr (Real.rpow_pos_of_pos hn_pos_R ε))
      _ < ((ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ)) * ((m : ℝ) ^ ε)⁻¹ :=
          mul_lt_mul_of_pos_left hinv_gt (lt_of_le_of_lt hsig_n_nn hratio)
  exact absurd (hCA.2.2 m hm_pos) (not_le.mpr hstrict)

/-- **Corollary (Initial-Segment Prime Support)**:
The prime factors of any superabundant number form an initial segment of the primes:
if `q ∈ n.primeFactors` and `p < q` is prime, then `p ∈ n.primeFactors`. -/
theorem superabundant_primeFactors_initial_segment {n p q : ℕ}
    (hSA : IsSuperabundant n) (hp : p.Prime) (hq_mem : q ∈ n.primeFactors) (hpq : p < q) :
    p ∈ n.primeFactors := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_pos : 0 < n.factorization q :=
    Nat.Prime.factorization_pos_of_dvd hq hSA.1.ne' (Nat.dvd_of_mem_primeFactors hq_mem)
  have hp_pos : 0 < n.factorization p :=
    lt_of_lt_of_le hq_pos (superabundant_exponent_antitone hSA hp hq hpq)
  exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_iff_one_le_factorization hSA.1.ne' |>.mpr hp_pos, hSA.1.ne'⟩

#print axioms harmonic_gt_log_add_gamma
#print axioms lagarias_eq_at_one
#print axioms robin_rhs_lt_lagarias_rhs
#print axioms robin_implies_lagarias
#print axioms sigma_div_self_lt_two_sqrt_two_omega_sub_one
#print axioms sigma_div_self_odd_lt_sqrt_two_omega_add_one
#print axioms robin_and_lagarias_of_omega_bound
#print axioms robin_and_lagarias_of_odd_omega_bound
#print axioms robin_and_lagarias_of_smooth
#print axioms robin_of_nonabundant
#print axioms lagarias_of_nonabundant
#print axioms lagarias_of_prime_pow
#print axioms lagarias_of_semiprime
#print axioms lagarias_of_perfect
#print axioms superabundant_exponent_antitone
#print axioms colossallyAbundant_exponent_antitone
#print axioms superabundant_primeFactors_initial_segment

end Wave10.RobinLagariasRHBridge
