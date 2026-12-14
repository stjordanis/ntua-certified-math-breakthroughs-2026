/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tier 2 Machine-Checked Analytic Number Theory & RH/GRH Conditional Bridges

Formalizes genuine, quantitative analytic number theory and RH/GRH-implication bridge theorems
on top of Mathlib `v4.33.1`'s `Chebyshev`, `DirichletCharacter`, `ArithmeticFunction`, and
`riemannZeta` libraries:

1. **Quantitative RH-Chebyshev → Explicit Short-Interval Prime Gap Bridge**:
   - `psi_sub_theta_explicit_sqrt_bound`: Explicit Costa–Pereira bound
     `0 ≤ ψ x - θ x ≤ 3 (log 4 + 4) √x` for all `x : ℝ`.
   - `theta_sub_le_primeCounting_sub_mul_log`: Exact short-interval upper bound
     `θ(x + h) - θ(x) ≤ (π(⌊x+h⌋) - π(⌊x⌋)) log(x + h)`.
   - `rh_chebyshev_implies_prime_density_in_short_interval` &
     `rh_chebyshev_implies_explicit_prime_in_short_interval`: Assuming `|ψ(t) - t| ≤ C √t (log t)²`
     for `t ≥ x₀`, proves explicit quantitative short-interval prime counts and existence of a
     prime `p ∈ (x, x + h]` for every `h > (2 C (log(x+h))² + 3(log 4 + 4)) √(x + h)`.
   - `schoenfeld_rh_short_interval_prime`: Explicit specialization to Schoenfeld's RH constant
     `C = 1 / (8π)`.
2. **Chebyshev–Abel Prime-Counting Error Bridge** (`theta_error_implies_primeCounting_bridge`):
   Exact Abel summation bridge linking `π(⌊x⌋) - x / log x` directly to `(θ(x) - x) / log x`.
3. **GRH & Dirichlet Character Orthogonality Bridge for Primes in Arithmetic Progressions**:
   - `chebyshev_psi_ap_character_decomposition`: Exact identity
     `φ(q) · ψ(x; q, a) = ∑_{χ mod q} χ(a)⁻¹ · ψ(x, χ)` for every `a` coprime to `q`.
   - `grh_twisted_psi_implies_ap_error_bound`: Quantitative conditional GRH error transfer
     `‖ψ(x; q, a) - x / φ(q)‖ ≤ (E₀ + (φ(q) - 1) E₁) / φ(q)`.
4. **Riemann Zeta & Dirichlet L-Function Critical-Strip Bridges**:
   - `riemannZeta_critical_strip_box_finite_zeros`: Finiteness of zeros in every compact critical
     strip box `[0, 1] × [-T, T]`.
   - `riemannZeta_no_zeros_re_ge_one` & `dirichlet_LFunction_no_zeros_re_ge_one`: Hadamard–de la
     Vallée Poussin boundary zero-free regions for `ζ(s)` and `L(s, χ)`.
5. **Robin–Euler Multiplicative Divisor-Sum Bridge**:
   - `robin_sigma_prime_pow_euler_bound`: Exact prime-power identity and strict Euler-factor bound
     `σ₁(p^k) / p^k < p / (p - 1)`.
   - `robin_sigma_div_self_lt_euler_product`: For every `n > 1`,
     `σ₁(n) / n < ∏_{p ∈ n.primeFactors} p / (p - 1)`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms.
-/

set_option linter.style.longLine false

namespace Discoveries2026.RhGrhConditionalBridges

open ArithmeticFunction Chebyshev Complex Finset MeasureTheory Nat Real

/-! ## Section 1: Quantitative RH-Chebyshev → Explicit Short-Interval Prime Gap Bridge -/

/-- The RH-equivalent Chebyshev error bound `|ψ(t) - t| ≤ C √t (log t)²` for all `t ≥ x₀`. -/
def RhChebyshevBound (C x₀ : ℝ) : Prop :=
  ∀ t : ℝ, x₀ ≤ t → |Chebyshev.psi t - t| ≤ C * Real.sqrt t * (Real.log t) ^ 2

/-- Explicit Costa–Pereira square-root bound: for all `x : ℝ`,
`ψ x - θ x ≤ 3 * (log 4 + 4) * √x`. -/
theorem psi_sub_theta_explicit_sqrt_bound (x : ℝ) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 3 * (Real.log 4 + 4) * Real.sqrt x := by
  rcases le_total x 1 with hx | hx
  · rw [Chebyshev.theta_eq_zero_of_le_one hx, Chebyshev.psi_eq_zero_of_le_one hx, sub_self]
    have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  · have hbound : ∀ n : ℕ, 2 ≤ n →
        Chebyshev.psi (x ^ (1 / (n : ℝ))) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      intro n hn
      have hx0 : 0 ≤ x := by linarith
      have hpow_nn : 0 ≤ x ^ (1 / (n : ℝ)) := Real.rpow_nonneg hx0 _
      have h1 := Chebyshev.psi_le_const_mul_self hpow_nn
      have h2 : x ^ (1 / (n : ℝ)) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hx (by
          rw [one_div_le_one_div (by exact_mod_cast (by omega : 0 < n)) (by norm_num)]
          exact_mod_cast hn)
      have hlog : 0 ≤ Real.log 4 + 4 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
        linarith
      calc Chebyshev.psi (x ^ (1 / (n : ℝ)))
          ≤ (Real.log 4 + 4) * x ^ (1 / (n : ℝ)) := h1
        _ ≤ (Real.log 4 + 4) * Real.sqrt x := mul_le_mul_of_nonneg_left h2 hlog
    have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    have h2 := hbound 2 (by norm_num)
    have h3 := hbound 3 (by norm_num)
    have h5 := hbound 5 (by norm_num)
    simp only [one_div] at h2 h3 h5
    linarith

/-- Error transfer from `|ψ(x) - x| ≤ E` to `|θ(x) - x| ≤ E + 3 (log 4 + 4) √x`. -/
theorem psi_error_implies_theta_error {x E : ℝ} (hpsi : |Chebyshev.psi x - x| ≤ E) :
    |Chebyshev.theta x - x| ≤ E + 3 * (Real.log 4 + 4) * Real.sqrt x := by
  have hle : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  have hdiff : Chebyshev.psi x - Chebyshev.theta x ≤ 3 * (Real.log 4 + 4) * Real.sqrt x :=
    psi_sub_theta_explicit_sqrt_bound x
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnn : 0 ≤ 3 * (Real.log 4 + 4) * Real.sqrt x := by positivity
  rw [abs_le] at hpsi ⊢
  constructor <;> linarith

/-- Exact short-interval Chebyshev-to-prime-counting inequality:
`θ(x + h) - θ(x) ≤ (π(⌊x+h⌋) - π(⌊x⌋)) · log(x + h)`. -/
theorem theta_sub_le_primeCounting_sub_mul_log {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) :
    Chebyshev.theta (x + h) - Chebyshev.theta x ≤
      ((Nat.primeCounting ⌊x + h⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) * Real.log (x + h) := by
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  have hsub_Ioc : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊x + h⌋₊ :=
    Finset.Ioc_subset_Ioc_right hfl
  have hdiff_set :
      (Finset.Ioc 0 ⌊x + h⌋₊).filter Nat.Prime \ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime =
      (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hp0, hphi⟩, hpr⟩, hnot⟩
      refine ⟨⟨?_, hphi⟩, hpr⟩
      by_contra hle
      exact hnot ⟨⟨hp0, by omega⟩, hpr⟩
    · rintro ⟨⟨hplo, hphi⟩, hpr⟩
      exact ⟨⟨⟨by omega, hphi⟩, hpr⟩, fun ⟨⟨_, hle⟩, _⟩ => by omega⟩
  have hsub_filt : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Ioc 0 ⌊x + h⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ hsub_Ioc
  have htheta_diff : Chebyshev.theta (x + h) - Chebyshev.theta x =
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [← hdiff_set]
    have := Finset.sum_sdiff hsub_filt (f := fun p : ℕ => Real.log p)
    linarith
  have hpi_eq : ∀ m : ℕ, Nat.primeCounting m = ((Finset.Ioc 0 m).filter Nat.Prime).card := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
  have hcard_diff :
      ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime).card =
      Nat.primeCounting ⌊x + h⌋₊ - Nat.primeCounting ⌊x⌋₊ := by
    rw [← hdiff_set, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_filt, hpi_eq, hpi_eq]
  have hpi_mono : Nat.primeCounting ⌊x⌋₊ ≤ Nat.primeCounting ⌊x + h⌋₊ :=
    Nat.monotone_primeCounting hfl
  rw [htheta_diff]
  calc ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime, Real.log p
      ≤ ∑ _p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime, Real.log (x + h) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpIoc, hpr⟩ := Finset.mem_filter.mp hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hp_le : (p : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hpIoc).2
        exact Real.log_le_log hp_pos hp_le
    _ = (((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime).card : ℝ) * Real.log (x + h) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Nat.primeCounting ⌊x + h⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) * Real.log (x + h) := by
        rw [hcard_diff, Nat.cast_sub hpi_mono]

/-- **Quantitative RH-Chebyshev → Short-Interval `θ` Lower Bound:**
Under `RhChebyshevBound C x₀`, for every `x ≥ x₀ ≥ 2` and `h > 0`,
`h - (2 C (log(x + h))² + 3 (log 4 + 4)) √(x + h) ≤ θ(x + h) - θ(x)`. -/
theorem rh_chebyshev_implies_theta_gap {C x₀ : ℝ} (hC : 0 ≤ C) (hx₀ : 2 ≤ x₀)
    (hRH : RhChebyshevBound C x₀) {x h : ℝ} (hx : x₀ ≤ x) (hh : 0 < h) :
    h - (2 * C * (Real.log (x + h)) ^ 2 + 3 * (Real.log 4 + 4)) * Real.sqrt (x + h) ≤
      Chebyshev.theta (x + h) - Chebyshev.theta x := by
  have h1 := hRH (x + h) (by linarith)
  have h2 := hRH x hx
  have hth1 := psi_error_implies_theta_error h1
  have hth2 := Chebyshev.theta_le_psi x
  rw [abs_le] at hth1 h2
  have hsqrt_mono : Real.sqrt x ≤ Real.sqrt (x + h) := Real.sqrt_le_sqrt (by linarith)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_mono : Real.log x ≤ Real.log (x + h) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_sq_mono : (Real.log x) ^ 2 ≤ (Real.log (x + h)) ^ 2 := by nlinarith
  have hterm_mono : C * Real.sqrt x * (Real.log x) ^ 2 ≤
      C * Real.sqrt (x + h) * (Real.log (x + h)) ^ 2 := by
    have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hlog2_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
    have hlog2'_nn : 0 ≤ (Real.log (x + h)) ^ 2 := sq_nonneg _
    calc C * Real.sqrt x * (Real.log x) ^ 2
        ≤ C * Real.sqrt (x + h) * (Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_mono hC) hlog2_nn
      _ ≤ C * Real.sqrt (x + h) * (Real.log (x + h)) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_sq_mono (mul_nonneg hC (Real.sqrt_nonneg _))
  linarith

/-- **Quantitative RH-Chebyshev → Short-Interval Prime Density Lower Bound:**
Under `RhChebyshevBound C x₀`, for every `x ≥ x₀ ≥ 2` and `h > 0`,
$$\frac{h - (2 C (\log(x+h))^2 + 3(\log 4 + 4))\sqrt{x+h}}{\log(x+h)}
  \le \pi(\lfloor x + h \rfloor) - \pi(\lfloor x \rfloor).$$ -/
theorem rh_chebyshev_implies_prime_density_in_short_interval {C x₀ : ℝ}
    (hC : 0 ≤ C) (hx₀ : 2 ≤ x₀) (hRH : RhChebyshevBound C x₀)
    {x h : ℝ} (hx : x₀ ≤ x) (hh : 0 < h) :
    (h - (2 * C * (Real.log (x + h)) ^ 2 + 3 * (Real.log 4 + 4)) * Real.sqrt (x + h)) /
        Real.log (x + h) ≤
      (Nat.primeCounting ⌊x + h⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hlog_pos : 0 < Real.log (x + h) := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlog_pos]
  exact (rh_chebyshev_implies_theta_gap hC hx₀ hRH hx hh).trans
    (theta_sub_le_primeCounting_sub_mul_log (by linarith) hh.le)

/-- **Main Quantitative Conditional Bridge (RH-Chebyshev → Explicit Prime in `(x, x + h]`):**
Whenever `|ψ(t) - t| ≤ C √t (log t)²` for all `t ≥ x₀ ≥ 2`, every interval `(x, x + h]` with
`x ≥ x₀` and `h > (2 C (log(x+h))² + 3 (log 4 + 4)) √(x+h)` contains an explicit prime `p`! -/
theorem rh_chebyshev_implies_explicit_prime_in_short_interval {C x₀ : ℝ}
    (hC : 0 ≤ C) (hx₀ : 2 ≤ x₀) (hRH : RhChebyshevBound C x₀)
    {x h : ℝ} (hx : x₀ ≤ x) (hh : 0 < h)
    (hgap : (2 * C * (Real.log (x + h)) ^ 2 + 3 * (Real.log 4 + 4)) * Real.sqrt (x + h) < h) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + h := by
  have hdens := rh_chebyshev_implies_prime_density_in_short_interval hC hx₀ hRH hx hh
  have hlog_pos : 0 < Real.log (x + h) := Real.log_pos (by linarith)
  have hpos_diff : (0 : ℝ) < (Nat.primeCounting ⌊x + h⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have hfrac : 0 < (h - (2 * C * (Real.log (x + h)) ^ 2 + 3 * (Real.log 4 + 4)) *
        Real.sqrt (x + h)) / Real.log (x + h) := div_pos (by linarith) hlog_pos
    linarith
  have hlt_nat : Nat.primeCounting ⌊x⌋₊ < Nat.primeCounting ⌊x + h⌋₊ := by
    exact_mod_cast sub_pos.mp hpos_diff
  have hpi_eq : ∀ m : ℕ, Nat.primeCounting m = ((Finset.Ioc 0 m).filter Nat.Prime).card := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
  rw [hpi_eq, hpi_eq] at hlt_nat
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  have hsub : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Ioc 0 ⌊x + h⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hfl)
  have hsdiff_ne : ((Finset.Ioc 0 ⌊x + h⌋₊).filter Nat.Prime \
      (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard_le := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨p, hp⟩ := hsdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨⟨hp0, hphi⟩, hpr⟩, hnot⟩ := hp
  have hgt_fl : ⌊x⌋₊ < p := by
    by_contra hle
    exact hnot ⟨⟨hp0, by omega⟩, hpr⟩
  refine ⟨p, hpr, ?_, ?_⟩
  · exact (Nat.floor_lt (by linarith)).mp hgt_fl
  · exact (Nat.le_floor_iff (by linarith)).mp hphi

/-- **Schoenfeld (1976) RH Constant Specialization (`C = 1 / (8π)`):**
If `|ψ(t) - t| ≤ (1 / (8π)) √t (log t)²` for all `t ≥ 74`, then every interval `(x, x + h]`
with `x ≥ 74` and `h > ((log(x+h))² / (4π) + 3(log 4 + 4)) √(x+h)` contains a prime `p`. -/
theorem schoenfeld_rh_short_interval_prime
    (hSch : RhChebyshevBound (1 / (8 * Real.pi)) 74)
    {x h : ℝ} (hx : 74 ≤ x) (hh : 0 < h)
    (hgap : ((Real.log (x + h)) ^ 2 / (4 * Real.pi) + 3 * (Real.log 4 + 4)) *
        Real.sqrt (x + h) < h) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + h := by
  have hC : 0 ≤ (1 : ℝ) / (8 * Real.pi) := by positivity
  have heq : 2 * (1 / (8 * Real.pi)) * (Real.log (x + h)) ^ 2 =
      (Real.log (x + h)) ^ 2 / (4 * Real.pi) := by ring
  rw [← heq] at hgap
  exact rh_chebyshev_implies_explicit_prime_in_short_interval hC (by norm_num) hSch hx hh hgap

/-! ## Section 2: Chebyshev–Abel Prime-Counting Error Bridge -/

/-- **Exact Chebyshev–Abel Prime-Counting Bridge:**
For every `x ≥ 2`, the prime-counting error `π(⌊x⌋) - x / log x` equals
`(θ(x) - x) / log x + ∫_2^x θ(t) / (t (log t)²) dt`. -/
theorem theta_error_implies_primeCounting_bridge {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x =
      (Chebyshev.theta x - x) / Real.log x +
        ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx, sub_div]
  ring

/-! ## Section 3: GRH & Dirichlet Character Orthogonality Bridge (Primes in APs) -/

/-- Chebyshev `ψ(x; q, a)` counting prime powers `n ≤ x` with `n ≡ a (mod q)`. -/
noncomputable def chebyshevPsiMod (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = a % q), Λ n

/-- Twisted Chebyshev function `ψ(x, χ) = ∑_{n ≤ x} χ(n) Λ(n)` for a Dirichlet character `χ mod q`. -/
noncomputable def chebyshevPsiTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)

/-- **Exact Dirichlet Character Orthogonality Decomposition of `ψ(x; q, a)`:**
For every modulus `q ≥ 1` (`[NeZero q]`), every `a` coprime to `q`, and every `x : ℝ`,
$$(\phi(q) : \mathbb{C}) \cdot (\psi(x; q, a) : \mathbb{C})
  = \sum_{\chi : \mathrm{DirichletCharacter}\,\mathbb{C}\,q} \chi(a)^{-1} \cdot \psi(x, \chi).$$ -/
theorem chebyshev_psi_ap_character_decomposition {q : ℕ} [NeZero q]
    {a : ℕ} (ha : Nat.Coprime a q) (x : ℝ) :
    (q.totient : ℂ) * (chebyshevPsiMod q a x : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, (χ a)⁻¹ * chebyshevPsiTwist χ x := by
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  unfold chebyshevPsiMod chebyshevPsiTwist
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ n : ℕ,
      ∑ χ : DirichletCharacter ℂ q, (χ a)⁻¹ * (χ n * (Λ n : ℂ)) =
      (if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0) * (Λ n : ℂ) := by
    intro n
    have hmul : ∀ χ : DirichletCharacter ℂ q,
        (χ a)⁻¹ * (χ n * (Λ n : ℂ)) = (χ (a : ZMod q)⁻¹ * χ (n : ZMod q)) * (Λ n : ℂ) := by
      intro χ
      rw [← mul_assoc]
      congr 1
      have hinv : χ (a : ZMod q)⁻¹ = (χ a)⁻¹ := by
        have hmul1 : (a : ZMod q)⁻¹ * (a : ZMod q) = 1 :=
          (ZMod.inv_mul_eq_one_of_isUnit ha_unit (a : ZMod q)).mpr rfl
        have hχ1 : χ (a : ZMod q)⁻¹ * χ (a : ZMod q) = 1 := by
          rw [← map_mul, hmul1, map_one]
        exact eq_inv_of_mul_eq_one_left hχ1
      rw [hinv]
    simp_rw [hmul, ← Finset.sum_mul]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (n : ZMod q)]
  simp_rw [hinner]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hmod : ((a : ZMod q) = (n : ZMod q)) ↔ n % q = a % q := by
    rw [ZMod.natCast_eq_natCast_iff', eq_comm]
  by_cases h : n % q = a % q
  · have h' : (a : ZMod q) = (n : ZMod q) := hmod.mpr h
    simp [h, h']
  · have h' : (a : ZMod q) ≠ (n : ZMod q) := fun hc => h (hmod.mp hc)
    simp [h, h']

/-- Every Dirichlet character evaluated at a unit has complex modulus `1`. -/
lemma norm_dirichletChar_eq_one_of_coprime {q a : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (ha : Nat.Coprime a q) :
    ‖χ a‖ = 1 := by
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  set u : (ZMod q)ˣ := ha_unit.unit
  have hpow : (χ a) ^ Fintype.card (ZMod q)ˣ = 1 := by
    have hu : (u : ZMod q) = (a : ZMod q) := ha_unit.unit_spec
    rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm_pow : ‖χ a‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  have hnn : 0 ≤ ‖χ a‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ a‖ ^ Fintype.card (ZMod q)ˣ < 1 ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hlt hnn hpos.ne'
    rw [one_pow] at this; linarith
  · have : (1 : ℝ) ^ Fintype.card (ZMod q)ˣ < ‖χ a‖ ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
    rw [one_pow] at this; linarith

/-- **Quantitative Conditional GRH Error Transfer to Primes in Arithmetic Progressions:**
If `‖ψ(x, 1) - x‖ ≤ E₀` for the principal character `1 : DirichletCharacter ℂ q` and
`‖ψ(x, χ)‖ ≤ E₁` for every non-principal character `χ ≠ 1`, then for EVERY `a` coprime to `q`:
$$\left|\psi(x; q, a) - \frac{x}{\phi(q)}\right| \le \frac{E_0 + (\phi(q) - 1) E_1}{\phi(q)}.$$ -/
theorem grh_twisted_psi_implies_ap_error_bound {q a : ℕ} [NeZero q]
    (ha : Nat.Coprime a q) (x E₀ E₁ : ℝ)
    (h0 : ‖chebyshevPsiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ ≤ E₀)
    (h1 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖chebyshevPsiTwist χ x‖ ≤ E₁) :
    |chebyshevPsiMod q a x - x / (q.totient : ℝ)| ≤
      (E₀ + ((q.totient : ℝ) - 1) * E₁) / (q.totient : ℝ) := by
  classical
  have hφ_pos_nat : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hφ_pos_nat
  have hφ_ne_C : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφ_pos_nat.ne'
  have hdecomp := chebyshev_psi_ap_character_decomposition ha x
  -- Subtract `x` from both sides of `φ(q) · ψ(x; q, a) = ∑ χ, χ(a)⁻¹ ψ(x, χ)`
  have h1eval : ((1 : DirichletCharacter ℂ q) a)⁻¹ = 1 := by
    have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
    have hval : (1 : DirichletCharacter ℂ q) a = 1 := MulChar.one_apply ha_unit
    rw [hval, inv_one]
  have hsplit : (q.totient : ℂ) * (chebyshevPsiMod q a x : ℂ) - (x : ℂ) =
      (chebyshevPsiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)) +
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), (χ a)⁻¹ * chebyshevPsiTwist χ x := by
    rw [hdecomp, ← Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q => (χ a)⁻¹ * chebyshevPsiTwist χ x) (Finset.mem_univ 1),
      h1eval, one_mul]
    ring
  have hnorm_lhs : ‖(q.totient : ℂ) * (chebyshevPsiMod q a x : ℂ) - (x : ℂ)‖ =
      (q.totient : ℝ) * |chebyshevPsiMod q a x - x / (q.totient : ℝ)| := by
    have hreal : (q.totient : ℂ) * (chebyshevPsiMod q a x : ℂ) - (x : ℂ) =
        (((q.totient : ℝ) * (chebyshevPsiMod q a x - x / (q.totient : ℝ)) : ℝ) : ℂ) := by
      push_cast; field_simp [hφ_ne_C]
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hφ_pos]
  have hcard_char : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hcard_erase : ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card = q.totient - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : DirichletCharacter ℂ q)), hcard_char]
  have hnorm_bound :
      ‖(q.totient : ℂ) * (chebyshevPsiMod q a x : ℂ) - (x : ℂ)‖ ≤
      E₀ + ((q.totient : ℝ) - 1) * E₁ := by
    rw [hsplit]
    calc ‖(chebyshevPsiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), (χ a)⁻¹ * chebyshevPsiTwist χ x‖
        ≤ ‖chebyshevPsiTwist (1 : DirichletCharacter ℂ q) x - (x : ℂ)‖ +
          ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), (χ a)⁻¹ * chebyshevPsiTwist χ x‖ :=
          norm_add_le _ _
      _ ≤ E₀ + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖(χ a)⁻¹ * chebyshevPsiTwist χ x‖ :=
          add_le_add h0 (norm_sum_le _ _)
      _ ≤ E₀ + ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), E₁ := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun χ hχ => ?_)
          rw [norm_mul, norm_inv, norm_dirichletChar_eq_one_of_coprime χ ha, inv_one, one_mul]
          exact h1 χ (Finset.mem_erase.mp hχ).1
      _ = E₀ + ((q.totient : ℝ) - 1) * E₁ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_erase, Nat.cast_sub hφ_pos_nat, Nat.cast_one]
  rw [hnorm_lhs] at hnorm_bound
  rw [le_div_iff₀ hφ_pos, mul_comm]
  exact hnorm_bound

/-! ## Section 4: Riemann Zeta & Dirichlet L-Function Critical-Strip Bridges -/

/-- **Hadamard–de la Vallée Poussin Boundary Zero-Free Region for `ζ(s)`:**
`riemannZeta s ≠ 0` for all `s ∈ ℂ` with `1 ≤ s.re`. -/
theorem riemannZeta_no_zeros_re_ge_one {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

/-- **Boundary Zero-Free Region for Nontrivial Dirichlet `L`-Functions (GRH Boundary):**
For every nontrivial Dirichlet character `χ mod q` and every `s ∈ ℂ` with `1 ≤ s.re`,
`χ.LFunction s ≠ 0`. -/
theorem dirichlet_LFunction_no_zeros_re_ge_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    χ.LFunction s ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs

/-- **Finiteness of Zeros of `ζ(s)` in Any Compact Critical-Strip Box `[0, 1] × [-T, T]`:**
Directly bridges `riemannZetaZeros` discreteness to finite zero-counting `N(T)` in the strip. -/
theorem riemannZeta_critical_strip_box_finite_zeros (T : ℝ) :
    ({s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} ∩ riemannZetaZeros).Finite := by
  have hbox_eq : {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} =
      Complex.equivRealProdCLM ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-T) T) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      Complex.equivRealProdCLM_apply, abs_le]
    tauto
  have hcomp : IsCompact {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
    rw [hbox_eq]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  exact hcomp.inter_riemannZetaZeros_finite

/-! ## Section 5: Robin–Euler Multiplicative Divisor-Sum Bridge -/

/-- **Exact Prime-Power Divisor-Sum Formula & Strict Euler-Factor Bound:**
For every prime `p` and `k ≥ 1`,
$$\frac{\sigma_1(p^k)}{p^k} = \frac{p^{k+1} - 1}{p^k (p - 1)} < \frac{p}{p - 1}.$$ -/
theorem robin_sigma_prime_pow_euler_bound {p k : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.sigma 1 (p ^ k) : ℝ) / ((p ^ k : ℕ) : ℝ) =
      ((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) ^ k * ((p : ℝ) - 1)) ∧
    (ArithmeticFunction.sigma 1 (p ^ k) : ℝ) / ((p ^ k : ℕ) : ℝ) <
      (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  have hsig : (ArithmeticFunction.sigma 1 (p ^ k) : ℝ) =
      ((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) - 1) := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hp]
    simp only [mul_one, Nat.cast_sum, Nat.cast_pow]
    have hgeom := geom_sum_mul (p : ℝ) (k + 1)
    rw [eq_div_iff hp_sub_pos.ne']
    exact hgeom
  have heq : (ArithmeticFunction.sigma 1 (p ^ k) : ℝ) / ((p ^ k : ℕ) : ℝ) =
      ((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) ^ k * ((p : ℝ) - 1)) := by
    rw [hsig, Nat.cast_pow, div_div, mul_comm]
  refine ⟨heq, ?_⟩
  rw [heq, div_lt_div_iff₀ (mul_pos hpk_pos hp_sub_pos) hp_sub_pos]
  have : ((p : ℝ) ^ (k + 1) - 1) * ((p : ℝ) - 1) =
      (p : ℝ) * ((p : ℝ) ^ k * ((p : ℝ) - 1)) - ((p : ℝ) - 1) := by ring
  linarith

/-- **Global Robin–Euler Product Bound (`σ₁(n)/n < ∏_{p|n} p/(p-1)` for all `n > 1`):**
Establishes the exact multiplicative Euler-product ceiling underlying Gronwall's theorem and
Robin's RH criterion `σ(n) < e^γ n log log n`. -/
theorem robin_sigma_div_self_lt_euler_product {n : ℕ} (hn : 1 < n) :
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
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
  · intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hsig_pos : 0 < ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hpr]
      exact Finset.sum_pos (fun _ _ => pow_pos hpr.pos _) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hpk_pos : 0 < p ^ n.factorization p := pow_pos hpr.pos _
    exact div_pos (by exact_mod_cast hsig_pos) (by exact_mod_cast hpk_pos)
  · intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact (robin_sigma_prime_pow_euler_bound hpr).2

#print axioms psi_sub_theta_explicit_sqrt_bound
#print axioms psi_error_implies_theta_error
#print axioms theta_sub_le_primeCounting_sub_mul_log
#print axioms rh_chebyshev_implies_theta_gap
#print axioms rh_chebyshev_implies_prime_density_in_short_interval
#print axioms rh_chebyshev_implies_explicit_prime_in_short_interval
#print axioms schoenfeld_rh_short_interval_prime
#print axioms theta_error_implies_primeCounting_bridge
#print axioms chebyshev_psi_ap_character_decomposition
#print axioms grh_twisted_psi_implies_ap_error_bound
#print axioms riemannZeta_no_zeros_re_ge_one
#print axioms dirichlet_LFunction_no_zeros_re_ge_one
#print axioms riemannZeta_critical_strip_box_finite_zeros
#print axioms robin_sigma_prime_pow_euler_bound
#print axioms robin_sigma_div_self_lt_euler_product

end Discoveries2026.RhGrhConditionalBridges
