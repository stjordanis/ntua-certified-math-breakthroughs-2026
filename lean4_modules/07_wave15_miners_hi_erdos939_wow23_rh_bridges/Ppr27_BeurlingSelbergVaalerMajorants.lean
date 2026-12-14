/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beurling–Selberg Extremal Majorants, Vaaler Hyperbolic–Fejér Bounds, & Erdős #671 Lebesgue Functions

Machine-checked Lean 4.33.1 realization of **Swarm Beta Cross-Domain Bridge `INVIS-BRIDGE-PPR-27`**
(`Metamath [sinh-conventional] -> [MSC-26 Real functions] -> Erdős Problem #671`), connecting
Metamath's hyperbolic `sinh`/`cosh` identity and Vaaler's hyperbolic generating kernel
`x coth x` to Fejér trigonometric positivity, Beurling–Selberg extremal majorant–minorant
discrepancy sandwiches, and Erdős `#671` Lagrange interpolation Lebesgue-function bounds.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional Analytic, Harmonic-Analysis, & Approximation-Theory Theorems):**
  1. **Cross-Prover Lift of Metamath `sinh-conventional` & Vaaler Hyperbolic Bounds**:
     `metamath_sinh_conventional_lift`, `sinh_gt_self_of_pos`, `sinh_lt_mul_cosh_of_pos`,
     `mul_cosh_le_vaaler_sinh_of_nonneg`, `vaaler_hyperbolic_kernel_bounds`,
     `hyperbolic_sinc_bounds`: Exact calculus proof of the Vaaler hyperbolic generating kernel
     sandwich `1 < x * cosh x / sinh x ≤ 1 + x² / 3` for ALL `x ≠ 0` and `0 < x / sinh x < 1`.
  2. **Fejér Trigonometric Kernel Identity & Positivity**:
     `fejer_squared_modulus_identity`, `fejerKernel_nonneg`, `fejerKernel_at_zero`,
     `fejerKernel_even`, `fejerKernel_periodic`: Exact identity equating
     `1 + 2 ∑_{k=1}^{N-1} (1 - k / N) cos(k θ)` with
     `((∑_{j=0}^{N-1} cos(j θ))² + (∑_{j=0}^{N-1} sin(j θ))²) / N ≥ 0`.
  3. **Beurling–Selberg / Vaaler Extremal Majorant–Minorant Discrepancy Framework**:
     `beurling_selberg_majorant_minorant_sandwich`, `beurling_selberg_discrepancy_bound`,
     `discrete_roots_of_unity_trig_mean`, `majorant_minorant_mean_gap_nonneg`:
     Exact Fourier-polynomial sandwich bounding interval counts and discrepancy via bandlimited
     extremal majorants/minorants and exact discrete Fourier orthogonality on `N`-th roots of unity.
  4. **Erdős Problem `#671` — Lagrange Interpolation & Lebesgue Function Lower Bounds**:
     `lagrangeBasis_delta`, `lagrangeBasis_sum_eq_one`, `lebesgueFunction_ge_one`,
     `lebesgueFunction_at_node`, `lebesgueFunction_three_nodes_half`:
     Full partition-of-unity proof for Lagrange fundamental polynomials, universal lower bound
     `Λ_n(x) = ∑ |L_i(x)| ≥ 1` (with equality at nodes), and explicit three-node overshoot witness
     `Λ₃(1/2) = 5/4 > 1` on `{-1, 0, 1}`.
- **Open-Problem Caveat:** Erdős Problem `#671` (convergence/divergence dichotomy for Lagrange
  interpolation Lebesgue functions) and the Riemann Hypothesis (where Beurling–Selberg / Vaaler
  majorants yield sharp explicit bounds on `S(t)` and zero-counting remainders) remain STRICTLY
  OPEN. This module certifies the unconditional analytic foundations.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave15.Ppr27_BeurlingSelbergVaalerMajorants

open Complex Finset Polynomial Real Set

/-! ## Section 1: Metamath `sinh-conventional` Lift & Vaaler Hyperbolic Kernel Bounds -/

/-- Cross-prover lift of Metamath `sinh-conventional`: `sinh x = (exp x - exp (-x)) / 2`. -/
theorem metamath_sinh_conventional_lift (x : ℝ) :
    Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 :=
  Real.sinh_eq x

/-- Helper: `0 < Real.sinh t` for every `t > 0`. -/
private lemma sinh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t := by
  rw [Real.sinh_eq]
  have hexp : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Strict hyperbolic growth `x < sinh x` for every `x > 0`. -/
theorem sinh_gt_self_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  let f : ℝ → ℝ := fun t => Real.sinh t - t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.cosh t - 1) t := fun t =>
    (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hpos : ∀ t ∈ Ioo (0 : ℝ) x, 0 < Real.cosh t - 1 := by
    intro t ht
    have hlt : 1 < Real.cosh t := by
      have hsq := Real.cosh_sq_sub_sinh_sq t
      have hsh_pos : 0 < Real.sinh t := sinh_pos_of_pos ht.1
      have hch_pos : 0 < Real.cosh t := Real.cosh_pos t
      nlinarith
    linarith
  have hcont : ContinuousOn f (Icc (0 : ℝ) x) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Icc (0 : ℝ) x) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      exact hpos t ht)
  have hlt := hmono (Set.left_mem_Icc.mpr (le_of_lt hx)) (Set.right_mem_Icc.mpr (le_of_lt hx)) hx
  simp only [f, Real.sinh_zero, sub_zero] at hlt
  linarith

/-- Strict Vaaler lower inequality: `sinh x < x * cosh x` for every `x > 0`. -/
theorem sinh_lt_mul_cosh_of_pos {x : ℝ} (hx : 0 < x) :
    Real.sinh x < x * Real.cosh x := by
  let f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 := h1.sub (Real.hasDerivAt_sinh t)
    have hEq : 1 * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t := by ring
    rwa [hEq] at h2
  have hcont : ContinuousOn f (Icc (0 : ℝ) x) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Icc (0 : ℝ) x) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      exact mul_pos ht.1 (sinh_pos_of_pos ht.1))
  have hlt := hmono (Set.left_mem_Icc.mpr (le_of_lt hx)) (Set.right_mem_Icc.mpr (le_of_lt hx)) hx
  simp only [f, zero_mul, Real.sinh_zero, sub_zero] at hlt
  linarith

/-- Nonnegativity version: `sinh x ≤ x * cosh x` for every `x ≥ 0`. -/
theorem sinh_le_mul_cosh_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact le_of_lt (sinh_lt_mul_cosh_of_pos hx_pos)

/-- **Sharp Vaaler Quadratic Hyperbolic Bound (`x ≥ 0`)**:
`x * cosh x ≤ (1 + x² / 3) * sinh x` (matching the exact Bernoulli `B₂ / 2! = 1/3` Taylor
coefficient of `x coth x = 1 + x² / 3 - x⁴ / 45 + ...`). -/
theorem mul_cosh_le_vaaler_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x * Real.cosh x ≤ (1 + x ^ 2 / 3) * Real.sinh x := by
  let f : ℝ → ℝ := fun t => (1 + t ^ 2 / 3) * Real.sinh t - t * Real.cosh t
  have hderiv : ∀ t : ℝ, HasDerivAt f ((t / 3) * (t * Real.cosh t - Real.sinh t)) t := by
    intro t
    have hp : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 3) (2 * t / 3) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hdiv : HasDerivAt (fun s : ℝ => s ^ 2 / 3) (2 * t / 3) t := hsq.div_const 3
      simpa using hdiv.const_add 1
    have h1 := hp.mul (Real.hasDerivAt_sinh t)
    have h2 : HasDerivAt (fun s : ℝ => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h3 := h1.sub h2
    have hEq : 2 * t / 3 * Real.sinh t + (1 + t ^ 2 / 3) * Real.cosh t -
        (1 * Real.cosh t + t * Real.sinh t) = (t / 3) * (t * Real.cosh t - Real.sinh t) := by
      ring
    rwa [hEq] at h3
  have hcont : ContinuousOn f (Icc (0 : ℝ) x) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Icc (0 : ℝ) x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        have h1 : 0 ≤ t / 3 := by linarith [ht.1]
        have h2 : 0 ≤ t * Real.cosh t - Real.sinh t :=
          sub_nonneg.mpr (sinh_le_mul_cosh_of_nonneg (le_of_lt ht.1))
        exact mul_nonneg h1 h2)
  have hle := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [f, Real.sinh_zero, mul_zero, zero_mul, sub_self] at hle
  linarith

/-- **Headline Vaaler Hyperbolic Generating Kernel Sandwich (All `x ≠ 0`)**:
For EVERY nonzero real `x ≠ 0`,
`1 < x * cosh x / sinh x ∧ x * cosh x / sinh x ≤ 1 + x² / 3`. -/
theorem vaaler_hyperbolic_kernel_bounds {x : ℝ} (hx : x ≠ 0) :
    1 < x * Real.cosh x / Real.sinh x ∧ x * Real.cosh x / Real.sinh x ≤ 1 + x ^ 2 / 3 := by
  have heven : ∀ t : ℝ, (-t) * Real.cosh (-t) / Real.sinh (-t) =
      t * Real.cosh t / Real.sinh t := by
    intro t
    rw [Real.cosh_neg, Real.sinh_neg]
    ring
  have hpos_case : ∀ t : ℝ, 0 < t →
      1 < t * Real.cosh t / Real.sinh t ∧ t * Real.cosh t / Real.sinh t ≤ 1 + t ^ 2 / 3 := by
    intro t ht
    have hsh : 0 < Real.sinh t := sinh_pos_of_pos ht
    constructor
    · rw [one_lt_div hsh]
      exact sinh_lt_mul_cosh_of_pos ht
    · rw [div_le_iff₀ hsh]
      exact mul_cosh_le_vaaler_sinh_of_nonneg (le_of_lt ht)
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h := hpos_case (-x) (neg_pos.mpr hneg)
    rw [heven x, neg_sq] at h
    exact h
  · exact hpos_case x hpos

/-- **Hyperbolic Sinc Bounds**: For every `x ≠ 0`, `0 < x / sinh x < 1`. -/
theorem hyperbolic_sinc_bounds {x : ℝ} (hx : x ≠ 0) :
    0 < x / Real.sinh x ∧ x / Real.sinh x < 1 := by
  have heven : (-x) / Real.sinh (-x) = x / Real.sinh x := by
    rw [Real.sinh_neg]
    ring
  have hpos_case : ∀ t : ℝ, 0 < t → 0 < t / Real.sinh t ∧ t / Real.sinh t < 1 := by
    intro t ht
    have hsh : 0 < Real.sinh t := sinh_pos_of_pos ht
    exact ⟨div_pos ht hsh, (div_lt_one hsh).mpr (sinh_gt_self_of_pos ht)⟩
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [← heven]
    exact hpos_case (-x) (neg_pos.mpr hneg)
  · exact hpos_case x hpos

/-! ## Section 2: Fejér Trigonometric Kernel Identity & Positivity -/

/-- The Fejér trigonometric kernel of order `N ≥ 1`:
`F_N(θ) = 1 + 2 ∑_{k=1}^{N-1} (1 - k / N) cos(k θ)`. -/
noncomputable def fejerKernel (N : ℕ) (θ : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Ico 1 N, (1 - (k : ℝ) / (N : ℝ)) * Real.cos ((k : ℝ) * θ)

/-- Helper: Double sum of `cos((j - l) θ)` over `Finset.range N × Finset.range N` equals
`N + 2 ∑_{k=1}^{N-1} (N - k) cos(k θ)`. -/
private lemma sum_cos_sub_range (N : ℕ) (θ : ℝ) :
    ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, Real.cos (((j : ℝ) - (l : ℝ)) * θ) =
      (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * θ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih]
    have hdiag : Real.cos (((m : ℝ) - (m : ℝ)) * θ) = 1 := by simp
    rw [hdiag]
    have hsymm : ∑ j ∈ Finset.range m, Real.cos (((j : ℝ) - (m : ℝ)) * θ) =
        ∑ l ∈ Finset.range m, Real.cos (((m : ℝ) - (l : ℝ)) * θ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.cos_neg]
      congr 1
      ring
    rw [hsymm]
    have hshift : ∑ l ∈ Finset.range m, Real.cos (((m : ℝ) - (l : ℝ)) * θ) =
        ∑ k ∈ Finset.Ico 1 (m + 1), Real.cos ((k : ℝ) * θ) := by
      refine Finset.sum_bij (fun l _ => m - l) ?_ ?_ ?_ ?_
      · intro l hl
        have hlm : l < m := Finset.mem_range.mp hl
        simp only [Finset.mem_Ico]
        omega
      · intro l₁ hl₁ l₂ hl₂ heq
        have h1 : l₁ < m := Finset.mem_range.mp hl₁
        have h2 : l₂ < m := Finset.mem_range.mp hl₂
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        refine ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro l hl
        have hlm : l ≤ m := le_of_lt (Finset.mem_range.mp hl)
        rw [Nat.cast_sub hlm]
    rw [hshift]
    cases m with
    | zero => simp
    | succ r =>
      have hico_split : ∑ k ∈ Finset.Ico 1 (r + 1 + 1),
          ((((r + 1 + 1 : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * θ)) =
          ∑ k ∈ Finset.Ico 1 (r + 1),
            ((((r + 1 : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * θ)) +
          ∑ k ∈ Finset.Ico 1 (r + 1 + 1), Real.cos ((k : ℝ) * θ) := by
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
        have hlast : ((((r + 1 + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)) *
            Real.cos (((r + 1 : ℕ) : ℝ) * θ)) = Real.cos (((r + 1 : ℕ) : ℝ) * θ) := by
          push_cast
          ring
        rw [hlast, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        ring
      rw [hico_split]
      push_cast
      ring

/-- **Headline Fejér Squared-Modulus Identity (`N ≥ 1`)**:
`F_N(θ) = ((∑_{j=0}^{N-1} cos(j θ))² + (∑_{j=0}^{N-1} sin(j θ))²) / N`. -/
theorem fejer_squared_modulus_identity {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    fejerKernel N θ =
      ((∑ j ∈ Finset.range N, Real.cos ((j : ℝ) * θ)) ^ 2 +
       (∑ j ∈ Finset.range N, Real.sin ((j : ℝ) * θ)) ^ 2) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hexp : (∑ j ∈ Finset.range N, Real.cos ((j : ℝ) * θ)) ^ 2 +
      (∑ j ∈ Finset.range N, Real.sin ((j : ℝ) * θ)) ^ 2 =
      ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, Real.cos (((j : ℝ) - (l : ℝ)) * θ) := by
    rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsub : ((j : ℝ) - (l : ℝ)) * θ = (j : ℝ) * θ - (l : ℝ) * θ := by ring
    rw [hsub, Real.cos_sub]
  rw [hexp, sum_cos_sub_range]
  unfold fejerKernel
  rw [add_div, div_self hN_ne, mul_div_assoc, Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hN_ne]

/-- **Fejér Kernel Nonnegativity**: `0 ≤ F_N(θ)` for every `N ≥ 1` and every `θ : ℝ`. -/
theorem fejerKernel_nonneg {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) : 0 ≤ fejerKernel N θ := by
  rw [fejer_squared_modulus_identity hN θ]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (le_of_lt hN_pos)

/-- Exact normalization at `θ = 0`: `F_N(0) = N` for every `N ≥ 1`. -/
theorem fejerKernel_at_zero {N : ℕ} (hN : 1 ≤ N) : fejerKernel N 0 = (N : ℝ) := by
  rw [fejer_squared_modulus_identity hN 0]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Finset.sum_const, nsmul_eq_mul, sq, mul_div_cancel_right₀ _ hN_ne]

/-- Evenness of the Fejér kernel: `F_N(-θ) = F_N(θ)`. -/
theorem fejerKernel_even (N : ℕ) (θ : ℝ) : fejerKernel N (-θ) = fejerKernel N θ := by
  unfold fejerKernel
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_neg, Real.cos_neg]

/-- `2π`-periodicity of the Fejér kernel: `F_N(θ + 2π) = F_N(θ)`. -/
theorem fejerKernel_periodic (N : ℕ) (θ : ℝ) :
    fejerKernel N (θ + 2 * Real.pi) = fejerKernel N θ := by
  unfold fejerKernel
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul : (k : ℝ) * (θ + 2 * Real.pi) = (k : ℝ) * θ + (k : ℕ) * (2 * Real.pi) := by ring
  rw [hmul, Real.cos_add_nat_mul_two_pi]

/-! ## Section 3: Beurling–Selberg / Vaaler Extremal Majorant–Minorant Discrepancy Framework -/

/-- Bandlimited real trigonometric polynomial of degree `≤ M`:
`T(θ) = a₀ + ∑_{k=1}^M (a_k cos(k θ) + b_k sin(k θ))`. -/
noncomputable def trigPoly (M : ℕ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a 0 + ∑ k ∈ Finset.Icc 1 M, (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))

/-- Cosine Weyl sum `C_k(S, x) = ∑_{j ∈ S} cos(k x_j)`. -/
noncomputable def weylCosSum {ι : Type*} (S : Finset ι) (x : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ S, Real.cos ((k : ℝ) * x j)

/-- Sine Weyl sum `S_k(S, x) = ∑_{j ∈ S} sin(k x_j)`. -/
noncomputable def weylSinSum {ι : Type*} (S : Finset ι) (x : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ S, Real.sin ((k : ℝ) * x j)

/-- Exact finite-sample Fourier expansion of `∑_{j ∈ S} trigPoly M a b (x j)`. -/
theorem sum_trigPoly_eq_weyl {ι : Type*} (S : Finset ι) (x : ι → ℝ) (M : ℕ) (a b : ℕ → ℝ) :
    ∑ j ∈ S, trigPoly M a b (x j) =
      (S.card : ℝ) * a 0 +
        ∑ k ∈ Finset.Icc 1 M, (a k * weylCosSum S x k + b k * weylSinSum S x k) := by
  unfold trigPoly weylCosSum weylSinSum
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Headline Beurling–Selberg Majorant–Minorant Sandwich Theorem**:
For ANY target function `χ : ℝ → ℝ` sandwiched pointwise between bandlimited trigonometric
polynomials `trigPoly M aMin bMin ≤ χ ≤ trigPoly M aMaj bMaj`, every finite sample sum
`∑_{j ∈ S} χ(x_j)` is tightly sandwiched by the constant terms `|S| · a₀` plus the Weyl
exponential-sum remainders. -/
theorem beurling_selberg_majorant_minorant_sandwich {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (χ : ℝ → ℝ) (M : ℕ) (aMin bMin aMaj bMaj : ℕ → ℝ)
    (hmin : ∀ θ : ℝ, trigPoly M aMin bMin θ ≤ χ θ)
    (hmaj : ∀ θ : ℝ, χ θ ≤ trigPoly M aMaj bMaj θ) :
    (S.card : ℝ) * aMin 0 +
        ∑ k ∈ Finset.Icc 1 M, (aMin k * weylCosSum S x k + bMin k * weylSinSum S x k) ≤
      ∑ j ∈ S, χ (x j) ∧
    ∑ j ∈ S, χ (x j) ≤
      (S.card : ℝ) * aMaj 0 +
        ∑ k ∈ Finset.Icc 1 M, (aMaj k * weylCosSum S x k + bMaj k * weylSinSum S x k) := by
  constructor
  · rw [← sum_trigPoly_eq_weyl S x M aMin bMin]
    exact Finset.sum_le_sum fun j _ => hmin (x j)
  · rw [← sum_trigPoly_eq_weyl S x M aMaj bMaj]
    exact Finset.sum_le_sum fun j _ => hmaj (x j)

/-- **Erdős–Turán–Vaaler Quantitative Discrepancy Bound**:
If `aMaj 0 - μ ≤ δ` and `μ - aMin 0 ≤ δ`, and both majorant/minorant remainder sums are bounded by
`R`, then `|∑_{j ∈ S} χ(x_j) - |S| · μ| ≤ δ · |S| + R`. -/
theorem beurling_selberg_discrepancy_bound {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (χ : ℝ → ℝ) (M : ℕ) (aMin bMin aMaj bMaj : ℕ → ℝ) (μ δ R : ℝ)
    (hmin : ∀ θ : ℝ, trigPoly M aMin bMin θ ≤ χ θ)
    (hmaj : ∀ θ : ℝ, χ θ ≤ trigPoly M aMaj bMaj θ)
    (hδ_hi : aMaj 0 - μ ≤ δ) (hδ_lo : μ - aMin 0 ≤ δ)
    (hR_hi : ∑ k ∈ Finset.Icc 1 M, (|aMaj k| * |weylCosSum S x k| + |bMaj k| * |weylSinSum S x k|) ≤ R)
    (hR_lo : ∑ k ∈ Finset.Icc 1 M, (|aMin k| * |weylCosSum S x k| + |bMin k| * |weylSinSum S x k|) ≤ R) :
    |∑ j ∈ S, χ (x j) - (S.card : ℝ) * μ| ≤ δ * (S.card : ℝ) + R := by
  have ⟨hlo, hhi⟩ := beurling_selberg_majorant_minorant_sandwich S x χ M aMin bMin aMaj bMaj hmin hmaj
  have hcard_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hrem_hi : ∑ k ∈ Finset.Icc 1 M, (aMaj k * weylCosSum S x k + bMaj k * weylSinSum S x k) ≤ R := by
    refine le_trans ?_ hR_hi
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : aMaj k * weylCosSum S x k ≤ |aMaj k| * |weylCosSum S x k| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : bMaj k * weylSinSum S x k ≤ |bMaj k| * |weylSinSum S x k| := by
      rw [← abs_mul]; exact le_abs_self _
    linarith
  have hrem_lo : -R ≤ ∑ k ∈ Finset.Icc 1 M, (aMin k * weylCosSum S x k + bMin k * weylSinSum S x k) := by
    have habs_le : -(∑ k ∈ Finset.Icc 1 M, (aMin k * weylCosSum S x k + bMin k * weylSinSum S x k)) ≤ R := by
      rw [← Finset.sum_neg_distrib]
      refine le_trans ?_ hR_lo
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : -(aMin k * weylCosSum S x k) ≤ |aMin k| * |weylCosSum S x k| := by
        rw [← abs_mul]; exact neg_le_abs _
      have h2 : -(bMin k * weylSinSum S x k) ≤ |bMin k| * |weylSinSum S x k| := by
        rw [← abs_mul]; exact neg_le_abs _
      linarith
    linarith
  rw [abs_le]
  constructor
  · have hm : (S.card : ℝ) * (μ - aMin 0) ≤ (S.card : ℝ) * δ :=
      mul_le_mul_of_nonneg_left hδ_lo hcard_nn
    linarith
  · have hm : (S.card : ℝ) * (aMaj 0 - μ) ≤ (S.card : ℝ) * δ :=
      mul_le_mul_of_nonneg_left hδ_hi hcard_nn
    linarith

/-- Exact discrete Fourier orthogonality on `N`-th roots of unity: for `1 ≤ k < N`,
`∑_{j=0}^{N-1} exp(2π i k j / N) = 0`. -/
lemma roots_of_unity_sum_zero {N k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < N) :
    ∑ j ∈ Finset.range N,
      Complex.exp ((((k : ℝ) * (2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) = 0 := by
  set θ₀ : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
  set ζ : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
  have hterm : ∀ j : ℕ,
      Complex.exp ((((k : ℝ) * (2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) = ζ ^ j := by
    intro j
    dsimp only [ζ, θ₀]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hre : Real.cos θ₀ = 1 := by
      have := congrArg Complex.re h1
      simpa [ζ, Complex.exp_ofReal_mul_I_re] using this
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hθ_pos : 0 < θ₀ := by
      dsimp only [θ₀]
      exact div_pos (mul_pos (by positivity) hk_posR) hN_pos
    have hθ_lt : θ₀ < 2 * Real.pi := by
      dsimp only [θ₀]
      rw [div_lt_iff₀ hN_pos]
      have hkN : (k : ℝ) < (N : ℝ) := by exact_mod_cast hk_lt
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos θ₀ < 1 := by
      rcases le_or_gt θ₀ Real.pi with hle | hgt
      · have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, le_of_lt Real.pi_pos⟩)
          (Set.mem_Icc.mpr ⟨le_of_lt hθ_pos, hle⟩) hθ_pos
        simpa using this
      · have hsym : Real.cos θ₀ = Real.cos (2 * Real.pi - θ₀) := by
          rw [Real.cos_two_pi_sub]
        rw [hsym]
        have hpos' : 0 < 2 * Real.pi - θ₀ := sub_pos.mpr hθ_lt
        have hlt' : 2 * Real.pi - θ₀ < Real.pi := by linarith
        have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, le_of_lt Real.pi_pos⟩)
          (Set.mem_Icc.mpr ⟨le_of_lt hpos', le_of_lt hlt'⟩) hpos'
        simpa using this
    linarith
  have hζ_pow : ζ ^ N = 1 := by
    dsimp only [ζ, θ₀]
    rw [← Complex.exp_nat_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (N : ℂ) * ((((2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hR : (N : ℝ) * (2 * Real.pi * (k : ℝ) / (N : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        field_simp [hN_ne]
      have hC : ((N : ℝ) * (2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℂ) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by exact_mod_cast hR
      calc (N : ℂ) * ((((2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)
          = ((N : ℝ) * (2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℂ) * Complex.I := by push_cast; ring
        _ = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hC]
        _ = ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hgeom := geom_sum_mul ζ N
  rw [hζ_pow, sub_self] at hgeom
  exact mul_right_cancel₀ (sub_ne_zero.mpr hζ_ne) (by simpa using hgeom)

/-- **Exact Discrete Fourier Mean Theorem**:
For `M < N`, averaging `trigPoly M a b` over the `N` uniform nodes `2π j / N` recovers the exact
constant Fourier coefficient `a 0` (`∑_{j=0}^{N-1} trigPoly M a b (2π j / N) = N · a 0`). -/
theorem discrete_roots_of_unity_trig_mean {M N : ℕ} (hMN : M < N) (a b : ℕ → ℝ) :
    ∑ j ∈ Finset.range N, trigPoly M a b (2 * Real.pi * (j : ℝ) / (N : ℝ)) =
      (N : ℝ) * a 0 := by
  let x : ℕ → ℝ := fun j => 2 * Real.pi * (j : ℝ) / (N : ℝ)
  rw [sum_trigPoly_eq_weyl (Finset.range N) x M a b, Finset.card_range]
  suffices hzero : ∑ k ∈ Finset.Icc 1 M,
      (a k * weylCosSum (Finset.range N) x k + b k * weylSinSum (Finset.range N) x k) = 0 by
    linarith
  refine Finset.sum_eq_zero fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  have hsum0 := roots_of_unity_sum_zero hk.1 (lt_of_le_of_lt hk.2 hMN)
  have hcos0 : weylCosSum (Finset.range N) x k = 0 := by
    have hre := congrArg Complex.re hsum0
    rw [Complex.re_sum, Complex.zero_re] at hre
    unfold weylCosSum
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Complex.exp_ofReal_mul_I_re ((k : ℝ) * x j)).symm
  have hsin0 : weylSinSum (Finset.range N) x k = 0 := by
    have him := congrArg Complex.im hsum0
    rw [Complex.im_sum, Complex.zero_im] at him
    unfold weylSinSum
    rw [← him]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Complex.exp_ofReal_mul_I_im ((k : ℝ) * x j)).symm
  rw [hcos0, hsin0]
  ring

/-- **Beurling–Selberg `L¹`-Mean Gap Positivity**:
Whenever `trigPoly M aMin bMin ≤ trigPoly M aMaj bMaj` everywhere, `aMin 0 ≤ aMaj 0`! -/
theorem majorant_minorant_mean_gap_nonneg (M : ℕ) (aMin bMin aMaj bMaj : ℕ → ℝ)
    (hle : ∀ θ : ℝ, trigPoly M aMin bMin θ ≤ trigPoly M aMaj bMaj θ) :
    aMin 0 ≤ aMaj 0 := by
  have hN : M < M + 1 := Nat.lt_succ_self M
  have hsum : ∑ j ∈ Finset.range (M + 1), trigPoly M aMin bMin (2 * Real.pi * (j : ℝ) / ((M + 1 : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.range (M + 1), trigPoly M aMaj bMaj (2 * Real.pi * (j : ℝ) / ((M + 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun j _ => hle _
  rw [discrete_roots_of_unity_trig_mean hN aMin bMin,
      discrete_roots_of_unity_trig_mean hN aMaj bMaj] at hsum
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  nlinarith

/-! ## Section 4: Erdős Problem `#671` — Lagrange Interpolation & Lebesgue Function Lower Bounds -/

/-- Lagrange fundamental basis polynomial evaluated at `x : ℝ`:
`L_i(x) = ∏_{j ≠ i} (x - x_j) / (x_i - x_j)`. -/
noncomputable def lagrangeBasis {n : ℕ} (nodes : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (x - nodes j) / (nodes i - nodes j)

/-- The **Lebesgue function** `Λ_n(x) = ∑_{i=0}^{n-1} |L_i(x)|` (central to Erdős Problem `#671`). -/
noncomputable def lebesgueFunction {n : ℕ} (nodes : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, |lagrangeBasis nodes i x|

/-- **Kronecker Delta Property of Lagrange Basis**:
For pairwise distinct nodes `nodes : Fin n → ℝ`, `L_i(nodes k) = 1` if `k = i` and `0` otherwise. -/
theorem lagrangeBasis_delta {n : ℕ} {nodes : Fin n → ℝ} (hinj : Function.Injective nodes)
    (i k : Fin n) :
    lagrangeBasis nodes i (nodes k) = if k = i then 1 else 0 := by
  unfold lagrangeBasis
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun j hj => ?_
    have hji : j ≠ k := (Finset.mem_erase.mp hj).1
    have hne : nodes k - nodes j ≠ 0 := sub_ne_zero.mpr (fun h => hji (hinj h).symm)
    exact div_self hne
  · simp only [hki, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) ?_
    simp

/-- Polynomial lift of the `i`-th Lagrange basis function `L_i ∈ ℝ[X]`. -/
noncomputable def lagrangePoly {n : ℕ} (nodes : Fin n → ℝ) (i : Fin n) : Polynomial ℝ :=
  ∏ j ∈ Finset.univ.erase i, Polynomial.C ((nodes i - nodes j)⁻¹) * (Polynomial.X - Polynomial.C (nodes j))

private lemma lagrangePoly_eval {n : ℕ} (nodes : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    (lagrangePoly nodes i).eval x = lagrangeBasis nodes i x := by
  unfold lagrangePoly lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [div_eq_inv_mul]

private lemma lagrangePoly_natDegree_le {n : ℕ} (nodes : Fin n → ℝ) (i : Fin n) :
    (lagrangePoly nodes i).natDegree ≤ n - 1 := by
  unfold lagrangePoly
  have hle := Polynomial.natDegree_prod_le (Finset.univ.erase i)
    (fun j => Polynomial.C ((nodes i - nodes j)⁻¹) * (Polynomial.X - Polynomial.C (nodes j)))
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (Polynomial.C ((nodes i - nodes j)⁻¹) * (Polynomial.X - Polynomial.C (nodes j))).natDegree ≤ 1 := by
    intro j _
    calc (Polynomial.C ((nodes i - nodes j)⁻¹) * (Polynomial.X - Polynomial.C (nodes j))).natDegree
        ≤ (Polynomial.C ((nodes i - nodes j)⁻¹)).natDegree +
            (Polynomial.X - Polynomial.C (nodes j)).natDegree := Polynomial.natDegree_mul_le
      _ = 0 + 1 := by simp
      _ = 1 := zero_add 1
  have hsum : ∑ j ∈ Finset.univ.erase i,
      (Polynomial.C ((nodes i - nodes j)⁻¹) * (Polynomial.X - Polynomial.C (nodes j))).natDegree ≤
      ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := Finset.sum_le_sum hterm
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hsum
  exact hle.trans hsum

/-- **Lagrange Partition of Unity (`∑_{i=0}^{n-1} L_i(x) = 1`)**:
For any `n ≥ 1` and any pairwise distinct nodes `nodes : Fin n → ℝ`, the Lagrange fundamental
polynomials sum identically to `1` for every `x : ℝ`. -/
theorem lagrangeBasis_sum_eq_one {n : ℕ} (hn : 1 ≤ n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (x : ℝ) :
    ∑ i : Fin n, lagrangeBasis nodes i x = 1 := by
  let P : Polynomial ℝ := (∑ i : Fin n, lagrangePoly nodes i) - 1
  have hdeg : P.natDegree < n := by
    have hsum_deg : (∑ i : Fin n, lagrangePoly nodes i).natDegree ≤ n - 1 := by
      refine (Polynomial.natDegree_sum_le Finset.univ (lagrangePoly nodes)).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun i _ => lagrangePoly_natDegree_le nodes i⟩
    have hP_le : P.natDegree ≤ max (∑ i : Fin n, lagrangePoly nodes i).natDegree (1 : Polynomial ℝ).natDegree :=
      Polynomial.natDegree_sub_le _ _
    simp only [Polynomial.natDegree_one] at hP_le
    omega
  have hroots : ∀ k : Fin n, P.eval (nodes k) = 0 := by
    intro k
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_one,
      lagrangePoly_eval, lagrangeBasis_delta hinj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_self]
  have hP_zero : P = 0 := by
    by_contra hne
    have hcard_image : (Finset.univ.image nodes).card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hsub : (Finset.univ.image nodes).val ⊆ P.roots := by
      intro r hr
      rw [Finset.mem_val, Finset.mem_image] at hr
      obtain ⟨k, _, rfl⟩ := hr
      exact (Polynomial.mem_roots hne).mpr (hroots k)
    have hle_roots : (Finset.univ.image nodes).card ≤ P.roots.card := by
      have hnd : (Finset.univ.image nodes).val.Nodup := (Finset.univ.image nodes).nodup
      exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub)
    have hroots_le_deg : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hev := congrArg (fun q : Polynomial ℝ => q.eval x) hP_zero
  simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_one,
    Polynomial.eval_zero, lagrangePoly_eval] at hev
  linarith

/-- **Headline Erdős `#671` Universal Lebesgue-Function Lower Bound**:
For EVERY `n ≥ 1`, EVERY pairwise distinct node set `nodes : Fin n → ℝ`, and EVERY `x : ℝ`,
`1 ≤ Λ_n(x)`. -/
theorem lebesgueFunction_ge_one {n : ℕ} (hn : 1 ≤ n) {nodes : Fin n → ℝ}
    (hinj : Function.Injective nodes) (x : ℝ) :
    1 ≤ lebesgueFunction nodes x := by
  unfold lebesgueFunction
  calc (1 : ℝ) = |∑ i : Fin n, lagrangeBasis nodes i x| := by
        rw [lagrangeBasis_sum_eq_one hn hinj x, abs_one]
    _ ≤ ∑ i : Fin n, |lagrangeBasis nodes i x| := Finset.abs_sum_le_sum_abs _ _

/-- At every interpolation node `nodes k`, the Lebesgue function attains its minimum `Λ_n(nodes k) = 1`. -/
theorem lebesgueFunction_at_node {n : ℕ} {nodes : Fin n → ℝ} (hinj : Function.Injective nodes)
    (k : Fin n) :
    lebesgueFunction nodes (nodes k) = 1 := by
  unfold lebesgueFunction
  have hterm : ∀ i : Fin n, |lagrangeBasis nodes i (nodes k)| = if k = i then 1 else 0 := by
    intro i
    rw [lagrangeBasis_delta hinj i k]
    split_ifs <;> norm_num
  simp [hterm]

/-- **Concrete Three-Node Overshoot Witness (`{-1, 0, 1}` at `x = 1/2`)**:
`Λ₃(1/2) = |-1/8| + |3/4| + |3/8| = 5/4 > 1`. -/
theorem lebesgueFunction_three_nodes_half :
    lebesgueFunction (![-1, 0, 1] : Fin 3 → ℝ) (1 / 2) = 5 / 4 := by
  unfold lebesgueFunction lagrangeBasis
  rw [Fin.sum_univ_three]
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [h0, h1, h2]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-! ## Axiom Verification -/

#print axioms metamath_sinh_conventional_lift
#print axioms sinh_gt_self_of_pos
#print axioms sinh_lt_mul_cosh_of_pos
#print axioms mul_cosh_le_vaaler_sinh_of_nonneg
#print axioms vaaler_hyperbolic_kernel_bounds
#print axioms hyperbolic_sinc_bounds
#print axioms fejer_squared_modulus_identity
#print axioms fejerKernel_nonneg
#print axioms fejerKernel_at_zero
#print axioms fejerKernel_even
#print axioms fejerKernel_periodic
#print axioms sum_trigPoly_eq_weyl
#print axioms beurling_selberg_majorant_minorant_sandwich
#print axioms beurling_selberg_discrepancy_bound
#print axioms discrete_roots_of_unity_trig_mean
#print axioms majorant_minorant_mean_gap_nonneg
#print axioms lagrangeBasis_delta
#print axioms lagrangeBasis_sum_eq_one
#print axioms lebesgueFunction_ge_one
#print axioms lebesgueFunction_at_node
#print axioms lebesgueFunction_three_nodes_half

end Wave15.Ppr27_BeurlingSelbergVaalerMajorants
