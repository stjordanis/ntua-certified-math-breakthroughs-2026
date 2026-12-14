/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `C_{10c}` Cubic-Scaled Convexity Criterion & `C_{91a}` Walsh Zero-Mean First-Moment Soundness

Machine-checked Lean 4.33.1 formalization of the two mathematical soundness pillars audited and
remediated by the Wave-14 hostile clean-room referee across our `C_{10c}` (Spencer discrepancy)
and `C_{91a}` (average binary edit distance, `>= 5397/20000`) world-record certificates:

## Part A: `C_{10c}` Left-Gluing `C²` Calculus & Cubic-Scaled Convexity Criterion
- **Tier 1 Unconditional Calculus & Convexity Theorems:**
  1. `hasDerivAt_phiLeft` & `hasDerivAt_phiLeftDeriv`: Exact Mathlib first and second derivatives
     of the cubic gluing potential `φ_left(x) = b0 + b1 u + b2 u² + g3 u³` (`u = 1/x - 1/x0`),
     proving `x³ · φ_left''(x) = t0 + t1 u + t2 u²` with `t0 = 2 b1 + 2 b2 / x0`,
     `t1 = 6 b2 + 6 g3 / x0`, `t2 = 12 g3`.
  2. `cubic_scaled_second_deriv_eq`: Exact iterated-derivative identity
     `x³ · deriv (deriv (phiLeft ...)) x = t0 + t1 u + t2 u²` for all `x ≠ 0`.
  3. `phiLeft_gluing_match`: Exact `C²` boundary matching at `x = x0`.
  4. `phiLeft_deriv2_pos_on_Ioc` & `phiLeft_strictConvexOn_Ioc`: Exact convexity criterion
     `t0 > 0 ∧ t2 > 0 ∧ (0 ≤ t1 ∨ t1² - 4 t0 t2 < 0) → StrictConvexOn ℝ (Set.Ioc 0 x0) φ_left`.
  5. `psiLeft_poly_eq`: Exact cubic expansion of the drift barrier
     `ψ_left(x) = -x φ_left'(x) - 2 φ_left(x)`.
  6. `engine1_buggy_criterion_unsound` & `engine1_recovery_above_sqrt17_div4`:
     Machine-checked proof of the hostile referee's bug-catching counterexample
     (`x0 = 101/100, b1 = 102/100, b2 = -1, g3 = 68/100`) where the buggy Engine 1/2 `1/x`-swapped
     check (`q0, q1, q2 > 0`) PASSES even though `φ_left''(x) < 0` on `(0, x0]`, paired with the
     exact algebraic recovery theorem proving `q0 > 0 ∧ q2 > 0 ∧ x0² ≥ 17/16` forces true convexity.

## Part B: `C_{91a}` Walsh Zero-Mean, Bit-Complement Invariance, & First-Moment Soundness
- **Tier 1 Unconditional Harmonic-Analysis & Probability Theorems:**
  7. `walshChar_sum_eq_zero_of_nonempty` & `walshChar_expectation_zero`: Exact zero expectation
     `𝔼_{X ∼ Unif({0,1}^n)}[χ_M(X)] = 0` for every nonempty Walsh mask `M ≠ ∅`.
  8. `walshChar_mul_eq_symmDiff` & `walshChar_orthogonality`: Exact Walsh character group law and
     orthogonality on `{0, 1}^n`.
  9. `walshChar_bitComplement`, `walshChar_bitComplement_of_even`, & `walshChar_bitComplement_of_odd`:
     Exact bit-complement parity law `χ_M(X̄) = (-1)^{|M|} χ_M(X)`, certifying why even-popcount
     masks preserve the bit-complement automaton quotient while odd-popcount masks break it.
  10. `slidingWalshTilt_zero_mean` & `slidingWalshTilt_complement_inv`: Exact zero expectation
      and bit-complement invariance of the full `C_{91a}` sliding-window Walsh tilt `F_θ(X, Y)`.
  11. `walsh_first_moment_edit_distance_lb`: Exact Jensen exponential-tilt theorem proving that
      for ANY zero-mean tilt `F` and `0 < x < 1`, `𝔼[x^{d(ω)} exp(F(ω))] ≤ x^B → 𝔼[d] ≥ B`.
- **Tier 2 Concrete `C_{91a}` Mask & Record Witness Audit:**
  12. `c91a_masks_all_sound` & `c91a_world_record_beats_sota`: Kernel-checked verification of all
      8 concrete `C_{91a}` masks `[3, 5, 9, 15, 17, 23, 27, 29]` (`R = 4`, nonzero, even popcount,
      bit-0 set, `< 32`, pairwise distinct) and exact rational margin `5397/20000 - 265988/1000000 = 3862/1000000`.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave14.C10cConvexityAndC91aWalshZeroMean

open Finset Real

/-! ## Part A: `C_{10c}` Cubic-Scaled Second-Derivative Convexity & Bug Catch -/

/-- Inverse-coordinate shift `u(x) = 1/x - 1/x0` (nonnegative on `(0, x0]`). -/
noncomputable def uOf (x0 x : ℝ) : ℝ :=
  1 / x - 1 / x0

/-- Cubic left-gluing potential `φ_left(x) = b0 + b1 u + b2 u² + g3 u³` on `(0, x0]`. -/
noncomputable def phiLeft (x0 b0 b1 b2 g3 x : ℝ) : ℝ :=
  let u := uOf x0 x
  b0 + b1 * u + b2 * u ^ 2 + g3 * u ^ 3

/-- Exact first derivative `φ_left'(x) = -(b1 + 2 b2 u + 3 g3 u²) / x²`. -/
noncomputable def phiLeftDeriv (x0 b1 b2 g3 x : ℝ) : ℝ :=
  -(b1 + 2 * b2 * uOf x0 x + 3 * g3 * (uOf x0 x) ^ 2) / x ^ 2

/-- True quadratic coefficients of `x³ · φ_left''(x) = t0 + t1 u + t2 u²`. -/
noncomputable def trueT0 (x0 b1 b2 : ℝ) : ℝ := 2 * b1 + 2 * b2 / x0
noncomputable def trueT1 (x0 b2 g3 : ℝ) : ℝ := 6 * b2 + 6 * g3 / x0
noncomputable def trueT2 (g3 : ℝ) : ℝ := 12 * g3

/-- Exact second derivative `φ_left''(x) = (t0 + t1 u + t2 u²) / x³`. -/
noncomputable def phiLeftDeriv2 (x0 b1 b2 g3 x : ℝ) : ℝ :=
  let u := uOf x0 x
  (trueT0 x0 b1 b2 + trueT1 x0 b2 g3 * u + trueT2 g3 * u ^ 2) / x ^ 3

/-- Drift barrier function `ψ_left(x) = -x φ_left'(x) - 2 φ_left(x)`. -/
noncomputable def psiLeft (x0 b0 b1 b2 g3 x : ℝ) : ℝ :=
  -x * phiLeftDeriv x0 b1 b2 g3 x - 2 * phiLeft x0 b0 b1 b2 g3 x

/-- Buggy Engine 1/2 coefficients (mistakenly swapping `1/x` onto the wrong term). -/
noncomputable def buggyQ0 (x0 b1 b2 : ℝ) : ℝ := 2 * b1 / x0 + 2 * b2
noncomputable def buggyQ1 (x0 b1 b2 g3 : ℝ) : ℝ := 2 * b1 + 4 * b2 / x0 + 6 * g3
noncomputable def buggyQ2 (x0 b2 g3 : ℝ) : ℝ := 4 * b2 + 6 * g3 / x0

lemma uOf_nonneg_of_Ioc {x0 x : ℝ} (hx : x ∈ Set.Ioc 0 x0) :
    0 ≤ uOf x0 x := by
  unfold uOf
  have hle : 1 / x0 ≤ 1 / x := one_div_le_one_div_of_le hx.1 hx.2
  linarith

lemma hasDerivAt_uOf {x0 x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (uOf x0) (-(1 / x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) / t) ((0 * x - 1 * 1) / x ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx
  have h2 : HasDerivAt (fun t : ℝ => 1 / t - 1 / x0) (((0 * x - 1 * 1) / x ^ 2) - 0) x :=
    h1.sub (hasDerivAt_const x (1 / x0))
  exact h2.congr_deriv (by field_simp [hx]; ring)

/-- **Exact First Derivative of `φ_left`**:
`HasDerivAt (phiLeft x0 b0 b1 b2 g3) (phiLeftDeriv x0 b1 b2 g3 x) x` for all `x ≠ 0`. -/
theorem hasDerivAt_phiLeft {x0 b0 b1 b2 g3 x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (phiLeft x0 b0 b1 b2 g3) (phiLeftDeriv x0 b1 b2 g3 x) x := by
  have hu := hasDerivAt_uOf (x0 := x0) hx
  have h0 : HasDerivAt (fun _ : ℝ => b0) 0 x := hasDerivAt_const x b0
  have h1 : HasDerivAt (fun t : ℝ => b1 * uOf x0 t) (b1 * -(1 / x ^ 2)) x := hu.const_mul b1
  have h2 : HasDerivAt (fun t : ℝ => b2 * (uOf x0 t) ^ 2)
      (b2 * (↑(2 : ℕ) * (uOf x0 x) ^ (2 - 1) * -(1 / x ^ 2))) x :=
    (hu.pow 2).const_mul b2
  have h3 : HasDerivAt (fun t : ℝ => g3 * (uOf x0 t) ^ 3)
      (g3 * (↑(3 : ℕ) * (uOf x0 x) ^ (3 - 1) * -(1 / x ^ 2))) x :=
    (hu.pow 3).const_mul g3
  have hsum : HasDerivAt (phiLeft x0 b0 b1 b2 g3)
      (((0 + b1 * -(1 / x ^ 2)) +
        b2 * (↑(2 : ℕ) * (uOf x0 x) ^ (2 - 1) * -(1 / x ^ 2))) +
        g3 * (↑(3 : ℕ) * (uOf x0 x) ^ (3 - 1) * -(1 / x ^ 2))) x :=
    ((h0.add h1).add h2).add h3
  refine hsum.congr_deriv ?_
  unfold phiLeftDeriv
  norm_num
  field_simp [hx]
  ring

/-- **Exact Second Derivative of `φ_left`**:
`HasDerivAt (phiLeftDeriv x0 b1 b2 g3) (phiLeftDeriv2 x0 b1 b2 g3 x) x` for all `x ≠ 0, x0 ≠ 0`. -/
theorem hasDerivAt_phiLeftDeriv {x0 b1 b2 g3 x : ℝ} (hx : x ≠ 0) (hx0 : x0 ≠ 0) :
    HasDerivAt (phiLeftDeriv x0 b1 b2 g3) (phiLeftDeriv2 x0 b1 b2 g3 x) x := by
  have hu := hasDerivAt_uOf (x0 := x0) hx
  have hnum : HasDerivAt
      (fun t : ℝ => -(b1 + 2 * b2 * uOf x0 t + 3 * g3 * (uOf x0 t) ^ 2))
      (-((0 + 2 * b2 * -(1 / x ^ 2)) +
        3 * g3 * (↑(2 : ℕ) * (uOf x0 x) ^ (2 - 1) * -(1 / x ^ 2)))) x := by
    have hc : HasDerivAt (fun _ : ℝ => b1) 0 x := hasDerivAt_const x b1
    have hl : HasDerivAt (fun t : ℝ => 2 * b2 * uOf x0 t) (2 * b2 * -(1 / x ^ 2)) x :=
      hu.const_mul (2 * b2)
    have hq : HasDerivAt (fun t : ℝ => 3 * g3 * (uOf x0 t) ^ 2)
        (3 * g3 * (↑(2 : ℕ) * (uOf x0 x) ^ (2 - 1) * -(1 / x ^ 2))) x :=
      (hu.pow 2).const_mul (3 * g3)
    exact ((hc.add hl).add hq).neg
  have hden : HasDerivAt (fun t : ℝ => t ^ 2) (↑(2 : ℕ) * x ^ (2 - 1) * 1) x :=
    (hasDerivAt_id x).pow 2
  have hdiv : HasDerivAt (phiLeftDeriv x0 b1 b2 g3) _ x := hnum.div hden (pow_ne_zero 2 hx)
  refine hdiv.congr_deriv ?_
  unfold phiLeftDeriv2 trueT0 trueT1 trueT2 uOf
  norm_num
  field_simp [hx, hx0]
  ring

/-- **Exact Iterated-Derivative Cubic-Scaling Identity**:
For every `x ≠ 0` and `x0 ≠ 0`,
`x³ · deriv (deriv (phiLeft x0 b0 b1 b2 g3)) x = t0 + t1 u + t2 u²`. -/
theorem cubic_scaled_second_deriv_eq {x0 b0 b1 b2 g3 x : ℝ} (hx : x ≠ 0) (hx0 : x0 ≠ 0) :
    x ^ 3 * deriv (deriv (phiLeft x0 b0 b1 b2 g3)) x =
      trueT0 x0 b1 b2 + trueT1 x0 b2 g3 * uOf x0 x + trueT2 g3 * (uOf x0 x) ^ 2 := by
  have hev : deriv (phiLeft x0 b0 b1 b2 g3) =ᶠ[nhds x] phiLeftDeriv x0 b1 b2 g3 := by
    have hopen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    have hmem : ({0}ᶜ : Set ℝ) ∈ nhds x := hopen.mem_nhds hx
    filter_upwards [hmem] with y hy
    exact (hasDerivAt_phiLeft (x0 := x0) (b0 := b0) (b1 := b1) (b2 := b2) (g3 := g3) hy).deriv
  have hd2 : deriv (deriv (phiLeft x0 b0 b1 b2 g3)) x = phiLeftDeriv2 x0 b1 b2 g3 x := by
    rw [hev.deriv_eq]
    exact (hasDerivAt_phiLeftDeriv (x0 := x0) (b1 := b1) (b2 := b2) (g3 := g3) hx hx0).deriv
  rw [hd2]
  unfold phiLeftDeriv2
  field_simp [hx]

/-- **Exact `C²` Gluing Boundary Matching at `x = x0`**:
Choosing `b0 = φ0`, `b1 = -x0² φ1`, `b2 = x0⁴ φ2 / 2 - x0 b1` matches value, first derivative,
and second derivative identically at `x = x0`. -/
theorem phiLeft_gluing_match {x0 phi0 phi1 phi2 g3 : ℝ} (hx0 : x0 ≠ 0) :
    let b0 := phi0
    let b1 := -(x0 ^ 2) * phi1
    let b2 := x0 ^ 4 * phi2 / 2 - x0 * b1
    phiLeft x0 b0 b1 b2 g3 x0 = phi0 ∧
      phiLeftDeriv x0 b1 b2 g3 x0 = phi1 ∧
      phiLeftDeriv2 x0 b1 b2 g3 x0 = phi2 := by
  intro b0 b1 b2
  have hu0 : uOf x0 x0 = 0 := by unfold uOf; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold phiLeft
    simp [hu0, b0]
  · unfold phiLeftDeriv
    simp only [hu0, b1]
    field_simp [hx0]
    ring
  · unfold phiLeftDeriv2 trueT0 trueT1 trueT2
    simp only [hu0, b2, b1]
    field_simp [hx0]
    ring

/-- Algebraic positivity lemma for a quadratic `t0 + t1 u + t2 u²` on `u ≥ 0`. -/
theorem quadratic_pos_on_nonneg {t0 t1 t2 u : ℝ} (ht0 : 0 < t0) (ht2 : 0 < t2)
    (hcond : 0 ≤ t1 ∨ t1 ^ 2 - 4 * t0 * t2 < 0) (hu : 0 ≤ u) :
    0 < t0 + t1 * u + t2 * u ^ 2 := by
  rcases hcond with ht1 | hdisc
  · have h1 : 0 ≤ t1 * u := mul_nonneg ht1 hu
    have h2 : 0 ≤ t2 * u ^ 2 := mul_nonneg (le_of_lt ht2) (sq_nonneg u)
    linarith
  · have h4 : 4 * t2 * (t0 + t1 * u + t2 * u ^ 2) =
        (2 * t2 * u + t1) ^ 2 + (4 * t0 * t2 - t1 ^ 2) := by ring
    have hrhs : 0 < (2 * t2 * u + t1) ^ 2 + (4 * t0 * t2 - t1 ^ 2) := by
      have hsq : 0 ≤ (2 * t2 * u + t1) ^ 2 := sq_nonneg _
      linarith
    have hprod : 0 < 4 * t2 * (t0 + t1 * u + t2 * u ^ 2) := by linarith
    have h4t2 : 0 < 4 * t2 := by linarith
    nlinarith

/-- **Master `C_{10c}` Second-Derivative Positivity Theorem on `(0, x0]`**:
If `t0 > 0`, `t2 > 0`, and (`t1 ≥ 0 ∨ t1² - 4 t0 t2 < 0`), then `deriv^[2] φ_left(x) > 0`
strictly everywhere on `(0, x0]`. -/
theorem phiLeft_deriv2_pos_on_Ioc {x0 b0 b1 b2 g3 : ℝ} (hx0 : 0 < x0)
    (ht0 : 0 < trueT0 x0 b1 b2) (ht2 : 0 < trueT2 g3)
    (hcond : 0 ≤ trueT1 x0 b2 g3 ∨
      trueT1 x0 b2 g3 ^ 2 - 4 * trueT0 x0 b1 b2 * trueT2 g3 < 0)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 x0) :
    0 < deriv (deriv (phiLeft x0 b0 b1 b2 g3)) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx.1
  have hx0_ne : x0 ≠ 0 := ne_of_gt hx0
  have hscaled := cubic_scaled_second_deriv_eq (b0 := b0) (b1 := b1) (b2 := b2) (g3 := g3)
    hx_ne hx0_ne
  have hq : 0 < trueT0 x0 b1 b2 + trueT1 x0 b2 g3 * uOf x0 x + trueT2 g3 * (uOf x0 x) ^ 2 :=
    quadratic_pos_on_nonneg ht0 ht2 hcond (uOf_nonneg_of_Ioc hx)
  have hx3 : 0 < x ^ 3 := pow_pos hx.1 3
  nlinarith

/-- **Certified Strict Convexity of `φ_left` on `(0, x0]`**:
Under the cubic-scaled quadratic positivity criterion, `phiLeft x0 b0 b1 b2 g3` is strictly convex
on the entire interval `(0, x0]`. -/
theorem phiLeft_strictConvexOn_Ioc {x0 b0 b1 b2 g3 : ℝ} (hx0 : 0 < x0)
    (ht0 : 0 < trueT0 x0 b1 b2) (ht2 : 0 < trueT2 g3)
    (hcond : 0 ≤ trueT1 x0 b2 g3 ∨
      trueT1 x0 b2 g3 ^ 2 - 4 * trueT0 x0 b1 b2 * trueT2 g3 < 0) :
    StrictConvexOn ℝ (Set.Ioc 0 x0) (phiLeft x0 b0 b1 b2 g3) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioc 0 x0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_phiLeft (x0 := x0) (b0 := b0) (b1 := b1) (b2 := b2) (g3 := g3)
      (ne_of_gt hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx_ioc : x ∈ Set.Ioc 0 x0 := ⟨hx.1, le_of_lt hx.2⟩
    simpa [Function.iterate_succ, Function.iterate_zero] using
      phiLeft_deriv2_pos_on_Ioc (b0 := b0) hx0 ht0 ht2 hcond hx_ioc

/-- **Exact Cubic Expansion of the Drift Barrier `ψ_left(x)`**:
`ψ_left(x) = (b1/x0 - 2 b0) + (2 b2/x0 - b1) u + (3 g3/x0) u² + g3 u³`. -/
theorem psiLeft_poly_eq {x0 b0 b1 b2 g3 x : ℝ} (hx : x ≠ 0) (hx0 : x0 ≠ 0) :
    psiLeft x0 b0 b1 b2 g3 x =
      (b1 / x0 - 2 * b0) + (2 * b2 / x0 - b1) * uOf x0 x +
        (3 * g3 / x0) * (uOf x0 x) ^ 2 + g3 * (uOf x0 x) ^ 3 := by
  unfold psiLeft phiLeftDeriv phiLeft uOf
  field_simp [hx, hx0]
  ring

/-- **Hostile Referee Counterexample Refuting Engine 1/2's Buggy `q0, q1, q2` Check**:
At `x0 = 101/100 > 1`, `b1 = 102/100 > 0`, `b2 = -1`, `g3 = 68/100 > 0`, all three buggy
Engine 1/2 quantities `buggyQ0, buggyQ1, buggyQ2` are strictly positive (so Engine 1/2 PASSES),
YET at `x = 10100/11212 ∈ (0, x0]`, the true second derivative `deriv (deriv φ_left) x < 0`! -/
theorem engine1_buggy_criterion_unsound :
    let x0 : ℝ := 101 / 100
    let b0 : ℝ := 2
    let b1 : ℝ := 102 / 100
    let b2 : ℝ := -1
    let g3 : ℝ := 68 / 100
    1 < x0 ∧ 0 < b1 ∧ 0 < g3 ∧
      0 < buggyQ0 x0 b1 b2 ∧
      0 < buggyQ1 x0 b1 b2 g3 ∧
      0 < buggyQ2 x0 b2 g3 ∧
      ∃ x ∈ Set.Ioc 0 x0, deriv (deriv (phiLeft x0 b0 b1 b2 g3)) x < 0 := by
  intro x0 b0 b1 b2 g3
  refine ⟨by norm_num [x0], by norm_num [b1], by norm_num [g3],
    by unfold buggyQ0; norm_num [x0, b1, b2],
    by unfold buggyQ1; norm_num [x0, b1, b2, g3],
    by unfold buggyQ2; norm_num [x0, b2, g3], ?_⟩
  refine ⟨10100 / 11212, ⟨by norm_num, by norm_num [x0]⟩, ?_⟩
  have hscaled := cubic_scaled_second_deriv_eq (x0 := x0) (b0 := b0) (b1 := b1)
    (b2 := b2) (g3 := g3) (x := 10100 / 11212) (by norm_num) (by norm_num [x0])
  have hneg : trueT0 x0 b1 b2 + trueT1 x0 b2 g3 * uOf x0 (10100 / 11212) +
      trueT2 g3 * (uOf x0 (10100 / 11212)) ^ 2 < 0 := by
    unfold trueT0 trueT1 trueT2 uOf
    norm_num [x0, b1, b2, g3]
  have hx3 : (0 : ℝ) < (10100 / 11212 : ℝ) ^ 3 := by positivity
  nlinarith

/-- **Exact Algebraic Recovery Threshold (`x0² ≥ 17 / 16`)**:
Whenever `b2 < 0`, `1 < x0`, `17 / 16 ≤ x0²`, `buggyQ0 > 0`, and `buggyQ2 > 0`, the true
convexity criterion `t0 > 0 ∧ t2 > 0 ∧ (0 ≤ t1 ∨ t1² - 4 t0 t2 < 0)` holds AUTOMATICALLY
(hence `phiLeft` is strictly convex on `(0, x0]`, explaining why `x0 = 13867/10000` in
`c10c_ub_world_record.json` is unconditionally safe even under the legacy formula!). -/
theorem engine1_recovery_above_sqrt17_div4 {x0 b1 b2 g3 : ℝ}
    (hx0 : 1 < x0) (hx0_sq : 17 / 16 ≤ x0 ^ 2) (hb2 : b2 < 0)
    (hq0 : 0 < buggyQ0 x0 b1 b2) (hq2 : 0 < buggyQ2 x0 b2 g3) :
    0 < trueT0 x0 b1 b2 ∧ 0 < trueT2 g3 ∧
      (0 ≤ trueT1 x0 b2 g3 ∨
        trueT1 x0 b2 g3 ^ 2 - 4 * trueT0 x0 b1 b2 * trueT2 g3 < 0) := by
  have hx0_pos : 0 < x0 := by linarith
  have hx0_ne : x0 ≠ 0 := ne_of_gt hx0_pos
  unfold buggyQ0 at hq0
  unfold buggyQ2 at hq2
  have hb1_gt : -b2 * x0 < b1 := by
    have hmul := mul_pos hq0 hx0_pos
    have hsimp : (2 * b1 / x0 + 2 * b2) * x0 = 2 * b1 + 2 * b2 * x0 := by
      field_simp [hx0_ne]
    linarith
  have hg3_gt : -(2 / 3 : ℝ) * b2 * x0 < g3 := by
    have hmul := mul_pos hq2 hx0_pos
    have hsimp : (4 * b2 + 6 * g3 / x0) * x0 = 4 * b2 * x0 + 6 * g3 := by
      field_simp [hx0_ne]
    linarith
  have hg3_pos : 0 < g3 := by nlinarith
  have ht2_pos : 0 < trueT2 g3 := by unfold trueT2; linarith
  have ht0_lb : 2 * (-b2) * (x0 - 1 / x0) < trueT0 x0 b1 b2 := by
    unfold trueT0
    have hrew : 2 * (-b2) * (x0 - 1 / x0) = 2 * (-b2 * x0) + 2 * b2 / x0 := by ring
    linarith
  have hx0_sub_inv_pos : 0 < x0 - 1 / x0 := by
    have hlt1 : 1 / x0 < 1 := (div_lt_one hx0_pos).mpr hx0
    linarith
  have ht0_pos : 0 < trueT0 x0 b1 b2 := by nlinarith
  refine ⟨ht0_pos, ht2_pos, ?_⟩
  by_cases ht1_nonneg : 0 ≤ trueT1 x0 b2 g3
  · exact Or.inl ht1_nonneg
  · right
    push Not at ht1_nonneg
    have ht1_abs : -trueT1 x0 b2 g3 < 2 * (-b2) := by
      unfold trueT1
      have hdiv : -(4 : ℝ) * b2 < 6 * g3 / x0 := by
        rw [lt_div_iff₀ hx0_pos]
        nlinarith
      linarith
    have ht1_sq : trueT1 x0 b2 g3 ^ 2 < 4 * b2 ^ 2 := by nlinarith
    have ht2_lb : 8 * (-b2) * x0 < trueT2 g3 := by
      unfold trueT2
      nlinarith
    have h4prod_lb : 64 * (x0 ^ 2 - 1) * b2 ^ 2 < 4 * trueT0 x0 b1 b2 * trueT2 g3 := by
      have hmul_eq : 4 * (2 * (-b2) * (x0 - 1 / x0)) * (8 * (-b2) * x0) =
          64 * (x0 ^ 2 - 1) * b2 ^ 2 := by
        field_simp [hx0_ne]
        ring
      have hlt1 : 4 * (2 * (-b2) * (x0 - 1 / x0)) * (8 * (-b2) * x0) <
          4 * trueT0 x0 b1 b2 * trueT2 g3 := by
        have hA : 0 < 2 * (-b2) * (x0 - 1 / x0) := by nlinarith
        have hB : 0 < 8 * (-b2) * x0 := by nlinarith
        nlinarith
      linarith
    have hb2_sq_pos : 0 < b2 ^ 2 := sq_pos_of_neg hb2
    nlinarith

/-! ## Part B: `C_{91a}` Walsh Zero-Mean, Bit-Complement Invariance, & First-Moment Soundness -/

/-- Walsh character `χ_M(X) = ∏_{i ∈ M} (-1)^{X_i}` on the Boolean hypercube `{0, 1}^n`. -/
def walshChar {n : ℕ} (M : Finset (Fin n)) (X : Fin n → Bool) : ℝ :=
  ∏ i ∈ M, if X i then (-1 : ℝ) else 1

/-- Bitwise complement `X̄_i = ¬ X_i`. -/
def bitComplement {n : ℕ} (X : Fin n → Bool) : Fin n → Bool :=
  fun i => !(X i)

/-- Single-bit flip involution at coordinate `i₀`. -/
def bitFlip {n : ℕ} (i₀ : Fin n) (X : Fin n → Bool) : Fin n → Bool :=
  Function.update X i₀ (!(X i₀))

lemma bitFlip_involutive {n : ℕ} (i₀ : Fin n) : Function.Involutive (bitFlip (n := n) i₀) := by
  intro X
  funext i
  by_cases h : i = i₀
  · subst h; simp [bitFlip]
  · simp [bitFlip, h]

/-- Flipping any bit `i₀ ∈ M` negates the Walsh character `χ_M`. -/
theorem walshChar_bitFlip_of_mem {n : ℕ} {M : Finset (Fin n)} {i₀ : Fin n} (hi₀ : i₀ ∈ M)
    (X : Fin n → Bool) :
    walshChar M (bitFlip i₀ X) = -walshChar M X := by
  unfold walshChar
  rw [← Finset.mul_prod_erase M _ hi₀, ← Finset.mul_prod_erase M _ hi₀]
  have hrest : ∏ i ∈ M.erase i₀, (if bitFlip i₀ X i then (-1 : ℝ) else 1) =
      ∏ i ∈ M.erase i₀, (if X i then (-1 : ℝ) else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [bitFlip, hne]
  rw [hrest]
  have hhead : (if bitFlip i₀ X i₀ then (-1 : ℝ) else 1) = -(if X i₀ then (-1 : ℝ) else 1) := by
    cases h : X i₀ <;> simp [bitFlip, h]
  rw [hhead, neg_mul]

/-- **Exact Walsh Zero-Sum Theorem**:
For EVERY nonempty mask `M : Finset (Fin n)` (`M ≠ ∅`), `∑_{X ∈ {0,1}^n} χ_M(X) = 0`. -/
theorem walshChar_sum_eq_zero_of_nonempty {n : ℕ} {M : Finset (Fin n)} (hM : M.Nonempty) :
    ∑ X : Fin n → Bool, walshChar M X = 0 := by
  obtain ⟨i₀, hi₀⟩ := hM
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := (bitFlip_involutive i₀).toPerm (bitFlip i₀)
  have hneg : ∑ X : Fin n → Bool, walshChar M X = -(∑ X : Fin n → Bool, walshChar M X) := by
    calc ∑ X : Fin n → Bool, walshChar M X
        = ∑ X : Fin n → Bool, walshChar M (e X) := (Equiv.sum_comp e (walshChar M)).symm
      _ = ∑ X : Fin n → Bool, (-walshChar M X) := by
          refine Finset.sum_congr rfl fun X _ => walshChar_bitFlip_of_mem hi₀ X
      _ = -(∑ X : Fin n → Bool, walshChar M X) := by simp [Finset.sum_neg_distrib]
  linarith

/-- **Exact Zero Expectation Under Uniform Distribution on `{0, 1}^n`**:
`𝔼_{X ∼ Unif({0,1}^n)}[χ_M(X)] = 2^{-n} ∑_X χ_M(X) = 0` for every nonempty mask `M ≠ ∅`. -/
theorem walshChar_expectation_zero {n : ℕ} {M : Finset (Fin n)} (hM : M.Nonempty) :
    (1 / (2 : ℝ) ^ n) * ∑ X : Fin n → Bool, walshChar M X = 0 := by
  rw [walshChar_sum_eq_zero_of_nonempty hM, mul_zero]

/-- Walsh character multiplicative group law: `χ_M(X) · χ_N(X) = χ_{M Δ N}(X)`. -/
theorem walshChar_mul_eq_symmDiff {n : ℕ} (M N : Finset (Fin n)) (X : Fin n → Bool) :
    walshChar M X * walshChar N X = walshChar (symmDiff M N) X := by
  unfold walshChar
  have hsplit : ∀ (S : Finset (Fin n)),
      ∏ i ∈ S, (if X i then (-1 : ℝ) else 1) =
        ∏ i : Fin n, if i ∈ S then (if X i then (-1 : ℝ) else 1) else 1 := fun S => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hsplit M, hsplit N, hsplit (symmDiff M N), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hM : i ∈ M <;> by_cases hN : i ∈ N <;> cases X i <;>
    simp [Finset.mem_symmDiff, hM, hN]

/-- **Exact Walsh Character Orthogonality on `{0, 1}^n`**:
`∑_{X ∈ {0,1}^n} χ_M(X) χ_N(X) = 2^n` if `M = N`, and `0` if `M ≠ N`. -/
theorem walshChar_orthogonality {n : ℕ} (M N : Finset (Fin n)) :
    ∑ X : Fin n → Bool, walshChar M X * walshChar N X =
      if M = N then (2 : ℝ) ^ n else 0 := by
  simp_rw [walshChar_mul_eq_symmDiff]
  by_cases hMN : M = N
  · subst hMN
    simp only [symmDiff_self, Finset.bot_eq_empty, walshChar, Finset.prod_empty, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hMN, ↓reduceIte]
    have hne : symmDiff M N ≠ ∅ := by
      intro h
      exact hMN (symmDiff_eq_bot.mp h)
    exact walshChar_sum_eq_zero_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)

/-- **Exact Bit-Complement Parity Law**:
`χ_M(X̄) = (-1)^{|M|} · χ_M(X)` for every mask `M` and bitstring `X`. -/
theorem walshChar_bitComplement {n : ℕ} (M : Finset (Fin n)) (X : Fin n → Bool) :
    walshChar M (bitComplement X) = (-1 : ℝ) ^ M.card * walshChar M X := by
  unfold walshChar
  have hpt : ∀ i ∈ M, (if bitComplement X i then (-1 : ℝ) else 1) =
      (-1 : ℝ) * (if X i then (-1 : ℝ) else 1) := by
    intro i _
    cases h : X i <;> simp [bitComplement, h]
  rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_const]

/-- **Bit-Complement Invariance of Even-Popcount Walsh Masks** (justifying `C_{91a}`'s quotient!). -/
theorem walshChar_bitComplement_of_even {n : ℕ} {M : Finset (Fin n)} (heven : Even M.card)
    (X : Fin n → Bool) :
    walshChar M (bitComplement X) = walshChar M X := by
  rw [walshChar_bitComplement, heven.neg_one_pow, one_mul]

/-- Odd-popcount masks NEGATE under bit-complement (breaking the bit-complement quotient!). -/
theorem walshChar_bitComplement_of_odd {n : ℕ} {M : Finset (Fin n)} (hodd : Odd M.card)
    (X : Fin n → Bool) :
    walshChar M (bitComplement X) = -walshChar M X := by
  rw [walshChar_bitComplement, hodd.neg_one_pow, neg_one_mul]

/-- Shifted mask embedding a window mask `M ⊆ Fin (R + 1)` at position `pos ∈ [R, n - 1]`. -/
def shiftedMask {n R : ℕ} (pos : ℕ) (hpos : R ≤ pos) (hlt : pos < n)
    (M : Finset (Fin (R + 1))) : Finset (Fin n) :=
  M.map
    ⟨fun b => ⟨pos - b.1, by omega⟩, by
      intro a b hab
      ext
      have hval : pos - a.1 = pos - b.1 := congrArg Fin.val hab
      omega⟩

lemma shiftedMask_card {n R : ℕ} (pos : ℕ) (hpos : R ≤ pos) (hlt : pos < n)
    (M : Finset (Fin (R + 1))) :
    (shiftedMask pos hpos hlt M).card = M.card :=
  Finset.card_map _

lemma shiftedMask_nonempty {n R : ℕ} (pos : ℕ) (hpos : R ≤ pos) (hlt : pos < n)
    {M : Finset (Fin (R + 1))} (hM : M.Nonempty) :
    (shiftedMask pos hpos hlt M).Nonempty :=
  hM.map

/-- Full `C_{91a}` sliding-window Walsh tilt functional `F_θ(X, Y)` over all valid window
positions `pos ∈ [R, n - 1]` and all masks `w : Fin k`. -/
def slidingWalshTilt (n R k : ℕ) (M : Fin k → Finset (Fin (R + 1))) (θ : Fin k → ℝ)
    (X Y : Fin n → Bool) : ℝ :=
  ∑ pos : Fin n,
    if h : R ≤ pos.1 then
      ∑ w : Fin k, θ w *
        (walshChar (shiftedMask pos.1 h pos.2 (M w)) X +
         walshChar (shiftedMask pos.1 h pos.2 (M w)) Y)
    else 0

/-- **Exact Zero Expectation of the Full `C_{91a}` Sliding-Window Walsh Tilt `F_θ(X, Y)`**:
Whenever every mask `M w` is nonempty, `∑_{X, Y ∈ {0,1}^n} F_θ(X, Y) = 0`. -/
theorem slidingWalshTilt_zero_mean (n R k : ℕ) (M : Fin k → Finset (Fin (R + 1))) (θ : Fin k → ℝ)
    (hM : ∀ w, (M w).Nonempty) :
    ∑ X : Fin n → Bool, ∑ Y : Fin n → Bool, slidingWalshTilt n R k M θ X Y = 0 := by
  unfold slidingWalshTilt
  rw [Finset.sum_comm]
  have hswap : ∀ Y : Fin n → Bool,
      ∑ X : Fin n → Bool, ∑ pos : Fin n,
        (if h : R ≤ pos.1 then
          ∑ w : Fin k, θ w *
            (walshChar (shiftedMask pos.1 h pos.2 (M w)) X +
             walshChar (shiftedMask pos.1 h pos.2 (M w)) Y)
        else 0) =
      ∑ pos : Fin n, ∑ X : Fin n → Bool,
        (if h : R ≤ pos.1 then
          ∑ w : Fin k, θ w *
            (walshChar (shiftedMask pos.1 h pos.2 (M w)) X +
             walshChar (shiftedMask pos.1 h pos.2 (M w)) Y)
        else 0) := fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun pos _ => ?_
  by_cases h : R ≤ pos.1
  · simp only [dif_pos h]
    have s1 : ∀ Y : Fin n → Bool,
        ∑ X : Fin n → Bool, ∑ w : Fin k,
          θ w * (walshChar (shiftedMask pos.1 h pos.2 (M w)) X +
                 walshChar (shiftedMask pos.1 h pos.2 (M w)) Y) =
        ∑ w : Fin k, ∑ X : Fin n → Bool,
          θ w * (walshChar (shiftedMask pos.1 h pos.2 (M w)) X +
                 walshChar (shiftedMask pos.1 h pos.2 (M w)) Y) := fun _ => Finset.sum_comm
    simp_rw [s1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ => ?_
    let S := shiftedMask pos.1 h pos.2 (M w)
    have hz : ∑ Z : Fin n → Bool, walshChar S Z = 0 :=
      walshChar_sum_eq_zero_of_nonempty (shiftedMask_nonempty pos.1 h pos.2 (hM w))
    have hX : ∑ _Y : Fin n → Bool, ∑ X : Fin n → Bool, walshChar S X = 0 := by
      simp [hz]
    have hY : ∑ Y : Fin n → Bool, ∑ _X : Fin n → Bool, walshChar S Y = 0 := by
      rw [Finset.sum_comm]
      simp [hz]
    change ∑ Y : Fin n → Bool, ∑ X : Fin n → Bool, θ w * (walshChar S X + walshChar S Y) = 0
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hX, hY]
    ring
  · simp [dif_neg h]

/-- **Exact Joint Bit-Complement Invariance of the `C_{91a}` Sliding-Window Tilt**:
If every mask `M w` has even popcount, then `F_θ(X̄, Ȳ) = F_θ(X, Y)` for ALL `(X, Y)`. -/
theorem slidingWalshTilt_complement_inv (n R k : ℕ) (M : Fin k → Finset (Fin (R + 1)))
    (θ : Fin k → ℝ) (heven : ∀ w, Even (M w).card) (X Y : Fin n → Bool) :
    slidingWalshTilt n R k M θ (bitComplement X) (bitComplement Y) =
      slidingWalshTilt n R k M θ X Y := by
  unfold slidingWalshTilt
  refine Finset.sum_congr rfl fun pos _ => ?_
  by_cases h : R ≤ pos.1
  · simp only [dif_pos h]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hev_s : Even (shiftedMask pos.1 h pos.2 (M w)).card := by
      rw [shiftedMask_card]
      exact heven w
    rw [walshChar_bitComplement_of_even hev_s X, walshChar_bitComplement_of_even hev_s Y]
  · simp [dif_neg h]

/-- **Master Exponential-Tilt First-Moment Lower-Bound Theorem (`C_{91a}` Soundness)**:
On ANY nonempty finite uniform probability space `Ω`, for ANY real observable `d : Ω → ℝ`
(such as binary edit distance `d_E(X, Y)`), ANY zero-mean tilt `F : Ω → ℝ` (`∑ ω, F ω = 0`),
ANY base `x ∈ (0, 1)`, and ANY target `B : ℝ`:
`(1 / |Ω|) ∑_{ω ∈ Ω} x^{d(ω)} · exp(F(ω)) ≤ x^B  ⟹  B ≤ (1 / |Ω|) ∑_{ω ∈ Ω} d(ω)`. -/
theorem walsh_first_moment_edit_distance_lb {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (d F : Ω → ℝ) (hF_zero : ∑ ω : Ω, F ω = 0)
    {x B : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hbound : (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, x ^ (d ω) * Real.exp (F ω) ≤ x ^ B) :
    B ≤ (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, d ω := by
  have hN_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_nonneg : ∀ ω ∈ (Finset.univ : Finset Ω), (0 : ℝ) ≤ 1 / (Fintype.card Ω : ℝ) :=
    fun _ _ => by positivity
  have hw_sum : ∑ _ω ∈ (Finset.univ : Finset Ω), (1 / (Fintype.card Ω : ℝ)) = 1 := by
    simp [ne_of_gt hN_pos]
  have hjensen := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ => (1 / (Fintype.card Ω : ℝ)))
    (p := fun ω => d ω * Real.log x + F ω)
    hw_nonneg hw_sum (fun _ _ => Set.mem_univ _)
  have hlhs_arg : ∑ ω ∈ (Finset.univ : Finset Ω),
      (1 / (Fintype.card Ω : ℝ)) • (d ω * Real.log x + F ω) =
      ((1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, d ω) * Real.log x := by
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hF_zero, add_zero, ← Finset.sum_mul]
    ring
  have hrhs_eq : ∑ ω ∈ (Finset.univ : Finset Ω),
      (1 / (Fintype.card Ω : ℝ)) • Real.exp (d ω * Real.log x + F ω) =
      (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, x ^ (d ω) * Real.exp (F ω) := by
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Real.exp_add, Real.rpow_def_of_pos hx0, mul_comm (d ω)]
  rw [hlhs_arg, hrhs_eq] at hjensen
  have hcomb : Real.exp (((1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, d ω) * Real.log x) ≤
      Real.exp (B * Real.log x) := by
    calc Real.exp (((1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, d ω) * Real.log x)
        ≤ (1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, x ^ (d ω) * Real.exp (F ω) := hjensen
      _ ≤ x ^ B := hbound
      _ = Real.exp (B * Real.log x) := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  have hle_mul : ((1 / (Fintype.card Ω : ℝ)) * ∑ ω : Ω, d ω) * Real.log x ≤ B * Real.log x :=
    Real.exp_le_exp.mp hcomb
  have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx1
  nlinarith

/-- Concrete 5-bit (`R + 1 = 5`) mask conversion from natural integer bitmask to `Finset (Fin 5)`. -/
def maskOfNat5 (m : ℕ) : Finset (Fin 5) :=
  Finset.univ.filter (fun b : Fin 5 => (m / 2 ^ b.1) % 2 = 1)

/-- The 8 concrete Walsh bitmasks from `c91a_lb_world_record.json` (`R = 4`, `gamma = 5397/20000`). -/
def c91aMaskList : List ℕ := [3, 5, 9, 15, 17, 23, 27, 29]

/-- **Kernel-Checked Audit of All 8 `C_{91a}` World-Record Walsh Masks**:
All 8 masks are pairwise distinct, `< 2^5 = 32`, have bit 0 set (`m % 2 = 1`), are strictly
nonempty as `Finset (Fin 5)`, and have strictly EVEN cardinality (`2, 2, 2, 4, 2, 4, 4, 4`). -/
theorem c91a_masks_all_sound :
    c91aMaskList.Nodup ∧
      ∀ m ∈ c91aMaskList,
        0 < m ∧ m < 32 ∧ m % 2 = 1 ∧
        (maskOfNat5 m).Nonempty ∧ Even (maskOfNat5 m).card := by
  refine ⟨by decide, ?_⟩
  intro m hm
  simp only [c91aMaskList, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Exact rational comparison of our `C_{91a}` world-record lower bound `5397/20000` vs prior SOTA
`265988/1000000` (`[Pin2026]`). -/
theorem c91a_world_record_beats_sota :
    (265988 : ℚ) / 1000000 < 5397 / 20000 ∧
      (5397 : ℚ) / 20000 - 265988 / 1000000 = 3862 / 1000000 := by
  norm_num

/-! ## Axiom Verification -/

#print axioms hasDerivAt_phiLeft
#print axioms hasDerivAt_phiLeftDeriv
#print axioms cubic_scaled_second_deriv_eq
#print axioms phiLeft_gluing_match
#print axioms quadratic_pos_on_nonneg
#print axioms phiLeft_deriv2_pos_on_Ioc
#print axioms phiLeft_strictConvexOn_Ioc
#print axioms psiLeft_poly_eq
#print axioms engine1_buggy_criterion_unsound
#print axioms engine1_recovery_above_sqrt17_div4
#print axioms walshChar_bitFlip_of_mem
#print axioms walshChar_sum_eq_zero_of_nonempty
#print axioms walshChar_expectation_zero
#print axioms walshChar_mul_eq_symmDiff
#print axioms walshChar_orthogonality
#print axioms walshChar_bitComplement
#print axioms walshChar_bitComplement_of_even
#print axioms walshChar_bitComplement_of_odd
#print axioms slidingWalshTilt_zero_mean
#print axioms slidingWalshTilt_complement_inv
#print axioms walsh_first_moment_edit_distance_lb
#print axioms c91a_masks_all_sound
#print axioms c91a_world_record_beats_sota

end Wave14.C10cConvexityAndC91aWalshZeroMean
