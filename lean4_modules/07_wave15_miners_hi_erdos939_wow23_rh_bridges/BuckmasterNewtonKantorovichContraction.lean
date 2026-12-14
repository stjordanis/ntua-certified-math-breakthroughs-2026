/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buckmaster–Kantorovich Radii-Polynomial Banach Contraction Certificates

Machine-checked Lean 4.33.1 formalization of the rigorous **Banach Fixed-Point / Radii-Polynomial
Newton–Kantorovich Contraction Certificate** powering Tristan Buckmaster's `arXiv:2611.07395`
certified PINN-to-Lean water-wave proofs AND `JordanSolver v65` `CleanRoomConicHighPrec`
high-precision conic-KKT root certification.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional General Banach-Space Contraction & Newton–Kantorovich Theorems):**
  1. `ball_contraction_mapsTo`, `ball_contraction_contractingWith`,
     `ball_contraction_existsUnique_fixedPoint`, `ball_contraction_iterate_bounds`:
     Complete Banach fixed-point existence, uniqueness, a priori error bound `‖x* - x₀‖ ≤ Y₀ / (1 - K)`,
     and geometric convergence `‖T^[n] x₀ - x*‖ ≤ Y₀ · K^n / (1 - K)` on `Metric.closedBall x₀ r`
     via Mathlib's `ContractingWith`.
  2. `radii_poly_linear_certificate` & `radii_poly_quadratic_certificate`:
     Linear (`Y₀ + (Z₀ - 1) r + Z₁ r² ≤ 0`, `Z₀ + Z₁ r < 1`) and sharp quadratic
     (`Y₀ + (Z₀ - 1) r + (1/2) Z₂ r² ≤ 0`, `Z₀ + Z₁ r < 1`) radii-polynomial contraction theorems.
  3. `c1_radial_quadratic_bound`, `c1_uniform_lipschitz_on_ball`, &
     `c1_newton_kantorovich_certificate`:
     Full Fréchet-differentiable (`HasFDerivAt`) Banach-space Newton–Kantorovich theorem deriving
     BOTH the sharp radial quadratic bound `‖T x - T x₀‖ ≤ Z₀ ‖x - x₀‖ + (1/2) Z₂ ‖x - x₀‖²`
     (via `image_norm_le_of_norm_deriv_right_le_deriv_boundary` along the segment `[x₀, x]`) AND
     the uniform contraction bound `Z₀ + Z₂ r < 1` directly from `‖DT(y)‖ ≤ Z₀ + Z₂ ‖y - x₀‖`.
  4. `kantorovich_discriminant_radius_cert` & `kantorovich_discriminant_interval_cert`:
     Exact Kantorovich discriminant theorem: whenever `2 Y₀ Z₂ < (1 - Z₀)²` (`Z₀ < 1`, `Z₂ > 0`),
     the minimal Kantorovich radius `r_- = ((1 - Z₀) - √((1 - Z₀)² - 2 Y₀ Z₂)) / Z₂` (and every
     `r ∈ [r_-, (1 - Z₀) / Z₂)`) simultaneously satisfies BOTH `Y₀ + (Z₀ - 1) r + (1/2) Z₂ r² ≤ 0`
     AND `Z₀ + Z₂ r < 1`.
  5. `newton_fixedPoint_iff_root`, `c1_newton_root_certificate`, & `certified_fixedPoint_stability`:
     Exact equivalence `T x = x ↔ F x = 0` for `T x = x - A (F x)` with injective `A`,
     full exact-root existence & uniqueness certificate, and uniform operator-perturbation stability
     `‖x₁* - x₂*‖ ≤ ε / (1 - K)` (certifying PINN / floating-point approximation error).
- **Tier 2 (Certified Nonlinear Algebraic Root Instantiations):**
  `certified_sqrt2_newton_kantorovich` and `certified_plastic_constant_newton_kantorovich`:
  Kernel-checked `C¹` quadratic Newton–Kantorovich certifications of exact unique roots of
  `x² - 2 = 0` near `1414 / 1000` and `x³ - x - 1 = 0` near `13247 / 10000`.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave15.BuckmasterNewtonKantorovichContraction

open Filter Function Metric Set Topology

/-! ## Section 1: Radii Polynomials & Master Closed-Ball `ContractingWith` Certificate -/

/-- Linear radii polynomial `p₁(r) = Y₀ + (Z₀ - 1) r + Z₁ r²`. -/
def linearRadiiPoly (Y₀ Z₀ Z₁ r : ℝ) : ℝ :=
  Y₀ + (Z₀ - 1) * r + Z₁ * r ^ 2

/-- Sharp quadratic Newton–Kantorovich radii polynomial `p₂(r) = Y₀ + (Z₀ - 1) r + (1/2) Z₂ r²`. -/
noncomputable def quadRadiiPoly (Y₀ Z₀ Z₂ r : ℝ) : ℝ :=
  Y₀ + (Z₀ - 1) * r + (1 / 2) * Z₂ * r ^ 2

section BanachBallCertificate

variable {E : Type*} [NormedAddCommGroup E]

/-- Self-mapping of `Metric.closedBall x₀ r` from defect bound `‖T x₀ - x₀‖ ≤ Y₀` and
radial increment bound `‖T x - T x₀‖ ≤ r - Y₀`. -/
theorem ball_contraction_mapsTo {T : E → E} {x₀ : E} {r Y₀ : ℝ}
    (hY₀ : ‖T x₀ - x₀‖ ≤ Y₀)
    (hSelf : ∀ x ∈ closedBall x₀ r, ‖T x - T x₀‖ ≤ r - Y₀) :
    MapsTo T (closedBall x₀ r) (closedBall x₀ r) := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  calc ‖T x - x₀‖
      = ‖(T x - T x₀) + (T x₀ - x₀)‖ := by abel_nf
    _ ≤ ‖T x - T x₀‖ + ‖T x₀ - x₀‖ := norm_add_le _ _
    _ ≤ (r - Y₀) + Y₀ := add_le_add (hSelf x hx) hY₀
    _ = r := sub_add_cancel r Y₀

/-- Restriction of `T` to `Metric.closedBall x₀ r` is `ContractingWith (⟨K, hK0⟩ : NNReal)`. -/
theorem ball_contraction_contractingWith {T : E → E} {x₀ : E} {r K : ℝ}
    (hMaps : MapsTo T (closedBall x₀ r) (closedBall x₀ r))
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hLip : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖T x - T y‖ ≤ K * ‖x - y‖) :
    ContractingWith (⟨K, hK0⟩ : NNReal) (hMaps.restrict T (closedBall x₀ r) (closedBall x₀ r)) := by
  refine ⟨by exact_mod_cast hK1, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist (T x.1) (T y.1) ≤ K * dist x.1 y.1
  rw [dist_eq_norm, dist_eq_norm]
  exact hLip x.1 x.2 y.1 y.2

/-- **Uniform Operator Perturbation Stability Certificate**:
If `T₁` is `K`-contracting on `closedBall x₀ r` (`K < 1`), `x₁*, x₂* ∈ closedBall x₀ r` are fixed
points of `T₁` and `T₂` respectively, and `‖T₁ x₂* - T₂ x₂*‖ ≤ ε`, then
`‖x₁* - x₂*‖ ≤ ε / (1 - K)`. -/
theorem certified_fixedPoint_stability {T₁ T₂ : E → E} {x₀ x₁ x₂ : E} {r K ε : ℝ}
    (hK1 : K < 1)
    (hx₁ : x₁ ∈ closedBall x₀ r) (hx₂ : x₂ ∈ closedBall x₀ r)
    (hfix₁ : T₁ x₁ = x₁) (hfix₂ : T₂ x₂ = x₂)
    (hLip : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖T₁ x - T₁ y‖ ≤ K * ‖x - y‖)
    (hPert : ‖T₁ x₂ - T₂ x₂‖ ≤ ε) :
    ‖x₁ - x₂‖ ≤ ε / (1 - K) := by
  have h1K_pos : 0 < 1 - K := sub_pos.mpr hK1
  have htri : ‖x₁ - x₂‖ ≤ K * ‖x₁ - x₂‖ + ε := by
    calc ‖x₁ - x₂‖
        = ‖(T₁ x₁ - T₁ x₂) + (T₁ x₂ - T₂ x₂)‖ := by rw [hfix₁, hfix₂]; abel_nf
      _ ≤ ‖T₁ x₁ - T₁ x₂‖ + ‖T₁ x₂ - T₂ x₂‖ := norm_add_le _ _
      _ ≤ K * ‖x₁ - x₂‖ + ε := add_le_add (hLip x₁ hx₁ x₂ hx₂) hPert
  rw [le_div_iff₀ h1K_pos]
  linarith

section CompleteBall

variable [CompleteSpace E]

/-- **Master Closed-Ball Banach Contraction Certificate (Existence, Uniqueness, & Iterate Bounds)**:
Given a self-map `T` on `closedBall x₀ r` (`0 ≤ r`) with defect `‖T x₀ - x₀‖ ≤ Y₀`, radial
self-mapping margin `‖T x - T x₀‖ ≤ r - Y₀`, and Lipschitz contraction `K ∈ [0, 1)` on the ball,
there exists a UNIQUE fixed point `xStar ∈ closedBall x₀ r`, toward which `T^[n] x₀` converges
geometrically with explicit a priori error bounds. -/
theorem ball_contraction_certificate {T : E → E} {x₀ : E} {r Y₀ K : ℝ}
    (hr : 0 ≤ r) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hY₀ : ‖T x₀ - x₀‖ ≤ Y₀)
    (hSelf : ∀ x ∈ closedBall x₀ r, ‖T x - T x₀‖ ≤ r - Y₀)
    (hLip : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖T x - T y‖ ≤ K * ‖x - y‖) :
    ∃ xStar ∈ closedBall x₀ r,
      T xStar = xStar ∧
      (∀ y ∈ closedBall x₀ r, T y = y → y = xStar) ∧
      ‖xStar - x₀‖ ≤ Y₀ / (1 - K) ∧
      Tendsto (fun n => T^[n] x₀) atTop (𝓝 xStar) ∧
      (∀ n : ℕ, ‖T^[n] x₀ - xStar‖ ≤ Y₀ * K ^ n / (1 - K)) := by
  have hMaps : MapsTo T (closedBall x₀ r) (closedBall x₀ r) :=
    ball_contraction_mapsTo hY₀ hSelf
  have hContr : ContractingWith (⟨K, hK0⟩ : NNReal)
      (hMaps.restrict T (closedBall x₀ r) (closedBall x₀ r)) :=
    ball_contraction_contractingWith hMaps hK0 hK1 hLip
  have hComp : IsComplete (closedBall x₀ r) := isClosed_closedBall.isComplete
  have : CompleteSpace (closedBall x₀ r) := hComp.completeSpace_coe
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr
  have : Nonempty (closedBall x₀ r) := ⟨⟨x₀, hx₀⟩⟩
  set xSub : closedBall x₀ r := hContr.fixedPoint _
  have hxFix : T xSub.1 = xSub.1 := Subtype.ext_iff.mp hContr.fixedPoint_isFixedPt
  have h1K_pos : 0 < 1 - K := sub_pos.mpr hK1
  have hUniq : ∀ y ∈ closedBall x₀ r, T y = y → y = xSub.1 := by
    intro y hy hTy
    have hyFix : IsFixedPt (hMaps.restrict T (closedBall x₀ r) (closedBall x₀ r)) ⟨y, hy⟩ :=
      Subtype.ext hTy
    exact Subtype.ext_iff.mp (hContr.fixedPoint_unique hyFix)
  have hApriori0 : ‖xSub.1 - x₀‖ ≤ Y₀ / (1 - K) := by
    have hdist := hContr.dist_fixedPoint_le ⟨x₀, hx₀⟩
    change dist x₀ xSub.1 ≤ dist x₀ (T x₀) / (1 - K) at hdist
    rw [dist_comm, dist_eq_norm] at hdist
    have hdx : dist x₀ (T x₀) = ‖T x₀ - x₀‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdx] at hdist
    exact hdist.trans (div_le_div_of_nonneg_right hY₀ (le_of_lt h1K_pos))
  have hTend : Tendsto (fun n => T^[n] x₀) atTop (𝓝 xSub.1) := by
    have ht := hContr.tendsto_iterate_fixedPoint ⟨x₀, hx₀⟩
    have hc := (continuous_subtype_val.tendsto xSub).comp ht
    refine hc.congr fun n => ?_
    change ((hMaps.restrict T (closedBall x₀ r) (closedBall x₀ r))^[n] ⟨x₀, hx₀⟩).1 = T^[n] x₀
    rw [MapsTo.iterate_restrict]
    rfl
  have hIter : ∀ n : ℕ, ‖T^[n] x₀ - xSub.1‖ ≤ Y₀ * K ^ n / (1 - K) := by
    intro n
    have hi := hContr.apriori_dist_iterate_fixedPoint_le ⟨x₀, hx₀⟩ n
    have hval : ((hMaps.restrict T (closedBall x₀ r) (closedBall x₀ r))^[n] ⟨x₀, hx₀⟩).1 =
        T^[n] x₀ := by
      rw [MapsTo.iterate_restrict]
      rfl
    change dist (((hMaps.restrict T (closedBall x₀ r) (closedBall x₀ r))^[n] ⟨x₀, hx₀⟩).1)
        xSub.1 ≤ dist x₀ (T x₀) * K ^ n / (1 - K) at hi
    rw [hval, dist_eq_norm] at hi
    have hdx : dist x₀ (T x₀) = ‖T x₀ - x₀‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdx] at hi
    have hnum : ‖T x₀ - x₀‖ * K ^ n ≤ Y₀ * K ^ n :=
      mul_le_mul_of_nonneg_right hY₀ (pow_nonneg hK0 n)
    exact hi.trans (div_le_div_of_nonneg_right hnum (le_of_lt h1K_pos))
  exact ⟨xSub.1, xSub.2, hxFix, hUniq, hApriori0, hTend, hIter⟩

/-- **Linear Radii-Polynomial Contraction Certificate (`Z₀ + Z₁ r < 1`)**:
If `‖T x₀ - x₀‖ ≤ Y₀`, `T` is `(Z₀ + Z₁ r)`-Lipschitz on `closedBall x₀ r` with `Z₀ + Z₁ r < 1`,
and `Y₀ + (Z₀ - 1) r + Z₁ r² ≤ 0`, then `T` has a unique fixed point in `closedBall x₀ r`. -/
theorem radii_poly_linear_certificate {T : E → E} {x₀ : E} {r Y₀ Z₀ Z₁ : ℝ}
    (hr : 0 ≤ r) (hZ₀ : 0 ≤ Z₀) (hZ₁ : 0 ≤ Z₁)
    (hY₀ : ‖T x₀ - x₀‖ ≤ Y₀)
    (hLip : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
      ‖T x - T y‖ ≤ (Z₀ + Z₁ * r) * ‖x - y‖)
    (hContr : Z₀ + Z₁ * r < 1)
    (hPoly : linearRadiiPoly Y₀ Z₀ Z₁ r ≤ 0) :
    ∃ xStar ∈ closedBall x₀ r,
      T xStar = xStar ∧
      (∀ y ∈ closedBall x₀ r, T y = y → y = xStar) ∧
      ‖xStar - x₀‖ ≤ Y₀ / (1 - (Z₀ + Z₁ * r)) ∧
      Tendsto (fun n => T^[n] x₀) atTop (𝓝 xStar) := by
  have hK0 : 0 ≤ Z₀ + Z₁ * r := by positivity
  have hSelf : ∀ x ∈ closedBall x₀ r, ‖T x - T x₀‖ ≤ r - Y₀ := by
    intro x hx
    have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr
    have hxr : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hstep := hLip x hx x₀ hx₀
    have hmul : (Z₀ + Z₁ * r) * ‖x - x₀‖ ≤ (Z₀ + Z₁ * r) * r :=
      mul_le_mul_of_nonneg_left hxr hK0
    unfold linearRadiiPoly at hPoly
    linarith
  obtain ⟨xStar, hmem, hfix, huniq, hap, htend, _⟩ :=
    ball_contraction_certificate hr hK0 hContr hY₀ hSelf hLip
  exact ⟨xStar, hmem, hfix, huniq, hap, htend⟩

/-- **Quadratic Radii-Polynomial Newton–Kantorovich Certificate**:
Given defect `‖T x₀ - x₀‖ ≤ Y₀`, radial quadratic bound
`‖T x - T x₀‖ ≤ Z₀ ‖x - x₀‖ + (1/2) Z₂ ‖x - x₀‖²`, uniform contraction constant
`K = Z₀ + Z₁ r < 1` on `closedBall x₀ r`, and quadratic radii polynomial
`Y₀ + (Z₀ - 1) r + (1/2) Z₂ r² ≤ 0`, proves existence, uniqueness, error bound, and geometric
convergence of the exact fixed point `xStar ∈ closedBall x₀ r`. -/
theorem radii_poly_quadratic_certificate {T : E → E} {x₀ : E} {r Y₀ Z₀ Z₁ Z₂ : ℝ}
    (hr : 0 ≤ r) (hZ₀ : 0 ≤ Z₀) (hZ₁ : 0 ≤ Z₁) (hZ₂ : 0 ≤ Z₂)
    (hY₀ : ‖T x₀ - x₀‖ ≤ Y₀)
    (hQuad : ∀ x ∈ closedBall x₀ r,
      ‖T x - T x₀‖ ≤ Z₀ * ‖x - x₀‖ + (1 / 2) * Z₂ * ‖x - x₀‖ ^ 2)
    (hLip : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
      ‖T x - T y‖ ≤ (Z₀ + Z₁ * r) * ‖x - y‖)
    (hContr : Z₀ + Z₁ * r < 1)
    (hPoly : quadRadiiPoly Y₀ Z₀ Z₂ r ≤ 0) :
    ∃ xStar ∈ closedBall x₀ r,
      T xStar = xStar ∧
      (∀ y ∈ closedBall x₀ r, T y = y → y = xStar) ∧
      ‖xStar - x₀‖ ≤ Y₀ / (1 - (Z₀ + Z₁ * r)) ∧
      Tendsto (fun n => T^[n] x₀) atTop (𝓝 xStar) ∧
      (∀ n : ℕ, ‖T^[n] x₀ - xStar‖ ≤ Y₀ * (Z₀ + Z₁ * r) ^ n / (1 - (Z₀ + Z₁ * r))) := by
  have hK0 : 0 ≤ Z₀ + Z₁ * r := by positivity
  have hSelf : ∀ x ∈ closedBall x₀ r, ‖T x - T x₀‖ ≤ r - Y₀ := by
    intro x hx
    have hxr : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hsq : ‖x - x₀‖ ^ 2 ≤ r ^ 2 := by
      have hnn : 0 ≤ ‖x - x₀‖ := norm_nonneg _
      nlinarith
    have hq := hQuad x hx
    have h1 : Z₀ * ‖x - x₀‖ ≤ Z₀ * r := mul_le_mul_of_nonneg_left hxr hZ₀
    have h2 : (1 / 2) * Z₂ * ‖x - x₀‖ ^ 2 ≤ (1 / 2) * Z₂ * r ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    unfold quadRadiiPoly at hPoly
    linarith
  exact ball_contraction_certificate hr hK0 hContr hY₀ hSelf hLip

end CompleteBall

/-! ## Section 2: `C¹` Fréchet-Derivative Derivation of the Sharp `(1/2) Z₂ r²` Bound -/

section C1Derivative

variable [NormedSpace ℝ E]

/-- **Fréchet-Derivative Sharp Radial Quadratic Bound (Mean-Value Integration Along `[x₀, x]`)**:
If `T : E → E` is Fréchet differentiable on `closedBall x₀ r` with affine derivative norm bound
`‖DT(y)‖ ≤ Z₀ + Z₂ · ‖y - x₀‖` for all `y ∈ closedBall x₀ r`, then for every `x ∈ closedBall x₀ r`,
`‖T x - T x₀‖ ≤ Z₀ · ‖x - x₀‖ + (1 / 2) · Z₂ · ‖x - x₀‖²`. -/
theorem c1_radial_quadratic_bound {T : E → E} {DT : E → E →L[ℝ] E} {x₀ : E} {r Z₀ Z₂ : ℝ}
    (hDeriv : ∀ y ∈ closedBall x₀ r, HasFDerivAt T (DT y) y)
    (hBound : ∀ y ∈ closedBall x₀ r, ‖DT y‖ ≤ Z₀ + Z₂ * ‖y - x₀‖)
    {x : E} (hx : x ∈ closedBall x₀ r) :
    ‖T x - T x₀‖ ≤ Z₀ * ‖x - x₀‖ + (1 / 2) * Z₂ * ‖x - x₀‖ ^ 2 := by
  let v : E := x - x₀
  let γ : ℝ → E := fun t => x₀ + t • v
  let f : ℝ → E := fun t => T (γ t) - T x₀
  let B : ℝ → ℝ := fun t => Z₀ * ‖v‖ * t + (1 / 2) * Z₂ * ‖v‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t => Z₀ * ‖v‖ + Z₂ * ‖v‖ ^ 2 * t
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall x₀ r := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    have hsub : γ t - x₀ = t • v := by simp [γ]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
    have hvr : ‖v‖ ≤ r := by simpa [v, mem_closedBall, dist_eq_norm] using hx
    calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
      _ = ‖v‖ := one_mul _
      _ ≤ r := hvr
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (DT (γ t) v) t := by
    intro t ht
    have hγd : HasDerivAt γ v t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x₀
    have hTd : HasFDerivAt T (DT (γ t)) (γ t) := hDeriv (γ t) (hγ_mem t ht)
    have hcomp : HasDerivAt (fun s => T (γ s)) (DT (γ t) v) t :=
      hTd.comp_hasDerivAt t hγd
    exact hcomp.sub_const (T x₀)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_right : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (DT (γ t) v) (Ici t) t :=
    fun t ht => (hf_deriv t ⟨ht.1, le_of_lt ht.2⟩).hasDerivWithinAt
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => Z₀ * ‖v‖ * s) (Z₀ * ‖v‖ * 1) t :=
      (hasDerivAt_id t).const_mul (Z₀ * ‖v‖)
    have h2 : HasDerivAt (fun s : ℝ => (1 / 2) * Z₂ * ‖v‖ ^ 2 * s ^ 2)
        ((1 / 2) * Z₂ * ‖v‖ ^ 2 * (2 * t)) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hsq.const_mul ((1 / 2) * Z₂ * ‖v‖ ^ 2)
    have hsum := h1.add h2
    have hEq : Z₀ * ‖v‖ * 1 + 1 / 2 * Z₂ * ‖v‖ ^ 2 * (2 * t) = B' t := by
      dsimp only [B']
      ring
    rwa [hEq] at hsum
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖DT (γ t) v‖ ≤ B' t := by
    intro t ht
    have hmem : γ t ∈ closedBall x₀ r := hγ_mem t ⟨ht.1, le_of_lt ht.2⟩
    have hsub : γ t - x₀ = t • v := by simp [γ]
    have hnorm_sub : ‖γ t - x₀‖ = t * ‖v‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
    calc ‖DT (γ t) v‖
        ≤ ‖DT (γ t)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm (DT (γ t)) v
      _ ≤ (Z₀ + Z₂ * ‖γ t - x₀‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hBound (γ t) hmem) (norm_nonneg v)
      _ = (Z₀ + Z₂ * (t * ‖v‖)) * ‖v‖ := by rw [hnorm_sub]
      _ = B' t := by dsimp only [B']; ring
  have ha : ‖f 0‖ ≤ B 0 := by
    simp [f, γ, B]
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf_right ha hB_deriv
    hbound (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hf1 : f 1 = T x - T x₀ := by
    simp [f, γ, v]
  have hB1 : B 1 = Z₀ * ‖x - x₀‖ + (1 / 2) * Z₂ * ‖x - x₀‖ ^ 2 := by
    simp [B, v]
  rwa [hf1, hB1] at hres

/-- **Fréchet-Derivative Uniform Ball Lipschitz Bound**:
If `‖DT(y)‖ ≤ Z₀ + Z₂ · ‖y - x₀‖` for all `y ∈ closedBall x₀ r`, then `T` is
`(Z₀ + Z₂ · r)`-Lipschitz on `closedBall x₀ r`. -/
theorem c1_uniform_lipschitz_on_ball {T : E → E} {DT : E → E →L[ℝ] E} {x₀ : E} {r Z₀ Z₂ : ℝ}
    (hZ₂ : 0 ≤ Z₂)
    (hDeriv : ∀ y ∈ closedBall x₀ r, HasFDerivAt T (DT y) y)
    (hBound : ∀ y ∈ closedBall x₀ r, ‖DT y‖ ≤ Z₀ + Z₂ * ‖y - x₀‖) :
    ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖T x - T y‖ ≤ (Z₀ + Z₂ * r) * ‖x - y‖ := by
  have hconv : Convex ℝ (closedBall x₀ r) := convex_closedBall x₀ r
  have hK_bound : ∀ z ∈ closedBall x₀ r, ‖DT z‖ ≤ Z₀ + Z₂ * r := by
    intro z hz
    have hzr : ‖z - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hmul : Z₂ * ‖z - x₀‖ ≤ Z₂ * r := mul_le_mul_of_nonneg_left hzr hZ₂
    linarith [hBound z hz]
  intro x hx y hy
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hDeriv z hz).hasFDerivWithinAt) hK_bound hy hx

/-- **Newton Root Equivalence**: For any injective linear preconditioner `A : E →ₗ[ℝ] E`,
`x` is a fixed point of the Newton operator `T(x) = x - A(F(x))` if and only if `F(x) = 0`. -/
theorem newton_fixedPoint_iff_root {F : E → E} {A : E →ₗ[ℝ] E} (hA : Function.Injective A) (x : E) :
    x - A (F x) = x ↔ F x = 0 := by
  constructor
  · intro h
    have hAz : A (F x) = 0 := by
      have : x - A (F x) - x = x - x := congrArg (· - x) h
      simpa using this
    exact hA (by simpa [map_zero] using hAz)
  · intro h
    simp [h]

section C1Complete

variable [CompleteSpace E]

/-- **Headline Theorem (`C¹` Newton–Kantorovich Contraction Certificate in Complete Normed Spaces)**:
Suppose `T : E → E` is Fréchet differentiable on `closedBall x₀ r` (`r ≥ 0`) with
`‖T x₀ - x₀‖ ≤ Y₀`, `‖DT(y)‖ ≤ Z₀ + Z₂ · ‖y - x₀‖`, strict contraction `Z₀ + Z₂ · r < 1`, and
quadratic radii polynomial `Y₀ + (Z₀ - 1) r + (1/2) Z₂ r² ≤ 0`.
Then `T` has a UNIQUE fixed point `xStar ∈ closedBall x₀ r`, with explicit geometric error bounds. -/
theorem c1_newton_kantorovich_certificate {T : E → E} {DT : E → E →L[ℝ] E} {x₀ : E}
    {r Y₀ Z₀ Z₂ : ℝ}
    (hr : 0 ≤ r) (hZ₀ : 0 ≤ Z₀) (hZ₂ : 0 ≤ Z₂)
    (hY₀ : ‖T x₀ - x₀‖ ≤ Y₀)
    (hDeriv : ∀ y ∈ closedBall x₀ r, HasFDerivAt T (DT y) y)
    (hBound : ∀ y ∈ closedBall x₀ r, ‖DT y‖ ≤ Z₀ + Z₂ * ‖y - x₀‖)
    (hContr : Z₀ + Z₂ * r < 1)
    (hPoly : quadRadiiPoly Y₀ Z₀ Z₂ r ≤ 0) :
    ∃ xStar ∈ closedBall x₀ r,
      T xStar = xStar ∧
      (∀ y ∈ closedBall x₀ r, T y = y → y = xStar) ∧
      ‖xStar - x₀‖ ≤ Y₀ / (1 - (Z₀ + Z₂ * r)) ∧
      Tendsto (fun n => T^[n] x₀) atTop (𝓝 xStar) ∧
      (∀ n : ℕ, ‖T^[n] x₀ - xStar‖ ≤ Y₀ * (Z₀ + Z₂ * r) ^ n / (1 - (Z₀ + Z₂ * r))) := by
  exact radii_poly_quadratic_certificate hr hZ₀ hZ₂ hZ₂ hY₀
    (fun x hx => c1_radial_quadratic_bound hDeriv hBound hx)
    (c1_uniform_lipschitz_on_ball hZ₂ hDeriv hBound)
    hContr hPoly

/-- **Exact Root Existence & Uniqueness Certificate for `F(x) = 0`**:
Combines `c1_newton_kantorovich_certificate` with `newton_fixedPoint_iff_root` for an injective
preconditioner `A : E →ₗ[ℝ] E` (e.g. approximate inverse Jacobian `A ≈ DF(x₀)⁻¹`). -/
theorem c1_newton_root_certificate {F : E → E} {A : E →ₗ[ℝ] E} (hA : Function.Injective A)
    {DT : E → E →L[ℝ] E} {x₀ : E} {r Y₀ Z₀ Z₂ : ℝ}
    (hr : 0 ≤ r) (hZ₀ : 0 ≤ Z₀) (hZ₂ : 0 ≤ Z₂)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀)
    (hDeriv : ∀ y ∈ closedBall x₀ r, HasFDerivAt (fun z => z - A (F z)) (DT y) y)
    (hBound : ∀ y ∈ closedBall x₀ r, ‖DT y‖ ≤ Z₀ + Z₂ * ‖y - x₀‖)
    (hContr : Z₀ + Z₂ * r < 1)
    (hPoly : quadRadiiPoly Y₀ Z₀ Z₂ r ≤ 0) :
    ∃ xStar ∈ closedBall x₀ r,
      F xStar = 0 ∧
      (∀ y ∈ closedBall x₀ r, F y = 0 → y = xStar) ∧
      ‖xStar - x₀‖ ≤ Y₀ / (1 - (Z₀ + Z₂ * r)) := by
  have hY₀' : ‖(x₀ - A (F x₀)) - x₀‖ ≤ Y₀ := by
    simpa [sub_sub_cancel_left, norm_neg] using hY₀
  obtain ⟨xStar, hmem, hfix, huniq, hap, _, _⟩ :=
    c1_newton_kantorovich_certificate hr hZ₀ hZ₂ hY₀' hDeriv hBound hContr hPoly
  refine ⟨xStar, hmem, (newton_fixedPoint_iff_root hA xStar).mp hfix, ?_, hap⟩
  intro y hy hFy
  exact huniq y hy ((newton_fixedPoint_iff_root hA y).mpr hFy)

end C1Complete

end C1Derivative

end BanachBallCertificate

/-! ## Section 3: Kantorovich Discriminant Radius Theorems -/

/-- Minimal Kantorovich radius `r_- = ((1 - Z₀) - √((1 - Z₀)² - 2 Y₀ Z₂)) / Z₂`. -/
noncomputable def kantorovichMinRadius (Y₀ Z₀ Z₂ : ℝ) : ℝ :=
  ((1 - Z₀) - Real.sqrt ((1 - Z₀) ^ 2 - 2 * Y₀ * Z₂)) / Z₂

/-- **Kantorovich Discriminant Theorem**:
Whenever `Y₀ ≥ 0`, `0 ≤ Z₀ < 1`, `Z₂ > 0`, and `2 · Y₀ · Z₂ < (1 - Z₀)²`, the minimal Kantorovich
radius `r_-` is nonnegative, is an exact root of `quadRadiiPoly Y₀ Z₀ Z₂ r_- = 0`, AND satisfies
strict contraction `Z₀ + Z₂ · r_- < 1`. -/
theorem kantorovich_discriminant_radius_cert {Y₀ Z₀ Z₂ : ℝ}
    (hY₀ : 0 ≤ Y₀) (hZ₀_lt : Z₀ < 1) (hZ₂ : 0 < Z₂)
    (hDisc : 2 * Y₀ * Z₂ < (1 - Z₀) ^ 2) :
    0 ≤ kantorovichMinRadius Y₀ Z₀ Z₂ ∧
      quadRadiiPoly Y₀ Z₀ Z₂ (kantorovichMinRadius Y₀ Z₀ Z₂) = 0 ∧
      Z₀ + Z₂ * kantorovichMinRadius Y₀ Z₀ Z₂ < 1 := by
  unfold kantorovichMinRadius quadRadiiPoly
  set D : ℝ := (1 - Z₀) ^ 2 - 2 * Y₀ * Z₂
  have hD_pos : 0 < D := sub_pos.mpr hDisc
  have h1Z₀ : 0 < 1 - Z₀ := sub_pos.mpr hZ₀_lt
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hsqrt_sq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
  have hsqrt_le : Real.sqrt D ≤ 1 - Z₀ := by
    rw [Real.sqrt_le_left (le_of_lt h1Z₀)]
    have hprod : 0 ≤ 2 * Y₀ * Z₂ := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr hsqrt_le) (le_of_lt hZ₂)
  · have hZ₂_ne : Z₂ ≠ 0 := ne_of_gt hZ₂
    field_simp [hZ₂_ne]
    nlinarith [hsqrt_sq]
  · have hmul : Z₂ * (((1 - Z₀) - Real.sqrt D) / Z₂) = (1 - Z₀) - Real.sqrt D :=
      mul_div_cancel₀ _ (ne_of_gt hZ₂)
    linarith

/-- **Full Kantorovich Certified Radius Interval**:
For EVERY `r ∈ [r_-, (1 - Z₀) / Z₂)`, BOTH `quadRadiiPoly Y₀ Z₀ Z₂ r ≤ 0` AND
`Z₀ + Z₂ · r < 1` hold simultaneously. -/
theorem kantorovich_discriminant_interval_cert {Y₀ Z₀ Z₂ r : ℝ}
    (hZ₂ : 0 < Z₂)
    (hDisc : 2 * Y₀ * Z₂ < (1 - Z₀) ^ 2)
    (hr_lo : kantorovichMinRadius Y₀ Z₀ Z₂ ≤ r)
    (hr_hi : r < (1 - Z₀) / Z₂) :
    quadRadiiPoly Y₀ Z₀ Z₂ r ≤ 0 ∧ Z₀ + Z₂ * r < 1 := by
  unfold kantorovichMinRadius at hr_lo
  unfold quadRadiiPoly
  set D : ℝ := (1 - Z₀) ^ 2 - 2 * Y₀ * Z₂
  have hD_pos : 0 < D := sub_pos.mpr hDisc
  have hsqrt_sq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt (le_of_lt hD_pos)
  have hhi_mul : Z₂ * r < 1 - Z₀ := by
    have := (lt_div_iff₀ hZ₂).mp hr_hi
    linarith
  have hlo_mul : (1 - Z₀) - Real.sqrt D ≤ Z₂ * r := by
    have := (div_le_iff₀ hZ₂).mp hr_lo
    linarith
  constructor
  · have hdiff1 : 0 ≤ (1 - Z₀) - Z₂ * r := by linarith
    have hdiff2 : (1 - Z₀) - Z₂ * r ≤ Real.sqrt D := by linarith
    have hsq_le : ((1 - Z₀) - Z₂ * r) ^ 2 ≤ D := by
      calc ((1 - Z₀) - Z₂ * r) ^ 2
          ≤ (Real.sqrt D) ^ 2 := by nlinarith
        _ = D := hsqrt_sq
    have h2Z₂ : 0 < 2 * Z₂ := by positivity
    have hmul_poly : 2 * Z₂ * (Y₀ + (Z₀ - 1) * r + 1 / 2 * Z₂ * r ^ 2) =
        ((1 - Z₀) - Z₂ * r) ^ 2 - D := by
      dsimp only [D]
      ring
    have hle0 : 2 * Z₂ * (Y₀ + (Z₀ - 1) * r + 1 / 2 * Z₂ * r ^ 2) ≤ 0 := by linarith
    nlinarith
  · linarith

/-! ## Section 4: Concrete Kernel-Checked 1D `C¹` Newton–Kantorovich Root Certifications -/

/-- Helper: 1D Fréchet derivative norm of scalar multiplication `c • id` equals `|c|`. -/
private lemma opNorm_smul_id_real (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ ℝ‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]

/-- **Certified Exact Root of `x² - 2 = 0` (`√2`) via `C¹` Quadratic Newton–Kantorovich**:
Starting from `x₀ = 1414 / 1000` with approximate inverse derivative `A = 500 / 1414`, certifies
a UNIQUE exact root `x* ∈ closedBall (1414 / 1000) (1 / 1000)` satisfying `x* ^ 2 = 2` and
`|x* - 1414 / 1000| ≤ 3 / 10000`. -/
theorem certified_sqrt2_newton_kantorovich :
    ∃ xStar ∈ closedBall (1414 / 1000 : ℝ) (1 / 1000),
      xStar ^ 2 - 2 = 0 ∧
      (∀ y ∈ closedBall (1414 / 1000 : ℝ) (1 / 1000), y ^ 2 - 2 = 0 → y = xStar) ∧
      ‖xStar - 1414 / 1000‖ ≤ 3 / 10000 := by
  let x₀ : ℝ := 1414 / 1000
  let a : ℝ := 500 / 1414
  let r : ℝ := 1 / 1000
  let Y₀ : ℝ := 3 / 10000 - 1 / 100000
  let Z₀ : ℝ := 0
  let Z₂ : ℝ := 1
  let F : ℝ → ℝ := fun x => x ^ 2 - 2
  let A : ℝ →ₗ[ℝ] ℝ := a • LinearMap.id
  have ha_ne : a ≠ 0 := by norm_num [a]
  have hA_inj : Function.Injective A := by
    intro u v huv
    simp only [A, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at huv
    exact mul_left_cancel₀ ha_ne huv
  let DT : ℝ → ℝ →L[ℝ] ℝ := fun y => (1 - 2 * a * y) • ContinuousLinearMap.id ℝ ℝ
  have hDeriv : ∀ y ∈ closedBall x₀ r, HasFDerivAt (fun z => z - A (F z)) (DT y) y := by
    intro y _
    have hfun : (fun z : ℝ => z - A (F z)) = (fun z : ℝ => z - a * (z ^ 2 - 2)) := rfl
    rw [hfun]
    have hd : HasDerivAt (fun z : ℝ => z - a * (z ^ 2 - 2)) (1 - 2 * a * y) y := by
      have h1 : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
      have h2 : HasDerivAt (fun z : ℝ => z ^ 2 - 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y).sub_const 2
      have h3 : HasDerivAt (fun z : ℝ => a * (z ^ 2 - 2)) (a * (2 * y)) y := h2.const_mul a
      have h4 := h1.sub h3
      have hEq : 1 - a * (2 * y) = 1 - 2 * a * y := by ring
      rwa [hEq] at h4
    have hfd := hd.hasFDerivAt
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ (1 - 2 * a * y) = DT y := by
      ext
      simp [DT]
    rwa [hclm] at hfd
  have hBound : ∀ y ∈ closedBall x₀ r, ‖DT y‖ ≤ Z₀ + Z₂ * ‖y - x₀‖ := by
    intro y _
    rw [opNorm_smul_id_real]
    have hid : 1 - 2 * a * y = -(2 * a) * (y - x₀) := by
      dsimp only [a, x₀]
      ring
    rw [hid, abs_mul, abs_neg, Real.norm_eq_abs]
    have h2a : |2 * a| ≤ 1 := by
      dsimp only [a]
      rw [abs_of_nonneg (by norm_num)]
      norm_num
    dsimp only [Z₀, Z₂]
    nlinarith [abs_nonneg (y - x₀)]
  have hY₀ : ‖A (F x₀)‖ ≤ Y₀ := by
    simp only [A, F, x₀, a, Y₀, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs]
    norm_num
  have hContr : Z₀ + Z₂ * r < 1 := by norm_num [Z₀, Z₂, r]
  have hPoly : quadRadiiPoly Y₀ Z₀ Z₂ r ≤ 0 := by
    unfold quadRadiiPoly
    norm_num [Y₀, Z₀, Z₂, r]
  obtain ⟨xStar, hmem, hroot, huniq, hap⟩ :=
    c1_newton_root_certificate hA_inj (by norm_num [r]) (by norm_num [Z₀]) (by norm_num [Z₂])
      hY₀ hDeriv hBound hContr hPoly
  refine ⟨xStar, hmem, hroot, huniq, ?_⟩
  have hnum : Y₀ / (1 - (Z₀ + Z₂ * r)) ≤ 3 / 10000 := by
    norm_num [Y₀, Z₀, Z₂, r]
  exact hap.trans hnum

/-- **Certified Exact Plastic-Constant Cubic Root (`x³ - x - 1 = 0`) via `C¹` Newton–Kantorovich**:
Starting from `x₀ = 13247 / 10000` with approximate inverse derivative `A = 1 / (3 x₀² - 1)`,
certifies a UNIQUE exact real root `x* ∈ closedBall (13247 / 10000) (1 / 1000)` satisfying
`x* ^ 3 - x* - 1 = 0` and `‖x* - 13247 / 10000‖ ≤ 1 / 10000`. -/
theorem certified_plastic_constant_newton_kantorovich :
    ∃ xStar ∈ closedBall (13247 / 10000 : ℝ) (1 / 1000),
      xStar ^ 3 - xStar - 1 = 0 ∧
      (∀ y ∈ closedBall (13247 / 10000 : ℝ) (1 / 1000), y ^ 3 - y - 1 = 0 → y = xStar) ∧
      ‖xStar - 13247 / 10000‖ ≤ 1 / 10000 := by
  let x₀ : ℝ := 13247 / 10000
  let a : ℝ := 1 / (3 * x₀ ^ 2 - 1)
  let r : ℝ := 1 / 1000
  let Y₀ : ℝ := 1 / 20000
  let Z₀ : ℝ := 0
  let Z₂ : ℝ := 2
  let F : ℝ → ℝ := fun x => x ^ 3 - x - 1
  let A : ℝ →ₗ[ℝ] ℝ := a • LinearMap.id
  have ha_pos : 0 < a := by norm_num [a, x₀]
  have hA_inj : Function.Injective A := by
    intro u v huv
    simp only [A, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at huv
    exact mul_left_cancel₀ (ne_of_gt ha_pos) huv
  let DT : ℝ → ℝ →L[ℝ] ℝ := fun y => (1 - a * (3 * y ^ 2 - 1)) • ContinuousLinearMap.id ℝ ℝ
  have hDeriv : ∀ y ∈ closedBall x₀ r, HasFDerivAt (fun z => z - A (F z)) (DT y) y := by
    intro y _
    have hfun : (fun z : ℝ => z - A (F z)) = (fun z : ℝ => z - a * (z ^ 3 - z - 1)) := rfl
    rw [hfun]
    have hd : HasDerivAt (fun z : ℝ => z - a * (z ^ 3 - z - 1)) (1 - a * (3 * y ^ 2 - 1)) y := by
      have h1 : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
      have h3 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y := by
        simpa using hasDerivAt_pow 3 y
      have hF : HasDerivAt (fun z : ℝ => z ^ 3 - z - 1) (3 * y ^ 2 - 1) y :=
        (h3.sub h1).sub_const 1
      exact h1.sub (hF.const_mul a)
    have hfd := hd.hasFDerivAt
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ (1 - a * (3 * y ^ 2 - 1)) = DT y := by
      ext
      simp [DT]
    rwa [hclm] at hfd
  have hBound : ∀ y ∈ closedBall x₀ r, ‖DT y‖ ≤ Z₀ + Z₂ * ‖y - x₀‖ := by
    intro y hy
    rw [opNorm_smul_id_real, Real.norm_eq_abs]
    have hyr : |y - x₀| ≤ r := by simpa [mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hy
    have hden_ne : 3 * x₀ ^ 2 - 1 ≠ 0 := by norm_num [x₀]
    have hfac : 1 - a * (3 * y ^ 2 - 1) = -(3 * a * (y + x₀)) * (y - x₀) := by
      dsimp only [a]
      field_simp [hden_ne]
      ring
    rw [hfac, abs_mul, abs_neg]
    have hy_lo : x₀ - r ≤ y := by linarith [(abs_le.mp hyr).1]
    have hy_hi : y ≤ x₀ + r := by linarith [(abs_le.mp hyr).2]
    have hsum_pos : 0 ≤ 3 * a * (y + x₀) := by
      have hx₀_pos : (0 : ℝ) < x₀ := by norm_num [x₀]
      have hlo_pos : (0 : ℝ) < x₀ - r := by norm_num [x₀, r]
      have hyx : 0 ≤ y + x₀ := by linarith
      exact mul_nonneg (by positivity) hyx
    have hcoef_le : |3 * a * (y + x₀)| ≤ 2 := by
      rw [abs_of_nonneg hsum_pos]
      have hle : 3 * a * (y + x₀) ≤ 3 * a * (2 * x₀ + r) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hnum : 3 * a * (2 * x₀ + r) ≤ 2 := by norm_num [a, x₀, r]
      linarith
    dsimp only [Z₀, Z₂]
    nlinarith [abs_nonneg (y - x₀)]
  have hY₀ : ‖A (F x₀)‖ ≤ Y₀ := by
    simp only [A, F, x₀, a, Y₀, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs]
    norm_num
  have hContr : Z₀ + Z₂ * r < 1 := by norm_num [Z₀, Z₂, r]
  have hPoly : quadRadiiPoly Y₀ Z₀ Z₂ r ≤ 0 := by
    unfold quadRadiiPoly
    norm_num [Y₀, Z₀, Z₂, r]
  obtain ⟨xStar, hmem, hroot, huniq, hap⟩ :=
    c1_newton_root_certificate hA_inj (by norm_num [r]) (by norm_num [Z₀]) (by norm_num [Z₂])
      hY₀ hDeriv hBound hContr hPoly
  refine ⟨xStar, hmem, hroot, huniq, ?_⟩
  have hnum : Y₀ / (1 - (Z₀ + Z₂ * r)) ≤ 1 / 10000 := by
    norm_num [Y₀, Z₀, Z₂, r]
  exact hap.trans hnum

/-! ## Axiom Verification -/

#print axioms ball_contraction_mapsTo
#print axioms ball_contraction_contractingWith
#print axioms ball_contraction_certificate
#print axioms radii_poly_linear_certificate
#print axioms radii_poly_quadratic_certificate
#print axioms c1_radial_quadratic_bound
#print axioms c1_uniform_lipschitz_on_ball
#print axioms c1_newton_kantorovich_certificate
#print axioms kantorovich_discriminant_radius_cert
#print axioms kantorovich_discriminant_interval_cert
#print axioms newton_fixedPoint_iff_root
#print axioms c1_newton_root_certificate
#print axioms certified_fixedPoint_stability
#print axioms certified_sqrt2_newton_kantorovich
#print axioms certified_plastic_constant_newton_kantorovich

end Wave15.BuckmasterNewtonKantorovichContraction
