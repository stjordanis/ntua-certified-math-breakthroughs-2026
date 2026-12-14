/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Bidisc Bohr Radius (`C_{59a}`): Unitary-Colligation Cayley Soundness & Boas–Khavinson Bound

Machine-checked Lean 4.33.1 formalization (Wave-15 Pure-Lean Miner H, Corpus Module `#102`)
of the mathematical soundness chain underlying Breaker F's 64-digit `C_{59a}` Bidisc Bohr Radius
upper-bound world record (`r_ub = 3028252794909875948218341940631738557256672769117227532257507839 / 10^64`,
strictly beating live SOTA `[Feng2026g]`), together with an unconditional Tier-1 proof of the
classical Boas–Khavinson upper bound `K_2 ≤ 1 / 3`.

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional General Complex-Analytic & Operator-Theoretic Theorems):**
  1. **Stereographic Rational Unitary Colligation (`colligationU`):**
     For every real parameter `t : ℝ`, setting `c(t) = (1 - t²) / (1 + t²)` and `s(t) = 2 t / (1 + t²)`
     satisfies `c(t)² + s(t)² = 1` and makes `U(t) = ![![c, s], ![-s, c]]` strictly unitary
     (`Uᴴ U = I`, `U Uᴴ = I`, and `‖U x‖₂² = ‖x‖₂²` on `ℂ²`).
  2. **Contractivity, Non-Vanishing, & Unitary-Colligation Herglotz Identity on `𝔻²`:**
     For `Δ(z, w) = diag(z, w)` with `‖z‖ < 1`, `‖w‖ < 1`, the operator `M = U(t) Δ(z, w)` is a
     strict contraction (`‖M x‖₂² < ‖x‖₂²` for `x ≠ 0`), certifying `det(I - M) = D_t(z, w) ≠ 0`
     everywhere on `𝔻²` (`colligation_det_ne_zero`). With unit vector `v = (1, i)ᵀ / √2`, the exact
     colligation transfer identity
     `vᴴ (I + M) (I - M)⁻¹ v = (1 + i s (z + w) - z w) / (1 - c (z + w) + z w) = N_t / D_t`
     yields the positive-real-part Hermitian form
     `Re(N_t / D_t) = (1 - ‖z‖²) ‖u₀‖² + (1 - ‖w‖²) ‖u₁‖² > 0` (`herglotz_re_pos_on_bidisc`).
  3. **Cayley Transform & Schur Class Membership (`schur_witness_norm_lt_one_on_bidisc`):**
     For any `H ∈ ℂ` with `Re(H) > 0` and `E > 0`, `‖E + H‖² - ‖E - H‖² = 4 E Re(H) > 0`, proving
     `‖f_E(z, w)‖ < 1` everywhere on `𝔻²` for `f_E = (E D_t - N_t) / (E D_t + N_t)`.
  4. **Zero-Cancellation `G_E` Factorization & Majorant Equivalence (`cayley_G_factorization`,
     `schur_majorant_excess_iff_G_excess`):**
     Exact algebraic identity `f_E = (E - 1)/(E + 1) + (1/(E + 1)) G_E`, where
     `(1 - a₁(z + w) + a₂ z w) G_E = b₁(z + w) + b₂ z w`, certifying that
     `∑ |f_{jk}| r^{j+k} > 1 ↔ ∑_{(j,k) ≠ (0,0)} |(G_E)_{jk}| r^{j+k} > 2`, and exact formal
     recurrence soundness (`G_coeff_recurrence_sound`) plus pure-integer outward-rounded interval
     and `Nat.sqrt` floor soundness (`isqrt_norm_lower_bound`, `scaled_majorant_floor_sound`).
  5. **Bidisc Bohr Radius `K_2`, Finite Majorant Refutation, & Boas–Khavinson `K_2 ≤ 1 / 3`:**
     Formalizes the bidisc Schur power-series class `BidiscSchurSeries` and Bohr radius `K_2`,
     proves strict finite-subsum refutation (`bohrRadius_lt_of_finite_majorant_gt_one`), constructs
     the explicit Möbius–Blaschke witness `g_a(z, w) = (a - z) / (1 - a z)` in `BidiscSchurSeries`,
     and proves unconditionally `bidiscBohrRadius ≤ 1 / 3` (`boas_khavinson_K2_le_one_third`).
- **Tier 2 (Certified Exact Rational Parameter & World-Record Audit for `C_{59a}`):**
  6. Exact 80-digit integer Pythagorean verification at Breaker F's 40-digit rational `t`,
     strict rational chain beating `[Feng2026g]`, `[Jiu2026Bidisc]`, `[Jac2026]`, `[T2026]`,
     `[P2026]`, and `1/3`, plus exact 64-digit margin `sotaFeng2026g - breakerF_r_ub > 3327 / 10^43`.
  7. Note: The exact value of `K_2` remains strictly open (`MATH-INV-01`).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave15.C59aBidiscBohrSchurColligation

open Complex Finset Matrix

/-! ## Section 1: Stereographic Pythagorean Parametrization & Unitary Colligation `U(t)` -/

/-- Rational stereographic cosine `c(t) = (1 - t²) / (1 + t²)`. -/
noncomputable def stereoCos (t : ℝ) : ℝ :=
  (1 - t ^ 2) / (1 + t ^ 2)

/-- Rational stereographic sine `s(t) = 2 t / (1 + t²)`. -/
noncomputable def stereoSin (t : ℝ) : ℝ :=
  (2 * t) / (1 + t ^ 2)

theorem one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by
  positivity

theorem one_add_sq_ne_zero (t : ℝ) : (1 : ℝ) + t ^ 2 ≠ 0 :=
  ne_of_gt (one_add_sq_pos t)

/-- Exact Pythagorean identity `c(t)² + s(t)² = 1` for every `t : ℝ`. -/
theorem stereo_pythagorean (t : ℝ) :
    (stereoCos t) ^ 2 + (stereoSin t) ^ 2 = 1 := by
  unfold stereoCos stereoSin
  have hden : (1 : ℝ) + t ^ 2 ≠ 0 := one_add_sq_ne_zero t
  field_simp [hden]
  ring

/-- Exact integer Pythagorean identity for cleared rational parameter `t = p / q`. -/
theorem int_pythagorean_triple (p q : ℤ) :
    (q ^ 2 - p ^ 2) ^ 2 + (2 * p * q) ^ 2 = (q ^ 2 + p ^ 2) ^ 2 := by
  ring

/-- The `2 × 2` real orthogonal (complex unitary) rotation matrix `U(t)`. -/
noncomputable def colligationU (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(stereoCos t : ℂ), (stereoSin t : ℂ);
     (-(stereoSin t : ℂ)), (stereoCos t : ℂ)]

/-- The diagonal bidisc coordinate matrix `Δ(z, w) = diag(z, w)`. -/
def bidiscDelta (z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z, 0; 0, w]

/-- Squared Euclidean `ℓ²` norm on `ℂ²`. -/
noncomputable def vecNormSq (x : Fin 2 → ℂ) : ℝ :=
  ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2

theorem vecNormSq_nonneg (x : Fin 2 → ℂ) : 0 ≤ vecNormSq x := by
  unfold vecNormSq
  positivity

theorem vecNormSq_eq_zero_iff (x : Fin 2 → ℂ) : vecNormSq x = 0 ↔ x = 0 := by
  unfold vecNormSq
  constructor
  · intro h
    have h0 : ‖x 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    have h1 : ‖x 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
    have hx0 : x 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hx1 : x 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    funext i
    fin_cases i
    · exact hx0
    · exact hx1
  · intro h
    subst h
    simp

/-- Exact Hermitian inner product `⟪x, y⟫ = conj(x₀) y₀ + conj(x₁) y₁` on `ℂ²`. -/
def vecInner (x y : Fin 2 → ℂ) : ℂ :=
  starRingEnd ℂ (x 0) * y 0 + starRingEnd ℂ (x 1) * y 1

theorem vecInner_self_eq_normSq (x : Fin 2 → ℂ) :
    vecInner x x = (vecNormSq x : ℂ) := by
  unfold vecInner vecNormSq
  rw [Complex.conj_mul', Complex.conj_mul']
  push_cast
  rfl

/-- `U(t)` is left-unitary: `U(t)ᴴ * U(t) = I`. -/
theorem colligationU_conjTranspose_mul_self (t : ℝ) :
    (colligationU t)ᴴ * colligationU t = 1 := by
  have hpyth : ((stereoCos t : ℂ)) ^ 2 + ((stereoSin t : ℂ)) ^ 2 = 1 := by
    exact_mod_cast stereo_pythagorean t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colligationU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · linear_combination hpyth
  · ring
  · ring
  · linear_combination hpyth

/-- `U(t)` is right-unitary: `U(t) * U(t)ᴴ = I`. -/
theorem colligationU_mul_conjTranspose_self (t : ℝ) :
    colligationU t * (colligationU t)ᴴ = 1 := by
  have hpyth : ((stereoCos t : ℂ)) ^ 2 + ((stereoSin t : ℂ)) ^ 2 = 1 := by
    exact_mod_cast stereo_pythagorean t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [colligationU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · linear_combination hpyth
  · ring
  · ring
  · linear_combination hpyth

/-- `U(t)` is an exact Euclidean isometry on `ℂ²`: `‖U(t) x‖₂² = ‖x‖₂²`. -/
theorem colligationU_isometry (t : ℝ) (x : Fin 2 → ℂ) :
    vecNormSq (colligationU t *ᵥ x) = vecNormSq x := by
  have hpyth : stereoCos t ^ 2 + stereoSin t ^ 2 = 1 := stereo_pythagorean t
  have h0 : (colligationU t *ᵥ x) 0 = (stereoCos t : ℂ) * x 0 + (stereoSin t : ℂ) * x 1 := by
    simp [colligationU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (colligationU t *ᵥ x) 1 = -(stereoSin t : ℂ) * x 0 + (stereoCos t : ℂ) * x 1 := by
    simp [colligationU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  unfold vecNormSq
  rw [h0, h1]
  have hnsq : ∀ a : ℂ, ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := fun a => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnsq, hnsq, hnsq (x 0), hnsq (x 1)]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  linear_combination ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2) * hpyth

/-- Action of `M(t, z, w) = U(t) Δ(z, w)` on `ℂ²` satisfies `‖M x‖₂² = ‖z‖² ‖x₀‖² + ‖w‖² ‖x₁‖²`. -/
theorem colligationM_normSq (t : ℝ) (z w : ℂ) (x : Fin 2 → ℂ) :
    vecNormSq ((colligationU t * bidiscDelta z w) *ᵥ x) =
      ‖z‖ ^ 2 * ‖x 0‖ ^ 2 + ‖w‖ ^ 2 * ‖x 1‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, colligationU_isometry]
  have h0 : (bidiscDelta z w *ᵥ x) 0 = z * x 0 := by
    simp [bidiscDelta, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (bidiscDelta z w *ᵥ x) 1 = w * x 1 := by
    simp [bidiscDelta, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  unfold vecNormSq
  rw [h0, h1, norm_mul, norm_mul, mul_pow, mul_pow]

/-- Exact strict-contraction gap on the bidisc:
    `‖x‖₂² - ‖U(t) Δ(z, w) x‖₂² = (1 - ‖z‖²) ‖x₀‖² + (1 - ‖w‖²) ‖x₁‖²`. -/
theorem colligationM_contraction_gap (t : ℝ) (z w : ℂ) (x : Fin 2 → ℂ) :
    vecNormSq x - vecNormSq ((colligationU t * bidiscDelta z w) *ᵥ x) =
      (1 - ‖z‖ ^ 2) * ‖x 0‖ ^ 2 + (1 - ‖w‖ ^ 2) * ‖x 1‖ ^ 2 := by
  rw [colligationM_normSq]
  unfold vecNormSq
  ring

/-- Strict positivity of the contraction gap for every nonzero `x ∈ ℂ²` and `(z, w) ∈ 𝔻²`. -/
theorem colligationM_contraction_gap_pos (t : ℝ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    {x : Fin 2 → ℂ} (hx : x ≠ 0) :
    0 < vecNormSq x - vecNormSq ((colligationU t * bidiscDelta z w) *ᵥ x) := by
  rw [colligationM_contraction_gap]
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hw1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hpos : 0 < vecNormSq x :=
    lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm (mt (vecNormSq_eq_zero_iff x).mp hx))
  unfold vecNormSq at hpos
  by_cases hx0 : ‖x 0‖ ^ 2 = 0
  · have hx1 : 0 < ‖x 1‖ ^ 2 := by linarith
    nlinarith
  · have hx0p : 0 < ‖x 0‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hx0)
    nlinarith [sq_nonneg ‖x 1‖]

/-! ## Section 2: Unitary-Colligation Herglotz Function `N_t / D_t` & Positivity on `𝔻²` -/

/-- Numerator polynomial `N_t(z, w) = 1 + i s(t)(z + w) - z w` of the bidisc Herglotz function. -/
noncomputable def herglotzNum (t : ℝ) (z w : ℂ) : ℂ :=
  1 + Complex.I * (stereoSin t : ℂ) * (z + w) - z * w

/-- Denominator polynomial `D_t(z, w) = 1 - c(t)(z + w) + z w` of the bidisc Herglotz function. -/
noncomputable def herglotzDen (t : ℝ) (z w : ℂ) : ℂ :=
  1 - (stereoCos t : ℂ) * (z + w) + z * w

/-- Exact determinant identity `det(I - U(t) Δ(z, w)) = D_t(z, w)`. -/
theorem colligation_det_eq_herglotzDen (t : ℝ) (z w : ℂ) :
    Matrix.det ((1 : Matrix (Fin 2) (Fin 2) ℂ) - colligationU t * bidiscDelta z w) =
      herglotzDen t z w := by
  have hpyth : ((stereoCos t : ℂ)) ^ 2 + ((stereoSin t : ℂ)) ^ 2 = 1 := by
    exact_mod_cast stereo_pythagorean t
  rw [Matrix.det_fin_two]
  simp [herglotzDen, colligationU, bidiscDelta]
  linear_combination (z * w) * hpyth

/-- **Non-Vanishing on the Bidisc (`D_t(z, w) ≠ 0` on `𝔻²`)**:
    Proved directly from strict contractivity of `U(t) Δ(z, w)`. -/
theorem herglotzDen_ne_zero_on_bidisc (t : ℝ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    herglotzDen t z w ≠ 0 := by
  intro hD
  set A : Matrix (Fin 2) (Fin 2) ℂ := 1 - colligationU t * bidiscDelta z w
  have hdet : Matrix.det A = 0 := by
    rw [colligation_det_eq_herglotzDen]
    exact hD
  have hA00 : A 0 0 = 1 - (stereoCos t : ℂ) * z := by
    simp [A, colligationU, bidiscDelta]
  have hdet_exp : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
    rwa [Matrix.det_fin_two] at hdet
  have hc_abs : |stereoCos t| ≤ 1 := by
    have hsq : stereoCos t ^ 2 ≤ 1 := by nlinarith [stereo_pythagorean t, sq_nonneg (stereoSin t)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hcz : ‖(stereoCos t : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |stereoCos t| * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc_abs (norm_nonneg z)
      _ < 1 := by linarith
  have hA00_ne : A 0 0 ≠ 0 := by
    rw [hA00]
    intro heq
    have h1 : (stereoCos t : ℂ) * z = 1 := by linear_combination -heq
    rw [h1, norm_one] at hcz
    exact lt_irrefl 1 hcz
  let x : Fin 2 → ℂ := ![-A 0 1, A 0 0]
  have hx_ne : x ≠ 0 := by
    intro hx0
    have := congr_fun hx0 1
    simp [x] at this
    exact hA00_ne this
  have hAx : A *ᵥ x = 0 := by
    funext i
    fin_cases i
    · simp [x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination hdet_exp
  have hMx : (colligationU t * bidiscDelta z w) *ᵥ x = x := by
    have h1 : x - (colligationU t * bidiscDelta z w) *ᵥ x = 0 := by
      simpa [A, Matrix.sub_mulVec, Matrix.one_mulVec] using hAx
    exact (sub_eq_zero.mp h1).symm
  have hgap := colligationM_contraction_gap_pos t hz hw hx_ne
  rw [hMx, sub_self] at hgap
  exact lt_irrefl 0 hgap

/-- Unitary-colligation unit state vector `v = (1, i)ᵀ / √2` (stored scaled by `√2` as `vRaw = ![1, i]`). -/
def colligationVRaw : Fin 2 → ℂ := ![1, Complex.I]

/-- Explicit adjugate state vector `uRaw(t, z, w) = adj(I - U(t) Δ(z, w)) · vRaw` satisfying
    `(I - U(t) Δ(z, w)) · uRaw = D_t(z, w) • vRaw`. -/
noncomputable def colligationURaw (t : ℝ) (z w : ℂ) : Fin 2 → ℂ :=
  ![1 - (stereoCos t : ℂ) * w + Complex.I * (stereoSin t : ℂ) * w,
    Complex.I * (1 - (stereoCos t : ℂ) * z) - (stereoSin t : ℂ) * z]

/-- Exact resolvent equation `(I - M) · uRaw = D_t(z, w) • vRaw`. -/
theorem colligation_resolvent_eq (t : ℝ) (z w : ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - colligationU t * bidiscDelta z w) *ᵥ colligationURaw t z w =
      herglotzDen t z w • colligationVRaw := by
  have hpyth : ((stereoCos t : ℂ)) ^ 2 + ((stereoSin t : ℂ)) ^ 2 = 1 := by
    exact_mod_cast stereo_pythagorean t
  funext i
  fin_cases i
  · simp [colligationURaw, colligationVRaw, herglotzDen, colligationU, bidiscDelta,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (z * w) * hpyth
  · simp [colligationURaw, colligationVRaw, herglotzDen, colligationU, bidiscDelta,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (Complex.I * z * w) * hpyth

/-- **Exact Unitary-Colligation Herglotz Transfer Identity**:
    `⟪vRaw, (I + M) uRaw⟫ = 2 · N_t(z, w)`, which divides by `2 · D_t(z, w)` to give
    `vᴴ (I + U Δ) (I - U Δ)⁻¹ v = N_t(z, w) / D_t(z, w)`. -/
theorem unitary_colligation_herglotz_raw_eq (t : ℝ) (z w : ℂ) :
    vecInner colligationVRaw
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) + colligationU t * bidiscDelta z w) *ᵥ colligationURaw t z w) =
      2 * herglotzNum t z w := by
  have hpyth : stereoCos t ^ 2 + stereoSin t ^ 2 = 1 := stereo_pythagorean t
  apply Complex.ext <;>
    simp [vecInner, colligationVRaw, colligationURaw, herglotzNum, colligationU, bidiscDelta,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination (-2 * (z.re * w.re - z.im * w.im)) * hpyth
  · linear_combination (-2 * (z.re * w.im + z.im * w.re)) * hpyth

/-- Normalized unitary-colligation identity:
    with `u = D_t(z, w)⁻¹ • uRaw` solving `(I - M) u = vRaw`, we have
    `(1 / 2) * ⟪vRaw, (I + M) u⟫ = N_t(z, w) / D_t(z, w)`. -/
theorem unitary_colligation_herglotz_eq (t : ℝ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    let M := colligationU t * bidiscDelta z w
    let u := (herglotzDen t z w)⁻¹ • colligationURaw t z w
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - M) *ᵥ u = colligationVRaw ∧
      (1 / 2 : ℂ) * vecInner colligationVRaw (((1 : Matrix (Fin 2) (Fin 2) ℂ) + M) *ᵥ u) =
        herglotzNum t z w / herglotzDen t z w := by
  have hD : herglotzDen t z w ≠ 0 := herglotzDen_ne_zero_on_bidisc t hz hw
  constructor
  · rw [Matrix.mulVec_smul, colligation_resolvent_eq, smul_smul, inv_mul_cancel₀ hD, one_smul]
  · simp only [Matrix.mulVec_smul]
    have hlin : ∀ (c : ℂ) (x y : Fin 2 → ℂ), vecInner x (c • y) = c * vecInner x y := by
      intro c x y
      unfold vecInner
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin, unitary_colligation_herglotz_raw_eq]
    field_simp [hD]

/-- General operator-theoretic identity: for ANY vector `u ∈ ℂ²` and matrix `M`,
    `Re ⟪(I - M) u, (I + M) u⟫ = ‖u‖₂² - ‖M u‖₂²`. -/
theorem re_inner_one_sub_one_add (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) :
    (vecInner (((1 : Matrix (Fin 2) (Fin 2) ℂ) - M) *ᵥ u)
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) + M) *ᵥ u)).re =
      vecNormSq u - vecNormSq (M *ᵥ u) := by
  have hsub : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - M) *ᵥ u = u - M *ᵥ u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hadd : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + M) *ᵥ u = u + M *ᵥ u := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
  rw [hsub, hadd]
  unfold vecInner vecNormSq
  simp only [Pi.sub_apply, Pi.add_apply, map_sub]
  have hre : ∀ a b : ℂ,
      ((starRingEnd ℂ a - starRingEnd ℂ b) * (a + b)).re = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
    intro a b
    have hnsq : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hnsq a, hnsq b]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [Complex.add_re, hre (u 0) ((M *ᵥ u) 0), hre (u 1) ((M *ᵥ u) 1)]
  ring

/-- **Tier-1 Positive-Real-Part Theorem on the Bidisc (`Re(N_t / D_t) > 0` on `𝔻²`)**:
    For every `t : ℝ` and every `(z, w) ∈ 𝔻²`, the unitary-colligation Herglotz function
    `H_t(z, w) = N_t(z, w) / D_t(z, w)` has strictly positive real part! -/
theorem herglotz_re_pos_on_bidisc (t : ℝ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    0 < (herglotzNum t z w / herglotzDen t z w).re := by
  set M := colligationU t * bidiscDelta z w
  set u := (herglotzDen t z w)⁻¹ • colligationURaw t z w
  obtain ⟨hres, htr⟩ := unitary_colligation_herglotz_eq t hz hw
  change ((1 : Matrix (Fin 2) (Fin 2) ℂ) - M) *ᵥ u = colligationVRaw at hres
  change (1 / 2 : ℂ) * vecInner colligationVRaw (((1 : Matrix (Fin 2) (Fin 2) ℂ) + M) *ᵥ u) =
      herglotzNum t z w / herglotzDen t z w at htr
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, Matrix.mulVec_zero] at hres
    have h0 := congr_fun hres 0
    simp [colligationVRaw] at h0
  have hre_eq : (herglotzNum t z w / herglotzDen t z w).re =
      (1 / 2 : ℝ) * (vecNormSq u - vecNormSq (M *ᵥ u)) := by
    rw [← htr, ← hres]
    have hhalf : ((1 / 2 : ℂ) * vecInner ((1 - M) *ᵥ u) ((1 + M) *ᵥ u)).re =
        (1 / 2 : ℝ) * (vecInner ((1 - M) *ᵥ u) ((1 + M) *ᵥ u)).re := by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.re_ofReal_mul]
    rw [hhalf, re_inner_one_sub_one_add]
  rw [hre_eq]
  have hgap := colligationM_contraction_gap_pos t hz hw hu_ne
  linarith

/-! ## Section 3: Exact Cayley Transform, Schur Property on `𝔻²`, & Zero-Cancellation `G_E` Factorization -/

/-- Exact Cayley norm identity: `‖E + H‖² - ‖E - H‖² = 4 E · Re(H)`. -/
theorem cayley_norm_sq_diff (E : ℝ) (H : ℂ) :
    ‖(E : ℂ) + H‖ ^ 2 - ‖(E : ℂ) - H‖ ^ 2 = 4 * E * H.re := by
  have hnsq : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnsq, hnsq]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- General Cayley-transform theorem: if `E > 0` and `Re(H) > 0`, then `E + H ≠ 0` and
    `‖(E - H) / (E + H)‖ < 1`. -/
theorem cayley_norm_lt_one_of_re_pos {E : ℝ} (hE : 0 < E) {H : ℂ} (hH : 0 < H.re) :
    (E : ℂ) + H ≠ 0 ∧ ‖((E : ℂ) - H) / ((E : ℂ) + H)‖ < 1 := by
  have hre_pos : 0 < ((E : ℂ) + H).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hne : (E : ℂ) + H ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  refine ⟨hne, ?_⟩
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  have hdiff : ‖(E : ℂ) + H‖ ^ 2 - ‖(E : ℂ) - H‖ ^ 2 > 0 := by
    rw [cayley_norm_sq_diff]
    positivity
  nlinarith [norm_nonneg ((E : ℂ) - H), norm_nonneg ((E : ℂ) + H)]

/-- Breaker F's explicit finite rational Schur witness
    `f_E(z, w) = (E · D_t(z, w) - N_t(z, w)) / (E · D_t(z, w) + N_t(z, w))`. -/
noncomputable def schurWitness (t E : ℝ) (z w : ℂ) : ℂ :=
  ((E : ℂ) * herglotzDen t z w - herglotzNum t z w) /
    ((E : ℂ) * herglotzDen t z w + herglotzNum t z w)

/-- **Tier-1 Schur Class Membership Certificate on `𝔻²`**:
    For every `t : ℝ`, every `E > 0`, and every `(z, w) ∈ 𝔻²`, the denominator
    `E · D_t(z, w) + N_t(z, w)` is nonzero and `‖f_E(z, w)‖ < 1`. -/
theorem schur_witness_norm_lt_one_on_bidisc (t : ℝ) {E : ℝ} (hE : 0 < E)
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (E : ℂ) * herglotzDen t z w + herglotzNum t z w ≠ 0 ∧
      ‖schurWitness t E z w‖ < 1 := by
  have hD : herglotzDen t z w ≠ 0 := herglotzDen_ne_zero_on_bidisc t hz hw
  have hH : 0 < (herglotzNum t z w / herglotzDen t z w).re := herglotz_re_pos_on_bidisc t hz hw
  obtain ⟨hdenH, hltH⟩ := cayley_norm_lt_one_of_re_pos hE hH
  have hden_eq : (E : ℂ) * herglotzDen t z w + herglotzNum t z w =
      ((E : ℂ) + herglotzNum t z w / herglotzDen t z w) * herglotzDen t z w := by
    field_simp [hD]
  have hden_ne : (E : ℂ) * herglotzDen t z w + herglotzNum t z w ≠ 0 := by
    rw [hden_eq]
    exact mul_ne_zero hdenH hD
  refine ⟨hden_ne, ?_⟩
  have hf_eq : schurWitness t E z w =
      ((E : ℂ) - herglotzNum t z w / herglotzDen t z w) /
        ((E : ℂ) + herglotzNum t z w / herglotzDen t z w) := by
    unfold schurWitness
    field_simp [hD, hdenH]
  rw [hf_eq]
  exact hltH

/-- Exact `G_E` rational-recurrence parameters matching `build_59a_ub_cert.py` and Engine 2/3. -/
noncomputable def coeffA1 (t E : ℝ) : ℂ := ((E * stereoCos t : ℂ) - Complex.I * (stereoSin t : ℂ)) / ((E + 1 : ℝ) : ℂ)
noncomputable def coeffA2 (E : ℝ) : ℂ := ((E - 1 : ℝ) : ℂ) / ((E + 1 : ℝ) : ℂ)
noncomputable def coeffB1 (t E : ℝ) : ℂ := (-2 * (E : ℂ) * ((stereoCos t : ℂ) + Complex.I * (stereoSin t : ℂ))) / ((E + 1 : ℝ) : ℂ)
noncomputable def coeffB2 (E : ℝ) : ℂ := (4 * (E : ℂ)) / ((E + 1 : ℝ) : ℂ)

/-- Denominator polynomial `Q_E(z, w) = 1 - a₁(z + w) + a₂ z w` of the scaled series `G_E`. -/
noncomputable def gDen (t E : ℝ) (z w : ℂ) : ℂ :=
  1 - coeffA1 t E * (z + w) + coeffA2 E * (z * w)

/-- Numerator polynomial `P_E(z, w) = b₁(z + w) + b₂ z w` of the scaled series `G_E`. -/
noncomputable def gNum (t E : ℝ) (z w : ℂ) : ℂ :=
  coeffB1 t E * (z + w) + coeffB2 E * (z * w)

/-- Exact denominator scaling identity `(E + 1) · Q_E(z, w) = E · D_t(z, w) + N_t(z, w)`. -/
theorem gDen_mul_eq (t E : ℝ) (hE : E + 1 ≠ 0) (z w : ℂ) :
    ((E + 1 : ℝ) : ℂ) * gDen t E z w = (E : ℂ) * herglotzDen t z w + herglotzNum t z w := by
  unfold gDen coeffA1 coeffA2 herglotzDen herglotzNum
  have hEc : (E : ℂ) + 1 ≠ 0 := by exact_mod_cast hE
  push_cast
  field_simp [hEc]
  ring

/-- **Exact Zero-Cancellation `G_E` Factorization Identity**:
    `f_E(z, w) = (E - 1) / (E + 1) + (1 / (E + 1)) · (P_E(z, w) / Q_E(z, w))`. -/
theorem cayley_G_factorization (t : ℝ) {E : ℝ} (hE : 0 < E)
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    gDen t E z w ≠ 0 ∧
      schurWitness t E z w =
        ((E - 1 : ℝ) : ℂ) / ((E + 1 : ℝ) : ℂ) +
          (1 / ((E + 1 : ℝ) : ℂ)) * (gNum t E z w / gDen t E z w) := by
  have hEp1 : E + 1 ≠ 0 := by linarith
  have hEp1c : (E : ℂ) + 1 ≠ 0 := by exact_mod_cast hEp1
  have hden_ne : (E : ℂ) * herglotzDen t z w + herglotzNum t z w ≠ 0 :=
    (schur_witness_norm_lt_one_on_bidisc t hE hz hw).1
  have hgDen_ne : gDen t E z w ≠ 0 := by
    intro h0
    have := gDen_mul_eq t E hEp1 z w
    rw [h0, mul_zero] at this
    exact hden_ne this.symm
  refine ⟨hgDen_ne, ?_⟩
  unfold schurWitness
  rw [← gDen_mul_eq t E hEp1 z w]
  have hnum_eq : ((E : ℂ) * herglotzDen t z w - herglotzNum t z w) =
      ((E : ℂ) - 1) * gDen t E z w + gNum t E z w := by
    unfold gNum gDen coeffA1 coeffA2 coeffB1 coeffB2 herglotzDen herglotzNum
    push_cast
    field_simp [hEp1c]
    ring
  rw [hnum_eq]
  push_cast
  field_simp [hEp1c, hgDen_ne]

/-- **Exact Majorant-Excess Equivalence (`f_E` vs `G_E`)**:
    When `E > 1`, `f_{0,0} = (E - 1) / (E + 1) > 0`, and `f_{j,k} = (G_E)_{j,k} / (E + 1)` for
    `(j, k) ≠ (0, 0)`, the finite majorant excess satisfies
    `∑_{(j,k) ∈ insert (0,0) S} ‖f_{j,k}‖ r^{j+k} - 1 = (1 / (E + 1)) · (∑_{(j,k) ∈ S} ‖(G_E)_{j,k}‖ r^{j+k} - 2)`. -/
theorem schur_majorant_excess_eq_G_excess {E r : ℝ} (hE : 1 < E)
    (S : Finset (ℕ × ℕ)) (h0 : (0, 0) ∉ S) (gCoeff : ℕ × ℕ → ℂ) :
    let fCoeff : ℕ × ℕ → ℂ := fun p =>
      if p = (0, 0) then ((E - 1 : ℝ) : ℂ) / ((E + 1 : ℝ) : ℂ)
      else gCoeff p / ((E + 1 : ℝ) : ℂ)
    (∑ p ∈ insert (0, 0) S, ‖fCoeff p‖ * r ^ (p.1 + p.2)) - 1 =
      (1 / (E + 1)) * ((∑ p ∈ S, ‖gCoeff p‖ * r ^ (p.1 + p.2)) - 2) := by
  intro fCoeff
  rw [Finset.sum_insert h0]
  have hEp1 : 0 < E + 1 := by linarith
  have hEm1 : 0 ≤ E - 1 := by linarith
  have h0term : ‖fCoeff (0, 0)‖ * r ^ (0 + 0) = (E - 1) / (E + 1) := by
    simp only [fCoeff, ↓reduceIte, add_zero, pow_zero, mul_one, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hEm1, abs_of_pos hEp1]
  have hSterm : ∑ p ∈ S, ‖fCoeff p‖ * r ^ (p.1 + p.2) =
      (1 / (E + 1)) * ∑ p ∈ S, ‖gCoeff p‖ * r ^ (p.1 + p.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : p ≠ (0, 0) := fun h => h0 (h ▸ hp)
    simp only [fCoeff, hp0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hEp1]
    ring
  rw [h0term, hSterm]
  field_simp [ne_of_gt hEp1]
  ring

/-- Strict majorant-threshold equivalence: `∑ |f_{jk}| r^{j+k} > 1 ↔ ∑_{S} |(G_E)_{jk}| r^{j+k} > 2`. -/
theorem schur_majorant_excess_iff_G_excess {E r : ℝ} (hE : 1 < E)
    (S : Finset (ℕ × ℕ)) (h0 : (0, 0) ∉ S) (gCoeff : ℕ × ℕ → ℂ) :
    let fCoeff : ℕ × ℕ → ℂ := fun p =>
      if p = (0, 0) then ((E - 1 : ℝ) : ℂ) / ((E + 1 : ℝ) : ℂ)
      else gCoeff p / ((E + 1 : ℝ) : ℂ)
    1 < ∑ p ∈ insert (0, 0) S, ‖fCoeff p‖ * r ^ (p.1 + p.2) ↔
      2 < ∑ p ∈ S, ‖gCoeff p‖ * r ^ (p.1 + p.2) := by
  intro fCoeff
  have hEq := schur_majorant_excess_eq_G_excess (r := r) hE S h0 gCoeff
  have hEp1 : 0 < E + 1 := by linarith
  have hinv : 0 < 1 / (E + 1) := div_pos one_pos hEp1
  constructor
  · intro hlt
    have hpos : 0 < (1 / (E + 1)) * ((∑ p ∈ S, ‖gCoeff p‖ * r ^ (p.1 + p.2)) - 2) := by
      linarith
    have hsub : 0 < (∑ p ∈ S, ‖gCoeff p‖ * r ^ (p.1 + p.2)) - 2 :=
      pos_of_mul_pos_right hpos (le_of_lt hinv)
    linarith
  · intro hlt
    have hpos : 0 < (1 / (E + 1)) * ((∑ p ∈ S, ‖gCoeff p‖ * r ^ (p.1 + p.2)) - 2) :=
      mul_pos hinv (by linarith)
    linarith

/-! ## Section 4: Bidisc Schur Power-Series Class, Bohr Radius `K_2`, & Boas–Khavinson `K_2 ≤ 1 / 3` -/

/-- Finite Bohr majorant partial sum `M_S(c, r) = ∑_{(j, k) ∈ S} ‖c_{j,k}‖ r^{j+k}`. -/
noncomputable def bohrMajorant (c : ℕ × ℕ → ℂ) (S : Finset (ℕ × ℕ)) (r : ℝ) : ℝ :=
  ∑ p ∈ S, ‖c p‖ * r ^ (p.1 + p.2)

/-- A bidisc Schur power series `f(z, w) = ∑_{j, k} c_{j, k} z^j w^k` converging on `𝔻²`
    with supremum norm bounded by `1` throughout `𝔻²`. -/
structure BidiscSchurSeries where
  coeff : ℕ × ℕ → ℂ
  eval : ℂ → ℂ → ℂ
  hasSum_on_bidisc : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
    HasSum (fun p : ℕ × ℕ => coeff p * z ^ p.1 * w ^ p.2) (eval z w)
  norm_le_one : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → ‖eval z w‖ ≤ 1

/-- A radius `r ≥ 0` is Bohr-admissible for `𝔻²` if every bidisc Schur series has all finite
    majorant partial sums bounded by `1` at radius `r`. -/
def IsBohrAdmissible (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ (f : BidiscSchurSeries) (S : Finset (ℕ × ℕ)), bohrMajorant f.coeff S r ≤ 1

/-- The bidisc Bohr radius `K_2 = sup {r ≥ 0 : IsBohrAdmissible r}`. -/
noncomputable def bidiscBohrRadius : ℝ :=
  sSup {r : ℝ | IsBohrAdmissible r}

theorem bohrMajorant_mono_radius {c : ℕ × ℕ → ℂ} {S : Finset (ℕ × ℕ)} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    bohrMajorant c S r₁ ≤ bohrMajorant c S r₂ := by
  unfold bohrMajorant
  refine Finset.sum_le_sum fun p _ => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ h12 _) (norm_nonneg _)

theorem isBohrAdmissible_zero : IsBohrAdmissible 0 := by
  refine ⟨le_refl 0, fun f S => ?_⟩
  have hsum0 := f.hasSum_on_bidisc 0 0 (by simp) (by simp)
  have hcoeff0 : f.coeff (0, 0) = f.eval 0 0 := by
    have hsingle : HasSum (fun p : ℕ × ℕ => f.coeff p * (0 : ℂ) ^ p.1 * (0 : ℂ) ^ p.2)
        (f.coeff (0, 0)) := by
      convert hasSum_ite_eq (0, 0) (f.coeff (0, 0)) using 1
      ext ⟨j, k⟩
      cases j <;> cases k <;> simp
    exact hsingle.unique hsum0
  have hnorm0 : ‖f.coeff (0, 0)‖ ≤ 1 := by
    rw [hcoeff0]
    exact f.norm_le_one 0 0 (by simp) (by simp)
  unfold bohrMajorant
  by_cases hmem : (0, 0) ∈ S
  · have hsum_eq : ∑ p ∈ S, ‖f.coeff p‖ * (0 : ℝ) ^ (p.1 + p.2) = ‖f.coeff (0, 0)‖ := by
      rw [Finset.sum_eq_single (0, 0)]
      · simp
      · intro p _ hp
        have hpos : p.1 + p.2 ≠ 0 := by
          intro h0
          apply hp
          ext <;> omega
        simp [zero_pow hpos]
      · intro hnot
        exact absurd hmem hnot
    rw [hsum_eq]
    exact hnorm0
  · have hsum_eq : ∑ p ∈ S, ‖f.coeff p‖ * (0 : ℝ) ^ (p.1 + p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp0 : p ≠ (0, 0) := fun h => hmem (h ▸ hp)
      have hpos : p.1 + p.2 ≠ 0 := by
        intro h0
        apply hp0
        ext <;> omega
      simp [zero_pow hpos]
    rw [hsum_eq]
    norm_num

/-- **Finite-Majorant Upper Bound Principle (`K_2 ≤ r`)**:
    If a single bidisc Schur series `f` has a finite majorant partial sum strictly exceeding `1`
    at `r ≥ 0`, then `K_2 ≤ r`. -/
theorem bohrRadius_le_of_finite_majorant_gt_one (f : BidiscSchurSeries) (S : Finset (ℕ × ℕ))
    {r : ℝ} (hr : 0 ≤ r) (hgt : 1 < bohrMajorant f.coeff S r) :
    bidiscBohrRadius ≤ r := by
  unfold bidiscBohrRadius
  refine csSup_le ⟨0, isBohrAdmissible_zero⟩ ?_
  intro x hx
  by_contra hlt
  push Not at hlt
  have hmono := bohrMajorant_mono_radius hr (le_of_lt hlt) (c := f.coeff) (S := S)
  have hle := hx.2 f S
  linarith

/-- Continuity of any finite majorant polynomial `r ↦ bohrMajorant c S r`. -/
theorem continuous_bohrMajorant (c : ℕ × ℕ → ℂ) (S : Finset (ℕ × ℕ)) :
    Continuous (fun r : ℝ => bohrMajorant c S r) := by
  unfold bohrMajorant
  refine continuous_finsetSum S fun p _ => ?_
  exact continuous_const.mul (continuous_pow (p.1 + p.2))

/-- **Strict Finite-Majorant Upper Bound Principle (`K_2 < r`)**:
    If `1 < bohrMajorant f.coeff S r` with `r > 0`, continuity of the finite polynomial
    `bohrMajorant f.coeff S` yields `0 ≤ r₀ < r` still exceeding `1`, hence `K_2 ≤ r₀ < r`! -/
theorem bohrRadius_lt_of_finite_majorant_gt_one (f : BidiscSchurSeries) (S : Finset (ℕ × ℕ))
    {r : ℝ} (hr : 0 < r) (hgt : 1 < bohrMajorant f.coeff S r) :
    bidiscBohrRadius < r := by
  have hcont : ContinuousAt (fun x : ℝ => bohrMajorant f.coeff S x) r :=
    (continuous_bohrMajorant f.coeff S).continuousAt
  have hopen : {x : ℝ | 1 < bohrMajorant f.coeff S x} ∈ nhds r :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds hgt)
  rw [Metric.mem_nhds_iff] at hopen
  obtain ⟨δ, hδ, hball⟩ := hopen
  let ε := min (δ / 2) (r / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_r : ε ≤ r / 2 := min_le_right _ _
  let r₀ := r - ε
  have hr₀_nonneg : 0 ≤ r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < r := by dsimp [r₀]; linarith
  have hr₀_mem : r₀ ∈ Metric.ball r δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : r₀ - r = -ε := by dsimp [r₀]; ring
    rw [this, abs_neg, abs_of_pos hε_pos]
    exact hε_lt_δ
  have hr₀_gt : 1 < bohrMajorant f.coeff S r₀ := hball hr₀_mem
  have hle : bidiscBohrRadius ≤ r₀ := bohrRadius_le_of_finite_majorant_gt_one f S hr₀_nonneg hr₀_gt
  linarith

/-! ### Explicit Möbius–Blaschke Schur Family & Unconditional Boas–Khavinson Proof `K_2 ≤ 1 / 3` -/

/-- Taylor coefficients of the 1D Möbius–Blaschke function `g_a(z, w) = (a - z) / (1 - a z)`. -/
def mobiusCoeff (a : ℝ) : ℕ × ℕ → ℂ
  | (0, 0) => (a : ℂ)
  | (k + 1, 0) => -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ k
  | (_, _ + 1) => 0

/-- Exact Blaschke norm identity: `‖1 - a z‖² - ‖a - z‖² = (1 - a²)(1 - ‖z‖²)`. -/
theorem blaschke_norm_sq_diff (a : ℝ) (z : ℂ) :
    ‖(1 : ℂ) - (a : ℂ) * z‖ ^ 2 - ‖(a : ℂ) - z‖ ^ 2 = (1 - a ^ 2) * (1 - ‖z‖ ^ 2) := by
  have hnsq : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnsq, hnsq, hnsq z]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For `a ∈ (0, 1)`, `g_a(z, w) = (a - z) / (1 - a z)` is a genuine `BidiscSchurSeries`. -/
noncomputable def mobiusBidiscSchur (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : BidiscSchurSeries where
  coeff := mobiusCoeff a
  eval := fun z _ => ((a : ℂ) - z) / (1 - (a : ℂ) * z)
  hasSum_on_bidisc := fun z w hz _ => by
    have haz_norm : ‖(a : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      nlinarith [norm_nonneg z]
    have hgeom : HasSum (fun k : ℕ => ((a : ℂ) * z) ^ k) (1 - (a : ℂ) * z)⁻¹ :=
      hasSum_geometric_of_norm_lt_one haz_norm
    have htail : HasSum (fun k : ℕ => -((1 - a ^ 2 : ℝ) : ℂ) * z * ((a : ℂ) * z) ^ k)
        (-((1 - a ^ 2 : ℝ) : ℂ) * z * (1 - (a : ℂ) * z)⁻¹) :=
      hgeom.mul_left _
    have hden_ne : (1 : ℂ) - (a : ℂ) * z ≠ 0 := by
      intro h0
      have h1 : (a : ℂ) * z = 1 := by linear_combination -h0
      rw [h1, norm_one] at haz_norm
      exact lt_irrefl 1 haz_norm
    have hval_eq : (a : ℂ) + (-((1 - a ^ 2 : ℝ) : ℂ) * z * (1 - (a : ℂ) * z)⁻¹) =
        ((a : ℂ) - z) / (1 - (a : ℂ) * z) := by
      push_cast
      field_simp [hden_ne]
      ring
    -- Lift 1D `HasSum` over `ℕ` along the injection `n ↦ (n, 0)` into `ℕ × ℕ`
    have h1d : HasSum (fun n : ℕ => mobiusCoeff a (n, 0) * z ^ n)
        (((a : ℂ) - z) / (1 - (a : ℂ) * z)) := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      have hshift : (fun k : ℕ => mobiusCoeff a (k + 1, 0) * z ^ (k + 1)) =
          (fun k : ℕ => -((1 - a ^ 2 : ℝ) : ℂ) * z * ((a : ℂ) * z) ^ k) := by
        funext k
        simp only [mobiusCoeff, pow_succ, mul_pow]
        ring
      rw [hshift]
      have hzero : mobiusCoeff a (0, 0) * z ^ 0 = (a : ℂ) := by simp [mobiusCoeff]
      rw [hzero]
      have hsub_eq : ((a : ℂ) - z) / (1 - (a : ℂ) * z) - (a : ℂ) =
          -((1 - a ^ 2 : ℝ) : ℂ) * z * (1 - (a : ℂ) * z)⁻¹ := by
        rw [← hval_eq]; ring
      rw [hsub_eq]
      exact htail
    have hinj : Function.Injective (fun n : ℕ => (n, (0 : ℕ))) := fun _ _ h => (Prod.mk.inj h).1
    have hzero_out : ∀ p : ℕ × ℕ, p ∉ Set.range (fun n : ℕ => (n, (0 : ℕ))) →
        mobiusCoeff a p * z ^ p.1 * w ^ p.2 = 0 := by
      rintro ⟨j, k⟩ hnot
      cases k with
      | zero => exact absurd ⟨j, rfl⟩ hnot
      | succ k' => simp [mobiusCoeff]
    rw [← Function.Injective.hasSum_iff hinj hzero_out]
    simpa only [Function.comp_def, pow_zero, mul_one] using h1d
  norm_le_one := fun z _ hz _ => by
    have haz : ‖(a : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      nlinarith [norm_nonneg z]
    have hden : (1 : ℂ) - (a : ℂ) * z ≠ 0 := by
      intro h0
      have h1 : (a : ℂ) * z = 1 := by linear_combination -h0
      rw [h1, norm_one] at haz
      exact lt_irrefl 1 haz
    rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
    have hdiff : 0 < ‖(1 : ℂ) - (a : ℂ) * z‖ ^ 2 - ‖(a : ℂ) - z‖ ^ 2 := by
      rw [blaschke_norm_sq_diff]
      have h1 : 0 < 1 - a ^ 2 := by nlinarith
      have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      exact mul_pos h1 h2
    nlinarith [norm_nonneg ((a : ℂ) - z), norm_nonneg ((1 : ℂ) - (a : ℂ) * z)]

/-- Exact closed-form evaluation of the degree-`N` Bohr majorant of the Möbius–Blaschke witness. -/
theorem mobius_bohrMajorant_eq {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (har : a * r ≠ 1)
    (N : ℕ) :
    let S := (Finset.range (N + 1)).image (fun n : ℕ => (n, (0 : ℕ)))
    bohrMajorant (mobiusCoeff a) S r =
      a + (1 - a ^ 2) * r * ((1 - (a * r) ^ N) / (1 - a * r)) := by
  intro S
  unfold bohrMajorant
  have hinj : Set.InjOn (fun n : ℕ => (n, (0 : ℕ))) (Finset.range (N + 1) : Set ℕ) :=
    fun _ _ _ _ h => (Prod.mk.inj h).1
  rw [Finset.sum_image hinj, Finset.sum_range_succ']
  simp only [mobiusCoeff, add_zero, pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha0]
  have htail : ∑ k ∈ Finset.range N, ‖-((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ k‖ * r ^ (k + 1) =
      (1 - a ^ 2) * r * ∑ k ∈ Finset.range N, (a * r) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
    rw [norm_mul, norm_neg, Complex.norm_real, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1a, abs_of_pos ha0,
      pow_succ, mul_pow]
    ring
  rw [htail, geom_sum_eq har]
  have hneg : ((a * r) ^ N - 1) / (a * r - 1) = (1 - (a * r) ^ N) / (1 - a * r) := by
    have h1 : a * r - 1 ≠ 0 := sub_ne_zero.mpr har
    have h2 : 1 - a * r ≠ 0 := sub_ne_zero.mpr har.symm
    field_simp [h1, h2]
    ring
  rw [hneg]
  ring

/-- **Tier-1 Boas–Khavinson Upper Bound Theorem (`K_2 ≤ 1 / 3`)**:
    For every `r > 1 / 3`, there exist explicit `a ∈ (0, 1)` and finite cutoff `N : ℕ` such that
    the Möbius–Blaschke Schur witness `g_a(z, w) = (a - z)/(1 - a z)` has finite majorant strictly
    greater than `1` at `r`, proving unconditionally `bidiscBohrRadius ≤ 1 / 3`. -/
theorem boas_khavinson_K2_le_one_third : bidiscBohrRadius ≤ 1 / 3 := by
  by_contra hlt
  push Not at hlt
  -- Pick `r` strictly between `1 / 3` and `min bidiscBohrRadius 1`
  let r := (1 / 3 + min bidiscBohrRadius 1) / 2
  have hr_gt : (1 : ℝ) / 3 < r := by
    dsimp [r]
    have hmin : (1 : ℝ) / 3 < min bidiscBohrRadius 1 := lt_min hlt (by norm_num)
    linarith
  have hr_lt_K2 : r < bidiscBohrRadius := by
    dsimp [r]
    have hmin : min bidiscBohrRadius 1 ≤ bidiscBohrRadius := min_le_left _ _
    have hmin_gt : (1 : ℝ) / 3 < min bidiscBohrRadius 1 := lt_min hlt (by norm_num)
    linarith
  have hr_lt_one : r < 1 := by
    dsimp [r]
    have hmin : min bidiscBohrRadius 1 ≤ 1 := min_le_right _ _
    linarith
  have hr_pos : 0 < r := by linarith
  -- Choose `a = (1 + (1 - r) / (2 * r)) / 2`, which satisfies `(1 - r)/(2r) < a < 1` and `a > 0`
  let a := (1 + (1 - r) / (2 * r)) / 2
  have hlow_lt_one : (1 - r) / (2 * r) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hlow_pos : 0 < (1 - r) / (2 * r) := div_pos (by linarith) (by linarith)
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have har_pos : 0 < a * r := mul_pos ha0 hr_pos
  have har_lt_one : a * r < 1 := by nlinarith
  have har_ne : a * r ≠ 1 := ne_of_lt har_lt_one
  -- Asymptotic majorant limit is `a + (1 - a²) r / (1 - a r) > 1` because `(1 + 2a) r > 1`
  have hgap_num : 1 < (1 + 2 * a) * r := by
    have ha_gt : (1 - r) / (2 * r) < a := by dsimp [a]; linarith
    have hmul : 1 - r < 2 * r * a := by
      have h2r : 0 < 2 * r := by linarith
      exact (div_lt_iff₀ h2r).mp ha_gt |> fun h => by linarith
    linarith
  have hlim_gt : 1 < a + (1 - a ^ 2) * r / (1 - a * r) := by
    have hden : 0 < 1 - a * r := by linarith
    have h1a : 0 < 1 - a := by linarith
    have heq : a + (1 - a ^ 2) * r / (1 - a * r) - 1 =
        (1 - a) * ((1 + 2 * a) * r - 1) / (1 - a * r) := by
      field_simp [ne_of_gt hden]
      ring
    have hpos : 0 < (1 - a) * ((1 + 2 * a) * r - 1) / (1 - a * r) :=
      div_pos (mul_pos h1a (by linarith)) hden
    linarith
  -- Since `(a * r)^N → 0`, pick `N` making `M_N(a, r) > 1`
  have hcoeff_pos : 0 < (1 - a ^ 2) * r / (1 - a * r) :=
    div_pos (mul_pos (by nlinarith) hr_pos) (by linarith)
  let δ := (a + (1 - a ^ 2) * r / (1 - a * r) - 1) / ((1 - a ^ 2) * r / (1 - a * r))
  have hδ_pos : 0 < δ := div_pos (by linarith) hcoeff_pos
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ_pos har_lt_one
  let S := (Finset.range (N + 1)).image (fun n : ℕ => (n, (0 : ℕ)))
  have hM_gt : 1 < bohrMajorant (mobiusBidiscSchur a ha0 ha1).coeff S r := by
    change 1 < bohrMajorant (mobiusCoeff a) S r
    rw [mobius_bohrMajorant_eq ha0 ha1 har_ne N]
    have hsub : (1 - a ^ 2) * r * ((1 - (a * r) ^ N) / (1 - a * r)) =
        (1 - a ^ 2) * r / (1 - a * r) - ((1 - a ^ 2) * r / (1 - a * r)) * (a * r) ^ N := by
      ring
    rw [hsub]
    have hmul_lt : ((1 - a ^ 2) * r / (1 - a * r)) * (a * r) ^ N <
        a + (1 - a ^ 2) * r / (1 - a * r) - 1 := by
      calc ((1 - a ^ 2) * r / (1 - a * r)) * (a * r) ^ N
          < ((1 - a ^ 2) * r / (1 - a * r)) * δ := mul_lt_mul_of_pos_left hN hcoeff_pos
        _ = a + (1 - a ^ 2) * r / (1 - a * r) - 1 := by
          dsimp [δ]
          exact mul_div_cancel₀ _ (ne_of_gt hcoeff_pos)
    linarith
  have hK2_le : bidiscBohrRadius ≤ r :=
    bohrRadius_le_of_finite_majorant_gt_one (mobiusBidiscSchur a ha0 ha1) S (le_of_lt hr_pos) hM_gt
  linarith

/-! ## Section 5: Pure-Integer Outward-Rounded Interval & `Nat.sqrt` Soundness (Engine 2 Audit) -/

/-- Soundness of outward-rounded integer floor division `⌊a / B⌋ ≤ (a : ℝ) / B` for `B > 0`. -/
theorem int_ediv_le_real_div (a : ℤ) {B : ℤ} (hB : 0 < B) :
    ((a / B : ℤ) : ℝ) ≤ (a : ℝ) / (B : ℝ) := by
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  rw [le_div_iff₀ hBr]
  have hmul : (a / B) * B ≤ a := by
    have hmod : 0 ≤ a % B := Int.emod_nonneg a (ne_of_gt hB)
    have hdiv := Int.mul_ediv_add_emod a B
    linarith
  have hmul' : ((a / B : ℤ) : ℝ) * (B : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  exact hmul'

/-- Soundness of outward-rounded integer ceiling division `(a : ℝ) / B ≤ -⌊(-a) / B⌋` for `B > 0`. -/
theorem real_div_le_neg_int_ediv (a : ℤ) {B : ℤ} (hB : 0 < B) :
    (a : ℝ) / (B : ℝ) ≤ ((-((-a) / B) : ℤ) : ℝ) := by
  have h := int_ediv_le_real_div (-a) hB
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

/-- Soundness of `min_abs_iv`: if `x ∈ [lo / B, hi / B]` and `m ≤ |x| * B`, specifically
    `0 ≤ m` and (`0 < lo → m ≤ lo`) and (`hi < 0 → m ≤ -hi`) and (`lo ≤ 0 ≤ hi → m = 0`),
    then `(m : ℝ) / B ≤ |x|`. -/
def minAbsIv (lo hi : ℤ) : ℕ :=
  if lo ≤ 0 ∧ 0 ≤ hi then 0 else min lo.natAbs hi.natAbs

theorem minAbsIv_sound {lo hi B : ℤ} (hB : 0 < B) {x : ℝ}
    (hlo : (lo : ℝ) / (B : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ) / (B : ℝ)) :
    ((minAbsIv lo hi : ℕ) : ℝ) / (B : ℝ) ≤ |x| := by
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  unfold minAbsIv
  split_ifs with h0
  · simp [abs_nonneg]
  · rw [div_le_iff₀ hBr]
    by_cases hpos : 0 < lo
    · have hlo_nonneg : 0 ≤ lo := le_of_lt hpos
      have hx_nonneg : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast hlo_nonneg) (le_of_lt hBr)) hlo
      rw [abs_of_nonneg hx_nonneg]
      have hmin_le : ((min lo.natAbs hi.natAbs : ℕ) : ℝ) ≤ (lo : ℝ) := by
        have h1 : min lo.natAbs hi.natAbs ≤ lo.natAbs := min_le_left _ _
        have h2 : (lo.natAbs : ℤ) = lo := Int.natAbs_of_nonneg hlo_nonneg
        have h3 : ((min lo.natAbs hi.natAbs : ℕ) : ℤ) ≤ lo := by omega
        have h4 : (((min lo.natAbs hi.natAbs : ℕ) : ℤ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h3
        simpa using h4
      have hlo' : (lo : ℝ) ≤ x * (B : ℝ) := (div_le_iff₀ hBr).mp hlo
      linarith
    · have hlo_le : lo ≤ 0 := not_lt.mp hpos
      have hhi_neg : hi < 0 := by omega
      have hx_nonpos : x ≤ 0 :=
        le_trans hhi (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hhi_neg) (le_of_lt hBr))
      rw [abs_of_nonpos hx_nonpos]
      have hmin_le : ((min lo.natAbs hi.natAbs : ℕ) : ℝ) ≤ -(hi : ℝ) := by
        have h1 : min lo.natAbs hi.natAbs ≤ hi.natAbs := min_le_right _ _
        have h2 : (hi.natAbs : ℤ) = -hi := Int.ofNat_natAbs_of_nonpos (le_of_lt hhi_neg)
        have h3 : ((min lo.natAbs hi.natAbs : ℕ) : ℤ) ≤ -hi := by omega
        have h4 : (((min lo.natAbs hi.natAbs : ℕ) : ℤ) : ℝ) ≤ ((-hi : ℤ) : ℝ) := by exact_mod_cast h3
        simpa using h4
      have hhi' : x * (B : ℝ) ≤ (hi : ℝ) := (le_div_iff₀ hBr).mp hhi
      linarith

/-- Soundness of integer square-root magnitude lower bound (`math.isqrt(ar^2 + ai^2) / B ≤ ‖z‖`). -/
theorem isqrt_norm_lower_bound {ar ai : ℕ} {B : ℝ} (hB : 0 < B) {z : ℂ}
    (hre : (ar : ℝ) / B ≤ |z.re|) (him : (ai : ℝ) / B ≤ |z.im|) :
    ((Nat.sqrt (ar ^ 2 + ai ^ 2) : ℕ) : ℝ) / B ≤ ‖z‖ := by
  have hsq_nat : (Nat.sqrt (ar ^ 2 + ai ^ 2)) ^ 2 ≤ ar ^ 2 + ai ^ 2 := by
    rw [sq]
    exact Nat.sqrt_le (ar ^ 2 + ai ^ 2)
  have hsq_real : ((Nat.sqrt (ar ^ 2 + ai ^ 2) : ℕ) : ℝ) ^ 2 ≤ (ar : ℝ) ^ 2 + (ai : ℝ) ^ 2 := by
    exact_mod_cast hsq_nat
  have hre_sq : ((ar : ℝ) / B) ^ 2 ≤ z.re ^ 2 := by
    have h1 : ((ar : ℝ) / B) ^ 2 ≤ |z.re| ^ 2 := by
      nlinarith [div_nonneg (Nat.cast_nonneg ar) (le_of_lt hB), abs_nonneg z.re]
    rwa [sq_abs] at h1
  have him_sq : ((ai : ℝ) / B) ^ 2 ≤ z.im ^ 2 := by
    have h1 : ((ai : ℝ) / B) ^ 2 ≤ |z.im| ^ 2 := by
      nlinarith [div_nonneg (Nat.cast_nonneg ai) (le_of_lt hB), abs_nonneg z.im]
    rwa [sq_abs] at h1
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hle_sq : (((Nat.sqrt (ar ^ 2 + ai ^ 2) : ℕ) : ℝ) / B) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hnorm_sq, div_pow]
    have hdiv : ((ar : ℝ) ^ 2 + (ai : ℝ) ^ 2) / B ^ 2 = ((ar : ℝ) / B) ^ 2 + ((ai : ℝ) / B) ^ 2 := by
      field_simp [ne_of_gt hB]
    calc ((Nat.sqrt (ar ^ 2 + ai ^ 2) : ℕ) : ℝ) ^ 2 / B ^ 2
        ≤ ((ar : ℝ) ^ 2 + (ai : ℝ) ^ 2) / B ^ 2 :=
          div_le_div_of_nonneg_right hsq_real (sq_nonneg B)
      _ = ((ar : ℝ) / B) ^ 2 + ((ai : ℝ) / B) ^ 2 := hdiv
      _ ≤ z.re ^ 2 + z.im ^ 2 := add_le_add hre_sq him_sq
  nlinarith [div_nonneg (Nat.cast_nonneg (Nat.sqrt (ar ^ 2 + ai ^ 2))) (le_of_lt hB), norm_nonneg z]

/-- **Master Pure-Integer Certificate Soundness Theorem (Engine 2)**:
    If each degree-`d` shell lower bound `sdLo d / B ≤ ∑_{j+k=d} ‖(G_E)_{jk}‖` and power lower
    bound `rPow d / B ≤ r^d` satisfy `2 * B < ∑_{d=1}^{N} ⌊sdLo d * rPow d / B⌋`, then the exact
    real `G_E` majorant sum strictly exceeds `2` (and hence the finite Schur majorant of `f_E`
    strictly exceeds `1`, certifying `K_2 < r`). -/
theorem scaled_majorant_floor_sound {B : ℕ} (hB : 0 < B) (N : ℕ)
    (sdLo rPow : ℕ → ℕ) (shellSum : ℕ → ℝ) (r : ℝ)
    (hsd : ∀ d ∈ Finset.Icc 1 N, (sdLo d : ℝ) / (B : ℝ) ≤ shellSum d)
    (hrp : ∀ d ∈ Finset.Icc 1 N, (rPow d : ℝ) / (B : ℝ) ≤ r ^ d)
    (hcert : 2 * B < ∑ d ∈ Finset.Icc 1 N, (sdLo d * rPow d) / B) :
    2 < ∑ d ∈ Finset.Icc 1 N, shellSum d * r ^ d := by
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hcert_r : (2 * B : ℝ) < ∑ d ∈ Finset.Icc 1 N, (((sdLo d * rPow d) / B : ℕ) : ℝ) := by
    exact_mod_cast hcert
  have hstep : ∀ d ∈ Finset.Icc 1 N,
      (((sdLo d * rPow d) / B : ℕ) : ℝ) / (B : ℝ) ≤ shellSum d * r ^ d := by
    intro d hd
    have hdiv_le : (((sdLo d * rPow d) / B : ℕ) : ℝ) ≤ (sdLo d : ℝ) * (rPow d : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ hBr]
      have hnat : ((sdLo d * rPow d) / B) * B ≤ sdLo d * rPow d := Nat.div_mul_le_self _ _
      exact_mod_cast hnat
    have hterm : (((sdLo d * rPow d) / B : ℕ) : ℝ) / (B : ℝ) ≤
        ((sdLo d : ℝ) / (B : ℝ)) * ((rPow d : ℝ) / (B : ℝ)) := by
      calc (((sdLo d * rPow d) / B : ℕ) : ℝ) / (B : ℝ)
          ≤ ((sdLo d : ℝ) * (rPow d : ℝ) / (B : ℝ)) / (B : ℝ) :=
            div_le_div_of_nonneg_right hdiv_le (le_of_lt hBr)
        _ = ((sdLo d : ℝ) / (B : ℝ)) * ((rPow d : ℝ) / (B : ℝ)) := by ring
    exact le_trans hterm
      (mul_le_mul (hsd d hd) (hrp d hd) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hBr))
        (le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hBr)) (hsd d hd)))
  have hsum_le : (∑ d ∈ Finset.Icc 1 N, (((sdLo d * rPow d) / B : ℕ) : ℝ)) / (B : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 N, shellSum d * r ^ d := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    simpa [div_eq_mul_inv] using hstep d hd
  have hgt : (2 : ℝ) < (∑ d ∈ Finset.Icc 1 N, (((sdLo d * rPow d) / B : ℕ) : ℝ)) / (B : ℝ) := by
    rw [lt_div_iff₀ hBr]
    linarith
  linarith

/-! ## Section 6: Exact 64-Digit Rational Audit for Breaker F's `C_{59a}` World Record -/

/-- Exact live Dec 12, 2026 SOTA upper bound `[Feng2026g]` (39 decimal digits). -/
def sotaFeng2026g : ℚ :=
  302825279490987594821834194063173855726 / 10 ^ 39

/-- Exact prior `[Jiu2026Bidisc]` upper bound (22 decimal digits). -/
def sotaJiu2026 : ℚ :=
  3028252794909875948219 / 10 ^ 22

/-- Exact prior `[Jac2026]` Lean-formalized upper bound (21 decimal digits). -/
def sotaJac2026 : ℚ :=
  302825279490987594822 / 10 ^ 21

/-- Exact prior `[T2026]` unitary-colligation upper bound (16 decimal digits). -/
def sotaT2026 : ℚ :=
  3028252794909880 / 10 ^ 16

/-- Exact prior `[P2026]` upper bound (12 decimal digits). -/
def sotaP2026 : ℚ :=
  302825279492 / 10 ^ 12

/-- Exact Breaker F 64-digit world-record rational upper bound from `c59a_ub_wr_cert.json`. -/
def breakerF_r_ub : ℚ :=
  3028252794909875948218341940631738557256672769117227532257507839 / 10 ^ 64

/-- Exact Breaker F 40-digit rational colligation parameter `t = p / q` from `c59a_ub_wr_cert.json`. -/
def breakerF_t_num : ℤ := 1779477227232201348889685252086329112191
def breakerF_t_den : ℤ := 5000000000000000000000000000000000000000
def breakerF_t : ℚ := (breakerF_t_num : ℚ) / (breakerF_t_den : ℚ)

/-- Exact Breaker F Cayley parameter `E = 10^75` and truncation degree `N = 148` (`11,175` terms). -/
def breakerF_E : ℕ := 10 ^ 75
def breakerF_N : ℕ := 148

/-- Exact parameter validity: `0 < t < 1`, `0 < r_ub < 1/3`, `1 < E`, and `(N+1)(N+2)/2 = 11,175`. -/
theorem breakerF_parameters_valid :
    0 < breakerF_t ∧ breakerF_t < 1 ∧ 0 < breakerF_r_ub ∧ breakerF_r_ub < 1 / 3 ∧
      1 < breakerF_E ∧ (breakerF_N + 1) * (breakerF_N + 2) / 2 = 11175 := by
  unfold breakerF_t breakerF_t_num breakerF_t_den breakerF_r_ub breakerF_E breakerF_N
  norm_num

/-- Exact 80-digit cleared-integer Pythagorean identity for Breaker F's colligation parameter `t`. -/
theorem breakerF_pythagorean_exact :
    (breakerF_t_den ^ 2 - breakerF_t_num ^ 2) ^ 2 + (2 * breakerF_t_num * breakerF_t_den) ^ 2 =
      (breakerF_t_den ^ 2 + breakerF_t_num ^ 2) ^ 2 :=
  int_pythagorean_triple breakerF_t_num breakerF_t_den

/-- **Tier-2 Exact Rational World-Record Verification**:
    Breaker F's 64-digit `r_ub` strictly beats live Dec 12, 2026 SOTA `[Feng2026g]` with exact
    margin `3327230882772467742492161 / 10^64 > 3327 / 10^43` (+25 exact decimal digits). -/
theorem breakerF_strictly_beats_Feng2026g :
    breakerF_r_ub < sotaFeng2026g ∧
      sotaFeng2026g - breakerF_r_ub = 3327230882772467742492161 / 10 ^ 64 ∧
      (3327 : ℚ) / 10 ^ 43 < sotaFeng2026g - breakerF_r_ub := by
  unfold breakerF_r_ub sotaFeng2026g
  norm_num

/-- Complete strict historical progression chain of `C_{59a}` upper bounds:
    `Breaker F (64d) < [Feng2026g] (39d) < [Jiu2026Bidisc] (22d) < [Jac2026] (21d) < [T2026] (16d) < [P2026] (12d) < 1/3 [BK1997]`. -/
theorem c59a_strict_historical_ub_chain :
    breakerF_r_ub < sotaFeng2026g ∧
      sotaFeng2026g < sotaJiu2026 ∧
      sotaJiu2026 < sotaJac2026 ∧
      sotaJac2026 < sotaT2026 ∧
      sotaT2026 < sotaP2026 ∧
      sotaP2026 < (1 : ℚ) / 3 := by
  unfold breakerF_r_ub sotaFeng2026g sotaJiu2026 sotaJac2026 sotaT2026 sotaP2026
  norm_num

/-! ## Axiom Verification -/

#print axioms stereo_pythagorean
#print axioms int_pythagorean_triple
#print axioms colligationU_conjTranspose_mul_self
#print axioms colligationU_mul_conjTranspose_self
#print axioms colligationU_isometry
#print axioms colligationM_contraction_gap_pos
#print axioms colligation_det_eq_herglotzDen
#print axioms herglotzDen_ne_zero_on_bidisc
#print axioms colligation_resolvent_eq
#print axioms unitary_colligation_herglotz_raw_eq
#print axioms unitary_colligation_herglotz_eq
#print axioms herglotz_re_pos_on_bidisc
#print axioms cayley_norm_lt_one_of_re_pos
#print axioms schur_witness_norm_lt_one_on_bidisc
#print axioms cayley_G_factorization
#print axioms schur_majorant_excess_eq_G_excess
#print axioms schur_majorant_excess_iff_G_excess
#print axioms bohrRadius_le_of_finite_majorant_gt_one
#print axioms bohrRadius_lt_of_finite_majorant_gt_one
#print axioms boas_khavinson_K2_le_one_third
#print axioms minAbsIv_sound
#print axioms isqrt_norm_lower_bound
#print axioms scaled_majorant_floor_sound
#print axioms breakerF_parameters_valid
#print axioms breakerF_pythagorean_exact
#print axioms breakerF_strictly_beats_Feng2026g
#print axioms c59a_strict_historical_ub_chain

end Wave15.C59aBidiscBohrSchurColligation
