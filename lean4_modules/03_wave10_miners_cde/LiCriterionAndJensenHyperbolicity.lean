/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Li's Criterion (Finite-Spectrum Equivalence), Simultaneous Dirichlet–Kronecker Approximation, Laguerre–Pólya Root Reality, and Pólya–Jensen Hyperbolicity

Machine-checked analytic/algebraic theorems directly bridging `CORPUS-ANTHROPIC-FORMAL-MATH-ZETA23`
(`xiPrime_over_xi_re_pos`), `CORPUS-AXIOM-RIEMANN-JENSEN`, and `INVIS-BRIDGE-21` (De Bruijn–Newman
& Li's Criterion for RH).

## Epistemic Classification (MATH-INV-01)
- **Tier 2: Certified Exact Structural & Equivalence Theorems** for finite-spectrum Li sums,
  simultaneous Diophantine cosine positivity, Laguerre–Pólya / Gauss–Lucas logarithmic derivatives,
  and degree-2/3 Jensen polynomial hyperbolicity (Newton–Turán–discriminant obstructions).
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

## Main Results
1. `norm_liWeight_eq_one_iff`, `norm_liWeight_lt_one_iff`, `norm_liWeight_gt_one_iff`,
   `liWeight_one_sub`: Exact Möbius-circle geometry of Li's transform `w(ρ) = 1 - ρ⁻¹`.
2. `exists_ge_forall_cos_ge_half` & `exists_ge_forall_re_pow_ge_half_norm_pow`:
   Simultaneous Dirichlet–Kronecker approximation via `6^m`-torus pigeonhole: for ANY finite
   family `θ : Fin m → ℝ` and ANY `K ≥ 1`, `∃ n ≥ K, ∀ i, 1/2 ≤ cos (n * θ i)`.
3. `finite_li_criterion_iff_critical_line`: **Exact 3-way Finite-Spectrum Li's Criterion**:
   for ANY finite set `Z ⊂ ℂ \ {0, 1}` closed under `ρ ↦ 1 - ρ`,
   `(∀ ρ ∈ Z, ρ.re = 1/2) ↔ (∀ n ≥ 1, 0 ≤ λ_n(Z)) ↔ (∃ C, ∀ n ≥ 1, C ≤ λ_n(Z))`.
4. `real_rooted_logDeriv_im_neg_of_im_pos` & `real_roots_of_deriv_of_real_rooted`:
   Laguerre–Pólya / Gauss–Lucas logarithmic derivative sign theorem (`Im(P'(z)/P(z)) < 0` on the
   upper half-plane) implying reality of all critical points of any real-rooted polynomial.
5. `jensen_deg2_turan_iff` & `jensen_deg3_newton_turan_and_disc`:
   Exact degree-2 and degree-3 Jensen polynomial hyperbolicity / Newton–Turán / cubic-discriminant
   inequalities connecting directly to Pólya's (1927) & Griffin–Ono–Rolen–Zagier's (2019) RH criterion.
-/

set_option linter.style.longLine false

namespace Wave10.LiCriterionAndJensenHyperbolicity

open Complex Finset Polynomial Real

/-! ## Section 1: Exact Möbius-Circle Geometry of Li's Transform `w(ρ) = 1 - ρ⁻¹` -/

/-- Li's Möbius transform `w(ρ) = 1 - 1 / ρ`, mapping the critical line `Re(ρ) = 1/2` onto `S¹`. -/
noncomputable def liWeight (ρ : ℂ) : ℂ := 1 - ρ⁻¹

/-- The `n`-th Li sum over a finite zero set `Z ⊂ ℂ`: `λ_n(Z) = ∑_{ρ ∈ Z} Re(1 - (1 - 1/ρ)^n)`. -/
noncomputable def liSum (Z : Finset ℂ) (n : ℕ) : ℝ :=
  ∑ ρ ∈ Z, (1 - (liWeight ρ) ^ n).re

/-- Exact norm-squared formula: `‖1 - ρ⁻¹‖² = (‖ρ‖² - 2 Re(ρ) + 1) / ‖ρ‖²` for `ρ ≠ 0`. -/
theorem norm_sq_liWeight {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liWeight ρ‖ ^ 2 = (‖ρ‖ ^ 2 - 2 * ρ.re + 1) / ‖ρ‖ ^ 2 := by
  have h1 : liWeight ρ = (ρ - 1) / ρ := by
    unfold liWeight; field_simp [hρ]
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  rw [h1, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  ring

/-- `‖1 - ρ⁻¹‖ = 1 ↔ Re(ρ) = 1 / 2` for `ρ ≠ 0`. -/
theorem norm_liWeight_eq_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liWeight ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hsq : ‖liWeight ρ‖ = 1 ↔ ‖liWeight ρ‖ ^ 2 = 1 := by
    constructor
    · intro h; rw [h, one_pow]
    · intro h
      have hnn : 0 ≤ ‖liWeight ρ‖ := norm_nonneg _
      nlinarith
  rw [hsq, norm_sq_liWeight hρ, div_eq_one_iff_eq (pow_pos hnorm_pos 2).ne']
  constructor <;> intro h <;> linarith

/-- `‖1 - ρ⁻¹‖ < 1 ↔ 1 / 2 < Re(ρ)` for `ρ ≠ 0`. -/
theorem norm_liWeight_lt_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liWeight ρ‖ < 1 ↔ 1 / 2 < ρ.re := by
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hsq : ‖liWeight ρ‖ < 1 ↔ ‖liWeight ρ‖ ^ 2 < 1 := by
    have hnn : 0 ≤ ‖liWeight ρ‖ := norm_nonneg _
    constructor <;> intro h <;> nlinarith
  rw [hsq, norm_sq_liWeight hρ, div_lt_one (pow_pos hnorm_pos 2)]
  constructor <;> intro h <;> linarith

/-- `1 < ‖1 - ρ⁻¹‖ ↔ Re(ρ) < 1 / 2` for `ρ ≠ 0`. -/
theorem norm_liWeight_gt_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    1 < ‖liWeight ρ‖ ↔ ρ.re < 1 / 2 := by
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hsq : 1 < ‖liWeight ρ‖ ↔ 1 < ‖liWeight ρ‖ ^ 2 := by
    have hnn : 0 ≤ ‖liWeight ρ‖ := norm_nonneg _
    constructor <;> intro h <;> nlinarith
  rw [hsq, norm_sq_liWeight hρ, one_lt_div (pow_pos hnorm_pos 2)]
  constructor <;> intro h <;> linarith

/-- Functional-equation inversion: `w(1 - ρ) = w(ρ)⁻¹` for `ρ ∉ {0, 1}`. -/
theorem liWeight_one_sub {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    liWeight (1 - ρ) = (liWeight ρ)⁻¹ := by
  unfold liWeight
  have h1m : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  field_simp [hρ0, h1m]
  ring

/-! ## Section 2: Simultaneous Dirichlet–Kronecker Cosine Positivity via `6^m`-Torus Pigeonhole -/

/-- Fractional-part bucket in `Fin 6` for an angle modulo `2π`. -/
private noncomputable def angleBucket (x : ℝ) : Fin 6 :=
  let t : ℝ := x / (2 * Real.pi) - (⌊x / (2 * Real.pi)⌋ : ℝ)
  ⟨min 5 (Int.toNat ⌊6 * t⌋), by omega⟩

/-- If two angles fall in the same `Fin 6` bucket, their difference has `cos (x - y) ≥ 1 / 2`. -/
private lemma cos_sub_ge_half_of_angleBucket_eq {x y : ℝ} (h : angleBucket x = angleBucket y) :
    (1 / 2 : ℝ) ≤ Real.cos (x - y) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set tx : ℝ := x / (2 * Real.pi) - (⌊x / (2 * Real.pi)⌋ : ℝ)
  set ty : ℝ := y / (2 * Real.pi) - (⌊y / (2 * Real.pi)⌋ : ℝ)
  have htx0 : 0 ≤ tx := Int.fract_nonneg _
  have htx1 : tx < 1 := Int.fract_lt_one _
  have hty0 : 0 ≤ ty := Int.fract_nonneg _
  have hty1 : ty < 1 := Int.fract_lt_one _
  have hflx_nn : 0 ≤ ⌊6 * tx⌋ := Int.floor_nonneg.mpr (by linarith)
  have hfly_nn : 0 ≤ ⌊6 * ty⌋ := Int.floor_nonneg.mpr (by linarith)
  have hflx_lt : ⌊6 * tx⌋ < 6 := Int.floor_lt.mpr (by norm_num; linarith)
  have hfly_lt : ⌊6 * ty⌋ < 6 := Int.floor_lt.mpr (by norm_num; linarith)
  have hnatx_lt : Int.toNat ⌊6 * tx⌋ ≤ 5 := by omega
  have hnaty_lt : Int.toNat ⌊6 * ty⌋ ≤ 5 := by omega
  have hval : min 5 (Int.toNat ⌊6 * tx⌋) = min 5 (Int.toNat ⌊6 * ty⌋) :=
    congrArg Fin.val h
  rw [Nat.min_eq_right hnatx_lt, Nat.min_eq_right hnaty_lt] at hval
  have hfl_eq : ⌊6 * tx⌋ = ⌊6 * ty⌋ := by omega
  have hdiff_abs : |tx - ty| ≤ 1 / 6 := by
    have hx_lo : (⌊6 * tx⌋ : ℝ) ≤ 6 * tx := Int.floor_le _
    have hx_hi : 6 * tx < (⌊6 * tx⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hy_lo : (⌊6 * ty⌋ : ℝ) ≤ 6 * ty := Int.floor_le _
    have hy_hi : 6 * ty < (⌊6 * ty⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [hfl_eq] at hx_lo hx_hi
    rw [abs_le]
    constructor <;> linarith
  set q : ℤ := ⌊x / (2 * Real.pi)⌋ - ⌊y / (2 * Real.pi)⌋
  set δ : ℝ := 2 * Real.pi * (tx - ty)
  have hxy : x - y = δ + (q : ℝ) * (2 * Real.pi) := by
    have hx_eq : x = (tx + (⌊x / (2 * Real.pi)⌋ : ℝ)) * (2 * Real.pi) := by
      have : tx + (⌊x / (2 * Real.pi)⌋ : ℝ) = x / (2 * Real.pi) := by ring
      rw [this, div_mul_cancel₀ _ hpi.ne']
    have hy_eq : y = (ty + (⌊y / (2 * Real.pi)⌋ : ℝ)) * (2 * Real.pi) := by
      have : ty + (⌊y / (2 * Real.pi)⌋ : ℝ) = y / (2 * Real.pi) := by ring
      rw [this, div_mul_cancel₀ _ hpi.ne']
    calc x - y
        = (tx + (⌊x / (2 * Real.pi)⌋ : ℝ)) * (2 * Real.pi) -
          (ty + (⌊y / (2 * Real.pi)⌋ : ℝ)) * (2 * Real.pi) := by rw [← hx_eq, ← hy_eq]
      _ = δ + (q : ℝ) * (2 * Real.pi) := by push_cast [q, δ]; ring
  rw [hxy, Real.cos_add_int_mul_two_pi]
  have hδ_le : |δ| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos hpi]
    have := mul_le_mul_of_nonneg_left hdiff_abs hpi.le
    linarith
  calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
    _ ≤ Real.cos |δ| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ) (by linarith [Real.pi_pos]) hδ_le
    _ = Real.cos δ := Real.cos_abs δ

/-- **Simultaneous Dirichlet–Kronecker Cosine Positivity**:
For ANY finite family of angles `θ : Fin m → ℝ` and ANY threshold `K ≥ 1`, there exists
`n ≥ K` such that `1 / 2 ≤ cos (n * θ i)` simultaneously for EVERY `i : Fin m`. -/
theorem exists_ge_forall_cos_ge_half {m : ℕ} (θ : Fin m → ℝ) {K : ℕ} (_hK : 1 ≤ K) :
    ∃ n : ℕ, K ≤ n ∧ ∀ i : Fin m, (1 / 2 : ℝ) ≤ Real.cos ((n : ℝ) * θ i) := by
  let f : Fin (6 ^ m + 1) → (Fin m → Fin 6) :=
    fun j i => angleBucket (((j.val * K : ℕ) : ℝ) * θ i)
  have hcard : Fintype.card (Fin m → Fin 6) < Fintype.card (Fin (6 ^ m + 1)) := by
    simp
  obtain ⟨a, b, hab, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · refine ⟨(b.val - a.val) * K, ?_, fun i => ?_⟩
    · have : 1 ≤ b.val - a.val := by omega
      nlinarith
    · have hi : angleBucket (((b.val * K : ℕ) : ℝ) * θ i) =
          angleBucket (((a.val * K : ℕ) : ℝ) * θ i) := (congrFun hfeq i).symm
      have hcos := cos_sub_ge_half_of_angleBucket_eq hi
      have harg : (((b.val - a.val) * K : ℕ) : ℝ) * θ i =
          (((b.val * K : ℕ) : ℝ) * θ i) - (((a.val * K : ℕ) : ℝ) * θ i) := by
        rw [Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_mul]
        ring
      rwa [harg]
  · refine ⟨(a.val - b.val) * K, ?_, fun i => ?_⟩
    · have : 1 ≤ a.val - b.val := by omega
      nlinarith
    · have hi : angleBucket (((a.val * K : ℕ) : ℝ) * θ i) =
          angleBucket (((b.val * K : ℕ) : ℝ) * θ i) := congrFun hfeq i
      have hcos := cos_sub_ge_half_of_angleBucket_eq hi
      have harg : (((a.val - b.val) * K : ℕ) : ℝ) * θ i =
          (((a.val * K : ℕ) : ℝ) * θ i) - (((b.val * K : ℕ) : ℝ) * θ i) := by
        rw [Nat.cast_mul, Nat.cast_sub hgt.le, Nat.cast_mul, Nat.cast_mul]
        ring
      rwa [harg]

/-- Complex-power corollary: for ANY finite family `w : Fin m → ℂ` and ANY `K ≥ 1`,
there exists `n ≥ K` such that `(1 / 2) * ‖w i‖ ^ n ≤ ((w i) ^ n).re` for EVERY `i : Fin m`. -/
theorem exists_ge_forall_re_pow_ge_half_norm_pow {m : ℕ} (w : Fin m → ℂ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ n : ℕ, K ≤ n ∧ ∀ i : Fin m, (1 / 2 : ℝ) * ‖w i‖ ^ n ≤ ((w i) ^ n).re := by
  obtain ⟨n, hnK, hcos⟩ := exists_ge_forall_cos_ge_half (fun i => Complex.arg (w i)) hK
  refine ⟨n, hnK, fun i => ?_⟩
  have hpolar : w i = (‖w i‖ : ℂ) * Complex.exp ((Complex.arg (w i) : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (w i)
    exact h.symm
  have hpow : (w i) ^ n = ((‖w i‖ ^ n : ℝ) : ℂ) *
      Complex.exp ((((n : ℝ) * Complex.arg (w i) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hpolar]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  have hre : ((w i) ^ n).re = ‖w i‖ ^ n * Real.cos ((n : ℝ) * Complex.arg (w i)) := by
    rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hnn : 0 ≤ ‖w i‖ ^ n := pow_nonneg (norm_nonneg _) n
  have hci := hcos i
  nlinarith

/-! ## Section 3: Exact 3-Way Finite-Spectrum Equivalence of Li's Criterion -/

/-- **Exact 3-Way Finite-Spectrum Li's Criterion Equivalence**:
For ANY finite set `Z ⊂ ℂ \ {0, 1}` closed under the functional-equation symmetry `ρ ↦ 1 - ρ`,
the following three conditions are equivalent:
1. Every `ρ ∈ Z` lies on the critical line `Re(ρ) = 1/2`.
2. Every Li sum is non-negative: `∀ n ≥ 1, 0 ≤ λ_n(Z)`.
3. The Li sums are bounded below: `∃ C : ℝ, ∀ n ≥ 1, C ≤ λ_n(Z)`. -/
theorem finite_li_criterion_iff_critical_line {Z : Finset ℂ}
    (h01 : ∀ ρ ∈ Z, ρ ≠ 0 ∧ ρ ≠ 1)
    (hsym : ∀ ρ ∈ Z, 1 - ρ ∈ Z) :
    ((∀ ρ ∈ Z, ρ.re = 1 / 2) ↔ (∀ n : ℕ, 1 ≤ n → 0 ≤ liSum Z n)) ∧
    ((∀ n : ℕ, 1 ≤ n → 0 ≤ liSum Z n) ↔ (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → C ≤ liSum Z n)) := by
  have h12 : (∀ ρ ∈ Z, ρ.re = 1 / 2) → (∀ n : ℕ, 1 ≤ n → 0 ≤ liSum Z n) := by
    intro hcrit n _
    unfold liSum
    refine Finset.sum_nonneg fun ρ hρ => ?_
    have hnorm1 : ‖liWeight ρ‖ = 1 :=
      (norm_liWeight_eq_one_iff (h01 ρ hρ).1).mpr (hcrit ρ hρ)
    have hre_le : ((liWeight ρ) ^ n).re ≤ 1 := by
      calc ((liWeight ρ) ^ n).re ≤ ‖(liWeight ρ) ^ n‖ := Complex.re_le_norm _
        _ = ‖liWeight ρ‖ ^ n := norm_pow _ n
        _ = 1 := by rw [hnorm1, one_pow]
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have h23 : (∀ n : ℕ, 1 ≤ n → 0 ≤ liSum Z n) → (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → C ≤ liSum Z n) :=
    fun h => ⟨0, h⟩
  have h31 : (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → C ≤ liSum Z n) → (∀ ρ ∈ Z, ρ.re = 1 / 2) := by
    rintro ⟨C, hC⟩ ρ₀ hρ₀
    by_contra hne_half
    -- Find a zero in Z with |w(ρ)| > 1 using ρ ↦ 1 - ρ symmetry
    have hex_gt1 : ∃ ρ₁ ∈ Z, 1 < ‖liWeight ρ₁‖ := by
      rcases lt_or_gt_of_ne hne_half with hlt | hgt
      · exact ⟨ρ₀, hρ₀, (norm_liWeight_gt_one_iff (h01 ρ₀ hρ₀).1).mpr hlt⟩
      · refine ⟨1 - ρ₀, hsym ρ₀ hρ₀, ?_⟩
        rw [norm_liWeight_gt_one_iff (h01 (1 - ρ₀) (hsym ρ₀ hρ₀)).1]
        simp only [Complex.sub_re, Complex.one_re]
        linarith
    obtain ⟨ρ₁, hρ₁Z, hρ₁_gt1⟩ := hex_gt1
    have hZne : Z.Nonempty := ⟨ρ₁, hρ₁Z⟩
    -- Let R = max_{ρ ∈ Z} ‖liWeight ρ‖ > 1
    let R : ℝ := Z.sup' hZne (fun ρ => ‖liWeight ρ‖)
    have hR_ge : ∀ ρ ∈ Z, ‖liWeight ρ‖ ≤ R := fun ρ hρ => Finset.le_sup' (fun ρ => ‖liWeight ρ‖) hρ
    have hR_gt1 : 1 < R := hρ₁_gt1.trans_le (hR_ge ρ₁ hρ₁Z)
    have hR_pos : 0 < R := by linarith
    let M : Finset ℂ := Z.filter (fun ρ => ‖liWeight ρ‖ = R)
    let L : Finset ℂ := Z.filter (fun ρ => ‖liWeight ρ‖ < R)
    have hM_ne : M.Nonempty := by
      obtain ⟨ρm, hρmZ, hρm_eq⟩ := Finset.exists_mem_eq_sup' hZne (fun ρ => ‖liWeight ρ‖)
      exact ⟨ρm, Finset.mem_filter.mpr ⟨hρmZ, hρm_eq.symm⟩⟩
    have hM_card_pos : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hM_ne
    have hdisj : Disjoint M L := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; linarith
    have hunion : M ∪ L = Z := by
      ext ρ
      simp only [Finset.mem_union, M, L, Finset.mem_filter]
      constructor
      · rintro (⟨hZ, _⟩ | ⟨hZ, _⟩) <;> exact hZ
      · intro hZ
        rcases eq_or_lt_of_le (hR_ge ρ hZ) with heq | hlt
        · exact Or.inl ⟨hZ, heq⟩
        · exact Or.inr ⟨hZ, hlt⟩
    -- Obtain a uniform strict upper bound r ∈ [0, R) on L
    have hex_r : ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ ∀ ρ ∈ L, ‖liWeight ρ‖ ≤ r := by
      by_cases hL : L.Nonempty
      · refine ⟨L.sup' hL (fun ρ => ‖liWeight ρ‖), ?_, ?_, fun ρ hρ => Finset.le_sup' (fun ρ => ‖liWeight ρ‖) hρ⟩
        · obtain ⟨ρL, hρL⟩ := hL
          exact (norm_nonneg _).trans (Finset.le_sup' (fun ρ => ‖liWeight ρ‖) hρL)
        · rw [Finset.sup'_lt_iff]
          intro ρ hρ
          exact (Finset.mem_filter.mp hρ).2
      · rw [Finset.not_nonempty_iff_eq_empty] at hL
        exact ⟨0, le_rfl, hR_pos, fun ρ hρ => by rw [hL] at hρ; simp at hρ⟩
    obtain ⟨r, hr_nn, hr_lt, hr_le⟩ := hex_r
    -- Choose K ≥ 1 large enough that R^n swamps both L-terms and (|Z| - C)
    have hq_lt1 : r / R < 1 := (div_lt_one hR_pos).mpr hr_lt
    have hq_nn : 0 ≤ r / R := div_nonneg hr_nn hR_pos.le
    -- Find K₁ with (r/R)^K₁ * L.card ≤ (1/4) * M.card
    have hex_K1 : ∃ K₁ : ℕ, 1 ≤ K₁ ∧ (L.card : ℝ) * (r / R) ^ K₁ ≤ (1 / 4 : ℝ) * (M.card : ℝ) := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) L.card) with hL0 | hLpos
      · exact ⟨1, le_rfl, by rw [← hL0, zero_mul]; positivity⟩
      · have hpos : 0 < ((1 / 4 : ℝ) * (M.card : ℝ)) / (L.card : ℝ) := by positivity
        obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one hpos hq_lt1
        refine ⟨max 1 K₁, le_max_left _ _, ?_⟩
        have hpow_le : (r / R) ^ max 1 K₁ ≤ (r / R) ^ K₁ :=
          pow_le_pow_of_le_one hq_nn hq_lt1.le (le_max_right 1 K₁)
        have hlt := hpow_le.trans_lt hK₁
        rw [lt_div_iff₀ hLpos] at hlt
        linarith
    -- Find K₂ with (|Z| - C + 1) < (1/4) * M.card * R^K₂ via (R⁻¹)^K₂ → 0
    have hex_K2 : ∃ K₂ : ℕ, 1 ≤ K₂ ∧ ((Z.card : ℝ) - C) < (1 / 4 : ℝ) * (M.card : ℝ) * R ^ K₂ := by
      set B : ℝ := max 1 ((Z.card : ℝ) - C + 1)
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hinv_lt1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR_gt1
      have hε_pos : 0 < ((1 / 4 : ℝ) * (M.card : ℝ)) / B := by positivity
      obtain ⟨K₂, hK₂⟩ := exists_pow_lt_of_lt_one hε_pos hinv_lt1
      refine ⟨max 1 K₂, le_max_left _ _, ?_⟩
      have hRinv_le : (R⁻¹) ^ max 1 K₂ ≤ (R⁻¹) ^ K₂ :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hR_pos.le) hinv_lt1.le (le_max_right 1 K₂)
      have hlt := hRinv_le.trans_lt hK₂
      rw [inv_pow, lt_div_iff₀ hB_pos, inv_mul_eq_div, div_lt_iff₀ (pow_pos hR_pos _)] at hlt
      have hmax : (Z.card : ℝ) - C < B := by
        have := le_max_right (1 : ℝ) ((Z.card : ℝ) - C + 1); linarith
      linarith
    obtain ⟨K₁, hK₁_ge, hK₁⟩ := hex_K1
    obtain ⟨K₂, hK₂_ge, hK₂⟩ := hex_K2
    let K := max K₁ K₂
    have hK_ge1 : 1 ≤ K := le_trans hK₁_ge (le_max_left _ _)
    -- Enumerate M via an equivalence e : Fin M.card ≃ M and apply simultaneous Kronecker!
    let e : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
    obtain ⟨n, hnK, hre_ge⟩ :=
      exists_ge_forall_re_pow_ge_half_norm_pow (fun i : Fin M.card => liWeight (e i).val) hK_ge1
    have hn1 : 1 ≤ n := le_trans hK_ge1 hnK
    -- Bound the sum over M from below by (1/2) * M.card * R^n
    have hM_sum : (1 / 2 : ℝ) * (M.card : ℝ) * R ^ n ≤
        ∑ ρ ∈ M, ((liWeight ρ) ^ n).re := by
      have hterm : ∀ ρ ∈ M, (1 / 2 : ℝ) * R ^ n ≤ ((liWeight ρ) ^ n).re := by
        intro ρ hρ
        set i : Fin M.card := e.symm ⟨ρ, hρ⟩
        have hei : (e i).val = ρ := by simp [i]
        have h1 := hre_ge i
        rw [hei, (Finset.mem_filter.mp hρ).2] at h1
        exact h1
      calc (1 / 2 : ℝ) * (M.card : ℝ) * R ^ n
          = ∑ _ρ ∈ M, (1 / 2 : ℝ) * R ^ n := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ ρ ∈ M, ((liWeight ρ) ^ n).re := Finset.sum_le_sum hterm
    -- Bound the sum over L from below by -(L.card * r^n)
    have hL_sum : -((L.card : ℝ) * r ^ n) ≤ ∑ ρ ∈ L, ((liWeight ρ) ^ n).re := by
      have hterm : ∀ ρ ∈ L, -(r ^ n) ≤ ((liWeight ρ) ^ n).re := by
        intro ρ hρ
        have h1 : |((liWeight ρ) ^ n).re| ≤ ‖(liWeight ρ) ^ n‖ := Complex.abs_re_le_norm _
        have h2 : ‖(liWeight ρ) ^ n‖ ≤ r ^ n := by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hr_le ρ hρ) n
        have h3 := (abs_le.mp (h1.trans h2)).1
        exact h3
      calc -((L.card : ℝ) * r ^ n)
          = ∑ _ρ ∈ L, -(r ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ ρ ∈ L, ((liWeight ρ) ^ n).re := Finset.sum_le_sum hterm
    -- Combine: liSum Z n = |Z| - ∑_M Re(w^n) - ∑_L Re(w^n) < C
    have hli_eq : liSum Z n = (Z.card : ℝ) -
        (∑ ρ ∈ M, ((liWeight ρ) ^ n).re + ∑ ρ ∈ L, ((liWeight ρ) ^ n).re) := by
      unfold liSum
      simp only [Complex.sub_re, Complex.one_re]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hunion,
        Finset.sum_union hdisj]
    have hL_small : (L.card : ℝ) * r ^ n ≤ (1 / 4 : ℝ) * (M.card : ℝ) * R ^ n := by
      have hnK1 : K₁ ≤ n := le_trans (le_max_left _ _) hnK
      have hpow : (r / R) ^ n ≤ (r / R) ^ K₁ := pow_le_pow_of_le_one hq_nn hq_lt1.le hnK1
      have h1 : (L.card : ℝ) * (r / R) ^ n ≤ (1 / 4 : ℝ) * (M.card : ℝ) :=
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans hK₁
      have hRn_pos : 0 < R ^ n := pow_pos hR_pos n
      have h2 := mul_le_mul_of_nonneg_right h1 hRn_pos.le
      rw [div_pow] at h2
      have heq : (L.card : ℝ) * (r ^ n / R ^ n) * R ^ n = (L.card : ℝ) * r ^ n := by
        field_simp [hRn_pos.ne']
      linarith
    have hM_big : (Z.card : ℝ) - C < (1 / 4 : ℝ) * (M.card : ℝ) * R ^ n := by
      have hnK2 : K₂ ≤ n := le_trans (le_max_right _ _) hnK
      have hpow : R ^ K₂ ≤ R ^ n := pow_le_pow_right₀ hR_gt1.le hnK2
      exact hK₂.trans_le (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hC_contra : liSum Z n < C := by linarith
    exact absurd (hC n hn1) (not_le.mpr hC_contra)
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-! ## Section 4: Laguerre–Pólya / Gauss–Lucas Real-Rooted Logarithmic Derivative Sign Theorem -/

/-- **Laguerre–Pólya / `xiPrime_over_xi` Sign Mechanism**:
For any nonempty finite family of real roots `r : Fin d → ℝ` (`d ≥ 1`) and any `z ∈ ℂ`
with `0 < z.im`, the logarithmic derivative `∑_{i} (z - r_i)⁻¹` has strictly NEGATIVE
imaginary part: `Im(∑ (z - r_i)⁻¹) = -z.im * ∑ ‖z - r_i‖⁻² < 0`. -/
theorem real_rooted_logDeriv_im_neg_of_im_pos {d : ℕ} (hd : 0 < d) (r : Fin d → ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    (∑ i : Fin d, (z - (r i : ℂ))⁻¹).im < 0 := by
  rw [Complex.im_sum]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine Finset.sum_neg (fun i _ => ?_) hne
  have him : (z - (r i : ℂ)).im = z.im := by simp
  have hnormSq_pos : 0 < Complex.normSq (z - (r i : ℂ)) := by
    rw [Complex.normSq_pos]
    intro hzero
    have := congrArg Complex.im hzero
    simp at this
    linarith
  rw [Complex.inv_im, him]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) hnormSq_pos

/-- Conjugate-half-plane companion: if `z.im < 0`, then `0 < Im(∑ (z - r_i)⁻¹)`. -/
theorem real_rooted_logDeriv_im_pos_of_im_neg {d : ℕ} (hd : 0 < d) (r : Fin d → ℝ)
    {z : ℂ} (hz : z.im < 0) :
    0 < (∑ i : Fin d, (z - (r i : ℂ))⁻¹).im := by
  rw [Complex.im_sum]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun i _ => ?_) hne
  have him : (z - (r i : ℂ)).im = z.im := by simp
  have hnormSq_pos : 0 < Complex.normSq (z - (r i : ℂ)) := by
    rw [Complex.normSq_pos]
    intro hzero
    have := congrArg Complex.im hzero
    simp at this
    linarith
  rw [Complex.inv_im, him]
  exact div_pos (neg_pos.mpr hz) hnormSq_pos

/-- Derivative product rule for `∏ i ∈ s, (X - C (r i))` evaluated at any `z : ℂ`. -/
lemma eval_derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℂ) (z : ℂ) :
    (Polynomial.derivative (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i)))).eval z =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (z - r j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun j _ => by simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]

/-- **Gauss–Lucas Real-Root Preservation Theorem**:
If a monic complex polynomial `P = ∏_{i : Fin d} (X - r_i)` has all real roots `r_i ∈ ℝ`,
then EVERY complex root `z` of its derivative `P'` is real (`z.im = 0`). -/
theorem real_roots_of_deriv_of_real_rooted {d : ℕ} (hd : 0 < d) (r : Fin d → ℝ)
    {z : ℂ} (hroot : (Polynomial.derivative (∏ i : Fin d, (Polynomial.X - Polynomial.C (r i : ℂ)))).eval z = 0) :
    z.im = 0 := by
  by_contra him_ne
  have hne_root : ∀ i : Fin d, z - (r i : ℂ) ≠ 0 := by
    intro i hzero
    have := congrArg Complex.im hzero
    simp at this
    exact him_ne this
  have hP_ne : (∏ i : Fin d, (z - (r i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hne_root i
  have hdiv : (∑ i : Fin d, (z - (r i : ℂ))⁻¹) = 0 := by
    have heval := eval_derivative_prod_X_sub_C Finset.univ (fun i => (r i : ℂ)) z
    rw [hroot] at heval
    have hmul : (∏ j : Fin d, (z - (r j : ℂ))) * (∑ i : Fin d, (z - (r i : ℂ))⁻¹) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin d, (∏ j : Fin d, (z - (r j : ℂ))) * (z - (r i : ℂ))⁻¹
          = ∑ i : Fin d, ∏ j ∈ Finset.univ.erase i, (z - (r j : ℂ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_prod_erase Finset.univ (fun j => z - (r j : ℂ)) (Finset.mem_univ i),
              mul_comm (z - (r i : ℂ)), mul_assoc, mul_inv_cancel₀ (hne_root i), mul_one]
        _ = 0 := heval.symm
    exact (mul_eq_zero.mp hmul).resolve_left hP_ne
  rcases lt_or_gt_of_ne him_ne with hneg | hpos
  · have := real_rooted_logDeriv_im_pos_of_im_neg hd r hneg
    rw [hdiv, Complex.zero_im] at this
    linarith
  · have := real_rooted_logDeriv_im_neg_of_im_pos hd r hpos
    rw [hdiv, Complex.zero_im] at this
    linarith

/-! ## Section 5: Pólya–Jensen Polynomial Hyperbolicity Obstructions (Degrees 2 & 3) -/

/-- The degree-`d`, shift-`n` Jensen polynomial `J^{d,n}_γ(X) = ∑_{j=0}^d C(d,j) γ(n+j) X^j`. -/
noncomputable def jensenPoly (γ : ℕ → ℝ) (d n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C ((Nat.choose d j : ℝ) * γ (n + j)) * Polynomial.X ^ j

/-- Explicit evaluation of the degree-2 Jensen polynomial `J^{2,n}_γ(x) = γ(n+2) x² + 2 γ(n+1) x + γ(n)`. -/
lemma jensenPoly_two_eval (γ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (jensenPoly γ 2 n).eval x = γ (n + 2) * x ^ 2 + 2 * γ (n + 1) * x + γ n := by
  unfold jensenPoly
  simp [Finset.sum_range_succ]
  ring

/-- **Degree-2 Pólya–Jensen Hyperbolicity ↔ Turán Log-Concavity**:
For `γ(n + 2) ≠ 0`, the degree-2 Jensen polynomial `J^{2,n}_γ` has a real root (equivalently
is hyperbolic) IF AND ONLY IF Turán's inequality `γ(n + 1)² ≥ γ(n) * γ(n + 2)` holds. -/
theorem jensen_deg2_hyperbolic_iff_turan (γ : ℕ → ℝ) (n : ℕ) (h2 : γ (n + 2) ≠ 0) :
    (∃ r₁ r₂ : ℝ, ∀ x : ℝ, (jensenPoly γ 2 n).eval x = γ (n + 2) * (x - r₁) * (x - r₂)) ↔
      γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 := by
  constructor
  · rintro ⟨r₁, r₂, hfac⟩
    have h0 := hfac 0
    have h1 := hfac 1
    have hm1 := hfac (-1)
    rw [jensenPoly_two_eval] at h0 h1 hm1
    have hc : γ n = γ (n + 2) * (r₁ * r₂) := by linarith
    have hb : 2 * γ (n + 1) = -γ (n + 2) * (r₁ + r₂) := by linarith
    have hsq : 4 * (γ (n + 1) ^ 2 - γ n * γ (n + 2)) = γ (n + 2) ^ 2 * (r₁ - r₂) ^ 2 := by
      have hrewrite : 4 * (γ (n + 1) ^ 2 - γ n * γ (n + 2)) =
          (2 * γ (n + 1)) ^ 2 - 4 * γ n * γ (n + 2) := by ring
      rw [hrewrite, hb, hc]; ring
    have hnn : 0 ≤ γ (n + 2) ^ 2 * (r₁ - r₂) ^ 2 := by positivity
    linarith
  · intro hturan
    set Δ : ℝ := γ (n + 1) ^ 2 - γ n * γ (n + 2)
    have hΔ : 0 ≤ Δ := by linarith
    refine ⟨(-γ (n + 1) + Real.sqrt Δ) / γ (n + 2), (-γ (n + 1) - Real.sqrt Δ) / γ (n + 2), ?_⟩
    intro x
    rw [jensenPoly_two_eval]
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
    field_simp [h2]
    nlinarith [hsq]

/-- Explicit evaluation of the degree-3 Jensen polynomial
`J^{3,n}_γ(x) = γ(n+3) x³ + 3 γ(n+2) x² + 3 γ(n+1) x + γ(n)`. -/
lemma jensenPoly_three_eval (γ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (jensenPoly γ 3 n).eval x =
      γ (n + 3) * x ^ 3 + 3 * γ (n + 2) * x ^ 2 + 3 * γ (n + 1) * x + γ n := by
  unfold jensenPoly
  simp [Finset.sum_range_succ]
  ring

/-- **Degree-3 Pólya–Jensen Hyperbolicity → Newton–Turán & Cubic Discriminant Non-Negativity**:
If the degree-3 Jensen polynomial `J^{3,n}_γ` is hyperbolic (`J^{3,n}_γ(x) = γ(n+3)(x-r₁)(x-r₂)(x-r₃)`
for real roots `r₁, r₂, r₃`), then ALL THREE necessary hyperbolicity inequalities hold:
1. Lower Turán inequality: `γ(n) * γ(n + 2) ≤ γ(n + 1)²`,
2. Upper Turán inequality: `γ(n + 1) * γ(n + 3) ≤ γ(n + 2)²`,
3. Exact Jensen cubic discriminant inequality:
   `0 ≤ 3 γ(n+1)² γ(n+2)² - 4 γ(n) γ(n+2)³ - 4 γ(n+1)³ γ(n+3) - γ(n)² γ(n+3)² + 6 γ(n) γ(n+1) γ(n+2) γ(n+3)`. -/
theorem jensen_deg3_hyperbolic_implies_newton_and_disc (γ : ℕ → ℝ) (n : ℕ)
    (hfac : ∃ r₁ r₂ r₃ : ℝ, ∀ x : ℝ,
      (jensenPoly γ 3 n).eval x = γ (n + 3) * (x - r₁) * (x - r₂) * (x - r₃)) :
    γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧
    γ (n + 1) * γ (n + 3) ≤ γ (n + 2) ^ 2 ∧
    0 ≤ 3 * γ (n + 1) ^ 2 * γ (n + 2) ^ 2 - 4 * γ n * γ (n + 2) ^ 3 -
        4 * γ (n + 1) ^ 3 * γ (n + 3) - γ n ^ 2 * γ (n + 3) ^ 2 +
        6 * γ n * γ (n + 1) * γ (n + 2) * γ (n + 3) := by
  obtain ⟨r₁, r₂, r₃, h⟩ := hfac
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2
  rw [jensenPoly_three_eval] at h0 h1 hm1 h2
  set a := γ (n + 3)
  set b := γ (n + 2)
  set c := γ (n + 1)
  set d := γ n
  -- Extract Vieta identities by evaluating at x = 0, 1, -1, 2
  have hd_eq : d = -a * (r₁ * r₂ * r₃) := by linarith
  have hb_eq : 3 * b = -a * (r₁ + r₂ + r₃) := by linarith
  have hc_eq : 3 * c = a * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by linarith
  have hb' : b = -a * (r₁ + r₂ + r₃) / 3 := by linarith
  have hc' : c = a * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) / 3 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Lower Newton–Turán: 9(c² - d*b) = (a²/2)((r₁r₂-r₂r₃)² + (r₂r₃-r₃r₁)² + (r₃r₁-r₁r₂)²) ≥ 0
    have hid : c ^ 2 - d * b =
        a ^ 2 * ((r₁ * r₂ - r₂ * r₃) ^ 2 + (r₂ * r₃ - r₃ * r₁) ^ 2 + (r₃ * r₁ - r₁ * r₂) ^ 2) / 18 := by
      rw [hd_eq, hb', hc']; ring
    have hnn : 0 ≤ a ^ 2 * ((r₁ * r₂ - r₂ * r₃) ^ 2 + (r₂ * r₃ - r₃ * r₁) ^ 2 +
        (r₃ * r₁ - r₁ * r₂) ^ 2) / 18 := by positivity
    linarith
  · -- Upper Newton–Turán: 9(b² - c*a) = (a²/2)((r₁-r₂)² + (r₂-r₃)² + (r₃-r₁)²) ≥ 0
    have hid : b ^ 2 - c * a =
        a ^ 2 * ((r₁ - r₂) ^ 2 + (r₂ - r₃) ^ 2 + (r₃ - r₁) ^ 2) / 18 := by
      rw [hb', hc']; ring
    have hnn : 0 ≤ a ^ 2 * ((r₁ - r₂) ^ 2 + (r₂ - r₃) ^ 2 + (r₃ - r₁) ^ 2) / 18 := by positivity
    linarith
  · -- Exact cubic Jensen discriminant identity: 27 * Δ_J = a⁴ (r₁-r₂)² (r₂-r₃)² (r₃-r₁)² ≥ 0
    have hid : 3 * c ^ 2 * b ^ 2 - 4 * d * b ^ 3 - 4 * c ^ 3 * a - d ^ 2 * a ^ 2 + 6 * d * c * b * a =
        a ^ 4 * (r₁ - r₂) ^ 2 * (r₂ - r₃) ^ 2 * (r₃ - r₁) ^ 2 / 27 := by
      rw [hd_eq, hb', hc']; ring
    rw [hid]
    positivity

#print axioms norm_sq_liWeight
#print axioms norm_liWeight_eq_one_iff
#print axioms norm_liWeight_lt_one_iff
#print axioms norm_liWeight_gt_one_iff
#print axioms liWeight_one_sub
#print axioms exists_ge_forall_cos_ge_half
#print axioms exists_ge_forall_re_pow_ge_half_norm_pow
#print axioms finite_li_criterion_iff_critical_line
#print axioms real_rooted_logDeriv_im_neg_of_im_pos
#print axioms real_rooted_logDeriv_im_pos_of_im_neg
#print axioms real_roots_of_deriv_of_real_rooted
#print axioms jensen_deg2_hyperbolic_iff_turan
#print axioms jensen_deg3_hyperbolic_implies_newton_and_disc

end Wave10.LiCriterionAndJensenHyperbolicity
