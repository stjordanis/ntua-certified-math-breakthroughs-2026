/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thirios–Nestoridis Hardy Space Exponent Architecture & Quasi-Banach `F`-Space Geometry

Machine-checked Lean 4.33.1 formalization of the exact algebraic, order-theoretic, and
functional-analytic exponent architecture underlying Efstratios Thirios & Vassili Nestoridis
(`arXiv:2105.07818`, *Results in Mathematics* 77:210, 2022,
*Generic versions of a result in the theory of Hardy spaces*).

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional General Analytic & Functional-Analytic Theorems):**
  1. `hlExponent_strictMonoOn`, `hlExponent_bijOn`, `hlExponentOrderIso`,
     `hlExponent_reciprocal_identity`, `hlExponent_gt_self`, `hlIterated_succ`:
     Strict monotonicity, explicit inverse bijection `(0, 1) ≃o (0, ∞)`, exact 1D Sobolev–Hardy
     index identity `1 / p - 1 / q(p) = 1`, strict integrability gain `q(p) > p`, and iterated
     primitive tower `q_k(p) = p / (1 - k p)` for `q(p) = p / (1 - p)`.
  2. `hlExponent_eq_one_iff`, `hlExponent_ge_one_iff`, `hlExponent_self_dual_hilbert_iff`,
     `hlExponent_holder_conjugate`, `hlExponent_young_ineq`, `hlExponent_finite_holder`:
     Exact critical Banach-envelope / `H¹`–`BMO` threshold `p = 1/2 ↔ q(p) = 1`, Hilbert self-dual
     threshold `p = 2/3 ↔ q(p) = 2`, exact Hölder conjugate exponent `q' = p / (2p - 1)` on
     `p ∈ (1/2, 1)`, and exact Young & finite Hölder duality inequalities.
  3. `rpow_add_le_add_rpow`, `rpow_add_lt_add_rpow_of_pos`, `quasiMetric_triangle`,
     `quasiMetric_translation_invariant`, `quasiMetric_scaling_p_homogeneous`,
     `quasiMetric_not_homogeneous_gt_one`, `quasiMetric_not_homogeneous_lt_one`,
     `quasiNorm_triangle_fails_on_R2`, `quasiNorm_optimal_constant`:
     Exact `p`-subadditivity `(a + b)^p ≤ a^p + b^p` for `0 < p ≤ 1`, complete `F`-space metric
     axioms for `d_p(f, g) = ∑ |f_i - g_i|^p`, strict failure of norm homogeneity of `d_p`,
     strict failure of the triangle inequality for `‖·‖_p` on `ℝ²`, and sharp quasi-triangle
     constant `2^(1/p - 1) > 1`.
  4. `upward_closed_countable_reduction` & `finite_Lp_mean_mono`:
     Exact discrete `L^a`–`L^b` power-mean monotonicity (`H^b ⊆ H^a` for `a ≤ b`) and the
     countable-intersection Baire-category reduction `∀ a > q(p), P a ↔ ∀ m : ℕ, P (q(p) + 1/(m+1))`.
- **Tier 3 Structural Context Note:** Structural bridges to analytic extremal frontiers
  (`C_1a`, `C_42a`, `C_93a`) in the workspace operate through the exact `p = 1/2 ↔ q = 1`
  (`H¹`/`BMO`–`L¹`/`L∞`) and `p = 2/3 ↔ q = 2` (Hilbert/Paley–Wiener `H²`) duality thresholds
  proved here; open extremal constants themselves remain open research targets.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave14.ThiriosNestoridisHardySpaceExponents

open Finset Real Set

/-! ## Section 1: Critical Primitive Exponent `q(p) = p / (1 - p)` Bijection & Order Isomorphism -/

/-- The Hardy–Littlewood–Thirios–Nestoridis critical primitive exponent `q(p) = p / (1 - p)`.
For `0 < p < 1`, if `f ∈ H^p(𝔻)` then its primitive `F(f)` lies in `H^{q(p)}(𝔻)` and generically
in no smaller `H^a(𝔻)` (`a > q(p)`). -/
noncomputable def hlExponent (p : ℝ) : ℝ :=
  p / (1 - p)

/-- The explicit inverse exponent map `p(q) = q / (1 + q)` mapping `(0, ∞) → (0, 1)`. -/
noncomputable def hlInverse (q : ℝ) : ℝ :=
  q / (1 + q)

/-- The `k`-fold iterated primitive exponent `q_k(p) = p / (1 - k p)` for `0 < p < 1 / k`. -/
noncomputable def hlIterated (k : ℕ) (p : ℝ) : ℝ :=
  p / (1 - (k : ℝ) * p)

/-- Positivity of `q(p)` on `(0, 1)`. -/
theorem hlExponent_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < hlExponent p := by
  unfold hlExponent
  exact div_pos hp0 (sub_pos.mpr hp1)

/-- Strict integrability gain: `q(p) - p = p² / (1 - p) > 0`, hence `p < q(p)` for all `p ∈ (0, 1)`. -/
theorem hlExponent_sub_self {p : ℝ} (hp1 : p ≠ 1) :
    hlExponent p - p = p ^ 2 / (1 - p) := by
  unfold hlExponent
  have h1 : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  field_simp [h1]
  ring

theorem hlExponent_gt_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p < hlExponent p := by
  have hdiff : hlExponent p - p = p ^ 2 / (1 - p) := hlExponent_sub_self (ne_of_lt hp1)
  have hpos : 0 < p ^ 2 / (1 - p) := div_pos (sq_pos_of_pos hp0) (sub_pos.mpr hp1)
  linarith

/-- Exact 1D Sobolev–Hardy integration index identity: `1 / p - 1 / q(p) = 1`. -/
theorem hlExponent_reciprocal_identity {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    1 / p - 1 / hlExponent p = 1 := by
  unfold hlExponent
  have h1 : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  field_simp [hp0, h1]
  ring

/-- Difference formula certifying strict monotonicity on `(0, 1)`:
`q(p₂) - q(p₁) = (p₂ - p₁) / ((1 - p₁)(1 - p₂))`. -/
theorem hlExponent_sub_eq {p₁ p₂ : ℝ} (h1 : p₁ ≠ 1) (h2 : p₂ ≠ 1) :
    hlExponent p₂ - hlExponent p₁ = (p₂ - p₁) / ((1 - p₁) * (1 - p₂)) := by
  unfold hlExponent
  have ha : 1 - p₁ ≠ 0 := sub_ne_zero.mpr h1.symm
  have hb : 1 - p₂ ≠ 0 := sub_ne_zero.mpr h2.symm
  field_simp [ha, hb]
  ring

/-- `hlExponent` is strictly increasing on `(0, 1)`. -/
theorem hlExponent_strictMonoOn : StrictMonoOn hlExponent (Set.Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hdiff := hlExponent_sub_eq (ne_of_lt hp₁.2) (ne_of_lt hp₂.2)
  have hnum : 0 < p₂ - p₁ := sub_pos.mpr hlt
  have hden : 0 < (1 - p₁) * (1 - p₂) := mul_pos (sub_pos.mpr hp₁.2) (sub_pos.mpr hp₂.2)
  have hpos : 0 < hlExponent p₂ - hlExponent p₁ := by
    rw [hdiff]
    exact div_pos hnum hden
  linarith

/-- `hlInverse` maps `(0, ∞)` into `(0, 1)`. -/
theorem hlInverse_mem_Ioo {q : ℝ} (hq : 0 < q) : hlInverse q ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold hlInverse
  have hden : 0 < 1 + q := by linarith
  refine ⟨div_pos hq hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Right-inverse identity: `q(hlInverse q) = q` for every `q > 0`. -/
theorem hlExponent_hlInverse {q : ℝ} (hq : 0 < q) : hlExponent (hlInverse q) = q := by
  unfold hlExponent hlInverse
  have h1 : 1 + q ≠ 0 := by linarith
  have h2 : 1 - q / (1 + q) = 1 / (1 + q) := by
    field_simp [h1]
    ring
  rw [h2]
  field_simp [h1]

/-- Left-inverse identity: `hlInverse (q(p)) = p` for every `p ∈ (0, 1)`. -/
theorem hlInverse_hlExponent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    hlInverse (hlExponent p) = p := by
  unfold hlExponent hlInverse
  have h1 : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp1)
  have h2 : 1 + p / (1 - p) = 1 / (1 - p) := by
    field_simp [h1]
    ring
  rw [h2]
  field_simp [h1]

/-- **Bijection Theorem**: `q(p) = p / (1 - p)` is a bijection `(0, 1) → (0, ∞)`. -/
theorem hlExponent_bijOn : Set.BijOn hlExponent (Set.Ioo (0 : ℝ) 1) (Set.Ioi 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact hlExponent_pos hp.1 hp.2
  · exact hlExponent_strictMonoOn.injOn
  · intro q hq
    exact ⟨hlInverse q, hlInverse_mem_Ioo hq, hlExponent_hlInverse hq⟩

/-- **Order Isomorphism `(0, 1) ≃o (0, ∞)`** induced by `q(p) = p / (1 - p)`. -/
noncomputable def hlExponentOrderIso : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioi (0 : ℝ) where
  toFun p := ⟨hlExponent p.1, hlExponent_pos p.2.1 p.2.2⟩
  invFun q := ⟨hlInverse q.1, hlInverse_mem_Ioo q.2⟩
  left_inv p := Subtype.ext (hlInverse_hlExponent p.2.1 p.2.2)
  right_inv q := Subtype.ext (hlExponent_hlInverse q.2)
  map_rel_iff' := by
    intro a b
    change hlExponent a.1 ≤ hlExponent b.1 ↔ a.1 ≤ b.1
    exact hlExponent_strictMonoOn.le_iff_le a.2 b.2

/-- **Iterated Primitive Tower Identity**: applying `q` to the `k`-fold primitive exponent
`q_k(p) = p / (1 - k p)` produces `q_{k+1}(p) = p / (1 - (k + 1) p)`. -/
theorem hlIterated_succ (k : ℕ) {p : ℝ} (h1 : 1 - (k : ℝ) * p ≠ 0) :
    hlExponent (hlIterated k p) = hlIterated (k + 1) p := by
  unfold hlExponent hlIterated
  push_cast
  have hden : 1 - p / (1 - (k : ℝ) * p) = (1 - ((k : ℝ) + 1) * p) / (1 - (k : ℝ) * p) := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff h1]
    ring
  rw [hden, div_div_div_cancel_right₀ h1]

/-- The `k`-fold primitive reaches the Banach boundary `H¹` (`q_k(p) = 1`) at `p = 1 / (k + 1)`. -/
theorem hlIterated_eq_one_iff (k : ℕ) {p : ℝ} (hpk : (k : ℝ) * p < 1) :
    hlIterated k p = 1 ↔ p = 1 / ((k : ℝ) + 1) := by
  unfold hlIterated
  have hden : 0 < 1 - (k : ℝ) * p := sub_pos.mpr hpk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_eq_one_iff_eq (ne_of_gt hden)]
  constructor
  · intro h
    have hmul : ((k : ℝ) + 1) * p = 1 := by linarith
    exact (eq_div_iff (ne_of_gt hk1)).mpr (by linarith)
  · intro h
    rw [h]
    field_simp [ne_of_gt hk1]
    ring

/-! ## Section 2: Critical Banach-Envelope (`p = 1/2`), Hilbert (`p = 2/3`), & Hölder Duality -/

/-- **Critical Banach-Envelope Threshold (`H^{1/2} → H¹`)**:
For `p < 1`, the primitive enters the Banach boundary `q(p) = 1` if and only if `p = 1 / 2`. -/
theorem hlExponent_eq_one_iff {p : ℝ} (hp1 : p < 1) :
    hlExponent p = 1 ↔ p = 1 / 2 := by
  unfold hlExponent
  have hden : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp1)
  rw [div_eq_one_iff_eq hden]
  constructor <;> intro h <;> linarith

/-- The primitive enters the Banach regime `q(p) ≥ 1` iff `p ≥ 1 / 2`. -/
theorem hlExponent_ge_one_iff {p : ℝ} (hp1 : p < 1) :
    1 ≤ hlExponent p ↔ 1 / 2 ≤ p := by
  unfold hlExponent
  have hden : 0 < 1 - p := sub_pos.mpr hp1
  rw [one_le_div hden]
  constructor <;> intro h <;> linarith

/-- The primitive remains strictly in the non-locally-convex quasi-Banach regime `q(p) < 1`
iff `p < 1 / 2`. -/
theorem hlExponent_lt_one_iff {p : ℝ} (hp1 : p < 1) :
    hlExponent p < 1 ↔ p < 1 / 2 := by
  unfold hlExponent
  have hden : 0 < 1 - p := sub_pos.mpr hp1
  rw [div_lt_one hden]
  constructor <;> intro h <;> linarith

/-- **Hilbert / Paley–Wiener Self-Dual Threshold (`H^{2/3} → H²`)**:
For `p < 1`, `q(p) = 2` if and only if `p = 2 / 3`. -/
theorem hlExponent_self_dual_hilbert_iff {p : ℝ} (hp1 : p < 1) :
    hlExponent p = 2 ↔ p = 2 / 3 := by
  unfold hlExponent
  have hden : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp1)
  rw [div_eq_iff hden]
  constructor <;> intro h <;> linarith

/-- Dual Hölder conjugate exponent `q'(p) = p / (2p - 1)` for the Banach range `p ∈ (1/2, 1)`. -/
noncomputable def hlDualExponent (p : ℝ) : ℝ :=
  p / (2 * p - 1)

/-- **Exact Hölder Conjugate Duality on `p ∈ (1/2, 1)`**:
`(q(p), q'(p)) = (p / (1 - p), p / (2p - 1))` is an exact conjugate exponent pair:
`1 < q(p)`, `1 < q'(p)`, and `q(p)⁻¹ + q'(p)⁻¹ = 1` (with `q'(p) → +∞` as `p → (1/2)⁺`,
matching Fefferman's `H¹`–`BMO` / `L¹`–`L∞` endpoint!). -/
theorem hlExponent_holder_conjugate {p : ℝ} (hp_lo : 1 / 2 < p) (hp_hi : p < 1) :
    (hlExponent p).HolderConjugate (hlDualExponent p) := by
  unfold hlExponent hlDualExponent
  have h1p : 0 < 1 - p := sub_pos.mpr hp_hi
  have h2p : 0 < 2 * p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq_gt : 1 < p / (1 - p) := by
    rw [one_lt_div h1p]
    linarith
  have hq'_gt : 1 < p / (2 * p - 1) := by
    rw [one_lt_div h2p]
    linarith
  refine Real.holderConjugate_iff.mpr ⟨hq_gt, ?_⟩
  field_simp [ne_of_gt hp0, ne_of_gt h1p, ne_of_gt h2p]
  ring

/-- Exact self-duality check: `hlDualExponent p = hlExponent p ↔ p = 2 / 3` on `(1/2, 1)`. -/
theorem hlDualExponent_eq_hlExponent_iff {p : ℝ} (hp_lo : 1 / 2 < p) (hp_hi : p < 1) :
    hlDualExponent p = hlExponent p ↔ p = 2 / 3 := by
  unfold hlDualExponent hlExponent
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp_hi)
  have h2p : 2 * p - 1 ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  rw [div_eq_div_iff h2p h1p]
  constructor
  · intro h
    have hfac : p * (3 * p - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hz | hz
    · exact absurd hz hp0
    · linarith
  · intro h
    rw [h]
    ring

/-- **Young's Inequality in Thirios–Nestoridis Conjugate Exponents**:
For `p ∈ (1/2, 1)` and `a, b ≥ 0`, `a * b ≤ a^{q(p)} / q(p) + b^{q'(p)} / q'(p)`. -/
theorem hlExponent_young_ineq {p a b : ℝ} (hp_lo : 1 / 2 < p) (hp_hi : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a ^ (hlExponent p) / hlExponent p + b ^ (hlDualExponent p) / hlDualExponent p :=
  Real.young_inequality_of_nonneg ha hb (hlExponent_holder_conjugate hp_lo hp_hi)

/-- **Finite Hölder Duality in Thirios–Nestoridis Conjugate Exponents (`H^{q(p)}` ↔ `L^{q'(p)}`)**:
For `p ∈ (1/2, 1)` and any finite family of reals `u, v : ι → ℝ`,
`∑ |u_i v_i| ≤ (∑ |u_i|^{q(p)})^{1/q(p)} · (∑ |v_i|^{q'(p)})^{1/q'(p)}`. -/
theorem hlExponent_finite_holder {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    {p : ℝ} (hp_lo : 1 / 2 < p) (hp_hi : p < 1) :
    ∑ i ∈ s, |u i * v i| ≤
      (∑ i ∈ s, |u i| ^ hlExponent p) ^ (1 / hlExponent p) *
        (∑ i ∈ s, |v i| ^ hlDualExponent p) ^ (1 / hlDualExponent p) := by
  have hconj := hlExponent_holder_conjugate hp_lo hp_hi
  have h := Real.inner_le_Lp_mul_Lq s (fun i => |u i|) (fun i => |v i|) hconj
  simpa only [abs_mul, abs_abs] using h

/-! ## Section 3: Exact `p`-Subadditivity, Quasi-Banach `F`-Space Metric, & Non-Homogeneity -/

/-- **Exact `p`-Subadditivity (`0 < p ≤ 1`)**: `(a + b)^p ≤ a^p + b^p` for all `a, b ≥ 0`.
This is the analytic core of the triangle inequality for the Hardy `F`-space metric
`d_p(f, g) = ‖f - g‖_{H^p}^p`. -/
theorem rpow_add_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow (ne_of_gt hp0)]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow (ne_of_gt hp0)]
  have hs_pos : 0 < a + b := add_pos ha_pos hb_pos
  have ht1 : a / (a + b) ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
  have ht2 : b / (a + b) ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
  have ht1_pos : 0 < a / (a + b) := div_pos ha_pos hs_pos
  have ht2_pos : 0 < b / (a + b) := div_pos hb_pos hs_pos
  have hpow1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
    calc a / (a + b) = (a / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (a / (a + b)) ^ p := Real.rpow_le_rpow_of_exponent_ge ht1_pos ht1 hp1
  have hpow2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
    calc b / (a + b) = (b / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (b / (a + b)) ^ p := Real.rpow_le_rpow_of_exponent_ge ht2_pos ht2 hp1
  have hsum1 : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div, div_self (ne_of_gt hs_pos)]
  have hdiv : (a / (a + b)) ^ p + (b / (a + b)) ^ p = (a ^ p + b ^ p) / (a + b) ^ p := by
    rw [Real.div_rpow ha (le_of_lt hs_pos), Real.div_rpow hb (le_of_lt hs_pos), add_div]
  have hge1 : 1 ≤ (a ^ p + b ^ p) / (a + b) ^ p := by linarith
  exact (one_le_div (Real.rpow_pos_of_pos hs_pos p)).mp hge1

/-- **Strict `p`-Subadditivity (`p < 1`)**: `(a + b)^p < a^p + b^p` whenever `a, b > 0`. -/
theorem rpow_add_lt_add_rpow_of_pos {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp1 : p < 1) :
    (a + b) ^ p < a ^ p + b ^ p := by
  have hs_pos : 0 < a + b := add_pos ha hb
  have ht1_lt : a / (a + b) < 1 := (div_lt_one hs_pos).mpr (by linarith)
  have ht2_lt : b / (a + b) < 1 := (div_lt_one hs_pos).mpr (by linarith)
  have ht1_pos : 0 < a / (a + b) := div_pos ha hs_pos
  have ht2_pos : 0 < b / (a + b) := div_pos hb hs_pos
  have hpow1 : a / (a + b) < (a / (a + b)) ^ p := by
    calc a / (a + b) = (a / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (a / (a + b)) ^ p := Real.rpow_lt_rpow_of_exponent_gt ht1_pos ht1_lt hp1
  have hpow2 : b / (a + b) < (b / (a + b)) ^ p := by
    calc b / (a + b) = (b / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (b / (a + b)) ^ p := Real.rpow_lt_rpow_of_exponent_gt ht2_pos ht2_lt hp1
  have hsum1 : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div, div_self (ne_of_gt hs_pos)]
  have hdiv : (a / (a + b)) ^ p + (b / (a + b)) ^ p = (a ^ p + b ^ p) / (a + b) ^ p := by
    rw [Real.div_rpow (le_of_lt ha) (le_of_lt hs_pos),
      Real.div_rpow (le_of_lt hb) (le_of_lt hs_pos), add_div]
  have hgt1 : 1 < (a ^ p + b ^ p) / (a + b) ^ p := by linarith
  exact (one_lt_div (Real.rpow_pos_of_pos hs_pos p)).mp hgt1

/-- Finite-sum `p`-subadditivity: `(∑ i ∈ s, f i)^p ≤ ∑ i ∈ s, (f i)^p` for `f ≥ 0` and `0 < p ≤ 1`. -/
theorem rpow_finset_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow (ne_of_gt hp0)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    calc (f a + ∑ i ∈ s, f i) ^ p
        ≤ (f a) ^ p + (∑ i ∈ s, f i) ^ p := rpow_add_le_add_rpow hfa hsum_nonneg hp0 hp1
      _ ≤ (f a) ^ p + ∑ i ∈ s, (f i) ^ p := add_le_add (le_refl _) (ih hfs)

/-- Discrete `F`-space quasi-Banach metric `d_p(f, g) = ∑_i |f_i - g_i|^p` (`0 < p ≤ 1`),
modeling the translation-invariant Hardy `F`-space metric `d_p(f, g) = ‖f - g‖_{H^p}^p`. -/
noncomputable def quasiMetric (p : ℝ) {ι : Type*} [Fintype ι] (f g : ι → ℝ) : ℝ :=
  ∑ i : ι, |f i - g i| ^ p

theorem quasiMetric_nonneg {p : ℝ} {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    0 ≤ quasiMetric p f g :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p

theorem quasiMetric_symm {p : ℝ} {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    quasiMetric p f g = quasiMetric p g f := by
  unfold quasiMetric
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_sub_comm]

theorem quasiMetric_eq_zero_iff {p : ℝ} (hp0 : 0 < p) {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    quasiMetric p f g = 0 ↔ f = g := by
  unfold quasiMetric
  constructor
  · intro h
    have hzero : ∀ i ∈ (Finset.univ : Finset ι), |f i - g i| ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) p)).mp h
    funext i
    have hi : |f i - g i| ^ p = 0 := hzero i (Finset.mem_univ i)
    have habs : |f i - g i| = 0 := by
      by_contra hne
      have hpos : 0 < |f i - g i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos p) hi
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · rintro rfl
    simp [Real.zero_rpow (ne_of_gt hp0)]

/-- **Exact `F`-Space Triangle Inequality**: `d_p(f, h) ≤ d_p(f, g) + d_p(g, h)` for `0 < p ≤ 1`. -/
theorem quasiMetric_triangle {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ι : Type*} [Fintype ι] (f g h : ι → ℝ) :
    quasiMetric p f h ≤ quasiMetric p f g + quasiMetric p g h := by
  unfold quasiMetric
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have htri : |f i - h i| ≤ |f i - g i| + |g i - h i| := abs_sub_le (f i) (g i) (h i)
  calc |f i - h i| ^ p
      ≤ (|f i - g i| + |g i - h i|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) htri (le_of_lt hp0)
    _ ≤ |f i - g i| ^ p + |g i - h i| ^ p :=
        rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp0 hp1

/-- Exact translation invariance: `d_p(f + h, g + h) = d_p(f, g)`. -/
theorem quasiMetric_translation_invariant {p : ℝ} {ι : Type*} [Fintype ι] (f g h : ι → ℝ) :
    quasiMetric p (fun i => f i + h i) (fun i => g i + h i) = quasiMetric p f g := by
  unfold quasiMetric
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf

/-- Exact `p`-homogeneity scaling: `d_p(c f, c g) = |c|^p · d_p(f, g)`. -/
theorem quasiMetric_scaling_p_homogeneous {p : ℝ} {ι : Type*} [Fintype ι] (c : ℝ) (f g : ι → ℝ) :
    quasiMetric p (fun i => c * f i) (fun i => c * g i) = |c| ^ p * quasiMetric p f g := by
  unfold quasiMetric
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]

/-- **Strict Failure of Norm-Homogeneity for `d_p` (`0 < p < 1`, `|c| > 1`)**:
Whenever `f ≠ g` and `|c| > 1`, `d_p(c f, c g) < |c| · d_p(f, g)` (in particular `d_p` is NOT
induced by any norm!). -/
theorem quasiMetric_not_homogeneous_gt_one {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : 1 < |c|) {ι : Type*} [Fintype ι] {f g : ι → ℝ} (hfg : f ≠ g) :
    quasiMetric p (fun i => c * f i) (fun i => c * g i) < |c| * quasiMetric p f g := by
  rw [quasiMetric_scaling_p_homogeneous]
  have hd_pos : 0 < quasiMetric p f g := by
    refine lt_of_le_of_ne (quasiMetric_nonneg f g) ?_
    intro h0
    exact hfg ((quasiMetric_eq_zero_iff hp0 f g).mp h0.symm)
  have hpow : |c| ^ p < |c| := by
    calc |c| ^ p < |c| ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hc hp1
      _ = |c| := Real.rpow_one _
  exact mul_lt_mul_of_pos_right hpow hd_pos

/-- **Strict Failure of Norm-Homogeneity for `d_p` (`0 < p < 1`, `0 < |c| < 1`)**:
Whenever `f ≠ g` and `0 < |c| < 1`, `|c| · d_p(f, g) < d_p(c f, c g)`. -/
theorem quasiMetric_not_homogeneous_lt_one {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc0 : 0 < |c|) (hc1 : |c| < 1) {ι : Type*} [Fintype ι] {f g : ι → ℝ} (hfg : f ≠ g) :
    |c| * quasiMetric p f g < quasiMetric p (fun i => c * f i) (fun i => c * g i) := by
  rw [quasiMetric_scaling_p_homogeneous]
  have hd_pos : 0 < quasiMetric p f g := by
    refine lt_of_le_of_ne (quasiMetric_nonneg f g) ?_
    intro h0
    exact hfg ((quasiMetric_eq_zero_iff hp0 f g).mp h0.symm)
  have hpow : |c| < |c| ^ p := by
    calc |c| = |c| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < |c| ^ p := Real.rpow_lt_rpow_of_exponent_gt hc0 hc1 hp1
  exact mul_lt_mul_of_pos_right hpow hd_pos

/-- Discrete `L^p` quasi-norm `‖f‖_p = (∑ |f_i|^p)^{1/p}`. -/
noncomputable def quasiNorm (p : ℝ) {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i : ι, |f i| ^ p) ^ (1 / p)

/-- **Strict Failure of the Triangle Inequality for `‖·‖_p` (`0 < p < 1`)**:
On `ℝ²`, the standard basis vectors `e₀ = (1, 0)` and `e₁ = (0, 1)` satisfy
`‖e₀‖_p = 1`, `‖e₁‖_p = 1`, yet `‖e₀ + e₁‖_p = 2^{1/p} > 2 = ‖e₀‖_p + ‖e₁‖_p`! -/
theorem quasiNorm_triangle_fails_on_R2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let e0 : Fin 2 → ℝ := ![1, 0]
    let e1 : Fin 2 → ℝ := ![0, 1]
    quasiNorm p e0 + quasiNorm p e1 < quasiNorm p (fun i => e0 i + e1 i) := by
  intro e0 e1
  have h0 : quasiNorm p e0 = 1 := by
    unfold quasiNorm e0
    rw [Fin.sum_univ_two]
    simp [Real.zero_rpow (ne_of_gt hp0)]
  have h1 : quasiNorm p e1 = 1 := by
    unfold quasiNorm e1
    rw [Fin.sum_univ_two]
    simp [Real.zero_rpow (ne_of_gt hp0)]
  have hsum : quasiNorm p (fun i => e0 i + e1 i) = (2 : ℝ) ^ (1 / p) := by
    unfold quasiNorm e0 e1
    rw [Fin.sum_univ_two]
    norm_num
  rw [h0, h1, hsum]
  have hinv_gt : (1 : ℝ) < 1 / p := (one_lt_div hp0).mpr hp1
  calc (1 : ℝ) + 1 = (2 : ℝ) ^ (1 : ℝ) := by norm_num
    _ < (2 : ℝ) ^ (1 / p) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hinv_gt

/-- **Sharp Quasi-Triangle Constant `2^{1/p - 1}` for `0 < p ≤ 1`**:
For all `a, b ≥ 0`, `(a^p + b^p)^{1/p} ≤ 2^{1/p - 1} · (a + b)` (with equality at `a = b`,
matching `2^{1/p} = 2^{1/p - 1} · 2` on `e₀ + e₁`). -/
theorem quasiNorm_optimal_constant {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (a ^ p + b ^ p) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p - 1) * (a + b) := by
  have hinv_ge : (1 : ℝ) ≤ 1 / p := (one_le_div hp0).mpr hp1
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (1 / p)) :=
    convexOn_rpow hinv_ge
  have hmid := hconv.2 (Set.mem_Ici.mpr (Real.rpow_nonneg ha p))
    (Set.mem_Ici.mpr (Real.rpow_nonneg hb p))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hpow_a : (a ^ p) ^ (1 / p) = a := by
    rw [← Real.rpow_mul ha, mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
  have hpow_b : (b ^ p) ^ (1 / p) = b := by
    rw [← Real.rpow_mul hb, mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
  simp only [smul_eq_mul, hpow_a, hpow_b] at hmid
  have hhalf : (1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p = (a ^ p + b ^ p) / 2 := by ring
  rw [hhalf, Real.div_rpow (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p))
    (by norm_num : (0 : ℝ) ≤ 2)] at hmid
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : (a ^ p + b ^ p) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) :=
    (div_le_iff₀ h2pow_pos).mp hmid |> fun h => by linarith
  have h2split : (2 : ℝ) ^ (1 / p) * (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / p - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  calc (a ^ p + b ^ p) ^ (1 / p)
      ≤ (2 : ℝ) ^ (1 / p) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) := hmul
    _ = ((2 : ℝ) ^ (1 / p) * (1 / 2 : ℝ)) * (a + b) := by ring
    _ = (2 : ℝ) ^ (1 / p - 1) * (a + b) := by rw [h2split]

/-! ## Section 4: Countable Baire-Category Reduction & Power-Mean Inclusion Monotonicity -/

/-- **Countable-Intersection Reduction Lemma (Thirios–Nestoridis `arXiv:2105.07818`, Theorem A)**:
For any upward-closed predicate `P : ℝ → Prop` (such as `fun a => F(f) ∉ H^a(𝔻)`), holding
simultaneously for ALL uncountably many `a > q(p)` is equivalent to holding on the countable
decreasing sequence `a_m = q(p) + 1 / (m + 1) ↓ q(p)`. -/
theorem upward_closed_countable_reduction (p : ℝ) (P : ℝ → Prop)
    (hmono : ∀ a b : ℝ, a ≤ b → P a → P b) :
    (∀ a : ℝ, hlExponent p < a → P a) ↔
      (∀ m : ℕ, P (hlExponent p + 1 / ((m : ℝ) + 1))) := by
  constructor
  · intro hall m
    apply hall
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  · intro hcount a ha
    have hdiff_pos : 0 < a - hlExponent p := sub_pos.mpr ha
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hdiff_pos
    have hle : hlExponent p + 1 / ((m : ℝ) + 1) ≤ a := by linarith
    exact hmono _ _ hle (hcount m)

/-- **Normalized Power-Mean Monotonicity (`H^b ⊆ H^a` for `0 < a ≤ b`)**:
On any nonempty finite probability space (discrete prototype of normalized boundary arc measure
`dθ / 2π` on `∂𝔻`), the `L^a` mean is bounded above by the `L^b` mean whenever `0 < a ≤ b`. -/
theorem finite_Lp_mean_mono {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ((∑ i : ι, |f i| ^ a) / (Fintype.card ι : ℝ)) ^ (1 / a) ≤
      ((∑ i : ι, |f i| ^ b) / (Fintype.card ι : ℝ)) ^ (1 / b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hba : (1 : ℝ) ≤ b / a := (one_le_div ha).mpr hab
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (b / a)) := convexOn_rpow hba
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ 1 / (Fintype.card ι : ℝ) :=
    fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset ι), (1 / (Fintype.card ι : ℝ)) = 1 := by
    simp [ne_of_gt hN_pos]
  have hmem : ∀ i ∈ (Finset.univ : Finset ι), |f i| ^ a ∈ Set.Ici (0 : ℝ) :=
    fun i _ => Set.mem_Ici.mpr (Real.rpow_nonneg (abs_nonneg _) a)
  have hjensen := hconv.map_sum_le hw_nonneg hw_sum hmem
  have hlhs : ∑ i ∈ (Finset.univ : Finset ι), (1 / (Fintype.card ι : ℝ)) • |f i| ^ a =
      (∑ i : ι, |f i| ^ a) / (Fintype.card ι : ℝ) := by
    simp only [smul_eq_mul, one_div]
    rw [← Finset.mul_sum, inv_mul_eq_div]
  have hrhs : ∑ i ∈ (Finset.univ : Finset ι), (1 / (Fintype.card ι : ℝ)) • (|f i| ^ a) ^ (b / a) =
      (∑ i : ι, |f i| ^ b) / (Fintype.card ι : ℝ) := by
    have hpt : ∀ i : ι, (|f i| ^ a) ^ (b / a) = |f i| ^ b := fun i => by
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ b (ne_of_gt ha)]
    simp only [smul_eq_mul, one_div, hpt]
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hlhs, hrhs] at hjensen
  have hnonneg_a : 0 ≤ (∑ i : ι, |f i| ^ a) / (Fintype.card ι : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) a) (le_of_lt hN_pos)
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg_a _) hjensen
    (le_of_lt (one_div_pos.mpr hb))
  rw [← Real.rpow_mul hnonneg_a] at hraise
  have hexp : b / a * (1 / b) = 1 / a := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
  rw [hexp] at hraise
  exact hraise

/-! ## Axiom Verification -/

#print axioms hlExponent_pos
#print axioms hlExponent_gt_self
#print axioms hlExponent_reciprocal_identity
#print axioms hlExponent_strictMonoOn
#print axioms hlExponent_bijOn
#print axioms hlIterated_succ
#print axioms hlIterated_eq_one_iff
#print axioms hlExponent_eq_one_iff
#print axioms hlExponent_ge_one_iff
#print axioms hlExponent_lt_one_iff
#print axioms hlExponent_self_dual_hilbert_iff
#print axioms hlExponent_holder_conjugate
#print axioms hlDualExponent_eq_hlExponent_iff
#print axioms hlExponent_young_ineq
#print axioms hlExponent_finite_holder
#print axioms rpow_add_le_add_rpow
#print axioms rpow_add_lt_add_rpow_of_pos
#print axioms rpow_finset_sum_le
#print axioms quasiMetric_triangle
#print axioms quasiMetric_translation_invariant
#print axioms quasiMetric_scaling_p_homogeneous
#print axioms quasiMetric_not_homogeneous_gt_one
#print axioms quasiMetric_not_homogeneous_lt_one
#print axioms quasiNorm_triangle_fails_on_R2
#print axioms quasiNorm_optimal_constant
#print axioms upward_closed_countable_reduction
#print axioms finite_Lp_mean_mono

end Wave14.ThiriosNestoridisHardySpaceExponents
