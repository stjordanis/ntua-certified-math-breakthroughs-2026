import OMAStatements.S_mo_258206

/-!
Complete Lean 4 proof of MathOverflow 258206 (Tito Piezas III): algebraicity of the
three families of Ramanujan-Sato hypergeometric series `₂F₁(a, a; a + 1/2; -α)` for
`a ∈ {1/3, 1/4, 1/6}` and all integers `N > 1`.

Architecture:
* Section 1: Real Euler integral calculus, hypergeometric Picard-Fuchs ODE, and Wronskian uniqueness.
* Section 2: Computable integer q-expansion verification, Ramanujan's differential identities,
  Gamma₀(2)/Gamma₀(3) Sturm bounds, and four master modular identities.
* Section 3: Galois-free Hermite-Normal-Form modular polynomials, Ramanujan-sum integrality,
  and CM algebraicity of j-values and Dedekind eta ratios.
* Section 4: Positive real eta calculus, exact E₂ boundary values, positivity via zero-derivative
  principle, and exact algebraic evaluation for Cases III (a = 1/6), II (a = 1/4), and I (a = 1/3).
-/


/-! === Sec1_HypergeomODE.lean === -/

namespace OMA258206

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology Real

noncomputable section

/-- Real Euler integral kernel `t^(a-1) * (1-t)^(-1/2) * (1+u*t)^(-a)`. -/
def eulerKer (a u t : ℝ) : ℝ :=
  t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 + u * t) ^ (-a)

/-- First `u`-derivative kernel `-a * t^a * (1-t)^(-1/2) * (1+u*t)^(-a-1)`. -/
def eulerKer1 (a u t : ℝ) : ℝ :=
  -a * (t ^ a * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 + u * t) ^ (-a - 1))

/-- Second `u`-derivative kernel `a*(a+1) * t^(a+1) * (1-t)^(-1/2) * (1+u*t)^(-a-2)`. -/
def eulerKer2 (a u t : ℝ) : ℝ :=
  a * (a + 1) * (t ^ (a + 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 + u * t) ^ (-a - 2))

/-- Real Euler integral `I_a(u) = ∫_0^1 t^(a-1) (1-t)^(-1/2) (1+u*t)^(-a) dt`. -/
def eulerI (a u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, eulerKer a u t

def eulerI1 (a u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, eulerKer1 a u t

def eulerI2 (a u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, eulerKer2 a u t

/-- Real Gamma normalization constant `Γ(a + 1/2) / (Γ(a) * Γ(1/2))`. -/
def gammaNorm (a : ℝ) : ℝ := Real.Gamma (a + 1 / 2) / (Real.Gamma a * Real.Gamma (1 / 2))

/-- Normalized real hypergeometric function `g_a(u) = F(a, -u)` for real `u > -1`. -/
def hyperG (a u : ℝ) : ℝ := gammaNorm a * eulerI a u

lemma ae_ne_zero_and_one : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 ∧ t ≠ 1 := by
  have h0 : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 := by
    rw [ae_iff]; simp
  have h1 : ∀ᵐ (t : ℝ) ∂volume, t ≠ 1 := by
    rw [ae_iff]; simp
  exact h0.and h1

lemma beta_kernel_intervalIntegrable {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have hconv := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (1 / 2 : ℂ))
    (by simp [ha]) (by norm_num)
  have hnorm : IntervalIntegrable
      (fun t : ℝ => ‖(t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖) volume 0 1 :=
    hconv.norm
  refine hnorm.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_ne_zero_and_one] with t ⟨_, ht1⟩ ht
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have ht_pos : 0 < t := ht.1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
  have heq : (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) =
      ((t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cpow ht_pos.le, ofReal_cpow h1t_pos.le]
    push_cast
    congr 2
    ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (rpow_pos_of_pos ht_pos _)
    (rpow_pos_of_pos h1t_pos _))]

lemma ofReal_gammaNorm {a : ℝ} :
    ((gammaNorm a : ℝ) : ℂ) =
      Complex.Gamma ((a : ℂ) + 1 / 2) / (Complex.Gamma (a : ℂ) * Complex.Gamma (1 / 2)) := by
  simp only [gammaNorm, ofReal_div, ofReal_mul, ← Complex.Gamma_ofReal]
  push_cast
  rfl

lemma F_neg_real_eq_hyperG {a u : ℝ} (hu : -1 < u) :
    OMA.S_mo_258206.F a (-(u : ℂ)) = (hyperG a u : ℂ) := by
  unfold OMA.S_mo_258206.F hyperG eulerI
  rw [ofReal_mul, ofReal_gammaNorm]
  congr 1
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_zero_and_one] with t ⟨_, ht1⟩ ht
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have ht_pos : 0 < t := ht.1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
  have hut_pos : 0 < 1 + u * t := by
    by_cases hu0 : 0 ≤ u
    · linarith [mul_nonneg hu0 ht_pos.le]
    · nlinarith [ht.2]
  rw [eulerKer, ofReal_mul, ofReal_mul, ofReal_cpow ht_pos.le, ofReal_cpow h1t_pos.le,
    ofReal_cpow hut_pos.le]
  push_cast
  congr 1
  congr 1
  ring

lemma hyperG_zero {a : ℝ} (ha : 0 < a) : hyperG a 0 = 1 := by
  apply Complex.ofReal_injective
  rw [← F_neg_real_eq_hyperG (by norm_num : (-1 : ℝ) < 0), ofReal_one, ofReal_zero, neg_zero]
  unfold OMA.S_mo_258206.F
  have hint : (∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ ((a : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) *
        (1 - 0 * (t : ℂ)) ^ (-(a : ℂ))) = Complex.betaIntegral (a : ℂ) (1 / 2 : ℂ) := by
    unfold Complex.betaIntegral
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [zero_mul, sub_zero, one_cpow, mul_one, ofReal_sub, ofReal_one]
    congr 2; ring
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (1 / 2 : ℂ)
    (by simp [ha]) (by norm_num)
  rw [hint, hbeta]
  have h1 : Complex.Gamma ((a : ℂ) + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2 : Complex.Gamma (a : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [ha])
  have h3 : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  rw [div_mul_div_comm, mul_comm (Complex.Gamma ((a : ℂ) + 1 / 2)), div_self (mul_ne_zero (mul_ne_zero h2 h3) h1)]

lemma one_add_mul_ge_half {u t : ℝ} (hu : -(1 / 2 : ℝ) < u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 2 : ℝ) ≤ 1 + u * t := by
  by_cases h : 0 ≤ u
  · linarith [mul_nonneg h ht0]
  · nlinarith

lemma intervalIntegrable_of_bound_Ioc {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hbd : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 → ‖f t‖ ≤ g t) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hg ⊢
  refine hg.mono' hf_meas ?_
  rwa [ae_restrict_iff' measurableSet_Ioc]

lemma eulerKer_intervalIntegrable {a u : ℝ} (ha : 0 < a) (hu : -(1 / 2 : ℝ) < u) :
    IntervalIntegrable (eulerKer a u) volume 0 1 := by
  refine intervalIntegrable_of_bound_Ioc
    ((beta_kernel_intervalIntegrable ha).const_mul ((1 / 2 : ℝ) ^ (-a))) ?_ ?_
  · exact ((Measurable.pow_const measurable_id _).mul
      ((measurable_const.sub measurable_id).pow_const _)).mul
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)
      |>.aestronglyMeasurable
  · filter_upwards [ae_ne_zero_and_one] with t ⟨_, ht1⟩ ht
    have ht_pos : 0 < t := ht.1
    have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    have hhalf : (1 / 2 : ℝ) ≤ 1 + u * t := one_add_mul_ge_half hu ht_pos.le ht.2
    have hut_pos : 0 < 1 + u * t := by linarith
    have hpow : (1 + u * t) ^ (-a) ≤ (1 / 2 : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hhalf (by linarith)
    have hpos : 0 < eulerKer a u t :=
      mul_pos (mul_pos (rpow_pos_of_pos ht_pos _) (rpow_pos_of_pos h1t_pos _))
        (rpow_pos_of_pos hut_pos _)
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    unfold eulerKer
    have hb_nn : 0 ≤ t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (rpow_nonneg ht_pos.le _) (rpow_nonneg h1t_pos.le _)
    nlinarith

lemma eulerKer1_bound_pointwise {a x t : ℝ} (ha : 0 < a) (hx : -(1 / 2 : ℝ) < x)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ‖eulerKer1 a x t‖ ≤ a * (1 / 2 : ℝ) ^ (-a - 1) * (t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hhalf : (1 / 2 : ℝ) ≤ 1 + x * t := one_add_mul_ge_half hx ht0.le ht1.le
  have hut_pos : 0 < 1 + x * t := by linarith
  have hpow : (1 + x * t) ^ (-a - 1) ≤ (1 / 2 : ℝ) ^ (-a - 1) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hhalf (by linarith)
  have hta : t ^ a ≤ t ^ (a - 1) := by
    have heq : t ^ a = t ^ (a - 1) * t := by
      conv_lhs => rw [show a = (a - 1) + 1 by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    rw [heq]
    nlinarith [rpow_pos_of_pos ht0 (a - 1)]
  have hpos_inner : 0 < t ^ a * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 + x * t) ^ (-a - 1) :=
    mul_pos (mul_pos (rpow_pos_of_pos ht0 _) (rpow_pos_of_pos h1t_pos _))
      (rpow_pos_of_pos hut_pos _)
  rw [eulerKer1, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos hpos_inner]
  have h1 : t ^ a * (1 - t) ^ (-(1 / 2 : ℝ)) ≤ t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hta (rpow_nonneg h1t_pos.le _)
  have h2 : t ^ a * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 + x * t) ^ (-a - 1) ≤
      t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-a - 1) :=
    mul_le_mul h1 hpow (rpow_nonneg hut_pos.le _)
      (mul_nonneg (rpow_nonneg ht0.le _) (rpow_nonneg h1t_pos.le _))
  nlinarith

lemma eulerKer2_bound_pointwise {a x t : ℝ} (ha : 0 < a) (hx : -(1 / 2 : ℝ) < x)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ‖eulerKer2 a x t‖ ≤
      a * (a + 1) * (1 / 2 : ℝ) ^ (-a - 2) * (t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hhalf : (1 / 2 : ℝ) ≤ 1 + x * t := one_add_mul_ge_half hx ht0.le ht1.le
  have hut_pos : 0 < 1 + x * t := by linarith
  have hpow : (1 + x * t) ^ (-a - 2) ≤ (1 / 2 : ℝ) ^ (-a - 2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hhalf (by linarith)
  have hta : t ^ (a + 1) ≤ t ^ (a - 1) := by
    have heq : t ^ (a + 1) = t ^ (a - 1) * t ^ 2 := by
      conv_lhs => rw [show a + 1 = (a - 1) + 2 by ring]
      rw [Real.rpow_add ht0, Real.rpow_two]
    rw [heq]
    have hsq : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [rpow_pos_of_pos ht0 (a - 1)]
  have ha1 : 0 < a * (a + 1) := by positivity
  have hpos_inner : 0 < t ^ (a + 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 + x * t) ^ (-a - 2) :=
    mul_pos (mul_pos (rpow_pos_of_pos ht0 _) (rpow_pos_of_pos h1t_pos _))
      (rpow_pos_of_pos hut_pos _)
  rw [eulerKer2, Real.norm_eq_abs, abs_mul, abs_of_pos ha1, abs_of_pos hpos_inner]
  have h1 : t ^ (a + 1) * (1 - t) ^ (-(1 / 2 : ℝ)) ≤ t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hta (rpow_nonneg h1t_pos.le _)
  have h2 : t ^ (a + 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 + x * t) ^ (-a - 2) ≤
      t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-a - 2) :=
    mul_le_mul h1 hpow (rpow_nonneg hut_pos.le _)
      (mul_nonneg (rpow_nonneg ht0.le _) (rpow_nonneg h1t_pos.le _))
  nlinarith

lemma eulerKer1_intervalIntegrable {a u : ℝ} (ha : 0 < a) (hu : -(1 / 2 : ℝ) < u) :
    IntervalIntegrable (eulerKer1 a u) volume 0 1 := by
  refine intervalIntegrable_of_bound_Ioc
    ((beta_kernel_intervalIntegrable ha).const_mul (a * (1 / 2 : ℝ) ^ (-a - 1))) ?_ ?_
  · exact (measurable_const.mul (((Measurable.pow_const measurable_id _).mul
      ((measurable_const.sub measurable_id).pow_const _)).mul
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _))).aestronglyMeasurable
  · filter_upwards [ae_ne_zero_and_one] with t ⟨_, ht1⟩ ht
    exact eulerKer1_bound_pointwise ha hu ht.1 (lt_of_le_of_ne ht.2 ht1)

lemma hasDerivAt_eulerI {a u : ℝ} (ha : 0 < a) (hu : -(1 / 2 : ℝ) < u) :
    HasDerivAt (eulerI a) (eulerI1 a u) u := by
  have hs : Set.Ioi (-(1 / 2 : ℝ)) ∈ 𝓝 u := isOpen_Ioi.mem_nhds hu
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => eulerKer a x t) (F' := fun x t => eulerKer1 a x t)
    (bound := fun t => a * (1 / 2 : ℝ) ^ (-a - 1) * (t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))))
    hs
    (Eventually.of_forall fun x =>
      ((Measurable.pow_const measurable_id _).mul
        ((measurable_const.sub measurable_id).pow_const _)).mul
        ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)
        |>.aestronglyMeasurable)
    (eulerKer_intervalIntegrable ha hu)
    ((measurable_const.mul (((Measurable.pow_const measurable_id _).mul
      ((measurable_const.sub measurable_id).pow_const _)).mul
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _))).aestronglyMeasurable)
    ?_
    ((beta_kernel_intervalIntegrable ha).const_mul (a * (1 / 2 : ℝ) ^ (-a - 1)))
    ?_
  · exact h.2
  · filter_upwards [ae_ne_zero_and_one] with t ⟨_, ht1⟩ ht x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact eulerKer1_bound_pointwise ha hx ht.1 (lt_of_le_of_ne ht.2 ht1)
  · filter_upwards [ae_ne_zero_and_one] with t ⟨_, _⟩ ht x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht_pos : 0 < t := ht.1
    have hhalf : (1 / 2 : ℝ) ≤ 1 + x * t := one_add_mul_ge_half hx ht_pos.le ht.2
    have hlin : HasDerivAt (fun x : ℝ => 1 + x * t) t x := by
      simpa using (hasDerivAt_id x |>.mul_const t).const_add (1 : ℝ)
    have hpow : HasDerivAt (fun x : ℝ => (1 + x * t) ^ (-a))
        (t * (-a) * (1 + x * t) ^ (-a - 1)) x :=
      (hlin.rpow_const (p := -a) (Or.inl (by linarith))).congr_deriv (by ring)
    have hmul := hpow.const_mul (t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)))
    refine hmul.congr_deriv ?_
    unfold eulerKer1
    have ht_a : t ^ a = t ^ (a - 1) * t := by
      conv_lhs => rw [show a = (a - 1) + 1 by ring]
      rw [Real.rpow_add ht_pos, Real.rpow_one]
    rw [ht_a]; ring

lemma eulerI1_deriv_aux {a u : ℝ} (ha : 0 < a) (hu : -(1 / 2 : ℝ) < u) :
    IntervalIntegrable (eulerKer2 a u) volume 0 1 ∧
      HasDerivAt (eulerI1 a) (eulerI2 a u) u := by
  have hs : Set.Ioi (-(1 / 2 : ℝ)) ∈ 𝓝 u := isOpen_Ioi.mem_nhds hu
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => eulerKer1 a x t) (F' := fun x t => eulerKer2 a x t)
    (bound := fun t => a * (a + 1) * (1 / 2 : ℝ) ^ (-a - 2) *
      (t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))))
    hs
    (Eventually.of_forall fun x =>
      (measurable_const.mul (((Measurable.pow_const measurable_id _).mul
        ((measurable_const.sub measurable_id).pow_const _)).mul
        ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)))
        |>.aestronglyMeasurable)
    (eulerKer1_intervalIntegrable ha hu)
    ((measurable_const.mul (((Measurable.pow_const measurable_id _).mul
      ((measurable_const.sub measurable_id).pow_const _)).mul
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)))
      |>.aestronglyMeasurable)
    ?_
    ((beta_kernel_intervalIntegrable ha).const_mul (a * (a + 1) * (1 / 2 : ℝ) ^ (-a - 2)))
    ?_
  · filter_upwards [ae_ne_zero_and_one] with t ⟨_, ht1⟩ ht x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact eulerKer2_bound_pointwise ha hx ht.1 (lt_of_le_of_ne ht.2 ht1)
  · filter_upwards [ae_ne_zero_and_one] with t ⟨_, _⟩ ht x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht_pos : 0 < t := ht.1
    have hhalf : (1 / 2 : ℝ) ≤ 1 + x * t := one_add_mul_ge_half hx ht_pos.le ht.2
    have hlin : HasDerivAt (fun x : ℝ => 1 + x * t) t x := by
      simpa using (hasDerivAt_id x |>.mul_const t).const_add (1 : ℝ)
    have hpow : HasDerivAt (fun x : ℝ => (1 + x * t) ^ (-a - 1))
        (t * (-a - 1) * (1 + x * t) ^ (-a - 2)) x := by
      have := hlin.rpow_const (p := -a - 1) (Or.inl (by linarith))
      refine this.congr_deriv ?_
      rw [show -a - 1 - 1 = -a - 2 by ring]
    have hmul := (hpow.const_mul (t ^ a * (1 - t) ^ (-(1 / 2 : ℝ)))).const_mul (-a)
    refine hmul.congr_deriv ?_
    unfold eulerKer2
    rw [Real.rpow_add ht_pos, Real.rpow_one]; ring

lemma hasDerivAt_eulerI1 {a u : ℝ} (ha : 0 < a) (hu : -(1 / 2 : ℝ) < u) :
    HasDerivAt (eulerI1 a) (eulerI2 a u) u :=
  (eulerI1_deriv_aux ha hu).2

lemma eulerKer2_intervalIntegrable {a u : ℝ} (ha : 0 < a) (hu : -(1 / 2 : ℝ) < u) :
    IntervalIntegrable (eulerKer2 a u) volume 0 1 :=
  (eulerI1_deriv_aux ha hu).1

/-- The Gauss hypergeometric ODE for `eulerI a` on `(0, ∞)`. -/
theorem eulerI_ode {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    u * (1 + u) * eulerI2 a u + (a + 1 / 2) * (2 * u + 1) * eulerI1 a u +
      a ^ 2 * eulerI a u = 0 := by
  have hu' : -(1 / 2 : ℝ) < u := by linarith
  have hint0 := eulerKer_intervalIntegrable ha hu'
  have hint1 := eulerKer1_intervalIntegrable ha hu'
  have hint2 := eulerKer2_intervalIntegrable ha hu'
  set G : ℝ → ℝ := fun t =>
    u * (1 + u) * eulerKer2 a u t + (a + 1 / 2) * (2 * u + 1) * eulerKer1 a u t +
      a ^ 2 * eulerKer a u t
  have hG_int : IntervalIntegrable G volume 0 1 :=
    ((hint2.const_mul _).add (hint1.const_mul _)).add (hint0.const_mul _)
  have hLHS : u * (1 + u) * eulerI2 a u + (a + 1 / 2) * (2 * u + 1) * eulerI1 a u +
      a ^ 2 * eulerI a u = ∫ t in (0 : ℝ)..1, G t := by
    unfold eulerI eulerI1 eulerI2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint2.const_mul _) (hint1.const_mul _),
      ← intervalIntegral.integral_add ((hint2.const_mul _).add (hint1.const_mul _))
        (hint0.const_mul _)]
  rw [hLHS]
  set H : ℝ → ℝ := fun t => a * (t ^ a * (1 - t) ^ (1 / 2 : ℝ) * (1 + u * t) ^ (-a - 1))
  have hH_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (G t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hut : 0 < 1 + u * t := by nlinarith
    have d1 : HasDerivAt (fun t : ℝ => t ^ a) (a * t ^ (a - 1)) t := by
      have := (hasDerivAt_id t).rpow_const (p := a) (Or.inl ht0.ne')
      refine this.congr_deriv ?_
      simp only [id_eq]; ring
    have d2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) * (-1)) t := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have := hsub.rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1t.ne')
      refine this.congr_deriv ?_
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]; ring
    have d3 : HasDerivAt (fun t : ℝ => (1 + u * t) ^ (-a - 1))
        ((-a - 1) * (1 + u * t) ^ (-a - 2) * u) t := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + u * t) u t :=
        (((hasDerivAt_id t).const_mul u).const_add (1 : ℝ)).congr_deriv (by ring)
      have := hlin.rpow_const (p := -a - 1) (Or.inl hut.ne')
      refine this.congr_deriv ?_
      rw [show -a - 1 - 1 = -a - 2 by ring]; ring
    have dprod := ((d1.mul d2).mul d3).const_mul a
    refine dprod.congr_deriv ?_
    simp only [Pi.mul_apply, G, eulerKer, eulerKer1, eulerKer2]
    have ht_a : t ^ a = t ^ (a - 1) * t := by
      conv_lhs => rw [show a = (a - 1) + 1 by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    have ht_a1 : t ^ (a + 1) = t ^ (a - 1) * t ^ 2 := by
      conv_lhs => rw [show a + 1 = (a - 1) + 2 by ring]
      rw [Real.rpow_add ht0, Real.rpow_two]
    have h1t_half : (1 - t) ^ (1 / 2 : ℝ) = (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - t) := by
      conv_lhs => rw [show (1 / 2 : ℝ) = -(1 / 2 : ℝ) + 1 by ring]
      rw [Real.rpow_add h1t, Real.rpow_one]
    have hut_a : (1 + u * t) ^ (-a) = (1 + u * t) ^ (-a - 2) * (1 + u * t) ^ 2 := by
      conv_lhs => rw [show (-a : ℝ) = (-a - 2) + 2 by ring]
      rw [Real.rpow_add hut, Real.rpow_two]
    have hut_a1 : (1 + u * t) ^ (-a - 1) = (1 + u * t) ^ (-a - 2) * (1 + u * t) := by
      conv_lhs => rw [show (-a - 1 : ℝ) = (-a - 2) + 1 by ring]
      rw [Real.rpow_add hut, Real.rpow_one]
    rw [ht_a, ht_a1, h1t_half, hut_a, hut_a1]
    ring
  have hlim_sub : Tendsto (fun ε : ℝ => ∫ t in ε..(1 - ε), G t) (𝓝[>] 0) (𝓝 0) := by
    have hH0 : Tendsto H (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt H 0 := by
        unfold H
        have h1 : ContinuousAt (fun t : ℝ => t ^ a) 0 := continuousAt_id.rpow_const (Or.inr ha.le)
        have h2 : ContinuousAt (fun t : ℝ => (1 - t) ^ (1 / 2 : ℝ)) 0 :=
          (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
        have h3 : ContinuousAt (fun t : ℝ => (1 + u * t) ^ (-a - 1)) 0 :=
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
            (Or.inl (by norm_num))
        exact ((h1.mul h2).mul h3).const_mul a
      have hval : H 0 = 0 := by simp [H, Real.zero_rpow ha.ne']
      have htend := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hval] at htend
    have hH1 : Tendsto (fun ε : ℝ => H (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ => H (1 - ε)) 0 := by
        unfold H
        have hsub : ContinuousAt (fun ε : ℝ => 1 - ε) 0 := continuousAt_const.sub continuousAt_id
        have h1 : ContinuousAt (fun ε : ℝ => (1 - ε) ^ a) 0 :=
          hsub.rpow_const (Or.inl (by norm_num))
        have h2 : ContinuousAt (fun ε : ℝ => (1 - (1 - ε)) ^ (1 / 2 : ℝ)) 0 := by
          have : (fun ε : ℝ => (1 - (1 - ε)) ^ (1 / 2 : ℝ)) = fun ε : ℝ => ε ^ (1 / 2 : ℝ) := by
            ext ε; ring_nf
          rw [this]
          exact continuousAt_id.rpow_const (Or.inr (by norm_num))
        have h3 : ContinuousAt (fun ε : ℝ => (1 + u * (1 - ε)) ^ (-a - 1)) 0 :=
          (continuousAt_const.add (continuousAt_const.mul hsub)).rpow_const
            (Or.inl (by show (1 : ℝ) + u * (1 - 0) ≠ 0; linarith))
        exact ((h1.mul h2).mul h3).const_mul a
      have hval : H (1 - 0) = 0 := by simp [H]
      have htend := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [hval] at htend
    have hev : (fun ε : ℝ => ∫ t in ε..(1 - ε), G t) =ᶠ[𝓝[>] 0] fun ε => H (1 - ε) - H ε := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
      have hle : ε ≤ 1 - ε := by linarith [hε.2]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
      · rw [Set.uIcc_of_le hle] at ht
        exact hH_deriv t ⟨by linarith [hε.1, ht.1], by linarith [hε.1, ht.2]⟩
      · exact hG_int.mono_set (by
          rw [Set.uIcc_of_le hle, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact Set.Icc_subset_Icc hε.1.le (by linarith [hε.1]))
    have hsub := hH1.sub hH0
    simp only [sub_zero] at hsub
    exact hsub.congr' hev.symm
  have hlim_int : Tendsto (fun ε : ℝ => ∫ t in ε..(1 - ε), G t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, G t)) := by
    have hsplit : (fun ε : ℝ => ∫ t in ε..(1 - ε), G t) =ᶠ[𝓝[>] 0]
        fun ε => (∫ t in (0 : ℝ)..(1 - ε), G t) - (∫ t in (0 : ℝ)..ε, G t) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
      have hi1 : IntervalIntegrable G volume 0 ε :=
        hG_int.mono_set (by
          rw [Set.uIcc_of_le hε.1.le, Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc le_rfl (by linarith [hε.2]))
      have hi2 : IntervalIntegrable G volume ε (1 - ε) :=
        hG_int.mono_set (by
          rw [Set.uIcc_of_le (by linarith [hε.2]), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc hε.1.le (by linarith [hε.1]))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      linarith
    have hG_Icc : IntegrableOn G (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hG_int
    have hcont : ContinuousOn (fun x : ℝ => ∫ t in (0 : ℝ)..x, G t) (Set.Icc 0 1) := by
      have := intervalIntegral.continuousOn_primitive_interval hG_Icc
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at this
    have h0' : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..ε, G t) (𝓝[>] 0) (𝓝 0) := by
      have hmap0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝[Set.Icc 0 1] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
        exact ⟨hx.1.le, hx.2.le⟩
      have h00 := (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hmap0
      rw [intervalIntegral.integral_same] at h00
      exact h00
    have h1' : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..(1 - ε), G t) (𝓝[>] 0)
        (𝓝 (∫ t in (0 : ℝ)..1, G t)) := by
      have hmap : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝[Set.Icc 0 1] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have htend : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0)) :=
            ((continuous_const (y := (1 : ℝ))).sub continuous_id).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          simpa using htend
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
          exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
      exact (hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hmap
    have hsub := h1'.sub h0'
    simp only [sub_zero] at hsub
    exact hsub.congr' hsplit.symm
  exact tendsto_nhds_unique hlim_int hlim_sub

/-- Master Wronskian uniqueness theorem: if `(u, φ)` satisfies the modular Picard-Fuchs ODE pair
on `[1, ∞)` with `u(1) = 0`, `u'(1) = 0`, `φ'(1) = -φ(1)/2`, then
`F a (-u y) = ((y + 1) / 2) * (φ y / φ 1)` for all `y ≥ 1`. -/
theorem hypergeom_eq_linear_phi {a K : ℝ} {u φ : ℝ → ℝ}
    (ha : 0 < a) (hK : 0 < K)
    (hu_cont : ContinuousOn u (Set.Ici 1))
    (hφ_cont : ContinuousOn φ (Set.Ici 1))
    (hu1 : u 1 = 0)
    (hu_pos : ∀ y > 1, 0 < u y)
    (hφ_pos : ∀ y ≥ 1, 0 < φ y)
    (hφ_d1 : HasDerivWithinAt φ (-(φ 1) / 2) (Set.Ici 1) 1)
    (hu_d1 : HasDerivWithinAt u 0 (Set.Ici 1) 1)
    (hu_ode : ∀ y > 1, HasDerivAt u (K * φ y ^ 2 * (u y * (1 + u y)) ^ (a + 1 / 2)) y)
    (hφ_diff : ∀ y > 1, DifferentiableAt ℝ φ y)
    (hφ_ode : ∀ y > 1,
      HasDerivAt (fun t => deriv φ t / φ t ^ 2)
        (-(a ^ 2 * K ^ 2 * φ y ^ 3 * (u y * (1 + u y)) ^ (2 * a))) y) :
    ∀ y ≥ 1, OMA.S_mo_258206.F a (-(u y : ℂ)) =
      ((((y + 1) / 2) * (φ y / φ 1) : ℝ) : ℂ) := by
  set h : ℝ → ℝ := fun y => hyperG a (u y)
  set R : ℝ → ℝ := fun y => ((y + 1) / 2) * (φ y / φ 1)
  have hφ1_pos : 0 < φ 1 := hφ_pos 1 le_rfl
  have hg_d : ∀ x > -(1 / 2 : ℝ), HasDerivAt (hyperG a) (gammaNorm a * eulerI1 a x) x :=
    fun x hx => (hasDerivAt_eulerI ha hx).const_mul (gammaNorm a)
  have hg'_d : ∀ x > -(1 / 2 : ℝ),
      HasDerivAt (fun t => gammaNorm a * eulerI1 a t) (gammaNorm a * eulerI2 a x) x :=
    fun x hx => (hasDerivAt_eulerI1 ha hx).const_mul (gammaNorm a)
  set dh : ℝ → ℝ := fun y => (gammaNorm a * eulerI1 a (u y)) *
    (K * φ y ^ 2 * (u y * (1 + u y)) ^ (a + 1 / 2))
  set dR : ℝ → ℝ := fun y => (1 / 2) * (φ y / φ 1) + ((y + 1) / 2) * (deriv φ y / φ 1)
  have hh_d : ∀ y > 1, HasDerivAt h (dh y) y := fun y hy =>
    (hg_d (u y) (by linarith [hu_pos y hy])).comp y (hu_ode y hy)
  have hR_d : ∀ y > 1, HasDerivAt R (dR y) y := fun y hy => by
    have hd1 : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) y := by
      simpa using ((hasDerivAt_id y).add_const (1 : ℝ)).div_const (2 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ => φ t / φ 1) (deriv φ y / φ 1) y :=
      (hφ_diff y hy).hasDerivAt.div_const (φ 1)
    exact hd1.mul hd2
  set W : ℝ → ℝ := fun y => (h y * dR y - dh y * R y) / φ y ^ 2
  have hdR_ode : ∀ y > 1, HasDerivAt (fun t => dR t / φ t ^ 2)
      (-(a ^ 2 * K ^ 2 * φ y ^ 2 * (u y * (1 + u y)) ^ (2 * a)) * R y) y := by
    intro y hy
    have hφy : φ y ≠ 0 := (hφ_pos y hy.le).ne'
    have heq : (fun t => dR t / φ t ^ 2) =ᶠ[𝓝 y]
        fun t => (1 / (2 * φ 1)) * (φ t)⁻¹ + ((t + 1) / (2 * φ 1)) * (deriv φ t / φ t ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      have hφt : φ t ≠ 0 := (hφ_pos t ht.le).ne'
      simp only [dR]; field_simp [hφt, hφ1_pos.ne']
    have d1 : HasDerivAt (fun t => (1 / (2 * φ 1)) * (φ t)⁻¹)
        ((1 / (2 * φ 1)) * (-(deriv φ y) / φ y ^ 2)) y :=
      ((hφ_diff y hy).hasDerivAt.inv hφy).const_mul _
    have d2a : HasDerivAt (fun t : ℝ => (t + 1) / (2 * φ 1)) (1 / (2 * φ 1)) y := by
      simpa using ((hasDerivAt_id y).add_const (1 : ℝ)).div_const (2 * φ 1)
    have d2 := d2a.mul (hφ_ode y hy)
    refine (d1.add d2).congr_of_eventuallyEq heq |>.congr_deriv ?_
    simp only [R]; field_simp [hφy, hφ1_pos.ne']; ring
  have hdh_ode : ∀ y > 1, HasDerivAt (fun t => dh t / φ t ^ 2)
      (-(a ^ 2 * K ^ 2 * φ y ^ 2 * (u y * (1 + u y)) ^ (2 * a)) * h y) y := by
    intro y hy
    have huy : 0 < u y := hu_pos y hy
    have hu1y : 0 < u y * (1 + u y) := by positivity
    have heq : (fun t => dh t / φ t ^ 2) =ᶠ[𝓝 y]
        fun t => K * ((gammaNorm a * eulerI1 a (u t)) * (u t * (1 + u t)) ^ (a + 1 / 2)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      have hφt : φ t ≠ 0 := (hφ_pos t ht.le).ne'
      simp only [dh]; field_simp [hφt]
    have d_g1 : HasDerivAt (fun t => gammaNorm a * eulerI1 a (u t))
        ((gammaNorm a * eulerI2 a (u y)) * (K * φ y ^ 2 * (u y * (1 + u y)) ^ (a + 1 / 2))) y :=
      (hg'_d (u y) (by linarith)).comp y (hu_ode y hy)
    have d_poly : HasDerivAt (fun t => u t * (1 + u t))
        ((2 * u y + 1) * (K * φ y ^ 2 * (u y * (1 + u y)) ^ (a + 1 / 2))) y := by
      have := (hu_ode y hy).mul ((hu_ode y hy).const_add (1 : ℝ))
      exact this.congr_deriv (by ring)
    have d_pow : HasDerivAt (fun t => (u t * (1 + u t)) ^ (a + 1 / 2))
        ((a + 1 / 2) * (u y * (1 + u y)) ^ (a + 1 / 2 - 1) *
          ((2 * u y + 1) * (K * φ y ^ 2 * (u y * (1 + u y)) ^ (a + 1 / 2)))) y :=
      (d_poly.rpow_const (p := a + 1 / 2) (Or.inl hu1y.ne')).congr_deriv (by ring)
    have d_all := (d_g1.mul d_pow).const_mul K
    refine d_all.congr_of_eventuallyEq heq |>.congr_deriv ?_
    have hode := eulerI_ode ha huy
    have hp1 : (u y * (1 + u y)) ^ (a + 1 / 2) * (u y * (1 + u y)) ^ (a + 1 / 2) =
        (u y * (1 + u y)) ^ (2 * a) * (u y * (1 + u y)) := by
      rw [← Real.rpow_add hu1y, show (a + 1 / 2) + (a + 1 / 2) = 2 * a + 1 by ring,
        Real.rpow_add hu1y, Real.rpow_one]
    have hp2 : (u y * (1 + u y)) ^ (a + 1 / 2 - 1) * (u y * (1 + u y)) ^ (a + 1 / 2) =
        (u y * (1 + u y)) ^ (2 * a) := by
      rw [← Real.rpow_add hu1y]; congr 1; ring
    simp only [h, hyperG]
    calc
      K * (gammaNorm a * eulerI2 a (u y) * (K * φ y ^ 2 * (u y * (1 + u y)) ^ (a + 1 / 2)) *
            (u y * (1 + u y)) ^ (a + 1 / 2) +
          gammaNorm a * eulerI1 a (u y) *
            ((a + 1 / 2) * (u y * (1 + u y)) ^ (a + 1 / 2 - 1) *
              ((2 * u y + 1) * (K * φ y ^ 2 * (u y * (1 + u y)) ^ (a + 1 / 2)))))
          = K ^ 2 * φ y ^ 2 * gammaNorm a *
              (eulerI2 a (u y) * ((u y * (1 + u y)) ^ (a + 1 / 2) * (u y * (1 + u y)) ^ (a + 1 / 2)) +
               eulerI1 a (u y) * ((a + 1 / 2) * (2 * u y + 1) *
                 ((u y * (1 + u y)) ^ (a + 1 / 2 - 1) * (u y * (1 + u y)) ^ (a + 1 / 2)))) := by ring
      _ = K ^ 2 * φ y ^ 2 * gammaNorm a * (u y * (1 + u y)) ^ (2 * a) *
            (u y * (1 + u y) * eulerI2 a (u y) + (a + 1 / 2) * (2 * u y + 1) * eulerI1 a (u y)) := by
          rw [hp1, hp2]; ring
      _ = -(a ^ 2 * K ^ 2 * φ y ^ 2 * (u y * (1 + u y)) ^ (2 * a)) *
            (gammaNorm a * eulerI a (u y)) := by
          have hsub : u y * (1 + u y) * eulerI2 a (u y) +
              (a + 1 / 2) * (2 * u y + 1) * eulerI1 a (u y) = -(a ^ 2 * eulerI a (u y)) := by
            linarith
          rw [hsub]; ring
  have hW_d : ∀ y > 1, HasDerivAt W 0 y := by
    intro y hy
    have heq : W = fun t => h t * (dR t / φ t ^ 2) - (dh t / φ t ^ 2) * R t := by
      ext t; simp only [W]; ring
    rw [heq]
    exact ((hh_d y hy).mul (hdR_ode y hy) |>.sub ((hdh_ode y hy).mul (hR_d y hy))).congr_deriv (by ring)
  have hW_const : ∀ y > 1, ∀ z > 1, W y = W z := by
    intro y hy z hz
    rcases lt_trichotomy y z with hlt | rfl | hgt
    · obtain ⟨_, _, hmvt⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hlt
        (fun t ht => (hW_d t (lt_of_lt_of_le hy ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hW_d t (lt_trans hy ht.1))
      have hsub := (div_eq_zero_iff.mp hmvt.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      linarith
    · rfl
    · obtain ⟨_, _, hmvt⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hgt
        (fun t ht => (hW_d t (lt_of_lt_of_le hz ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hW_d t (lt_trans hz ht.1))
      have hsub := (div_eq_zero_iff.mp hmvt.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
      linarith
  set C : ℝ := W 2
  have hW_eq : ∀ y > 1, W y = C := fun y hy => hW_const y hy 2 (by norm_num)
  have hR_pos : ∀ y ≥ 1, 0 < R y := fun y hy => by
    simp only [R]; exact mul_pos (by linarith) (div_pos (hφ_pos y hy) hφ1_pos)
  have hdiv_d : ∀ y > 1, HasDerivAt (fun t => h t / R t) (-C * (φ y ^ 2 / R y ^ 2)) y := by
    intro y hy
    have hRy : R y ≠ 0 := (hR_pos y hy.le).ne'
    have hφy : φ y ≠ 0 := (hφ_pos y hy.le).ne'
    refine ((hh_d y hy).div (hR_d y hy) hRy).congr_deriv ?_
    have hWy : (h y * dR y - dh y * R y) / φ y ^ 2 = C := hW_eq y hy
    have hnum : dh y * R y - h y * dR y = -C * φ y ^ 2 := by
      have := (div_eq_iff (pow_ne_zero 2 hφy)).mp hWy
      linarith
    rw [hnum]; ring
  have hh_d1 : HasDerivWithinAt h 0 (Set.Ici 1) 1 := by
    have h1 := (hg_d (u 1) (by rw [hu1]; norm_num)).comp_hasDerivWithinAt 1 hu_d1
    exact h1.congr_deriv (by ring)
  have hR_d1 : HasDerivWithinAt R 0 (Set.Ici 1) 1 := by
    have hd1 : HasDerivWithinAt (fun t : ℝ => (t + 1) / 2) (1 / 2) (Set.Ici 1) 1 :=
      (((hasDerivWithinAt_id (1 : ℝ) (Set.Ici (1 : ℝ))).add_const (1 : ℝ)).div_const (2 : ℝ)).congr_deriv
        (by norm_num)
    have hd2 : HasDerivWithinAt (fun t : ℝ => φ t / φ 1) ((-(φ 1) / 2) / φ 1) (Set.Ici 1) 1 :=
      hφ_d1.div_const (φ 1)
    refine (hd1.mul hd2).congr_deriv ?_
    field_simp [hφ1_pos.ne']; ring
  have hdiv_d1 : HasDerivWithinAt (fun t => h t / R t) 0 (Set.Ici 1) 1 := by
    exact (hh_d1.div hR_d1 (hR_pos 1 le_rfl).ne').congr_deriv (by simp)
  have hdiv_cont : ContinuousOn (fun t => h t / R t) (Set.Ici 1) := by
    refine ContinuousOn.div ?_ ?_ (fun t ht => (hR_pos t ht).ne')
    · intro y hy
      have hy1 : 1 ≤ y := hy
      have huy : -(1 / 2 : ℝ) < u y := by
        rcases eq_or_lt_of_le hy1 with rfl | hlt
        · rw [hu1]; norm_num
        · linarith [hu_pos y hlt]
      exact (hg_d (u y) huy).continuousAt.comp_continuousWithinAt (hu_cont y hy)
    · exact ((continuousOn_id.add continuousOn_const).div_const 2).mul (hφ_cont.div_const _)
  have hC0 : C = 0 := by
    by_contra hCne
    have hslope : Tendsto (fun y : ℝ => (h y / R y - h 1 / R 1) / (y - 1)) (𝓝[>] 1) (𝓝 0) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
        (hdiv_d1.mono (Set.Ioi_subset_Ici le_rfl))
      have hset : Set.Ioi (1 : ℝ) \ {(1 : ℝ)} = Set.Ioi (1 : ℝ) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro hx; exact hx.ne'
      rw [hset] at h1
      refine h1.congr fun y => ?_
      simp [slope_def_field]
    have hpos_lim : Tendsto (fun t : ℝ => φ t ^ 2 / R t ^ 2) (𝓝[≥] 1) (𝓝 (φ 1 ^ 2 / R 1 ^ 2)) := by
      have hR_cont : ContinuousOn R (Set.Ici 1) :=
        ((continuousOn_id.add continuousOn_const).div_const 2).mul (hφ_cont.div_const _)
      have h1mem : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := Set.self_mem_Ici
      exact ((hφ_cont 1 h1mem |>.pow 2).div (hR_cont 1 h1mem |>.pow 2)
        (pow_ne_zero 2 (hR_pos 1 le_rfl).ne')).tendsto
    have hL_pos : 0 < φ 1 ^ 2 / R 1 ^ 2 := by positivity
    have hε : 0 < |C| * (φ 1 ^ 2 / R 1 ^ 2) / 2 := by positivity
    have hev1 : ∀ᶠ t in 𝓝[≥] (1 : ℝ), (φ 1 ^ 2 / R 1 ^ 2) / 2 < φ t ^ 2 / R t ^ 2 :=
      hpos_lim.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨δ₁, hδ₁, hB1⟩ := Metric.mem_nhdsWithin_iff.mp hev1
    have hev2 : ∀ᶠ y in 𝓝[>] (1 : ℝ),
        |(h y / R y - h 1 / R 1) / (y - 1)| < |C| * (φ 1 ^ 2 / R 1 ^ 2) / 2 := by
      have := hslope.eventually (Metric.ball_mem_nhds 0 hε)
      filter_upwards [this] with y hy
      rw [Real.dist_eq, sub_zero] at hy
      exact hy
    obtain ⟨δ₂, hδ₂, hB2⟩ := Metric.mem_nhdsWithin_iff.mp hev2
    set y := 1 + min δ₁ δ₂ / 2
    have hy1 : 1 < y := by simp only [y]; linarith [lt_min hδ₁ hδ₂]
    have hyd2 : y ∈ Metric.ball (1 : ℝ) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [y, add_sub_cancel_left,
        abs_of_pos (by linarith [lt_min hδ₁ hδ₂] : 0 < min δ₁ δ₂ / 2)]
      linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂]
    have hB2y : |(h y / R y - h 1 / R 1) / (y - 1)| < |C| * (φ 1 ^ 2 / R 1 ^ 2) / 2 :=
      hB2 ⟨hyd2, hy1⟩
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t => h t / R t)
      (fun t => -C * (φ t ^ 2 / R t ^ 2)) hy1
      (hdiv_cont.mono Set.Icc_subset_Ici_self)
      (fun t ht => hdiv_d t ht.1)
    have hξd1 : ξ ∈ Metric.ball (1 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      have hξ2 : ξ < 1 + min δ₁ δ₂ / 2 := hξ.2
      linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂]
    have hB1ξ : (φ 1 ^ 2 / R 1 ^ 2) / 2 < φ ξ ^ 2 / R ξ ^ 2 := hB1 ⟨hξd1, hξ.1.le⟩
    have hposξ : 0 < φ ξ ^ 2 / R ξ ^ 2 :=
      div_pos (sq_pos_of_pos (hφ_pos ξ hξ.1.le)) (sq_pos_of_pos (hR_pos ξ hξ.1.le))
    rw [← hmvt, abs_mul, abs_neg, abs_of_pos hposξ] at hB2y
    have : |C| * ((φ 1 ^ 2 / R 1 ^ 2) / 2) < |C| * (φ ξ ^ 2 / R ξ ^ 2) :=
      mul_lt_mul_of_pos_left hB1ξ (abs_pos.mpr hCne)
    linarith
  have hdiv_eq_one : ∀ y ≥ 1, h y / R y = 1 := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hlt
    · simp only [h, R, hu1, hyperG_zero ha]; field_simp [hφ1_pos.ne']; ring
    · have hzero : ∀ t ∈ Set.Ioo (1 : ℝ) y, HasDerivAt (fun t => h t / R t) 0 t := by
        intro t ht
        simpa [hC0] using hdiv_d t ht.1
      obtain ⟨_, _, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t => h t / R t) (fun _ => 0) hlt
        (hdiv_cont.mono Set.Icc_subset_Ici_self) (fun t ht => hzero t ht)
      have h1 : h 1 / R 1 = 1 := by
        simp only [h, R, hu1, hyperG_zero ha]; field_simp [hφ1_pos.ne']; ring
      have hsub : h y / R y - h 1 / R 1 = 0 :=
        (div_eq_zero_iff.mp hmvt.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      linarith
  intro y hy
  have huy : -1 < u y := by
    rcases eq_or_lt_of_le hy with rfl | hlt
    · rw [hu1]; norm_num
    · linarith [hu_pos y hlt]
  rw [F_neg_real_eq_hyperG huy]
  congr 1
  exact (div_eq_one_iff_eq (hR_pos y hy).ne').mp (hdiv_eq_one y hy)

end

end OMA258206


/-! === Sec2_LevelOneAndGamma0Identities.lean === -/

namespace OMA258206

open Complex Real Set Filter Function ModularForm ModularFormClass MatrixGroups
  EisensteinSeries Derivative ModularGroup
open UpperHalfPlane hiding I
open scoped Topology Real MatrixGroups ModularForm ArithmeticFunction.sigma Manifold

/-! ### Part 0: Computable Pure-`ℤ`/`ℚ` Series Engine (outside `noncomputable section`) -/

def sigNat (k n : ℕ) : ℕ :=
  ((List.range n).map fun i => if n % (i + 1) = 0 then (i + 1) ^ k else 0).sum

def cE2z (n : ℕ) : ℤ := if n = 0 then 1 else -24 * (sigNat 1 n : ℤ)
def cE4z (n : ℕ) : ℤ := if n = 0 then 1 else 240 * (sigNat 3 n : ℤ)
def cE6z (n : ℕ) : ℤ := if n = 0 then 1 else -504 * (sigNat 5 n : ℤ)

def serMulZ (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map fun i => a i * b (n - i)).sum

def serScaleZ (m : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n % m = 0 then a (n / m) else 0

def cP2z (n : ℕ) : ℤ := 2 * serScaleZ 2 cE2z n - cE2z n

def cP3z (n : ℕ) : ℤ :=
  if n = 0 then 1 else 12 * ((sigNat 1 n : ℤ) - 3 * (if n % 3 = 0 then (sigNat 1 (n / 3) : ℤ) else 0))

def cDeltaNumZ (n : ℕ) : ℤ :=
  serMulZ (serMulZ cE4z cE4z) cE4z n - serMulZ cE6z cE6z n

def cE2 (n : ℕ) : ℚ := (cE2z n : ℚ)
def cE4 (n : ℕ) : ℚ := (cE4z n : ℚ)
def cE6 (n : ℕ) : ℚ := (cE6z n : ℚ)
def cP2 (n : ℕ) : ℚ := (cP2z n : ℚ)
def cP3 (n : ℕ) : ℚ := (cP3z n : ℚ)

def serMul (a b : ℕ → ℚ) (n : ℕ) : ℚ :=
  ((List.range (n + 1)).map fun i => a i * b (n - i)).sum

def serScale (m : ℕ) (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n % m = 0 then a (n / m) else 0

def cDelta (n : ℕ) : ℚ := (cDeltaNumZ n : ℚ) / 1728

def arrMulZ (a b : Array ℤ) (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map fun i => a[i]! * b[n - i]!).sum

def arrConvZ (a b : Array ℤ) : Array ℤ :=
  Array.ofFn (n := a.size) fun i => arrMulZ a b i.1

def e2Arr : Array ℤ :=
  #[1, -24, -72, -96, -168, -144, -288, -192, -360, -312, -432, -288, -672, -336, -576, -576, -744]

def e4Arr : Array ℤ :=
  #[1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400, 181680, 272160, 319680, 490560, 527520, 743040, 846720, 1123440]

def e6Arr : Array ℤ :=
  #[1, -504, -16632, -122976, -532728, -1575504, -4058208, -8471232, -17047800, -29883672, -51991632, -81170208, -129985632, -187132176, -279550656, -384422976, -545530104]

def d1Arr : Array ℤ :=
  #[0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136]

def d2Arr : Array ℤ := Array.ofFn (n := 17) fun i => if i.1 % 2 = 0 then d1Arr[i.1 / 2]! else 0
def d3Arr : Array ℤ := Array.ofFn (n := 17) fun i => if i.1 % 3 = 0 then d1Arr[i.1 / 3]! else 0
def p2Arr : Array ℤ := Array.ofFn (n := 17) fun i => 2 * (if i.1 % 2 = 0 then e2Arr[i.1 / 2]! else 0) - e2Arr[i.1]!
def p3Arr : Array ℤ := Array.ofFn (n := 17) fun i => cP3z i.1

def s2Arr : Array ℤ := Array.ofFn (n := 17) fun i => d1Arr[i.1]! + 64 * d2Arr[i.1]!
def p2_2Arr : Array ℤ := arrConvZ p2Arr p2Arr
def p2_4Arr : Array ℤ := arrConvZ p2_2Arr p2_2Arr
def p2_6Arr : Array ℤ := arrConvZ p2_4Arr p2_2Arr
def d12Arr : Array ℤ := arrConvZ d1Arr d2Arr
def l2BArr : Array ℤ :=
  let lhs := arrConvZ p2_6Arr d12Arr
  let rhs := arrConvZ (arrConvZ s2Arr s2Arr) s2Arr
  Array.ofFn (n := 17) fun i => lhs[i.1]! - rhs[i.1]!

def s3Arr : Array ℤ := Array.ofFn (n := 17) fun i => d1Arr[i.1]! + 729 * d3Arr[i.1]!
def p3_2Arr : Array ℤ := arrConvZ p3Arr p3Arr
def p3_4Arr : Array ℤ := arrConvZ p3_2Arr p3_2Arr
def p3_6Arr : Array ℤ := arrConvZ p3_4Arr p3_2Arr
def a3Arr : Array ℤ := Array.ofFn (n := 17) fun i => p3_6Arr[i.1]! - 108 * s3Arr[i.1]!
def d13Arr : Array ℤ := arrConvZ d1Arr d3Arr
def b3Arr : Array ℤ :=
  let s3sq := arrConvZ s3Arr s3Arr
  Array.ofFn (n := 17) fun i => s3sq[i.1]! + 2916 * d13Arr[i.1]!
def l3BArr : Array ℤ :=
  let lhs := arrConvZ (arrConvZ a3Arr a3Arr) d13Arr
  let rhs := arrConvZ b3Arr b3Arr
  Array.ofFn (n := 17) fun i => lhs[i.1]! - rhs[i.1]!

def a3Val : Array ℤ :=
  #[1, -36, 4968, -58356, 805320, 5784264, 48363912, 257024160, 1115886024, 4089911580,
    12988059696, 37043464752, 97023380328, 232853647464, 526140508608, 1127839304808, 2286222122952]

def b3Val : Array ℤ :=
  #[0, 0, 1, -48, 5454, -120016, 1777509, -7529328, 28503764, -94712112, 110801574, -125300912,
    565022598, 890086752, -2263534240, -10281045168, 18977482872]

def d13Val : Array ℤ :=
  #[0, 0, 0, 0, 1, -24, 252, -1496, 5406, -12096, 18836, -37488, 95013, -86480, -240420, 461448, 156468]

lemma e2Arr_ok : ∀ k : Fin 17, cE2z k.1 = e2Arr[k.1]! := by decide
lemma e4Arr_ok : ∀ k : Fin 17, cE4z k.1 = e4Arr[k.1]! := by decide
lemma e6Arr_ok : ∀ k : Fin 17, cE6z k.1 = e6Arr[k.1]! := by decide
lemma d1Arr_ok : ∀ k : Fin 17,
    arrMulZ (arrConvZ e4Arr e4Arr) e4Arr k.1 - arrMulZ e6Arr e6Arr k.1 = 1728 * d1Arr[k.1]! := by decide
lemma l2A_z_zero : ∀ k : Fin 2,
    cE4z k.1 + 4 * serScaleZ 2 cE4z k.1 - 5 * serMulZ cP2z cP2z k.1 = 0 := by decide
lemma l3A_z_zero : ∀ k : Fin 2,
    cE4z k.1 + 9 * serScaleZ 3 cE4z k.1 - 10 * serMulZ cP3z cP3z k.1 = 0 := by decide
lemma l2BArr_zero : ∀ k : Fin 17, l2BArr[k.1]! = 0 := by decide
lemma a3Arr_ok : ∀ k : Fin 17, a3Arr[k.1]! = a3Val[k.1]! := by decide
lemma d13Arr_ok : ∀ k : Fin 17, d13Arr[k.1]! = d13Val[k.1]! := by decide
lemma b3Arr_ok : ∀ k : Fin 17, b3Arr[k.1]! = b3Val[k.1]! := by decide
lemma l3BVal_zero : ∀ k : Fin 17,
    arrMulZ (arrConvZ a3Val a3Val) d13Val k.1 - arrMulZ b3Val b3Val k.1 = 0 := by decide

lemma l3BArr_zero (k : Fin 17) : l3BArr[k.1]! = 0 := by
  have ha : ∀ j < 17, a3Arr[j]! = a3Val[j]! := fun j hj => a3Arr_ok ⟨j, hj⟩
  have hd : ∀ j < 17, d13Arr[j]! = d13Val[j]! := fun j hj => d13Arr_ok ⟨j, hj⟩
  have hb : ∀ j < 17, b3Arr[j]! = b3Val[j]! := fun j hj => b3Arr_ok ⟨j, hj⟩
  have hconv_eq : ∀ {x y x' y' : Array ℤ} {n : ℕ}, n < 17 →
      (∀ j < 17, x[j]! = x'[j]!) → (∀ j < 17, y[j]! = y'[j]!) →
      arrMulZ x y n = arrMulZ x' y' n := by
    intro x y x' y' n hn hx hy
    unfold arrMulZ
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < n + 1 := List.mem_range.mp hi
    rw [hx i (by omega), hy (n - i) (by omega)]
  have ha2 : ∀ j < 17, (arrConvZ a3Arr a3Arr)[j]! = (arrConvZ a3Val a3Val)[j]! := by
    intro j hj
    unfold arrConvZ
    have h1 : j < (Array.ofFn (n := a3Arr.size) fun i => arrMulZ a3Arr a3Arr i.1).size := by
      rw [Array.size_ofFn]; exact hj
    have h2 : j < (Array.ofFn (n := a3Val.size) fun i => arrMulZ a3Val a3Val i.1).size := by
      rw [Array.size_ofFn]; exact hj
    rw [getElem!_pos _ j h1, getElem!_pos _ j h2, Array.getElem_ofFn, Array.getElem_ofFn]
    exact hconv_eq hj ha ha
  unfold l3BArr
  have hk' : k.1 < (Array.ofFn (n := 17) fun i =>
      (arrConvZ (arrConvZ a3Arr a3Arr) d13Arr)[i.1]! - (arrConvZ b3Arr b3Arr)[i.1]!).size := by
    rw [Array.size_ofFn]; exact k.2
  rw [getElem!_pos _ k.1 hk', Array.getElem_ofFn]
  have hsz1 : k.1 < (arrConvZ a3Arr a3Arr).size := by
    unfold arrConvZ; rw [Array.size_ofFn]; exact k.2
  have hsz2 : k.1 < b3Arr.size := k.2
  have hL : (arrConvZ (arrConvZ a3Arr a3Arr) d13Arr)[k.1]! =
      arrMulZ (arrConvZ a3Val a3Val) d13Val k.1 := by
    unfold arrConvZ
    have hlt : k.1 < (Array.ofFn (n := (Array.ofFn (n := a3Arr.size) fun i => arrMulZ a3Arr a3Arr i.1).size)
        fun i => arrMulZ (Array.ofFn (n := a3Arr.size) fun i => arrMulZ a3Arr a3Arr i.1) d13Arr i.1).size := by
      rw [Array.size_ofFn, Array.size_ofFn]; exact k.2
    rw [getElem!_pos _ k.1 hlt, Array.getElem_ofFn]
    exact hconv_eq k.2 ha2 hd
  have hR : (arrConvZ b3Arr b3Arr)[k.1]! = arrMulZ b3Val b3Val k.1 := by
    unfold arrConvZ
    have hlt : k.1 < (Array.ofFn (n := b3Arr.size) fun i => arrMulZ b3Arr b3Arr i.1).size := by
      rw [Array.size_ofFn]; exact k.2
    rw [getElem!_pos _ k.1 hlt, Array.getElem_ofFn]
    exact hconv_eq k.2 hb hb
  rw [hL, hR]
  exact l3BVal_zero k

lemma list_range_map_sum_int_cast (f : ℕ → ℤ) (m : ℕ) :
    (((List.range m).map f).sum : ℚ) = ((List.range m).map fun i => (f i : ℚ)).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Int.cast_add, ih]

lemma serMul_of_int (a b : ℕ → ℤ) (n : ℕ) :
    serMul (fun i => (a i : ℚ)) (fun i => (b i : ℚ)) n = (serMulZ a b n : ℚ) := by
  unfold serMul serMulZ
  rw [list_range_map_sum_int_cast]
  congr 1; ext i; push_cast; rfl

lemma serScale_of_int (m : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    serScale m (fun i => (a i : ℚ)) n = (serScaleZ m a n : ℚ) := by
  unfold serScale serScaleZ; split_ifs <;> simp

lemma arrConvZ_getElem! {a b : Array ℤ} {n : ℕ} (hn : n < a.size) :
    (arrConvZ a b)[n]! = arrMulZ a b n := by
  unfold arrConvZ
  have hlt : n < (Array.ofFn (n := a.size) fun i => arrMulZ a b i.1).size := by simpa using hn
  rw [getElem!_pos _ n hlt, Array.getElem_ofFn]

lemma serMulZ_eq_arrMulZ {a b : ℕ → ℤ} {av bv : Array ℤ} {N : ℕ}
    (ha : ∀ k < N, a k = av[k]!) (hb : ∀ k < N, b k = bv[k]!) {n : ℕ} (hn : n < N) :
    serMulZ a b n = arrMulZ av bv n := by
  unfold serMulZ arrMulZ
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < n + 1 := List.mem_range.mp hi
  rw [ha i (by omega), hb (n - i) (by omega)]

lemma serMulZ_eq_arrConvZ {a b : ℕ → ℤ} {av bv : Array ℤ}
    (hsz : av.size = 17)
    (ha : ∀ k < 17, a k = av[k]!) (hb : ∀ k < 17, b k = bv[k]!) {n : ℕ} (hn : n < 17) :
    serMulZ a b n = (arrConvZ av bv)[n]! := by
  rw [arrConvZ_getElem! (by omega)]
  exact serMulZ_eq_arrMulZ ha hb hn

lemma cDelta_eq_d1Arr {n : ℕ} (hn : n < 17) : cDelta n = (d1Arr[n]! : ℚ) := by
  unfold cDelta cDeltaNumZ
  have he4 : ∀ k < 17, cE4z k = e4Arr[k]! := fun k hk => e4Arr_ok ⟨k, hk⟩
  have he6 : ∀ k < 17, cE6z k = e6Arr[k]! := fun k hk => e6Arr_ok ⟨k, hk⟩
  have h42 : ∀ k < 17, serMulZ cE4z cE4z k = (arrConvZ e4Arr e4Arr)[k]! := fun k hk =>
    serMulZ_eq_arrConvZ rfl he4 he4 hk
  have h43 : serMulZ (serMulZ cE4z cE4z) cE4z n = arrMulZ (arrConvZ e4Arr e4Arr) e4Arr n :=
    serMulZ_eq_arrMulZ h42 he4 hn
  have h62 : serMulZ cE6z cE6z n = arrMulZ e6Arr e6Arr n :=
    serMulZ_eq_arrMulZ he6 he6 hn
  rw [h43, h62, d1Arr_ok ⟨n, hn⟩]
  push_cast; ring

lemma serMul_eq_arrConvZ_q {a b : ℕ → ℚ} {av bv : Array ℤ}
    (hsz : av.size = 17)
    (ha : ∀ k < 17, a k = (av[k]! : ℚ)) (hb : ∀ k < 17, b k = (bv[k]! : ℚ)) {n : ℕ} (hn : n < 17) :
    serMul a b n = ((arrConvZ av bv)[n]! : ℚ) := by
  have heq : serMul a b n = serMul (fun i => (av[i]! : ℚ)) (fun i => (bv[i]! : ℚ)) n := by
    unfold serMul
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < n + 1 := List.mem_range.mp hi
    rw [ha i (by omega), hb (n - i) (by omega)]
  rw [heq, serMul_of_int, arrConvZ_getElem! (by omega)]
  rfl

noncomputable section


/-! ### Part 1: Modular Form Slash, Denom, and Boundedness Helpers -/

lemma sl2_slash_eq {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F 𝒮ℒ k]
    (f : F) (γ : SL(2, ℤ)) : (f : ℍ → ℂ) ∣[k] γ = f :=
  SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩

lemma sl_slash_mul (k : ℤ) (f : ℍ → ℂ) (γ₁ γ₂ : SL(2, ℤ)) :
    f ∣[k] (γ₁ * γ₂) = (f ∣[k] γ₁) ∣[k] γ₂ := by
  simp only [ModularForm.SL_slash, SlashAction.slash_mul]

abbrev mapSLR (γ : SL(2, ℤ)) : GL (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)

lemma denom_SL_eq (γ : SL(2, ℤ)) (z : ℍ) :
    denom (mapSLR γ) z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  change ((γ 1 0 : ℝ) : ℂ) * z + ((γ 1 1 : ℝ) : ℂ) = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)
  simp

lemma denom_T_eq_one (z : ℍ) : denom (mapSLR T) z = 1 := by
  rw [denom_SL_eq]; simp [ModularGroup.T]

lemma STj_mat (j : ℤ) :
    ((S * T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, j] := by
  have hTj : ((T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, j; 0, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [ModularGroup.coe_T_zpow]
  change ((S : Matrix (Fin 2) (Fin 2) ℤ) * ((T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) = _
  rw [hTj]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

lemma denom_STj_eq (j : ℤ) (z : ℍ) :
    denom (mapSLR (S * T ^ j)) z = (z : ℂ) + (j : ℂ) := by
  rw [denom_SL_eq]
  have h10 : ((S * T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    rw [STj_mat]; rfl
  have h11 : ((S * T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = j := by
    rw [STj_mat]; rfl
  rw [h10, h11]; simp

structure UHPHom where
  toFun : ℍ → ℂ

instance : FunLike UHPHom ℍ ℂ where
  coe := UHPHom.toFun
  coe_injective := fun ⟨_⟩ ⟨_⟩ h => congrArg UHPHom.mk h

lemma qExpansion_coeff_unique_fn {h : ℝ} {f : ℍ → ℂ} {c : ℕ → ℂ} (hh : 0 < h)
    (hfanalytic : AnalyticAt ℂ (cuspFunction h f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • Periodic.qParam h τ ^ m) (f τ)) (m : ℕ) :
    c m = (qExpansion h f).coeff m :=
  UpperHalfPlane.qExpansion_coeff_unique (UHPHom.mk f) hh hfanalytic hf m

lemma mdiff_pow {f : ℍ → ℂ} (hf : MDiff f) (n : ℕ) : MDiff (fun w => f w ^ n) := by
  induction n with
  | zero => simpa using (mdifferentiable_const (c := (1 : ℂ)))
  | succ n ih =>
    have heq : (fun w => f w ^ (n + 1)) = (fun w => f w ^ n) * f := by ext w; simp [pow_succ]
    rw [heq]; exact ih.mul hf

lemma mdiff_div_const {f : ℍ → ℂ} (hf : MDiff f) (c : ℂ) : MDiff (fun w => f w / c) := by
  have heq : (fun w => f w / c) = (fun _ => c⁻¹) * f := by ext w; simp [div_eq_mul_inv, mul_comm]
  rw [heq]; exact mdifferentiable_const.mul hf

lemma bdd_add {f g : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (fun w => f w + g w) := hf.add hg

lemma bdd_sub {f g : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (fun w => f w - g w) := hf.sub hg

lemma bdd_mul {f g : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (fun w => f w * g w) := hf.mul hg

lemma bdd_const_mul (c : ℂ) {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (fun w => c * f w) := hf.const_mul_left c

lemma bdd_pow {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (n : ℕ) :
    IsBoundedAtImInfty (fun w => f w ^ n) := by
  induction n with
  | zero =>
    exact Asymptotics.isBigO_of_le atImInfty (fun _ : ℍ => by simp)
  | succ n ih => simpa [pow_succ] using bdd_mul ih hf

lemma E4_stmt_eq_E4 (z : ℍ) : OMA.S_mo_258206.E₄ (z : ℂ) = ModularForm.E₄ z := by
  have hq := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ z
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have hcoef : -(2 * (4 : ℂ) / (bernoulli 4 : ℂ)) = 240 := by
    rw [hb4]; push_cast; norm_num
  unfold OMA.S_mo_258206.E₄
  change 1 + 240 * ∑' n : ℕ, (σ 3 (n + 1) : ℂ) * cexp (2 * π * I * z) ^ (n + 1) =
    ModularForm.E (by norm_num : 3 ≤ 4) z
  rw [hq]
  simp only [Nat.reduceSub, Nat.cast_ofNat, zpow_natCast]
  rw [tsum_pnat_eq_tsum_succ (f := fun n => (σ 3 n : ℂ) * cexp (2 * π * I * z) ^ n)]
  have hcoef' : (2 * (4 : ℂ) / (bernoulli 4 : ℂ)) = -240 := by linear_combination -hcoef
  rw [hcoef']
  ring

lemma jInv_eq_E4_cube_div_Δ (z : ℍ) :
    OMA.S_mo_258206.jInv (z : ℂ) = ModularForm.E₄ z ^ 3 / ModularForm.discriminant z := by
  unfold OMA.S_mo_258206.jInv ModularForm.discriminant
  rw [E4_stmt_eq_E4 z]

/-! ### Part 2: Building Level-1 `ModularForm` and `qExpansion` of `D f` -/

def mkLevelOneMF (k : ℤ) (f : ℍ → ℂ)
    (hS : f ∣[k] S = f) (hT : f ∣[k] T = f) (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) :
    ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact SlashInvariantForm.slash_action_generators_SL2Z hS hT γ
  holo' := hhol
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z hS hT γ]
    exact hbdd

@[simp]
lemma mkLevelOneMF_apply (k : ℤ) (f : ℍ → ℂ) (hS hT hhol hbdd) (z : ℍ) :
    mkLevelOneMF k f hS hT hhol hbdd z = f z := rfl

lemma periodic_of_T_invariant {k : ℤ} {f : ℍ → ℂ} (hT : f ∣[k] T = f) :
    Function.Periodic (f ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simp [hw]
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    have h := congrFun hT ⟨w, hw⟩
    rw [SL_slash_apply, modular_T_smul] at h
    have hd : denom (mapSLR T) (⟨w, hw⟩ : ℍ) = 1 := denom_T_eq_one _
    rw [hd, one_zpow, mul_one] at h
    convert h using 2
    ext; simp [add_comm]
  · have hw1 : ¬ 0 < (w + 1).im := by simp [hw]
    simp [ofComplex_apply_of_im_nonpos (not_lt.mp hw1), ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

lemma deriv_eq_qParam_mul_deriv_cuspFunction {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (z : ℍ) :
    D f z = Periodic.qParam 1 z * deriv (cuspFunction 1 f) (Periodic.qParam 1 z) := by
  have hF_diff : DifferentiableAt ℂ (cuspFunction 1 f) (Periodic.qParam 1 z) :=
    differentiableAt_cuspFunction one_pos hfper hfhol hfbdd
      (by simpa using norm_qParam_lt_one 1 z)
  have hq_deriv : HasDerivAt (fun w : ℂ => Periodic.qParam 1 w) (2 * π * I * Periodic.qParam 1 z) (z : ℂ) := by
    have heq : (fun w : ℂ => Periodic.qParam 1 w) = fun w => cexp ((2 * π * I) * w) := by
      ext w; simp [Periodic.qParam]
    rw [heq]
    have hlin : HasDerivAt (fun w : ℂ => (2 * π * I) * w) (2 * π * I) (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul (2 * π * I)
    have hexp := hlin.cexp
    simpa [Periodic.qParam, mul_comm] using hexp
  have hcomp : HasDerivAt ((cuspFunction 1 f) ∘ (fun w : ℂ => Periodic.qParam 1 w))
      (deriv (cuspFunction 1 f) (Periodic.qParam 1 z) * (2 * π * I * Periodic.qParam 1 z)) (z : ℂ) :=
    hF_diff.hasDerivAt.comp (z : ℂ) hq_deriv
  have hev : (f ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] ((cuspFunction 1 f) ∘ (fun w : ℂ => Periodic.qParam 1 w)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact (eq_cuspFunction ⟨w, hw⟩ one_ne_zero hfper).symm
  have hd := (hcomp.congr_of_eventuallyEq hev).deriv
  unfold normalizedDerivOfComplex
  rw [hd]
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp [h2pi]

lemma isBoundedAtImInfty_D {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) : IsBoundedAtImInfty (D f) := by
  set G : ℂ → ℂ := fun q => q * deriv (cuspFunction 1 f) q
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    differentiableOn_id.mul
      ((differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd).deriv Metric.isOpen_ball)
  have hG_cont : ContinuousAt G 0 :=
    (hG_diff.differentiableAt (Metric.ball_mem_nhds 0 zero_lt_one)).continuousAt
  have htend : Tendsto (D f) atImInfty (𝓝 0) := by
    have hcomp := hG_cont.tendsto.comp (qParam_tendsto_atImInfty one_pos)
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0] at hcomp
    refine hcomp.congr fun z => ?_
    exact (deriv_eq_qParam_mul_deriv_cuspFunction hfper hfhol hfbdd z).symm
  exact htend.isBigO_one ℝ

lemma qExpansion_D_coeff_zero {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) : (qExpansion 1 (D f)).coeff 0 = 0 := by
  have hD_per : Function.Periodic ((D f) ∘ ofComplex) 1 := by
    intro w
    by_cases hw : 0 < w.im
    · have hw1 : 0 < (w + 1).im := by simp [hw]
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
      rw [deriv_eq_qParam_mul_deriv_cuspFunction hfper hfhol hfbdd ⟨w + 1, hw1⟩,
        deriv_eq_qParam_mul_deriv_cuspFunction hfper hfhol hfbdd ⟨w, hw⟩]
      have hq : Periodic.qParam 1 (w + 1) = Periodic.qParam 1 w := by
        simp [Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
      simp only [hq]
    · have hw1 : ¬ 0 < (w + 1).im := by simp [hw]
      simp [ofComplex_apply_of_im_nonpos (not_lt.mp hw1), ofComplex_apply_of_im_nonpos (not_lt.mp hw)]
  have hD_hol : MDiff (D f) := normalizedDerivOfComplex_mdifferentiable hfhol
  have hD_bdd : IsBoundedAtImInfty (D f) := isBoundedAtImInfty_D hfper hfhol hfbdd
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
    (analyticAt_cuspFunction_zero one_pos hD_per hD_hol hD_bdd) hD_per]
  set G : ℂ → ℂ := fun q => q * deriv (cuspFunction 1 f) q
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    differentiableOn_id.mul
      ((differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd).deriv Metric.isOpen_ball)
  have htend : Tendsto (D f) atImInfty (𝓝 0) := by
    have hcomp := (hG_diff.differentiableAt (Metric.ball_mem_nhds 0 zero_lt_one)).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty one_pos)
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0] at hcomp
    exact hcomp.congr fun z => (deriv_eq_qParam_mul_deriv_cuspFunction hfper hfhol hfbdd z).symm
  exact htend.limUnder_eq

/-! ### Part 3: Ramanujan's Three Level-1 Differential Identities -/

lemma E2_T_invariant : E2 ∣[(2 : ℤ)] T = E2 := by
  rw [E2_slash_action T, D2_T, smul_zero, sub_zero]

lemma periodic_E2 : Function.Periodic (E2 ∘ ofComplex) 1 :=
  periodic_of_T_invariant E2_T_invariant

lemma qExpansion_E2_coeff (m : ℕ) :
    (qExpansion 1 E2).coeff m = if m = 0 then 1 else -24 * (σ 1 m : ℂ) := by
  have h := hasSum_qExpansion_E2
  have h' : ∀ τ : ℍ, HasSum (fun n : ℕ => (if n = 0 then 1 else -24 * (σ 1 n : ℂ)) • Periodic.qParam 1 τ ^ n)
      (E2 τ) := fun τ => by
    simpa [Periodic.qParam] using h τ
  exact (qExpansion_coeff_unique_fn one_pos
    (analyticAt_cuspFunction_zero one_pos periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2)
    h' m).symm

lemma E2_qExpansion_coeff_zero : (qExpansion 1 E2).coeff 0 = 1 := by
  simp [qExpansion_E2_coeff]

/-- Ramanujan's first identity: `D E₂ = (E₂² - E₄) / 12`. -/
theorem ramanujan_D_E2 (z : ℍ) : D E2 z = (E2 z ^ 2 - E₄ z) / 12 := by
  set F : ℍ → ℂ := fun w => 12 * D E2 w - E2 w ^ 2
  have hF_T : F ∣[(4 : ℤ)] T = F := by
    ext w
    have hDT : (D E2 ∣[(4 : ℤ)] T) w = D E2 w := by
      have h := congrFun (normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable (γ := T)) w
      rw [E2_T_invariant] at h
      have hT10 : T 1 0 = 0 := by decide
      simpa [hT10] using h.symm
    have hE2T : (E2 ∣[(2 : ℤ)] T) w = E2 w := congrFun E2_T_invariant w
    simp only [SL_slash_apply, F, denom_T_eq_one, one_zpow, mul_one] at hDT hE2T ⊢
    rw [hDT, hE2T]
  have hF_S : F ∣[(4 : ℤ)] S = F := by
    ext w
    have hE2S_all : E2 ∣[(2 : ℤ)] S = fun τ => E2 τ + 6 / (π * I) / (τ : ℂ) := by
      ext τ
      have h := congrFun (E2_slash_action S) τ
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2_S, riemannZeta_two] at h
      rw [h]; field_simp [Real.pi_ne_zero, I_ne_zero, τ.ne_zero]; ring_nf; rw [I_sq]; ring
    have hDS_lhs : D (E2 ∣[(2 : ℤ)] S) w = D E2 w - 6 / (π * I) * (2 * π * I)⁻¹ / (w : ℂ) ^ 2 := by
      rw [hE2S_all]
      have hinv : MDiff (fun τ : ℍ => (6 / (π * I)) / (τ : ℂ)) := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        intro z hz
        have hne : z ≠ 0 := (⟨z, hz⟩ : ℍ).ne_zero
        have heq : (fun x : ℂ => (6 / (π * I)) / (ofComplex x : ℂ)) =ᶠ[𝓝 z]
            fun x => (6 / (π * I)) / x := by
          filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with x hx
          simp [ofComplex_apply_of_im_pos hx]
        exact ((differentiableAt_const _).div differentiableAt_id hne).congr_of_eventuallyEq heq
          |>.differentiableWithinAt
      have hadd := congrFun (normalizedDerivOfComplex_add E2 (fun τ => (6 / (π * I)) / (τ : ℂ))
        E2_mdifferentiable hinv) w
      rw [show (fun τ : ℍ => E2 τ + 6 / (π * I) / (τ : ℂ)) =
        E2 + (fun τ : ℍ => (6 / (π * I)) / (τ : ℂ)) from rfl, hadd]
      simp only [Pi.add_apply, normalizedDerivOfComplex]
      have hev : ((fun τ : ℍ => (6 / (π * I)) / (τ : ℂ)) ∘ ofComplex) =ᶠ[𝓝 (w : ℂ)]
          fun x : ℂ => (6 / (π * I)) * x⁻¹ := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds w.2] with x hx
        simp [ofComplex_apply_of_im_pos hx, div_eq_mul_inv]
      have hd : HasDerivAt (fun x : ℂ => (6 / (π * I)) * x⁻¹)
          ((6 / (π * I)) * -((w : ℂ) ^ 2)⁻¹) (w : ℂ) :=
        ((hasDerivAt_inv w.ne_zero).const_mul (6 / (π * I)))
      rw [(hd.congr_of_eventuallyEq hev).deriv]
      ring
    have hDS_rhs := congrFun (normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable (γ := S)) w
    simp only [Pi.sub_apply, show S 1 0 = 1 by decide, Int.cast_one, ModularGroup.denom_S] at hDS_rhs
    have hE2Sw : (E2 ∣[(2 : ℤ)] S) w = E2 w + 6 / (π * I) / (w : ℂ) := congrFun hE2S_all w
    have hDSw : (D E2 ∣[(4 : ℤ)] S) w = D E2 w - 6 / (π * I) * (2 * π * I)⁻¹ / (w : ℂ) ^ 2 +
        2 * (2 * π * I)⁻¹ * (1 / (w : ℂ)) * (E2 w + 6 / (π * I) / (w : ℂ)) := by
      have := hDS_lhs.symm.trans hDS_rhs
      rw [hE2Sw] at this
      change (D E2 ∣[(2 + 2 : ℤ)] S) w = _
      linear_combination -this
    have hS4 : (F ∣[(4 : ℤ)] S) w = 12 * (D E2 ∣[(4 : ℤ)] S) w - ((E2 ∣[(2 : ℤ)] S) w) ^ 2 := by
      simp only [SL_slash_apply, F, ModularGroup.denom_S]
      have hpow : ((w : ℂ) ^ (-4 : ℤ)) = ((w : ℂ) ^ (-2 : ℤ)) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul]; rfl
      rw [hpow]; ring
    rw [hS4, hDSw, hE2Sw]
    simp only [F]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw : (w : ℂ) ≠ 0 := w.ne_zero
    field_simp [hpi, I_ne_zero, hw]
    ring_nf
  have hF_hol : MDiff F :=
    (mdifferentiable_const.mul (normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable)).sub
      (mdiff_pow E2_mdifferentiable 2)
  have hF_bdd : IsBoundedAtImInfty F :=
    bdd_sub (bdd_const_mul 12 (isBoundedAtImInfty_D periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2))
      (bdd_pow isBoundedAtImInfty_E2 2)
  let MF : ModularForm 𝒮ℒ 4 := mkLevelOneMF 4 F hF_S hF_T hF_hol hF_bdd
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • E₄ = MF :=
    (finrank_eq_one_iff_of_nonzero' E₄ (E_ne_zero (by norm_num) ⟨2, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_four_rank_one) MF
  have hF_c0 : (qExpansion 1 (MF : ℍ → ℂ)).coeff 0 = -1 := by
    have hD_per : Function.Periodic ((D E2) ∘ ofComplex) 1 := by
      have hDT : (D E2) ∣[(4 : ℤ)] T = D E2 := by
        ext w
        have h := congrFun (normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable (γ := T)) w
        rw [E2_T_invariant] at h
        have hT10 : T 1 0 = 0 := by decide
        simpa [hT10] using h.symm
      exact periodic_of_T_invariant hDT
    have hD_an : AnalyticAt ℂ (cuspFunction 1 (D E2)) 0 :=
      analyticAt_cuspFunction_zero one_pos hD_per
        (normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable)
        (isBoundedAtImInfty_D periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2)
    have hE2_an : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
      analyticAt_cuspFunction_zero one_pos periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2
    have h12D_an : AnalyticAt ℂ (cuspFunction 1 ((12 : ℂ) • D E2)) 0 := by
      rw [cuspFunction_smul hD_an.continuousAt]; exact hD_an.const_smul
    have hE2sq_an : AnalyticAt ℂ (cuspFunction 1 (E2 * E2)) 0 := by
      rw [cuspFunction_mul hE2_an.continuousAt hE2_an.continuousAt]; exact hE2_an.mul hE2_an
    have hMF_eq : (MF : ℍ → ℂ) = (12 : ℂ) • D E2 - E2 * E2 := by
      ext w; simp [MF, F, sq]
    rw [hMF_eq, qExpansion_sub h12D_an hE2sq_an, qExpansion_smul hD_an, qExpansion_mul hE2_an hE2_an]
    simp only [map_sub, map_mul, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff]
    rw [qExpansion_D_coeff_zero periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2,
      E2_qExpansion_coeff_zero]
    norm_num
  have hc_val : c = -1 := by
    have hq := congr_arg (fun f : ModularForm 𝒮ℒ 4 => (qExpansion 1 (f : ℍ → ℂ)).coeff 0) hc
    rw [FunLike.coe_smul, qExpansion_smul (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL),
      PowerSeries.coeff_smul, E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩, smul_eq_mul, mul_one, hF_c0] at hq
    exact hq
  have hz := congrFun (congrArg DFunLike.coe hc) z
  rw [hc_val] at hz
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, neg_one_mul, MF, mkLevelOneMF_apply,
    F] at hz
  linear_combination -hz / 12

/-- Ramanujan's second identity: `D E₄ = (E₂ * E₄ - E₆) / 3`. -/
theorem ramanujan_D_E4 (z : ℍ) : D E₄ z = (E2 z * E₄ z - E₆ z) / 3 := by
  set F : ℍ → ℂ := serreDerivative (4 : ℤ) E₄
  have hE4_hol : MDiff (E₄ : ℍ → ℂ) := ModularFormClass.holo E₄
  have hE4_per : Function.Periodic ((E₄ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  have hE4_bdd : IsBoundedAtImInfty (E₄ : ℍ → ℂ) := ModularFormClass.bdd_at_infty E₄
  have hF_S : F ∣[(6 : ℤ)] S = F :=
    serreDerivative_slash_invariant hE4_hol (sl2_slash_eq E₄ S)
  have hF_T : F ∣[(6 : ℤ)] T = F :=
    serreDerivative_slash_invariant hE4_hol (sl2_slash_eq E₄ T)
  have hF_hol : MDiff F := serreDerivative_mdifferentiable _ hE4_hol
  have hF_bdd : IsBoundedAtImInfty F := by
    have h1 := isBoundedAtImInfty_D hE4_per hE4_hol hE4_bdd
    have h2 := bdd_const_mul ((4 : ℂ) * 12⁻¹) (bdd_mul isBoundedAtImInfty_E2 hE4_bdd)
    have hsub := bdd_sub h1 h2
    refine hsub.congr (fun w => ?_) (fun _ => rfl)
    simp only [F, serreDerivative]; ring
  let MF : ModularForm 𝒮ℒ 6 := mkLevelOneMF 6 F hF_S hF_T hF_hol hF_bdd
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • E₆ = MF :=
    (finrank_eq_one_iff_of_nonzero' E₆ (E_ne_zero (by norm_num) ⟨3, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_six_rank_one) MF
  have hF_c0 : (qExpansion 1 (MF : ℍ → ℂ)).coeff 0 = -(1 / 3 : ℂ) := by
    have hD_per : Function.Periodic ((D E₄) ∘ ofComplex) 1 := by
      have hDT : (D E₄) ∣[(6 : ℤ)] T = D E₄ := by
        ext w
        have h := congrFun (normalizedDerivOfComplex_SL_slash (k := 4) hE4_hol (γ := T)) w
        rw [sl2_slash_eq E₄ T] at h
        have hT10 : T 1 0 = 0 := by decide
        simpa [hT10] using h.symm
      exact periodic_of_T_invariant hDT
    have hD_an : AnalyticAt ℂ (cuspFunction 1 (D E₄)) 0 :=
      analyticAt_cuspFunction_zero one_pos hD_per (normalizedDerivOfComplex_mdifferentiable hE4_hol)
        (isBoundedAtImInfty_D hE4_per hE4_hol hE4_bdd)
    have hE2_an : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
      analyticAt_cuspFunction_zero one_pos periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2
    have hE4_an : AnalyticAt ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
    have hprod_an : AnalyticAt ℂ (cuspFunction 1 (E2 * (E₄ : ℍ → ℂ))) 0 := by
      rw [cuspFunction_mul hE2_an.continuousAt hE4_an.continuousAt]; exact hE2_an.mul hE4_an
    have hsmul_an : AnalyticAt ℂ (cuspFunction 1 (((4 : ℂ) * 12⁻¹) • (E2 * (E₄ : ℍ → ℂ)))) 0 := by
      rw [cuspFunction_smul hprod_an.continuousAt]; exact hprod_an.const_smul
    have hMF_eq : (MF : ℍ → ℂ) = D E₄ - ((4 : ℂ) * 12⁻¹) • (E2 * (E₄ : ℍ → ℂ)) := by
      ext w; simp [MF, F, mul_assoc]
    rw [hMF_eq, qExpansion_sub hD_an hsmul_an, qExpansion_smul hprod_an, qExpansion_mul hE2_an hE4_an]
    simp only [map_sub, map_mul, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff]
    rw [qExpansion_D_coeff_zero hE4_per hE4_hol hE4_bdd, E2_qExpansion_coeff_zero,
      E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩]
    norm_num
  have hc_val : c = -(1 / 3 : ℂ) := by
    have hq := congr_arg (fun f : ModularForm 𝒮ℒ 6 => (qExpansion 1 (f : ℍ → ℂ)).coeff 0) hc
    rw [FunLike.coe_smul, qExpansion_smul (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL),
      PowerSeries.coeff_smul, E_qExpansion_coeff_zero (by norm_num) ⟨3, rfl⟩, smul_eq_mul, mul_one, hF_c0] at hq
    exact hq
  have hz := congrFun (congrArg DFunLike.coe hc) z
  rw [hc_val] at hz
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, MF, mkLevelOneMF_apply,
    F, serreDerivative] at hz
  linear_combination -hz

/-- Ramanujan's third identity: `D E₆ = (E₂ * E₆ - E₄²) / 2`. -/
theorem ramanujan_D_E6 (z : ℍ) : D E₆ z = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  set F : ℍ → ℂ := serreDerivative (6 : ℤ) E₆
  have hE6_hol : MDiff (E₆ : ℍ → ℂ) := ModularFormClass.holo E₆
  have hE6_per : Function.Periodic ((E₆ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL
  have hE6_bdd : IsBoundedAtImInfty (E₆ : ℍ → ℂ) := ModularFormClass.bdd_at_infty E₆
  have hF_S : F ∣[(8 : ℤ)] S = F :=
    serreDerivative_slash_invariant hE6_hol (sl2_slash_eq E₆ S)
  have hF_T : F ∣[(8 : ℤ)] T = F :=
    serreDerivative_slash_invariant hE6_hol (sl2_slash_eq E₆ T)
  have hF_hol : MDiff F := serreDerivative_mdifferentiable _ hE6_hol
  have hF_bdd : IsBoundedAtImInfty F := by
    have h1 := isBoundedAtImInfty_D hE6_per hE6_hol hE6_bdd
    have h2 := bdd_const_mul ((6 : ℂ) * 12⁻¹) (bdd_mul isBoundedAtImInfty_E2 hE6_bdd)
    have hsub := bdd_sub h1 h2
    refine hsub.congr (fun w => ?_) (fun _ => rfl)
    simp only [F, serreDerivative]; ring
  let MF : ModularForm 𝒮ℒ 8 := mkLevelOneMF 8 F hF_S hF_T hF_hol hF_bdd
  have hrank8 : Module.rank ℂ (ModularForm 𝒮ℒ 8) = 1 := by
    have h := ModularForm.dimension_level_one 8 ⟨4, rfl⟩
    simpa [Nat.ModEq] using h
  let E4sq : ModularForm 𝒮ℒ 8 := ModularForm.mcast (by decide) (E₄.mul E₄)
  have hE4sq_ne : E4sq ≠ 0 := by
    intro h
    have hq := congr_arg (fun f : ModularForm 𝒮ℒ 8 => (qExpansion 1 (f : ℍ → ℂ)).coeff 0) h
    have hc0 : (qExpansion 1 (E4sq : ℍ → ℂ)).coeff 0 = 1 := by
      change (qExpansion 1 (E₄.mul E₄ : ℍ → ℂ)).coeff 0 = 1
      rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
      simp [PowerSeries.coeff_mul, E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩]
    rw [hc0] at hq
    simp [qExpansion_zero] at hq
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • E4sq = MF :=
    (finrank_eq_one_iff_of_nonzero' E4sq hE4sq_ne).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp hrank8) MF
  have hF_c0 : (qExpansion 1 (MF : ℍ → ℂ)).coeff 0 = -(1 / 2 : ℂ) := by
    have hD_per : Function.Periodic ((D E₆) ∘ ofComplex) 1 := by
      have hDT : (D E₆) ∣[(8 : ℤ)] T = D E₆ := by
        ext w
        have h := congrFun (normalizedDerivOfComplex_SL_slash (k := 6) hE6_hol (γ := T)) w
        rw [sl2_slash_eq E₆ T] at h
        have hT10 : T 1 0 = 0 := by decide
        simpa [hT10] using h.symm
      exact periodic_of_T_invariant hDT
    have hD_an : AnalyticAt ℂ (cuspFunction 1 (D E₆)) 0 :=
      analyticAt_cuspFunction_zero one_pos hD_per (normalizedDerivOfComplex_mdifferentiable hE6_hol)
        (isBoundedAtImInfty_D hE6_per hE6_hol hE6_bdd)
    have hE2_an : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
      analyticAt_cuspFunction_zero one_pos periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2
    have hE6_an : AnalyticAt ℂ (cuspFunction 1 (E₆ : ℍ → ℂ)) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
    have hprod_an : AnalyticAt ℂ (cuspFunction 1 (E2 * (E₆ : ℍ → ℂ))) 0 := by
      rw [cuspFunction_mul hE2_an.continuousAt hE6_an.continuousAt]; exact hE2_an.mul hE6_an
    have hsmul_an : AnalyticAt ℂ (cuspFunction 1 (((6 : ℂ) * 12⁻¹) • (E2 * (E₆ : ℍ → ℂ)))) 0 := by
      rw [cuspFunction_smul hprod_an.continuousAt]; exact hprod_an.const_smul
    have hMF_eq : (MF : ℍ → ℂ) = D E₆ - ((6 : ℂ) * 12⁻¹) • (E2 * (E₆ : ℍ → ℂ)) := by
      ext w; simp [MF, F, mul_assoc]
    rw [hMF_eq, qExpansion_sub hD_an hsmul_an, qExpansion_smul hprod_an, qExpansion_mul hE2_an hE6_an]
    simp only [map_sub, map_mul, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff]
    rw [qExpansion_D_coeff_zero hE6_per hE6_hol hE6_bdd, E2_qExpansion_coeff_zero,
      E_qExpansion_coeff_zero (by norm_num) ⟨3, rfl⟩]
    norm_num
  have hc_val : c = -(1 / 2 : ℂ) := by
    have hq := congr_arg (fun f : ModularForm 𝒮ℒ 8 => (qExpansion 1 (f : ℍ → ℂ)).coeff 0) hc
    rw [FunLike.coe_smul, qExpansion_smul (ModularFormClass.analyticAt_cuspFunction_zero E4sq one_pos one_mem_strictPeriods_SL),
      PowerSeries.coeff_smul] at hq
    have hc0 : (qExpansion 1 (E4sq : ℍ → ℂ)).coeff 0 = 1 := by
      change (qExpansion 1 (E₄.mul E₄ : ℍ → ℂ)).coeff 0 = 1
      rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
      simp [PowerSeries.coeff_mul, E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩]
    rw [hc0, smul_eq_mul, mul_one, hF_c0] at hq
    exact hq
  have hz := congrFun (congrArg DFunLike.coe hc) z
  rw [hc_val] at hz
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, MF, mkLevelOneMF_apply,
    F, serreDerivative, E4sq, ModularForm.coe_mcast, ModularForm.coe_mul, Pi.mul_apply] at hz
  linear_combination -hz + (by ring : -(1 / 2 : ℂ) * (E₄ z * E₄ z) + (1 / 2 : ℂ) * E₄ z ^ 2 = 0)

/-! ### Part 4: Level-2 and Level-3 Sturm Bounds via Explicit Level-1 Coset Norm -/

/-- `q`-expansion order lower bound from `f z = O(‖q‖^M)` at `i∞`. -/
lemma coeff_eq_zero_of_isBigO_qParam_pow {f : ℍ → ℂ} {M : ℕ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f)
    (hO : f =O[atImInfty] fun z : ℍ => ‖Periodic.qParam 1 z‖ ^ M) :
    ∀ m < M, (qExpansion 1 f).coeff m = 0 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_contra hne
    set F := cuspFunction 1 f
    have hF_an : AnalyticAt ℂ F 0 := analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
    have hsum : ∀ z : ℍ, HasSum (fun n : ℕ => (qExpansion 1 f).coeff n * Periodic.qParam 1 z ^ n) (f z) := fun z => by
      simpa [smul_eq_mul] using hasSum_qExpansion one_pos hfper hfhol hfbdd z
    -- Rewrite `F(q) = q^m * G(q)` on `ball 0 1` where `G(0) = coeff m ≠ 0`
    -- Equivalently, along `z_k = (k : ℝ) * I` (`k → ∞`), `q_k = exp(-2π k) > 0`:
    -- `(f z_k) / q_k ^ m → coeff m` while `‖f z_k‖ / q_k ^ m ≤ C * q_k ^ (M - m) → 0`!
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hC
    obtain ⟨Y, hY⟩ := hC
    -- Consider `G(q) = ∑' n, coeff (n + m) * q^n` on `ball 0 1`
    have hG_tend : Tendsto (fun t : ℝ => (f ∘ ofComplex) ((t : ℂ) * I) /
        Periodic.qParam 1 ((t : ℂ) * I) ^ m) atTop (𝓝 ((qExpansion 1 f).coeff m)) := by
      -- For `‖q‖ < 1`, `F(q) - coeff m * q^m = q^(m+1) * ...`
      -- Simpler: `HasFPowerSeriesOnBall F (.ofScalars ℂ (fun n => coeff n)) 0 1`!
      have hps : HasFPowerSeriesOnBall F (.ofScalars ℂ fun n => (qExpansion 1 f).coeff n) 0 1 :=
        hasFPowerSeriesOnBall_cuspFunction one_pos hF_an (fun τ =>
          hasSum_qExpansion one_pos hfper hfhol hfbdd τ)
      -- By `HasFPowerSeriesAt`, for `q ≠ 0`, `F q = ∑' n, coeff n * q^n`
      -- Split at `m + 1`: terms `< m` vanish by `ih`!
      have htsum : ∀ {q : ℂ}, ‖q‖ < 1 → q ≠ 0 →
          F q / q ^ m = (qExpansion 1 f).coeff m +
            q * ∑' n : ℕ, (qExpansion 1 f).coeff (n + m + 1) * q ^ n := by
        intro q hq hq0
        have hs0 : HasSum (fun n : ℕ => (qExpansion 1 f).coeff n * q ^ n) (F q) := by
          simpa [smul_eq_mul] using hasSum_qExpansion_of_norm_lt one_pos hfper hfhol hfbdd hq
        have hs1 := (hasSum_nat_add_iff' (m + 1)).mpr hs0
        have hfin : ∑ i ∈ Finset.range (m + 1), (qExpansion 1 f).coeff i * q ^ i =
            (qExpansion 1 f).coeff m * q ^ m := by
          rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
            rw [ih i (Finset.mem_range.mp hi) (lt_trans (Finset.mem_range.mp hi) hm), zero_mul]),
            zero_add]
        rw [hfin] at hs1
        have htail : F q - (qExpansion 1 f).coeff m * q ^ m =
            q ^ (m + 1) * ∑' n : ℕ, (qExpansion 1 f).coeff (n + m + 1) * q ^ n := by
          rw [← hs1.tsum_eq, ← tsum_mul_left]
          refine tsum_congr fun n => ?_
          rw [show n + (m + 1) = n + m + 1 by omega, pow_add]; ring
        have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
        rw [sub_eq_iff_eq_add] at htail
        rw [htail, add_div, mul_div_cancel_right₀ _ hqm, pow_succ, mul_assoc,
          mul_div_cancel_left₀ _ hqm, add_comm]
      -- Bound the tail uniformly for `‖q‖ ≤ 1 / 2`: `∑' n, ‖coeff (n+m+1)‖ * (1/2)^n < ∞`
      have hsumm_half : Summable fun n : ℕ => ‖(qExpansion 1 f).coeff (n + m + 1)‖ * (1 / 2 : ℝ) ^ n := by
        have hs := (hasSum_qExpansion_of_norm_lt one_pos hfper hfhol hfbdd
          (q := (1 / 2 : ℂ)) (by norm_num)).summable.norm
        have hs' := (summable_nat_add_iff (m + 1)).mpr hs
        have hpow : (1 / 2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        refine (hs'.mul_left ((1 / 2 : ℝ) ^ (m + 1))⁻¹).congr fun n => ?_
        simp only [smul_eq_mul, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
          show n + (m + 1) = n + m + 1 by omega, pow_add]
        field_simp [hpow]
      set B := ∑' n : ℕ, ‖(qExpansion 1 f).coeff (n + m + 1)‖ * (1 / 2 : ℝ) ^ n
      have hq_tend : Tendsto (fun t : ℝ => Periodic.qParam 1 ((t : ℂ) * I)) atTop (𝓝 0) := by
        have h1 : ∀ t : ℝ, Periodic.qParam 1 ((t : ℂ) * I) = (Real.exp (-2 * π * t) : ℂ) := fun t => by
          simp only [Periodic.qParam, ofReal_one, div_one, ofReal_exp]
          congr 1; push_cast; ring_nf; rw [I_sq]; ring
        simp_rw [h1]
        have hr : Tendsto (fun t : ℝ => Real.exp (-2 * π * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id)
        exact (Complex.continuous_ofReal.tendsto 0).comp hr
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hq_ev : ∀ᶠ t : ℝ in atTop, ‖Periodic.qParam 1 ((t : ℂ) * I)‖ < min (1 / 2) (ε / (B + 1)) := by
        have hmin : 0 < min (1 / 2 : ℝ) (ε / (B + 1)) := by
          have hB : 0 ≤ B := tsum_nonneg fun n => by positivity
          exact lt_min (by norm_num) (div_pos hε (by linarith))
        have := hq_tend.eventually (Metric.ball_mem_nhds 0 hmin)
        filter_upwards [this] with t ht
        simpa using ht
      rw [Filter.eventually_atTop] at hq_ev
      obtain ⟨T, hT⟩ := hq_ev
      refine ⟨max T 1, fun t ht => ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T 1) ht)
      set z : ℍ := ⟨(t : ℂ) * I, by simp [ht_pos]⟩
      have hqt := hT t (le_trans (le_max_left T 1) ht)
      have hq_half : ‖Periodic.qParam 1 (z : ℂ)‖ < 1 / 2 := lt_of_lt_of_le hqt (min_le_left _ _)
      have hq_eps : ‖Periodic.qParam 1 (z : ℂ)‖ < ε / (B + 1) := lt_of_lt_of_le hqt (min_le_right _ _)
      have hq1 : ‖Periodic.qParam 1 (z : ℂ)‖ < 1 := by linarith
      have hq0 : Periodic.qParam 1 (z : ℂ) ≠ 0 := Complex.exp_ne_zero _
      have hfeq : (f ∘ ofComplex) ((t : ℂ) * I) = F (Periodic.qParam 1 (z : ℂ)) := by
        have h1 : (f ∘ ofComplex) ((t : ℂ) * I) = f z := by
          simp [Function.comp_apply, ofComplex_apply_of_im_pos z.2, z]
        rw [h1]
        exact (eq_cuspFunction z one_ne_zero hfper).symm
      rw [dist_eq_norm, hfeq, show Periodic.qParam 1 ((t : ℂ) * I) = Periodic.qParam 1 (z : ℂ) from rfl, htsum hq1 hq0,
        add_sub_cancel_left, norm_mul]
      have htail_le : ‖∑' n : ℕ, (qExpansion 1 f).coeff (n + m + 1) * Periodic.qParam 1 (z : ℂ) ^ n‖ ≤ B := by
        have hsumm_q : Summable fun n : ℕ => ‖(qExpansion 1 f).coeff (n + m + 1) * Periodic.qParam 1 (z : ℂ) ^ n‖ :=
          hsumm_half.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hq_half.le n) (norm_nonneg _)
        refine (norm_tsum_le_tsum_norm hsumm_q).trans (hsumm_q.tsum_le_tsum (fun n => ?_) hsumm_half)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq_half.le n) (norm_nonneg _)
      have hB_nn : 0 ≤ B := tsum_nonneg fun n => by positivity
      calc ‖Periodic.qParam 1 (z : ℂ)‖ * ‖∑' n, (qExpansion 1 f).coeff (n + m + 1) * Periodic.qParam 1 (z : ℂ) ^ n‖
          ≤ ‖Periodic.qParam 1 (z : ℂ)‖ * B := mul_le_mul_of_nonneg_left htail_le (norm_nonneg _)
        _ ≤ ‖Periodic.qParam 1 (z : ℂ)‖ * (B + 1) := by nlinarith [norm_nonneg (Periodic.qParam 1 (z : ℂ))]
        _ < (ε / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hq_eps (by linarith)
        _ = ε := div_mul_cancel₀ ε (by linarith)
    -- Meanwhile `‖f(t I) / q(t I)^m‖ ≤ C * ‖q(t I)‖^(M - m) → 0`!
    have hzero_tend : Tendsto (fun t : ℝ => (f ∘ ofComplex) ((t : ℂ) * I) /
        Periodic.qParam 1 ((t : ℂ) * I) ^ m) atTop (𝓝 0) := by
      have hq_norm : Tendsto (fun t : ℝ => ‖Periodic.qParam 1 ((t : ℂ) * I)‖ ^ (M - m)) atTop (𝓝 0) := by
        have h1 : ∀ t : ℝ, ‖Periodic.qParam 1 ((t : ℂ) * I)‖ = Real.exp (-2 * π * t) := fun t => by
          have : Periodic.qParam 1 ((t : ℂ) * I) = (Real.exp (-2 * π * t) : ℂ) := by
            simp only [Periodic.qParam, ofReal_one, div_one, ofReal_exp]
            congr 1; push_cast; ring_nf; rw [I_sq]; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        simp_rw [h1]
        have hr : Tendsto (fun t : ℝ => Real.exp (-2 * π * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id)
        have hpow := (continuous_pow (M - m)).tendsto 0 |>.comp hr
        rwa [zero_pow (Nat.sub_ne_zero_of_lt hm)] at hpow
      refine squeeze_zero_norm' ?_ (by simpa using hq_norm.const_mul (max C 0))
      rw [Filter.eventually_atTop]
      refine ⟨max Y 1, fun t ht => ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right Y 1) ht)
      set z : ℍ := ⟨(t : ℂ) * I, by simp [ht_pos]⟩
      have hYz : Y ≤ z.im := by simpa [z] using le_trans (le_max_left Y 1) ht
      have hbd := hY z.im hYz z rfl
      have hfz : (f ∘ ofComplex) ((t : ℂ) * I) = f z := by
        simp [Function.comp_apply, ofComplex_apply_of_im_pos z.2, z]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) M)] at hbd
      have hqpos : 0 < ‖Periodic.qParam 1 (z : ℂ)‖ ^ m :=
        pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) m
      rw [hfz, show Periodic.qParam 1 ((t : ℂ) * I) = Periodic.qParam 1 (z : ℂ) from rfl, norm_div, norm_pow,
        div_le_iff₀ hqpos]
      calc ‖f z‖ ≤ C * ‖Periodic.qParam 1 (z : ℂ)‖ ^ M := hbd
        _ ≤ max C 0 * ‖Periodic.qParam 1 (z : ℂ)‖ ^ M :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg _) M)
        _ = max C 0 * ‖Periodic.qParam 1 (z : ℂ)‖ ^ (M - m) * ‖Periodic.qParam 1 (z : ℂ)‖ ^ m := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm.le]
    exact hne (tendsto_nhds_unique hG_tend hzero_tend)

/-- `f z = O(‖q‖^M)` when `(qExpansion 1 f).coeff m = 0` for all `m < M`. -/
lemma isBigO_qParam_pow_of_coeff_zero {f : ℍ → ℂ} {M : ℕ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f)
    (hzero : ∀ m < M, (qExpansion 1 f).coeff m = 0) :
    f =O[atImInfty] fun z : ℍ => ‖Periodic.qParam 1 z‖ ^ M := by
  have hsumm_half : Summable fun n : ℕ => ‖(qExpansion 1 f).coeff (n + M)‖ * (1 / 2 : ℝ) ^ n := by
    have hs := (hasSum_qExpansion_of_norm_lt one_pos hfper hfhol hfbdd
      (q := (1 / 2 : ℂ)) (by norm_num)).summable.norm
    have hs' := (summable_nat_add_iff M).mpr hs
    have hpow : (1 / 2 : ℝ) ^ M ≠ 0 := by positivity
    refine (hs'.mul_left ((1 / 2 : ℝ) ^ M)⁻¹).congr fun n => ?_
    simp only [smul_eq_mul, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_add]
    field_simp [hpow]
  set B := ∑' n : ℕ, ‖(qExpansion 1 f).coeff (n + M)‖ * (1 / 2 : ℝ) ^ n
  rw [Asymptotics.isBigO_iff]
  refine ⟨B, ?_⟩
  have hev : ∀ᶠ z : ℍ in atImInfty, ‖Periodic.qParam 1 (z : ℂ)‖ < 1 / 2 := by
    have := (qParam_tendsto_atImInfty one_pos).eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with z hz
    simpa using hz
  filter_upwards [hev] with z hz
  have hq1 : ‖Periodic.qParam 1 (z : ℂ)‖ < 1 := by linarith
  have hs0 : HasSum (fun n : ℕ => (qExpansion 1 f).coeff n * Periodic.qParam 1 (z : ℂ) ^ n) (f z) := by
    simpa [smul_eq_mul] using hasSum_qExpansion one_pos hfper hfhol hfbdd z
  have hs1 := (hasSum_nat_add_iff' M).mpr hs0
  have hfin : ∑ i ∈ Finset.range M, (qExpansion 1 f).coeff i * Periodic.qParam 1 (z : ℂ) ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hzero i (Finset.mem_range.mp hi), zero_mul]
  rw [hfin, sub_zero] at hs1
  have hfeq : f z = Periodic.qParam 1 (z : ℂ) ^ M * ∑' n : ℕ, (qExpansion 1 f).coeff (n + M) * Periodic.qParam 1 (z : ℂ) ^ n := by
    rw [← hs1.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [pow_add]; ring
  rw [hfeq, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) M), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) M)
  have hsumm_q : Summable fun n : ℕ => ‖(qExpansion 1 f).coeff (n + M) * Periodic.qParam 1 (z : ℂ) ^ n‖ :=
    hsumm_half.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (norm_nonneg _)
  refine (norm_tsum_le_tsum_norm hsumm_q).trans (hsumm_q.tsum_le_tsum (fun n => ?_) hsumm_half)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (norm_nonneg _)

/-- Analyticity on `upperHalfPlaneSet` of `f ∘ ofComplex` from `MDiff f`. -/
lemma analyticOnNhd_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) :
    AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf
  exact hf.analyticOnNhd isOpen_upperHalfPlaneSet

/-- If `f ∣[k] γ = 0` on `ℍ` for `γ : SL(2, ℤ)`, then `f = 0`. -/
lemma eq_zero_of_slash_eq_zero {k : ℤ} {f : ℍ → ℂ} {γ : SL(2, ℤ)}
    (h : f ∣[k] γ = 0) : f = 0 := by
  ext z
  have h1 := congrFun h (γ⁻¹ • z)
  rw [SL_slash_apply, Pi.zero_apply, smul_inv_smul] at h1
  exact (mul_eq_zero.mp h1).resolve_right (zpow_ne_zero _ (denom_ne_zero γ (γ⁻¹ • z)))

/-- Product of `Γ₀(2)` coset slashes (`I, S, S*T`) yields a Level-1 `ModularForm 𝒮ℒ (3 * k)`,
giving a Sturm bound for `Γ₀(2)`: if `f` vanishes to order `> (3*k)/12`, then `f = 0`. -/
theorem sturm_bound_Gamma0_two {k : ℕ} (_hk2 : Even k) {f : ℍ → ℂ}
    (hΓ : ∀ γ : SL(2, ℤ), (2 : ℤ) ∣ γ 1 0 → f ∣[(k : ℤ)] γ = f)
    (hhol : MDiff f)
    (hbdd0 : IsBoundedAtImInfty f)
    (hbdd1 : IsBoundedAtImInfty (f ∣[(k : ℤ)] S))
    (hbdd2 : IsBoundedAtImInfty (f ∣[(k : ℤ)] (S * T)))
    (hzero : ∀ m ≤ (3 * k) / 12, (qExpansion 1 f).coeff m = 0) :
    f = 0 := by
  set f0 : ℍ → ℂ := f
  set f1 : ℍ → ℂ := f ∣[(k : ℤ)] S
  set f2 : ℍ → ℂ := f ∣[(k : ℤ)] (S * T)
  set N : ℍ → ℂ := fun z => f0 z * f1 z * f2 z
  -- Verify T-invariance of N: T fixes f0, sends f1 → f2, sends f2 → f1
  have hT_f0 : f0 ∣[(k : ℤ)] T = f0 := hΓ T (by decide)
  have hT_f1 : f1 ∣[(k : ℤ)] T = f2 := (sl_slash_mul k f S T).symm
  have hT_f2 : f2 ∣[(k : ℤ)] T = f1 := by
    have hmat : (S * T * T : SL(2, ℤ)) = (S * T * T * S⁻¹) * S := by group
    have hdvd : (2 : ℤ) ∣ (S * T * T * S⁻¹ : SL(2, ℤ)) 1 0 := by decide
    change (f ∣[(k : ℤ)] (S * T)) ∣[(k : ℤ)] T = f ∣[(k : ℤ)] S
    rw [← sl_slash_mul, hmat, sl_slash_mul, hΓ _ hdvd]
  have hN_T : N ∣[(3 * k : ℤ)] T = N := by
    have hmul1 : (f0 * f1) ∣[(k + k : ℤ)] T = (f0 ∣[(k : ℤ)] T) * (f1 ∣[(k : ℤ)] T) :=
      ModularForm.mul_slash_SL2 k k T f0 f1
    have hmul2 : ((f0 * f1) * f2) ∣[((k + k) + k : ℤ)] T =
        ((f0 * f1) ∣[(k + k : ℤ)] T) * (f2 ∣[(k : ℤ)] T) :=
      ModularForm.mul_slash_SL2 (k + k) k T (f0 * f1) f2
    have h3k : (3 * k : ℤ) = (k + k : ℤ) + k := by ring
    rw [h3k, show N = (f0 * f1) * f2 from rfl, hmul2, hmul1, hT_f0, hT_f1, hT_f2]
    ext z; simp only [Pi.mul_apply]; ring
  -- Verify S-invariance of N: S swaps f0 ↔ f1, fixes f2!
  have hS_f0 : f0 ∣[(k : ℤ)] S = f1 := rfl
  have hS_f1 : f1 ∣[(k : ℤ)] S = f0 := by
    have hmat : (S * S : SL(2, ℤ)) = -1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    change (f ∣[(k : ℤ)] S) ∣[(k : ℤ)] S = f
    rw [← sl_slash_mul, hmat]
    exact hΓ (-1) (by decide)
  have hS_f2 : f2 ∣[(k : ℤ)] S = f2 := by
    have hmat : (S * T * S : SL(2, ℤ)) = (S * T * S * (S * T)⁻¹) * (S * T) := by group
    have hdvd : (2 : ℤ) ∣ (S * T * S * (S * T)⁻¹ : SL(2, ℤ)) 1 0 := by decide
    change (f ∣[(k : ℤ)] (S * T)) ∣[(k : ℤ)] S = f ∣[(k : ℤ)] (S * T)
    rw [← sl_slash_mul, hmat, sl_slash_mul, hΓ _ hdvd]
  have hN_S : N ∣[(3 * k : ℤ)] S = N := by
    have hmul1 : (f0 * f1) ∣[(k + k : ℤ)] S = (f0 ∣[(k : ℤ)] S) * (f1 ∣[(k : ℤ)] S) :=
      ModularForm.mul_slash_SL2 k k S f0 f1
    have hmul2 : ((f0 * f1) * f2) ∣[((k + k) + k : ℤ)] S =
        ((f0 * f1) ∣[(k + k : ℤ)] S) * (f2 ∣[(k : ℤ)] S) :=
      ModularForm.mul_slash_SL2 (k + k) k S (f0 * f1) f2
    have h3k : (3 * k : ℤ) = (k + k : ℤ) + k := by ring
    rw [h3k, show N = (f0 * f1) * f2 from rfl, hmul2, hmul1, hS_f0, hS_f1, hS_f2]
    ext z; simp only [Pi.mul_apply]; ring
  have hhol1 : MDiff f1 := hhol.slash k _
  have hhol2 : MDiff f2 := hhol.slash k _
  have hN_hol : MDiff N := (hhol.mul hhol1).mul hhol2
  have hN_bdd : IsBoundedAtImInfty N := (hbdd0.mul hbdd1).mul hbdd2
  let MN : ModularForm 𝒮ℒ ((3 * k : ℕ) : ℤ) :=
    mkLevelOneMF ((3 * k : ℕ) : ℤ) N (by simpa using hN_S) (by simpa using hN_T) hN_hol hN_bdd
  have hper0 : Function.Periodic (f ∘ ofComplex) 1 := periodic_of_T_invariant hT_f0
  have hO0 : f =O[atImInfty] fun z : ℍ => ‖Periodic.qParam 1 z‖ ^ ((3 * k) / 12 + 1) :=
    isBigO_qParam_pow_of_coeff_zero hper0 hhol hbdd0 (fun m hm => hzero m (Nat.lt_succ_iff.mp hm))
  have hON : (MN : ℍ → ℂ) =O[atImInfty] fun z : ℍ => ‖Periodic.qParam 1 z‖ ^ ((3 * k) / 12 + 1) := by
    have h12 : (fun z => f1 z * f2 z) =O[atImInfty] (1 : ℍ → ℝ) := bdd_mul hbdd1 hbdd2
    have hm := hO0.mul h12
    refine hm.congr (fun z => by simp [MN, N, f0, mul_assoc]) (fun z => by simp)
  have hMN_zero : MN = 0 := by
    apply ModularForm.sturm_bound_levelOne_nat (k := 3 * k)
    have hN_per : Function.Periodic ((MN : ℍ → ℂ) ∘ ofComplex) 1 :=
      SlashInvariantFormClass.periodic_comp_ofComplex MN one_mem_strictPeriods_SL
    have hc0 := coeff_eq_zero_of_isBigO_qParam_pow hN_per hN_hol hN_bdd hON
    rw [lt_iff_not_ge]
    intro hle
    have hne_top : (qExpansion 1 (MN : ℍ → ℂ)).order ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    set r := (qExpansion 1 (MN : ℍ → ℂ)).order.toNat
    have hr_eq : (r : ℕ∞) = (qExpansion 1 (MN : ℍ → ℂ)).order := ENat.natCast_toNat hne_top
    have hr_le : r ≤ (3 * k) / 12 := by
      exact_mod_cast (hr_eq ▸ hle)
    have hcoeff_ne := PowerSeries.coeff_order (PowerSeries.order_eq_top.not.mp hne_top)
    rw [← hr_eq] at hcoeff_ne
    exact hcoeff_ne (hc0 r (Nat.lt_succ_of_le hr_le))
  -- Now `N = 0` on `ℍ`, so one of `f0, f1, f2` is identically zero on `ℍ`!
  have hN0 : ∀ z ∈ upperHalfPlaneSet, ((f0 ∘ ofComplex) z * (f1 ∘ ofComplex) z) * (f2 ∘ ofComplex) z = 0 := by
    intro z hz
    have h := congrFun (congrArg DFunLike.coe hMN_zero) ⟨z, hz⟩
    simpa [MN, N, ofComplex_apply_of_im_pos hz] using h
  have hconn : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have han0 := analyticOnNhd_of_mdiff hhol
  have han1 := analyticOnNhd_of_mdiff hhol1
  have han2 := analyticOnNhd_of_mdiff hhol2
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (han0.mul han1) han2 hN0 hconn with h01 | h2
  · rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero han0 han1 h01 hconn with h0 | h1
    · ext z; simpa [ofComplex_apply] using h0 z.1 z.2
    · exact eq_zero_of_slash_eq_zero (γ := S) (by ext z; simpa [f1, ofComplex_apply] using h1 z.1 z.2)
  · exact eq_zero_of_slash_eq_zero (γ := S * T) (by ext z; simpa [f2, ofComplex_apply] using h2 z.1 z.2)

/-- Product of `Γ₀(3)` coset slashes (`I, S, S*T, S*T^2`) yields a Level-1 `ModularForm 𝒮ℒ (4 * k)`,
giving a Sturm bound for `Γ₀(3)`: if `f` vanishes to order `> (4*k)/12`, then `f = 0`. -/
theorem sturm_bound_Gamma0_three {k : ℕ} (_hk2 : Even k) {f : ℍ → ℂ}
    (hΓ : ∀ γ : SL(2, ℤ), (3 : ℤ) ∣ γ 1 0 → f ∣[(k : ℤ)] γ = f)
    (hhol : MDiff f)
    (hbdd0 : IsBoundedAtImInfty f)
    (hbdd1 : IsBoundedAtImInfty (f ∣[(k : ℤ)] S))
    (hbdd2 : IsBoundedAtImInfty (f ∣[(k : ℤ)] (S * T)))
    (hbdd3 : IsBoundedAtImInfty (f ∣[(k : ℤ)] (S * T * T)))
    (hzero : ∀ m ≤ (4 * k) / 12, (qExpansion 1 f).coeff m = 0) :
    f = 0 := by
  set f0 : ℍ → ℂ := f
  set f1 : ℍ → ℂ := f ∣[(k : ℤ)] S
  set f2 : ℍ → ℂ := f ∣[(k : ℤ)] (S * T)
  set f3 : ℍ → ℂ := f ∣[(k : ℤ)] (S * T * T)
  set N : ℍ → ℂ := fun z => f0 z * f1 z * f2 z * f3 z
  have hT_f0 : f0 ∣[(k : ℤ)] T = f0 := hΓ T (by decide)
  have hT_f1 : f1 ∣[(k : ℤ)] T = f2 := (sl_slash_mul k f S T).symm
  have hT_f2 : f2 ∣[(k : ℤ)] T = f3 := (sl_slash_mul k f (S * T) T).symm
  have hT_f3 : f3 ∣[(k : ℤ)] T = f1 := by
    have hmat : (S * T * T * T : SL(2, ℤ)) = (S * T * T * T * S⁻¹) * S := by group
    have hdvd : (3 : ℤ) ∣ (S * T * T * T * S⁻¹ : SL(2, ℤ)) 1 0 := by decide
    change (f ∣[(k : ℤ)] (S * T * T)) ∣[(k : ℤ)] T = f ∣[(k : ℤ)] S
    rw [← sl_slash_mul, hmat, sl_slash_mul, hΓ _ hdvd]
  have hN_T : N ∣[(4 * k : ℤ)] T = N := by
    have h1 := ModularForm.mul_slash_SL2 k k T f0 f1
    have h2 := ModularForm.mul_slash_SL2 (k + k) k T (f0 * f1) f2
    have h3 := ModularForm.mul_slash_SL2 (k + k + k) k T (f0 * f1 * f2) f3
    have h4k : (4 * k : ℤ) = (k + k + k : ℤ) + k := by ring
    rw [h4k, show N = (f0 * f1 * f2) * f3 from rfl, h3, h2, h1, hT_f0, hT_f1, hT_f2, hT_f3]
    ext z; simp only [Pi.mul_apply]; ring
  have hS_f0 : f0 ∣[(k : ℤ)] S = f1 := rfl
  have hS_f1 : f1 ∣[(k : ℤ)] S = f0 := by
    have hmat : (S * S : SL(2, ℤ)) = -1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    change (f ∣[(k : ℤ)] S) ∣[(k : ℤ)] S = f
    rw [← sl_slash_mul, hmat]
    exact hΓ (-1) (by decide)
  have hS_f2 : f2 ∣[(k : ℤ)] S = f3 := by
    have hmat : (S * T * S : SL(2, ℤ)) = (S * T * S * (S * T * T)⁻¹) * (S * T * T) := by group
    have hdvd : (3 : ℤ) ∣ (S * T * S * (S * T * T)⁻¹ : SL(2, ℤ)) 1 0 := by decide
    change (f ∣[(k : ℤ)] (S * T)) ∣[(k : ℤ)] S = f ∣[(k : ℤ)] (S * T * T)
    rw [← sl_slash_mul, hmat, sl_slash_mul, hΓ _ hdvd]
  have hS_f3 : f3 ∣[(k : ℤ)] S = f2 := by
    have hmat : (S * T * T * S : SL(2, ℤ)) = (S * T * T * S * (S * T)⁻¹) * (S * T) := by group
    have hdvd : (3 : ℤ) ∣ (S * T * T * S * (S * T)⁻¹ : SL(2, ℤ)) 1 0 := by decide
    change (f ∣[(k : ℤ)] (S * T * T)) ∣[(k : ℤ)] S = f ∣[(k : ℤ)] (S * T)
    rw [← sl_slash_mul, hmat, sl_slash_mul, hΓ _ hdvd]
  have hN_S : N ∣[(4 * k : ℤ)] S = N := by
    have h1 := ModularForm.mul_slash_SL2 k k S f0 f1
    have h2 := ModularForm.mul_slash_SL2 (k + k) k S (f0 * f1) f2
    have h3 := ModularForm.mul_slash_SL2 (k + k + k) k S (f0 * f1 * f2) f3
    have h4k : (4 * k : ℤ) = (k + k + k : ℤ) + k := by ring
    rw [h4k, show N = (f0 * f1 * f2) * f3 from rfl, h3, h2, h1, hS_f0, hS_f1, hS_f2, hS_f3]
    ext z; simp only [Pi.mul_apply]; ring
  have hhol1 : MDiff f1 := hhol.slash k _
  have hhol2 : MDiff f2 := hhol.slash k _
  have hhol3 : MDiff f3 := hhol.slash k _
  have hN_hol : MDiff N := ((hhol.mul hhol1).mul hhol2).mul hhol3
  have hN_bdd : IsBoundedAtImInfty N := ((hbdd0.mul hbdd1).mul hbdd2).mul hbdd3
  let MN : ModularForm 𝒮ℒ ((4 * k : ℕ) : ℤ) :=
    mkLevelOneMF ((4 * k : ℕ) : ℤ) N (by simpa using hN_S) (by simpa using hN_T) hN_hol hN_bdd
  have hper0 : Function.Periodic (f ∘ ofComplex) 1 := periodic_of_T_invariant hT_f0
  have hO0 : f =O[atImInfty] fun z : ℍ => ‖Periodic.qParam 1 z‖ ^ ((4 * k) / 12 + 1) :=
    isBigO_qParam_pow_of_coeff_zero hper0 hhol hbdd0 (fun m hm => hzero m (Nat.lt_succ_iff.mp hm))
  have hON : (MN : ℍ → ℂ) =O[atImInfty] fun z : ℍ => ‖Periodic.qParam 1 z‖ ^ ((4 * k) / 12 + 1) := by
    have h123 : (fun z => f1 z * f2 z * f3 z) =O[atImInfty] (1 : ℍ → ℝ) :=
      bdd_mul (bdd_mul hbdd1 hbdd2) hbdd3
    have hm := hO0.mul h123
    refine hm.congr (fun z => by simp [MN, N, f0, mul_assoc]) (fun z => by simp)
  have hMN_zero : MN = 0 := by
    apply ModularForm.sturm_bound_levelOne_nat (k := 4 * k)
    have hN_per : Function.Periodic ((MN : ℍ → ℂ) ∘ ofComplex) 1 :=
      SlashInvariantFormClass.periodic_comp_ofComplex MN one_mem_strictPeriods_SL
    have hc0 := coeff_eq_zero_of_isBigO_qParam_pow hN_per hN_hol hN_bdd hON
    rw [lt_iff_not_ge]
    intro hle
    have hne_top : (qExpansion 1 (MN : ℍ → ℂ)).order ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    set r := (qExpansion 1 (MN : ℍ → ℂ)).order.toNat
    have hr_eq : (r : ℕ∞) = (qExpansion 1 (MN : ℍ → ℂ)).order := ENat.natCast_toNat hne_top
    have hr_le : r ≤ (4 * k) / 12 := by exact_mod_cast (hr_eq ▸ hle)
    have hcoeff_ne := PowerSeries.coeff_order (PowerSeries.order_eq_top.not.mp hne_top)
    rw [← hr_eq] at hcoeff_ne
    exact hcoeff_ne (hc0 r (Nat.lt_succ_of_le hr_le))
  have hN0 : ∀ z ∈ upperHalfPlaneSet,
      (((f0 ∘ ofComplex) z * (f1 ∘ ofComplex) z) * (f2 ∘ ofComplex) z) * (f3 ∘ ofComplex) z = 0 := by
    intro z hz
    have h := congrFun (congrArg DFunLike.coe hMN_zero) ⟨z, hz⟩
    simpa [MN, N, ofComplex_apply_of_im_pos hz] using h
  have hconn : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have han0 := analyticOnNhd_of_mdiff hhol
  have han1 := analyticOnNhd_of_mdiff hhol1
  have han2 := analyticOnNhd_of_mdiff hhol2
  have han3 := analyticOnNhd_of_mdiff hhol3
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero ((han0.mul han1).mul han2) han3 hN0 hconn with h012 | h3
  · rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (han0.mul han1) han2 h012 hconn with h01 | h2
    · rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero han0 han1 h01 hconn with h0 | h1
      · ext z; simpa [ofComplex_apply] using h0 z.1 z.2
      · exact eq_zero_of_slash_eq_zero (γ := S) (by ext z; simpa [f1, ofComplex_apply] using h1 z.1 z.2)
    · exact eq_zero_of_slash_eq_zero (γ := S * T) (by ext z; simpa [f2, ofComplex_apply] using h2 z.1 z.2)
  · exact eq_zero_of_slash_eq_zero (γ := S * T * T) (by ext z; simpa [f3, ofComplex_apply] using h3 z.1 z.2)

/-! ### Part 5: Scaled Level-`m` Modular Forms (`m = 2, 3`) and Their Coset Slashes -/

def scaleH (m : ℕ) (hm : 0 < m) (z : ℍ) : ℍ :=
  ⟨(m : ℂ) * z, by simp [Complex.mul_im]; exact mul_pos (Nat.cast_pos.mpr hm) z.2⟩

def divShiftH (m : ℕ) (hm : 0 < m) (j : ℤ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + j) / m, by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    exact div_pos (by simpa using z.2) (Nat.cast_pos.mpr hm)⟩

lemma scaleH_mdiff {m : ℕ} (hm : 0 < m) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (fun z => f (scaleH m hm z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  intro z hz
  have hz' : 0 < z.im := hz
  have hmz : (m : ℂ) * z ∈ upperHalfPlaneSet := by
    change 0 < ((m : ℂ) * z).im
    simp [Complex.mul_im]; exact mul_pos (Nat.cast_pos.mpr hm) hz'
  have hd : DifferentiableAt ℂ (fun w : ℂ => (f ∘ ofComplex) ((m : ℂ) * w)) z :=
    (hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hmz)).comp z
      (differentiableAt_id.const_mul (m : ℂ))
  have hev : ((fun w => f (scaleH m hm w)) ∘ ofComplex) =ᶠ[𝓝 z]
      fun w => (f ∘ ofComplex) ((m : ℂ) * w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    have hw' : 0 < w.im := hw
    have hmw : 0 < ((m : ℂ) * w).im := by simp [Complex.mul_im]; exact mul_pos (Nat.cast_pos.mpr hm) hw'
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hmw, scaleH]
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

lemma isBoundedAtImInfty_scaleH {m : ℕ} (hm : 0 < m) {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (fun z => f (scaleH m hm z)) := by
  have htend : Tendsto (scaleH m hm) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    have h1 : UpperHalfPlane.im ∘ scaleH m hm = fun z : ℍ => (m : ℝ) * z.im := by
      ext z; simp [Function.comp_apply, scaleH, Complex.mul_im]
    rw [h1]
    exact (Filter.tendsto_const_mul_atTop_of_pos (Nat.cast_pos.mpr hm)).mpr tendsto_comap
  exact hf.comp_tendsto htend

lemma isBoundedAtImInfty_divShiftH {m : ℕ} (hm : 0 < m) (j : ℤ) {f : ℍ → ℂ}
    (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (fun z => f (divShiftH m hm j z)) := by
  have htend : Tendsto (divShiftH m hm j) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    have h1 : UpperHalfPlane.im ∘ divShiftH m hm j = fun z : ℍ => z.im / (m : ℝ) := by
      ext z
      change (((z : ℂ) + j) / (m : ℂ)).im = z.im / (m : ℝ)
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]; simp
    rw [h1]
    exact (Filter.Tendsto.atTop_div_const (Nat.cast_pos.mpr hm) tendsto_comap)
  exact hf.comp_tendsto htend

/-- Given `γ ∈ Γ₀(m)`, construct `γ' = [[a, m*b], [c/m, d]] ∈ SL(2, ℤ)` satisfying
`scaleH m (γ • z) = γ' • scaleH m z` and `denom γ' (scaleH m z) = denom γ z`. -/
lemma Gamma0_conj {m : ℕ} (hm : 0 < m) (γ : SL(2, ℤ)) (hγ : (m : ℤ) ∣ γ 1 0) :
    ∃ γ' : SL(2, ℤ), γ' 1 0 * (m : ℤ) = γ 1 0 ∧
      (∀ z : ℍ, scaleH m hm (γ • z) = γ' • scaleH m hm z) ∧
      (∀ z : ℍ, denom (mapSLR γ') (scaleH m hm z) = denom (mapSLR γ) z) := by
  obtain ⟨c', hc'⟩ := hγ
  have hdet : γ 0 0 * γ 1 1 - (m * γ 0 1) * c' = 1 := by
    have hd := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at hd
    rw [hc'] at hd; linarith
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, (m : ℤ) * γ 0 1; c', γ 1 1], by
    rw [Matrix.det_fin_two]; simp [hdet]⟩
  have hden_eq : ∀ z : ℍ, denom (mapSLR γ') (scaleH m hm z) = denom (mapSLR γ) z := fun z => by
    rw [denom_SL_eq, denom_SL_eq]
    have hc'c : (γ 1 0 : ℂ) = (m : ℂ) * (c' : ℂ) := by exact_mod_cast hc'
    simp only [scaleH, UpperHalfPlane.coe_mk, γ', Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc'c]
    ring
  refine ⟨γ', ?_, ?_, hden_eq⟩
  · simp [γ', hc', mul_comm]
  · intro z
    ext
    change (m : ℂ) * ((γ • z : ℍ) : ℂ) = ((γ' • scaleH m hm z : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    have hd : ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ≠ 0 := by
      rw [← denom_SL_eq]; exact UpperHalfPlane.denom_ne_zero (mapSLR γ) z
    have hc'c : (γ 1 0 : ℂ) = (m : ℂ) * (c' : ℂ) := by exact_mod_cast hc'
    have hden' : (c' : ℂ) * ((m : ℂ) * z) + (γ 1 1 : ℂ) = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
      rw [hc'c]; ring
    simp only [eq_intCast, Complex.ofReal_intCast, scaleH, UpperHalfPlane.coe_mk, γ',
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_natCast, hden']
    field_simp [hd]; push_cast; ring

lemma scaleH_Gamma0_invariant {m : ℕ} (hm : 0 < m) {k : ℤ} {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) (γ : SL(2, ℤ)) (hγ : (m : ℤ) ∣ γ 1 0) :
    (fun z => f (scaleH m hm z)) ∣[k] γ = fun z => f (scaleH m hm z) := by
  obtain ⟨γ', _, hsm, hden⟩ := Gamma0_conj hm γ hγ
  ext z
  have h := congrFun (hf γ') (scaleH m hm z)
  rw [SL_slash_apply] at h ⊢
  rw [hsm z, ← hden z]
  exact h

lemma scaleH_STj_eq {m : ℕ} (hm : 0 < m) (j : ℤ) (z : ℍ) :
    scaleH m hm ((S * T ^ j) • z) = S • divShiftH m hm j z := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hz : (z : ℂ) + j ≠ 0 := by
    intro h0; have him := congr_arg Complex.im h0; simp at him; exact z.2.ne' him
  ext
  change (m : ℂ) * (((S * T ^ j) • z : ℍ) : ℂ) = ((S • divShiftH m hm j z : ℍ) : ℂ)
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  have h1 := STj_mat j
  have h00 : ((S * T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := by rw [h1]; rfl
  have h01 : ((S * T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := by rw [h1]; rfl
  have h10 : ((S * T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by rw [h1]; rfl
  have h11 : ((S * T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = j := by rw [h1]; rfl
  rw [h00, h01, h10, h11]
  simp only [eq_intCast, Complex.ofReal_intCast, ModularGroup.S,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, divShiftH, UpperHalfPlane.coe_mk]
  push_cast
  field_simp [hm0, hz]
  ring

/-- Explicit coset slash `(f ∘ scaleH m) ∣[k] (S * T^j)` = `(1/m)^k * f((z+j)/m)` for Level-1 `f`! -/
lemma scaleH_slash_STj {m : ℕ} (hm : 0 < m) {k : ℤ} {f : ℍ → ℂ}
    (hfS : f ∣[k] S = f) (j : ℤ) (z : ℍ) :
    ((fun w => f (scaleH m hm w)) ∣[k] (S * T ^ j)) z =
      ((m : ℂ) ^ (-k)) * f (divShiftH m hm j z) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [SL_slash_apply, scaleH_STj_eq hm j z, denom_STj_eq]
  have hS := congrFun hfS (divShiftH m hm j z)
  rw [SL_slash_apply, ModularGroup.denom_S] at hS
  have hdiv : (divShiftH m hm j z : ℂ) = ((z : ℂ) + j) / m := rfl
  rw [hdiv] at hS
  have hpow : (((z : ℂ) + j) / m) ^ (-k) = ((z : ℂ) + j) ^ (-k) * (m : ℂ) ^ k := by
    rw [div_zpow, div_eq_mul_inv, ← zpow_neg, neg_neg]
  rw [hpow] at hS
  calc f (S • divShiftH m hm j z) * ((z : ℂ) + j) ^ (-k)
      = (f (S • divShiftH m hm j z) * (((z : ℂ) + j) ^ (-k) * (m : ℂ) ^ k)) * (m : ℂ) ^ (-k) := by
          rw [mul_assoc, mul_assoc, ← zpow_add₀ hm0, add_neg_cancel, zpow_zero, mul_one]
    _ = f (divShiftH m hm j z) * (m : ℂ) ^ (-k) := by rw [hS]
    _ = (m : ℂ) ^ (-k) * f (divShiftH m hm j z) := mul_comm _ _

/-- Normalized weight-2 modular form `P_m(z) = m * E₂(m z) - E₂(z)` on `Γ₀(m)`. -/
def Pm (m : ℕ) (hm : 0 < m) (z : ℍ) : ℂ :=
  (m : ℂ) * E2 (scaleH m hm z) - E2 z

lemma Pm_Gamma0_invariant {m : ℕ} (hm : 0 < m) (γ : SL(2, ℤ)) (hγ : (m : ℤ) ∣ γ 1 0) :
    Pm m hm ∣[(2 : ℤ)] γ = Pm m hm := by
  obtain ⟨γ', hγ'c, hsm, hden⟩ := Gamma0_conj hm γ hγ
  ext z
  have h1 := congrFun (E2_slash_action γ') (scaleH m hm z)
  have h2 := congrFun (E2_slash_action γ) z
  simp only [SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2, ← hsm z] at h1 h2
  rw [hden z] at h1
  simp only [SL_slash_apply, Pm, sub_mul, mul_assoc]
  rw [h1, h2]
  have hc : (m : ℂ) * (γ' 1 0 : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast (mul_comm _ _).trans hγ'c
  have hkill : (m : ℂ) * (1 / (2 * riemannZeta 2) * (2 * π * I * (γ' 1 0 : ℂ) / denom (mapSLR γ) z)) =
      1 / (2 * riemannZeta 2) * (2 * π * I * (γ 1 0 : ℂ) / denom (mapSLR γ) z) := by
    rw [← hc]; ring
  linear_combination -hkill

lemma Pm_slash_STj {m : ℕ} (hm : 0 < m) (j : ℤ) (z : ℍ) :
    (Pm m hm ∣[(2 : ℤ)] (S * T ^ j)) z =
      (m : ℂ)⁻¹ * E2 (divShiftH m hm j z) - E2 z := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hz : (z : ℂ) + j ≠ 0 := by
    intro h0; have him := congr_arg Complex.im h0; simp at him; exact z.2.ne' him
  have hSTj_eq := scaleH_STj_eq hm j z
  have h1 := congrFun (E2_slash_action S) (divShiftH m hm j z)
  have h2 := congrFun (E2_slash_action (S * T ^ j)) z
  have hSTj_10 : ((S * T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    rw [STj_mat]; rfl
  have hS10 : (S 1 0 : ℂ) = 1 := by norm_num [ModularGroup.S]
  simp only [SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2,
    ModularGroup.denom_S, denom_STj_eq, hSTj_10, hS10, Int.cast_one, mul_one] at h1 h2
  have h1' : E2 (S • divShiftH m hm j z) * ((z : ℂ) + j) ^ (-2 : ℤ) =
      (m : ℂ) ^ (-2 : ℤ) * (E2 (divShiftH m hm j z) -
        1 / (2 * riemannZeta 2) * (2 * π * I / (((z : ℂ) + j) / m))) := by
    have hdiv : (divShiftH m hm j z : ℂ) = ((z : ℂ) + j) / m := rfl
    rw [hdiv] at h1
    rw [← h1, div_zpow, div_eq_mul_inv, ← zpow_neg, neg_neg]
    have hcancel : (m : ℂ) ^ (-2 : ℤ) * (m : ℂ) ^ (2 : ℤ) = 1 := by
      rw [← zpow_add₀ hm0, neg_add_cancel, zpow_zero]
    linear_combination -E2 (S • divShiftH m hm j z) * ((z : ℂ) + j) ^ (-2 : ℤ) * hcancel
  have hpow1 : (m : ℂ) * (m : ℂ) ^ (-2 : ℤ) = (m : ℂ)⁻¹ := by
    calc (m : ℂ) * (m : ℂ) ^ (-2 : ℤ) = (m : ℂ) ^ (1 : ℤ) * (m : ℂ) ^ (-2 : ℤ) := by rw [zpow_one]
      _ = (m : ℂ) ^ ((1 : ℤ) + (-2 : ℤ)) := (zpow_add₀ hm0 1 (-2)).symm
      _ = (m : ℂ) ^ (-1 : ℤ) := by norm_num
      _ = (m : ℂ)⁻¹ := zpow_neg_one (m : ℂ)
  have hpow2 : (m : ℂ) * ((m : ℂ) ^ (-2 : ℤ) * (1 / (2 * riemannZeta 2) * (2 * π * I / (((z : ℂ) + j) / m)))) =
      1 / (2 * riemannZeta 2) * (2 * π * I / ((z : ℂ) + j)) := by
    rw [div_div_eq_mul_div, ← mul_assoc, ← mul_assoc, hpow1]
    field_simp [hm0, hz]
  simp only [SL_slash_apply, Pm, sub_mul, mul_assoc, hSTj_eq, denom_STj_eq]
  rw [h1', h2]
  have hL' : (m : ℂ) * ((m : ℂ) ^ (-2 : ℤ) * (E2 (divShiftH m hm j z) -
      1 / (2 * riemannZeta 2) * (2 * π * I / (((z : ℂ) + j) / m)))) =
      (m : ℂ)⁻¹ * E2 (divShiftH m hm j z) -
        1 / (2 * riemannZeta 2) * (2 * π * I / ((z : ℂ) + j)) := by
    rw [← mul_assoc, hpow1, mul_sub, div_div_eq_mul_div]
    congr 1
    have hcancel : (m : ℂ)⁻¹ * (2 * π * I * (m : ℂ) / ((z : ℂ) + j)) = 2 * π * I / ((z : ℂ) + j) := by
      field_simp [hm0, hz]
    calc (m : ℂ)⁻¹ * (1 / (2 * riemannZeta 2) * (2 * π * I * (m : ℂ) / ((z : ℂ) + j)))
        = 1 / (2 * riemannZeta 2) * ((m : ℂ)⁻¹ * (2 * π * I * (m : ℂ) / ((z : ℂ) + j))) := by ring
      _ = 1 / (2 * riemannZeta 2) * (2 * π * I / ((z : ℂ) + j)) := by rw [hcancel]
  rw [hL']
  ring

lemma Pm_mdiff {m : ℕ} (hm : 0 < m) : MDiff (Pm m hm) :=
  (mdifferentiable_const.mul (scaleH_mdiff hm E2_mdifferentiable)).sub E2_mdifferentiable

lemma Pm_isBoundedAtImInfty {m : ℕ} (hm : 0 < m) : IsBoundedAtImInfty (Pm m hm) :=
  ((isBoundedAtImInfty_scaleH hm isBoundedAtImInfty_E2).const_mul_left _).sub isBoundedAtImInfty_E2

lemma Pm_slash_STj_isBoundedAtImInfty {m : ℕ} (hm : 0 < m) (j : ℤ) :
    IsBoundedAtImInfty (Pm m hm ∣[(2 : ℤ)] (S * T ^ j)) := by
  have heq : Pm m hm ∣[(2 : ℤ)] (S * T ^ j) = fun z => (m : ℂ)⁻¹ * E2 (divShiftH m hm j z) - E2 z :=
    funext (Pm_slash_STj hm j)
  rw [heq]
  exact ((isBoundedAtImInfty_divShiftH hm j isBoundedAtImInfty_E2).const_mul_left _).sub
    isBoundedAtImInfty_E2

lemma scaleH_slash_STj_isBoundedAtImInfty {m : ℕ} (hm : 0 < m) {k : ℤ} {f : ℍ → ℂ}
    (hfS : f ∣[k] S = f) (hbdd : IsBoundedAtImInfty f) (j : ℤ) :
    IsBoundedAtImInfty ((fun w => f (scaleH m hm w)) ∣[k] (S * T ^ j)) := by
  have heq : (fun w => f (scaleH m hm w)) ∣[k] (S * T ^ j) =
      fun z => ((m : ℂ) ^ (-k)) * f (divShiftH m hm j z) :=
    funext (scaleH_slash_STj hm hfS j)
  rw [heq]
  exact (isBoundedAtImInfty_divShiftH hm j hbdd).const_mul_left _

/-! ### Part 6: Exact `q`-Expansion Coefficients & Truncated Rational Series Engine -/

lemma periodic_scaleH {m : ℕ} (hm : 0 < m) {f : ℍ → ℂ} (hf : Function.Periodic (f ∘ ofComplex) 1) :
    Function.Periodic ((fun z => f (scaleH m hm z)) ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simp [hw]
    have hmw : 0 < ((m : ℂ) * w).im := by simp [Complex.mul_im]; exact mul_pos (Nat.cast_pos.mpr hm) hw
    have hmw1 : 0 < ((m : ℂ) * (w + 1)).im := by simp [Complex.mul_im]; exact mul_pos (Nat.cast_pos.mpr hm) hw
    simp only [Function.comp_apply]
    rw [ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    have hstep : ∀ k : ℕ, (f ∘ ofComplex) ((m : ℂ) * w + k) = (f ∘ ofComplex) ((m : ℂ) * w) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact (hf _).trans ih
    have h1 := hstep m
    simp only [Function.comp_apply] at h1
    rw [ofComplex_apply_of_im_pos hmw] at h1
    have hadd : (m : ℂ) * (w + 1) = (m : ℂ) * w + (m : ℂ) := by ring
    have harg : scaleH m hm ⟨w + 1, hw1⟩ = ofComplex ((m : ℂ) * w + (m : ℂ)) := by
      rw [ofComplex_apply_of_im_pos (by rw [← hadd]; exact hmw1)]
      ext; exact hadd
    rw [harg, h1]
    rfl
  · have hw1 : ¬ 0 < (w + 1).im := by simp [hw]
    simp [ofComplex_apply_of_im_nonpos (not_lt.mp hw1), ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

lemma qExpansion_scaleH {m : ℕ} (hm : 0 < m) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (n : ℕ) :
    (qExpansion 1 (fun z => f (scaleH m hm z))).coeff n =
      if m ∣ n then (qExpansion 1 f).coeff (n / m) else 0 := by
  have hper' := periodic_scaleH hm hfper
  have hsum : ∀ τ : ℍ, HasSum (fun k : ℕ =>
      (if m ∣ k then (qExpansion 1 f).coeff (k / m) else 0) • Periodic.qParam 1 τ ^ k) (f (scaleH m hm τ)) := by
    intro τ
    have h0 := hasSum_qExpansion one_pos hfper hfhol hfbdd (scaleH m hm τ)
    have hqpow : ∀ k : ℕ, Periodic.qParam 1 (scaleH m hm τ) ^ k = Periodic.qParam 1 τ ^ (m * k) := fun k => by
      simp only [Periodic.qParam, ofReal_one, div_one, scaleH, UpperHalfPlane.coe_mk,
        ← Complex.exp_nsmul, nsmul_eq_mul]
      congr 1; push_cast; ring
    simp_rw [hqpow] at h0
    have hinj : Function.Injective (fun k : ℕ => m * k) := mul_right_injective₀ hm.ne'
    refine (hinj.hasSum_iff (f := fun r : ℕ =>
      (if m ∣ r then (qExpansion 1 f).coeff (r / m) else 0) • Periodic.qParam 1 τ ^ r) (by
        intro r hr
        have hndvd : ¬ m ∣ r := fun ⟨k, hk⟩ => hr ⟨k, hk.symm⟩
        simp [hndvd])).mp ?_
    refine h0.congr_fun fun k => ?_
    simp [Nat.mul_div_cancel_left k hm]
  exact (qExpansion_coeff_unique_fn one_pos
    (analyticAt_cuspFunction_zero one_pos hper' (scaleH_mdiff hm hfhol)
      (isBoundedAtImInfty_scaleH hm hfbdd)) hsum n).symm

lemma list_range_map_sum_nat (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

lemma list_range_map_sum_rat (f : ℕ → ℚ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

lemma sigNat_eq_sigma (k n : ℕ) : sigNat k n = σ k n := by
  unfold sigNat
  rw [list_range_map_sum_nat, ArithmeticFunction.sigma_apply]
  have h1 : ∑ i ∈ Finset.range n, (if n % (i + 1) = 0 then (i + 1) ^ k else 0) =
      ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), d ^ k := by
    rw [Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc]; have := Finset.mem_range.mp hi; omega
    · intro i₁ _ i₂ _ h; omega
    · intro d hd; rw [Finset.mem_Icc] at hd; exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; simp [Nat.dvd_iff_mod_eq_zero]
  rw [h1]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd1, _⟩, hd⟩
    refine ⟨hd, ?_⟩
    intro hn0; subst hn0; omega
  · rintro ⟨hd, hn0⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0), Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd⟩, hd⟩

lemma qExpansion_E2_eq_cE2 (n : ℕ) : (qExpansion 1 E2).coeff n = (cE2 n : ℂ) := by
  rw [qExpansion_E2_coeff]
  unfold cE2 cE2z
  split_ifs <;> simp [sigNat_eq_sigma]

lemma qExpansion_E4_eq_cE4 (n : ℕ) : (qExpansion 1 (E₄ : ℍ → ℂ)).coeff n = (cE4 n : ℂ) := by
  have h := E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ n
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  rw [show (E₄ : ℍ → ℂ) = E (by norm_num : 3 ≤ 4) from rfl, h]
  unfold cE4 cE4z
  split_ifs
  · simp
  · rw [hb4, ← sigNat_eq_sigma]; push_cast; ring

lemma qExpansion_E6_eq_cE6 (n : ℕ) : (qExpansion 1 (E₆ : ℍ → ℂ)).coeff n = (cE6 n : ℂ) := by
  have h := E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ n
  have hb6 : bernoulli 6 = 1 / 42 := by decide +kernel
  rw [show (E₆ : ℍ → ℂ) = E (by norm_num : 3 ≤ 6) from rfl, h]
  unfold cE6 cE6z
  split_ifs
  · simp
  · rw [hb6, ← sigNat_eq_sigma]; push_cast; ring

lemma coeff_mul_eq_serMul {p q : PowerSeries ℂ} {a b : ℕ → ℚ}
    (hp : ∀ n, p.coeff n = (a n : ℂ)) (hq : ∀ n, q.coeff n = (b n : ℂ)) (n : ℕ) :
    (p * q).coeff n = (serMul a b n : ℂ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  unfold serMul
  rw [list_range_map_sum_rat]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp i, hq (n - i)]

lemma qExpansion_Delta_eq_cDelta (n : ℕ) :
    (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff n = (cDelta n : ℂ) := by
  have hΔ : (ModularForm.discriminant : ℍ → ℂ) =
      (1 / 1728 : ℂ) • ((E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ) - (E₆ : ℍ → ℂ) * (E₆ : ℍ → ℂ)) := by
    ext z
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul,
      ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hE4_an : AnalyticAt ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hE6_an : AnalyticAt ℂ (cuspFunction 1 (E₆ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have hE4_2 : AnalyticAt ℂ (cuspFunction 1 ((E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ))) 0 := by
    rw [cuspFunction_mul hE4_an.continuousAt hE4_an.continuousAt]; exact hE4_an.mul hE4_an
  have hE4_3 : AnalyticAt ℂ (cuspFunction 1 ((E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ))) 0 := by
    rw [cuspFunction_mul hE4_2.continuousAt hE4_an.continuousAt]; exact hE4_2.mul hE4_an
  have hE6_2 : AnalyticAt ℂ (cuspFunction 1 ((E₆ : ℍ → ℂ) * (E₆ : ℍ → ℂ))) 0 := by
    rw [cuspFunction_mul hE6_an.continuousAt hE6_an.continuousAt]; exact hE6_an.mul hE6_an
  have hsub_an : AnalyticAt ℂ (cuspFunction 1
      ((E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ) * (E₄ : ℍ → ℂ) - (E₆ : ℍ → ℂ) * (E₆ : ℍ → ℂ))) 0 := by
    rw [cuspFunction_sub hE4_3.continuousAt hE6_2.continuousAt]; exact hE4_3.sub hE6_2
  rw [hΔ, qExpansion_smul hsub_an, qExpansion_sub hE4_3 hE6_2, qExpansion_mul hE4_2 hE4_an,
    qExpansion_mul hE4_an hE4_an, qExpansion_mul hE6_an hE6_an]
  simp only [PowerSeries.coeff_smul, map_sub, smul_eq_mul]
  rw [coeff_mul_eq_serMul (coeff_mul_eq_serMul qExpansion_E4_eq_cE4 qExpansion_E4_eq_cE4)
      qExpansion_E4_eq_cE4,
    coeff_mul_eq_serMul qExpansion_E6_eq_cE6 qExpansion_E6_eq_cE6]
  have h43 : serMul (serMul cE4 cE4) cE4 n = (serMulZ (serMulZ cE4z cE4z) cE4z n : ℚ) := by
    have h42 : serMul cE4 cE4 = fun i => (serMulZ cE4z cE4z i : ℚ) :=
      funext fun i => serMul_of_int cE4z cE4z i
    rw [h42]; exact serMul_of_int (serMulZ cE4z cE4z) cE4z n
  have h62 : serMul cE6 cE6 n = (serMulZ cE6z cE6z n : ℚ) := serMul_of_int cE6z cE6z n
  rw [h43, h62]
  unfold cDelta cDeltaNumZ
  push_cast; ring

/-! ### Part 7: The Four Master Level-2 and Level-3 Modular Identities (`L2_A`, `L2_B`, `L3_A`, `L3_B`) -/

lemma analyticAt_cusp_scaleH {m : ℕ} (hm : 0 < m) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    AnalyticAt ℂ (cuspFunction 1 (fun z => f (scaleH m hm z))) 0 :=
  analyticAt_cuspFunction_zero one_pos (periodic_scaleH hm hfper) (scaleH_mdiff hm hfhol)
    (isBoundedAtImInfty_scaleH hm hfbdd)

lemma qExpansion_P2_eq_cP2 (n : ℕ) :
    (qExpansion 1 (Pm 2 two_pos)).coeff n = (cP2 n : ℂ) := by
  have hE2_an := analyticAt_cuspFunction_zero one_pos periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2
  have hE2_2_an := analyticAt_cusp_scaleH two_pos periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2
  have h2_an : AnalyticAt ℂ (cuspFunction 1 ((2 : ℂ) • fun z => E2 (scaleH 2 two_pos z))) 0 := by
    rw [cuspFunction_smul hE2_2_an.continuousAt]; exact hE2_2_an.const_smul
  have heq : Pm 2 two_pos = (2 : ℂ) • (fun z => E2 (scaleH 2 two_pos z)) - E2 := by
    ext z; simp [Pm]
  rw [heq, qExpansion_sub h2_an hE2_an, qExpansion_smul hE2_2_an]
  simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul, qExpansion_E2_eq_cE2,
    qExpansion_scaleH two_pos periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2]
  unfold cP2 cP2z serScaleZ cE2
  simp only [Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> push_cast <;> ring

lemma qExpansion_P3_eq_cP3 (n : ℕ) :
    (qExpansion 1 (fun z => Pm 3 (by norm_num) z / 2)).coeff n = (cP3 n : ℂ) := by
  have hE2_an := analyticAt_cuspFunction_zero one_pos periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2
  have hE2_3_an := analyticAt_cusp_scaleH (by norm_num : 0 < 3) periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2
  have h3_an : AnalyticAt ℂ (cuspFunction 1 ((3 : ℂ) • fun z => E2 (scaleH 3 (by norm_num) z))) 0 := by
    rw [cuspFunction_smul hE2_3_an.continuousAt]; exact hE2_3_an.const_smul
  have hsub_an : AnalyticAt ℂ (cuspFunction 1 ((3 : ℂ) • (fun z => E2 (scaleH 3 (by norm_num) z)) - E2)) 0 := by
    rw [cuspFunction_sub h3_an.continuousAt hE2_an.continuousAt]; exact h3_an.sub hE2_an
  have heq : (fun z => Pm 3 (by norm_num) z / 2) =
      (1 / 2 : ℂ) • ((3 : ℂ) • (fun z => E2 (scaleH 3 (by norm_num) z)) - E2) := by
    ext z; simp [Pm]; ring
  rw [heq, qExpansion_smul hsub_an, qExpansion_sub h3_an hE2_an, qExpansion_smul hE2_3_an]
  simp only [PowerSeries.coeff_smul, map_sub, smul_eq_mul, qExpansion_E2_eq_cE2,
    qExpansion_scaleH (by norm_num : 0 < 3) periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2]
  unfold cP3 cP3z cE2 cE2z
  simp only [Nat.dvd_iff_mod_eq_zero]
  by_cases hn0 : n = 0
  · subst hn0; norm_num
  · have hdiv0 : n % 3 = 0 → n / 3 ≠ 0 := by omega
    by_cases h3 : n % 3 = 0
    · simp [hn0, h3, hdiv0 h3]; ring
    · simp [hn0, h3]; ring

/-- Master Identity `(L2-A)`: `E₄(z) + 4 * E₄(2 z) = 5 * (2 E₂(2 z) - E₂(z))²`. -/
theorem identity_L2_A (z : ℍ) :
    E₄ z + 4 * E₄ (scaleH 2 two_pos z) = 5 * Pm 2 two_pos z ^ 2 := by
  set F : ℍ → ℂ := fun w => E₄ w + 4 * E₄ (scaleH 2 two_pos w) - 5 * Pm 2 two_pos w ^ 2
  have hE4_SL : ∀ γ : SL(2, ℤ), (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ = E₄ :=
    fun γ => sl2_slash_eq E₄ γ
  have hF_Γ : ∀ γ : SL(2, ℤ), (2 : ℤ) ∣ γ 1 0 → F ∣[(4 : ℤ)] γ = F := by
    intro γ hγ
    have h1 := hE4_SL γ
    have h2 := scaleH_Gamma0_invariant two_pos hE4_SL γ hγ
    have hP := Pm_Gamma0_invariant two_pos γ hγ
    have hP2 : (Pm 2 two_pos * Pm 2 two_pos) ∣[(4 : ℤ)] γ = Pm 2 two_pos * Pm 2 two_pos := by
      rw [show (4 : ℤ) = 2 + 2 by rfl, ModularForm.mul_slash_SL2, hP]
    ext w
    have h1w := congrFun h1 w
    have h2w := congrFun h2 w
    have hP2w := congrFun hP2 w
    simp only [SL_slash_apply, F, Pi.mul_apply, sq] at h1w h2w hP2w ⊢
    linear_combination h1w + 4 * h2w - 5 * hP2w
  have hF_hol : MDiff F :=
    ((ModularFormClass.holo E₄).add (mdifferentiable_const.mul
      (scaleH_mdiff two_pos (ModularFormClass.holo E₄)))).sub
      (mdifferentiable_const.mul (mdiff_pow (Pm_mdiff two_pos) 2))
  have hbdd_E4 := ModularFormClass.bdd_at_infty E₄
  have hF_bdd0 : IsBoundedAtImInfty F :=
    bdd_sub (bdd_add hbdd_E4 (bdd_const_mul 4 (isBoundedAtImInfty_scaleH two_pos hbdd_E4)))
      (bdd_const_mul 5 (bdd_pow (Pm_isBoundedAtImInfty two_pos) 2))
  have hF_bdd_STj : ∀ j : ℤ, IsBoundedAtImInfty (F ∣[(4 : ℤ)] (S * T ^ j)) := by
    intro j
    have heq : F ∣[(4 : ℤ)] (S * T ^ j) = fun w =>
        (E₄ : ℍ → ℂ) w + 4 * ((fun x => E₄ (scaleH 2 two_pos x)) ∣[(4 : ℤ)] (S * T ^ j)) w -
        5 * ((Pm 2 two_pos ∣[(2 : ℤ)] (S * T ^ j)) w) ^ 2 := by
      ext w
      have h1 := congrFun (hE4_SL (S * T ^ j)) w
      simp only [SL_slash_apply, F, sq] at h1 ⊢
      have hpow : denom (mapSLR (S * T ^ j)) w ^ (-4 : ℤ) =
          (denom (mapSLR (S * T ^ j)) w ^ (-2 : ℤ)) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul]; rfl
      rw [hpow, sq] at h1 ⊢
      linear_combination h1
    rw [heq]
    have hb2 := bdd_const_mul 4 (scaleH_slash_STj_isBoundedAtImInfty two_pos (hE4_SL S) hbdd_E4 j)
    have hbP := Pm_slash_STj_isBoundedAtImInfty two_pos j
    exact bdd_sub (bdd_add hbdd_E4 hb2) (bdd_const_mul 5 (bdd_pow hbP 2))
  have hF_bdd1 : IsBoundedAtImInfty (F ∣[(4 : ℤ)] S) := by
    simpa using hF_bdd_STj 0
  have hF_bdd2 : IsBoundedAtImInfty (F ∣[(4 : ℤ)] (S * T)) := by
    simpa using hF_bdd_STj 1
  have hF_zero : F = 0 := by
    refine sturm_bound_Gamma0_two ⟨2, rfl⟩ hF_Γ hF_hol hF_bdd0 hF_bdd1 hF_bdd2 ?_
    -- Check `coeff 0` and `coeff 1`!
    have hE4_an := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
    have hE4_2_an := analyticAt_cusp_scaleH two_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
      (ModularFormClass.holo E₄) hbdd_E4
    have hP2_an := analyticAt_cuspFunction_zero one_pos
      (periodic_of_T_invariant (Pm_Gamma0_invariant two_pos T (by decide)))
      (Pm_mdiff two_pos) (Pm_isBoundedAtImInfty two_pos)
    have h4_an : AnalyticAt ℂ (cuspFunction 1 ((4 : ℂ) • fun w => E₄ (scaleH 2 two_pos w))) 0 := by
      rw [cuspFunction_smul hE4_2_an.continuousAt]; exact hE4_2_an.const_smul
    have hadd_an : AnalyticAt ℂ (cuspFunction 1 ((E₄ : ℍ → ℂ) + (4 : ℂ) • fun w => E₄ (scaleH 2 two_pos w))) 0 := by
      rw [cuspFunction_add hE4_an.continuousAt h4_an.continuousAt]; exact hE4_an.add h4_an
    have hP2sq_an : AnalyticAt ℂ (cuspFunction 1 (Pm 2 two_pos * Pm 2 two_pos)) 0 := by
      rw [cuspFunction_mul hP2_an.continuousAt hP2_an.continuousAt]; exact hP2_an.mul hP2_an
    have h5_an : AnalyticAt ℂ (cuspFunction 1 ((5 : ℂ) • (Pm 2 two_pos * Pm 2 two_pos))) 0 := by
      rw [cuspFunction_smul hP2sq_an.continuousAt]; exact hP2sq_an.const_smul
    have hFeq : F = ((E₄ : ℍ → ℂ) + (4 : ℂ) • fun w => E₄ (scaleH 2 two_pos w)) -
        (5 : ℂ) • (Pm 2 two_pos * Pm 2 two_pos) := by
      ext w; simp [F, sq]
    intro m hm
    rw [hFeq, qExpansion_sub hadd_an h5_an, qExpansion_add hE4_an h4_an, qExpansion_smul hE4_2_an,
      qExpansion_smul hP2sq_an, qExpansion_mul hP2_an hP2_an]
    simp only [map_sub, map_add, PowerSeries.coeff_smul, smul_eq_mul, qExpansion_E4_eq_cE4,
      qExpansion_scaleH two_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
        (ModularFormClass.holo E₄) hbdd_E4,
      coeff_mul_eq_serMul qExpansion_P2_eq_cP2 qExpansion_P2_eq_cP2]
    have hrat : cE4 m + 4 * serScale 2 cE4 m - 5 * serMul cP2 cP2 m = 0 := by
      unfold cE4 cP2
      rw [serScale_of_int, serMul_of_int]
      have hz := l2A_z_zero ⟨m, by omega⟩
      exact_mod_cast hz
    have hcast : (cE4 m : ℂ) + 4 * (serScale 2 cE4 m : ℂ) - 5 * (serMul cP2 cP2 m : ℂ) = 0 := by
      exact_mod_cast hrat
    unfold serScale at hcast
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs at hcast ⊢ <;> simpa using hcast
  have hz := congrFun hF_zero z
  simp only [F, Pi.zero_apply] at hz
  linear_combination hz

/-- Master Identity `(L3-A)`: `E₄(z) + 9 * E₄(3 z) = 10 * ((3 E₂(3 z) - E₂(z)) / 2)²`. -/
theorem identity_L3_A (z : ℍ) :
    E₄ z + 9 * E₄ (scaleH 3 (by norm_num) z) = 10 * (Pm 3 (by norm_num) z / 2) ^ 2 := by
  have h3 : 0 < (3 : ℕ) := by norm_num
  set P3 : ℍ → ℂ := fun w => Pm 3 h3 w / 2
  set F : ℍ → ℂ := fun w => E₄ w + 9 * E₄ (scaleH 3 h3 w) - 10 * P3 w ^ 2
  have hE4_SL : ∀ γ : SL(2, ℤ), (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ = E₄ :=
    fun γ => sl2_slash_eq E₄ γ
  have hP3_Γ : ∀ γ : SL(2, ℤ), (3 : ℤ) ∣ γ 1 0 → P3 ∣[(2 : ℤ)] γ = P3 := by
    intro γ hγ
    ext w
    have h := congrFun (Pm_Gamma0_invariant h3 γ hγ) w
    simp only [SL_slash_apply, P3] at h ⊢
    linear_combination h / 2
  have hF_Γ : ∀ γ : SL(2, ℤ), (3 : ℤ) ∣ γ 1 0 → F ∣[(4 : ℤ)] γ = F := by
    intro γ hγ
    have h1 := hE4_SL γ
    have h2 := scaleH_Gamma0_invariant h3 hE4_SL γ hγ
    have hP := hP3_Γ γ hγ
    have hP2 : (P3 * P3) ∣[(4 : ℤ)] γ = P3 * P3 := by
      rw [show (4 : ℤ) = 2 + 2 by rfl, ModularForm.mul_slash_SL2, hP]
    ext w
    have h1w := congrFun h1 w
    have h2w := congrFun h2 w
    have hP2w := congrFun hP2 w
    simp only [SL_slash_apply, F, Pi.mul_apply, sq] at h1w h2w hP2w ⊢
    linear_combination h1w + 9 * h2w - 10 * hP2w
  have hP3_hol : MDiff P3 := mdiff_div_const (Pm_mdiff h3) 2
  have hF_hol : MDiff F :=
    ((ModularFormClass.holo E₄).add (mdifferentiable_const.mul
      (scaleH_mdiff h3 (ModularFormClass.holo E₄)))).sub
      (mdifferentiable_const.mul (mdiff_pow hP3_hol 2))
  have hbdd_E4 := ModularFormClass.bdd_at_infty E₄
  have hbdd_P3 : IsBoundedAtImInfty P3 := by
    have h1 := bdd_const_mul (2 : ℂ)⁻¹ (Pm_isBoundedAtImInfty h3)
    exact h1.congr (fun w => by simp [P3, div_eq_mul_inv, mul_comm]) (fun _ => rfl)
  have hF_bdd0 : IsBoundedAtImInfty F :=
    bdd_sub (bdd_add hbdd_E4 (bdd_const_mul 9 (isBoundedAtImInfty_scaleH h3 hbdd_E4)))
      (bdd_const_mul 10 (bdd_pow hbdd_P3 2))
  have hF_bdd_STj : ∀ j : ℤ, IsBoundedAtImInfty (F ∣[(4 : ℤ)] (S * T ^ j)) := by
    intro j
    have heq : F ∣[(4 : ℤ)] (S * T ^ j) = fun w =>
        (E₄ : ℍ → ℂ) w + 9 * ((fun x => E₄ (scaleH 3 h3 x)) ∣[(4 : ℤ)] (S * T ^ j)) w -
        10 * ((P3 ∣[(2 : ℤ)] (S * T ^ j)) w) ^ 2 := by
      ext w
      have h1 := congrFun (hE4_SL (S * T ^ j)) w
      simp only [SL_slash_apply, F, sq] at h1 ⊢
      have hpow : denom (mapSLR (S * T ^ j)) w ^ (-4 : ℤ) =
          (denom (mapSLR (S * T ^ j)) w ^ (-2 : ℤ)) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul]; rfl
      rw [hpow, sq] at h1 ⊢
      linear_combination h1
    rw [heq]
    have hb2 := bdd_const_mul 9 (scaleH_slash_STj_isBoundedAtImInfty h3 (hE4_SL S) hbdd_E4 j)
    have hbP : IsBoundedAtImInfty (P3 ∣[(2 : ℤ)] (S * T ^ j)) := by
      have h1 : P3 ∣[(2 : ℤ)] (S * T ^ j) = fun w => (2 : ℂ)⁻¹ * (Pm 3 h3 ∣[(2 : ℤ)] (S * T ^ j)) w := by
        ext w; simp [SL_slash_apply, P3]; ring
      rw [h1]; exact bdd_const_mul _ (Pm_slash_STj_isBoundedAtImInfty h3 j)
    exact bdd_sub (bdd_add hbdd_E4 hb2) (bdd_const_mul 10 (bdd_pow hbP 2))
  have hF_bdd1 : IsBoundedAtImInfty (F ∣[(4 : ℤ)] S) := by simpa using hF_bdd_STj 0
  have hF_bdd2 : IsBoundedAtImInfty (F ∣[(4 : ℤ)] (S * T)) := by simpa using hF_bdd_STj 1
  have hF_bdd3 : IsBoundedAtImInfty (F ∣[(4 : ℤ)] (S * T * T)) := by
    have h := hF_bdd_STj 2
    rwa [show (S * T ^ (2 : ℤ) : SL(2, ℤ)) = S * T * T by rw [zpow_two, mul_assoc]] at h
  have hF_zero : F = 0 := by
    refine sturm_bound_Gamma0_three ⟨2, rfl⟩ hF_Γ hF_hol hF_bdd0 hF_bdd1 hF_bdd2 hF_bdd3 ?_
    have hE4_an := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
    have hE4_3_an := analyticAt_cusp_scaleH h3
      (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
      (ModularFormClass.holo E₄) hbdd_E4
    have hP3_an := analyticAt_cuspFunction_zero one_pos
      (periodic_of_T_invariant (hP3_Γ T (by decide))) hP3_hol hbdd_P3
    have h9_an : AnalyticAt ℂ (cuspFunction 1 ((9 : ℂ) • fun w => E₄ (scaleH 3 h3 w))) 0 := by
      rw [cuspFunction_smul hE4_3_an.continuousAt]; exact hE4_3_an.const_smul
    have hadd_an : AnalyticAt ℂ (cuspFunction 1 ((E₄ : ℍ → ℂ) + (9 : ℂ) • fun w => E₄ (scaleH 3 h3 w))) 0 := by
      rw [cuspFunction_add hE4_an.continuousAt h9_an.continuousAt]; exact hE4_an.add h9_an
    have hP3sq_an : AnalyticAt ℂ (cuspFunction 1 (P3 * P3)) 0 := by
      rw [cuspFunction_mul hP3_an.continuousAt hP3_an.continuousAt]; exact hP3_an.mul hP3_an
    have h10_an : AnalyticAt ℂ (cuspFunction 1 ((10 : ℂ) • (P3 * P3))) 0 := by
      rw [cuspFunction_smul hP3sq_an.continuousAt]; exact hP3sq_an.const_smul
    have hFeq : F = ((E₄ : ℍ → ℂ) + (9 : ℂ) • fun w => E₄ (scaleH 3 h3 w)) -
        (10 : ℂ) • (P3 * P3) := by
      ext w; simp [F, sq]
    have hP3_q : ∀ k, (qExpansion 1 P3).coeff k = (cP3 k : ℂ) := qExpansion_P3_eq_cP3
    intro m hm
    rw [hFeq, qExpansion_sub hadd_an h10_an, qExpansion_add hE4_an h9_an, qExpansion_smul hE4_3_an,
      qExpansion_smul hP3sq_an, qExpansion_mul hP3_an hP3_an]
    simp only [map_sub, map_add, PowerSeries.coeff_smul, smul_eq_mul, qExpansion_E4_eq_cE4,
      qExpansion_scaleH h3
        (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
        (ModularFormClass.holo E₄) hbdd_E4,
      coeff_mul_eq_serMul hP3_q hP3_q]
    have hrat : cE4 m + 9 * serScale 3 cE4 m - 10 * serMul cP3 cP3 m = 0 := by
      unfold cE4 cP3
      rw [serScale_of_int, serMul_of_int]
      have hz := l3A_z_zero ⟨m, by omega⟩
      exact_mod_cast hz
    have hcast : (cE4 m : ℂ) + 9 * (serScale 3 cE4 m : ℂ) - 10 * (serMul cP3 cP3 m : ℂ) = 0 := by
      exact_mod_cast hrat
    unfold serScale at hcast
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs at hcast ⊢ <;> simpa using hcast
  have hz := congrFun hF_zero z
  simp only [F, P3, Pi.zero_apply] at hz
  linear_combination hz

/-! ### Part 7b: Master Identities `(L2-B)` and `(L3-B)` via Polynomial Cube / 4th-Power -/

/-- Master Identity `(L2-B)` cubed: `P₂(z)⁶ * Δ(z) * Δ(2z) = (Δ(z) + 64 * Δ(2z))³`. -/
theorem identity_L2_B_cubed (z : ℍ) :
    Pm 2 two_pos z ^ 6 * ModularForm.discriminant z * ModularForm.discriminant (scaleH 2 two_pos z) =
      (ModularForm.discriminant z + 64 * ModularForm.discriminant (scaleH 2 two_pos z)) ^ 3 := by
  set P2 := Pm 2 two_pos
  set Δ1 : ℍ → ℂ := ModularForm.discriminant
  set Δ2 : ℍ → ℂ := fun w => ModularForm.discriminant (scaleH 2 two_pos w)
  set F : ℍ → ℂ := fun w => P2 w ^ 6 * Δ1 w * Δ2 w - (Δ1 w + 64 * Δ2 w) ^ 3
  have hΔ_SL : ∀ γ : SL(2, ℤ), Δ1 ∣[(12 : ℤ)] γ = Δ1 :=
    fun γ => sl2_slash_eq CuspForm.discriminant γ
  have hΔ_hol : MDiff Δ1 := CuspFormClass.holo CuspForm.discriminant
  have hΔ_bdd : IsBoundedAtImInfty Δ1 := ModularFormClass.bdd_at_infty CuspForm.discriminant
  have hΔ_per : Function.Periodic (Δ1 ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL
  have hF_Γ : ∀ γ : SL(2, ℤ), (2 : ℤ) ∣ γ 1 0 → F ∣[(36 : ℤ)] γ = F := by
    intro γ hγ
    have hP := Pm_Gamma0_invariant two_pos γ hγ
    have h1 := hΔ_SL γ
    have h2 := scaleH_Gamma0_invariant two_pos hΔ_SL γ hγ
    ext w
    have hPw := congrFun hP w
    have h1w := congrFun h1 w
    have h2w := congrFun h2 w
    simp only [SL_slash_apply, F] at hPw h1w h2w ⊢
    have hden := UpperHalfPlane.denom_ne_zero (mapSLR γ) w
    have hp1 : denom (mapSLR γ) w ^ (-36 : ℤ) =
        (denom (mapSLR γ) w ^ (-2 : ℤ)) ^ 6 * denom (mapSLR γ) w ^ (-12 : ℤ) * denom (mapSLR γ) w ^ (-12 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hden, ← zpow_add₀ hden]; rfl
    have hp2 : denom (mapSLR γ) w ^ (-36 : ℤ) = (denom (mapSLR γ) w ^ (-12 : ℤ)) ^ 3 := by
      rw [← zpow_natCast, ← zpow_mul]; rfl
    have hL : P2 (γ • w) ^ 6 * Δ1 (γ • w) * Δ2 (γ • w) * denom (mapSLR γ) w ^ (-36 : ℤ) = P2 w ^ 6 * Δ1 w * Δ2 w := by
      rw [hp1]
      calc P2 (γ • w) ^ 6 * Δ1 (γ • w) * Δ2 (γ • w) *
            ((denom (mapSLR γ) w ^ (-2 : ℤ)) ^ 6 * denom (mapSLR γ) w ^ (-12 : ℤ) * denom (mapSLR γ) w ^ (-12 : ℤ))
          = (P2 (γ • w) * denom (mapSLR γ) w ^ (-2 : ℤ)) ^ 6 * (Δ1 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ)) *
            (Δ2 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ)) := by ring
        _ = P2 w ^ 6 * Δ1 w * Δ2 w := by rw [hPw, h1w, h2w]
    have hR : (Δ1 (γ • w) + 64 * Δ2 (γ • w)) ^ 3 * denom (mapSLR γ) w ^ (-36 : ℤ) = (Δ1 w + 64 * Δ2 w) ^ 3 := by
      rw [hp2]
      calc (Δ1 (γ • w) + 64 * Δ2 (γ • w)) ^ 3 * (denom (mapSLR γ) w ^ (-12 : ℤ)) ^ 3
          = ((Δ1 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ)) + 64 * (Δ2 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ))) ^ 3 := by ring
        _ = (Δ1 w + 64 * Δ2 w) ^ 3 := by rw [h1w, h2w]
    rw [sub_mul, hL, hR]
  have hP_hol := Pm_mdiff two_pos
  have hΔ2_hol := scaleH_mdiff two_pos hΔ_hol
  have hF_hol : MDiff F := by
    have hP6 : MDiff (fun w : ℍ => P2 w ^ 6) := mdiff_pow hP_hol 6
    have hsum : MDiff (fun w : ℍ => Δ1 w + (64 : ℂ) * Δ2 w) := hΔ_hol.add (mdifferentiable_const.mul hΔ2_hol)
    have hsum3 : MDiff (fun w : ℍ => (Δ1 w + (64 : ℂ) * Δ2 w) ^ 3) := mdiff_pow hsum 3
    exact ((hP6.mul hΔ_hol).mul hΔ2_hol).sub hsum3
  have hP_bdd := Pm_isBoundedAtImInfty two_pos
  have hΔ2_bdd := isBoundedAtImInfty_scaleH two_pos hΔ_bdd
  have hF_bdd0 : IsBoundedAtImInfty F := by
    have hP6 : IsBoundedAtImInfty (fun w : ℍ => P2 w ^ 6) := bdd_pow hP_bdd 6
    have hsum := bdd_add hΔ_bdd (bdd_const_mul 64 hΔ2_bdd)
    have hsum3 : IsBoundedAtImInfty (fun w : ℍ => (Δ1 w + (64 : ℂ) * Δ2 w) ^ 3) := bdd_pow hsum 3
    exact bdd_sub (bdd_mul (bdd_mul hP6 hΔ_bdd) hΔ2_bdd) hsum3
  have hF_bdd_STj : ∀ j : ℤ, IsBoundedAtImInfty (F ∣[(36 : ℤ)] (S * T ^ j)) := by
    intro j
    set g := (S * T ^ j : SL(2, ℤ))
    have heq : F ∣[(36 : ℤ)] g = fun w =>
        ((P2 ∣[(2 : ℤ)] g) w) ^ 6 * Δ1 w * (Δ2 ∣[(12 : ℤ)] g) w -
        (Δ1 w + 64 * (Δ2 ∣[(12 : ℤ)] g) w) ^ 3 := by
      ext w
      have h1w := congrFun (hΔ_SL g) w
      simp only [SL_slash_apply, F] at h1w ⊢
      have hden := UpperHalfPlane.denom_ne_zero (mapSLR g) w
      have hp1 : denom (mapSLR g) w ^ (-36 : ℤ) =
          (denom (mapSLR g) w ^ (-2 : ℤ)) ^ 6 * denom (mapSLR g) w ^ (-12 : ℤ) * denom (mapSLR g) w ^ (-12 : ℤ) := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hden, ← zpow_add₀ hden]; rfl
      have hp2 : denom (mapSLR g) w ^ (-36 : ℤ) = (denom (mapSLR g) w ^ (-12 : ℤ)) ^ 3 := by
        rw [← zpow_natCast, ← zpow_mul]; rfl
      rw [sub_mul]
      congr 1
      · rw [hp1]
        calc P2 (g • w) ^ 6 * Δ1 (g • w) * Δ2 (g • w) *
              ((denom (mapSLR g) w ^ (-2 : ℤ)) ^ 6 * denom (mapSLR g) w ^ (-12 : ℤ) * denom (mapSLR g) w ^ (-12 : ℤ))
            = (P2 (g • w) * denom (mapSLR g) w ^ (-2 : ℤ)) ^ 6 * (Δ1 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ)) *
              (Δ2 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ)) := by ring
          _ = _ := by rw [h1w]
      · rw [hp2]
        calc (Δ1 (g • w) + 64 * Δ2 (g • w)) ^ 3 * (denom (mapSLR g) w ^ (-12 : ℤ)) ^ 3
            = ((Δ1 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ)) + 64 * (Δ2 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ))) ^ 3 := by ring
          _ = _ := by rw [h1w]
    rw [heq]
    have hbP := Pm_slash_STj_isBoundedAtImInfty two_pos j
    have hb2 := scaleH_slash_STj_isBoundedAtImInfty two_pos (hΔ_SL S) hΔ_bdd j
    have hbP6 : IsBoundedAtImInfty (fun w : ℍ => ((P2 ∣[(2 : ℤ)] g) w) ^ 6) := bdd_pow hbP 6
    have hsum := bdd_add hΔ_bdd (bdd_const_mul 64 hb2)
    have hsum3 : IsBoundedAtImInfty (fun w : ℍ => (Δ1 w + (64 : ℂ) * (Δ2 ∣[(12 : ℤ)] g) w) ^ 3) := bdd_pow hsum 3
    exact bdd_sub (bdd_mul (bdd_mul hbP6 hΔ_bdd) hb2) hsum3
  have hF_bdd1 : IsBoundedAtImInfty (F ∣[(36 : ℤ)] S) := by simpa using hF_bdd_STj 0
  have hF_bdd2 : IsBoundedAtImInfty (F ∣[(36 : ℤ)] (S * T)) := by simpa using hF_bdd_STj 1
  have hF_zero : F = 0 := by
    refine sturm_bound_Gamma0_two ⟨18, rfl⟩ hF_Γ hF_hol hF_bdd0 hF_bdd1 hF_bdd2 ?_
    have hP_per := periodic_of_T_invariant (Pm_Gamma0_invariant two_pos T (by decide))
    have hΔ2_per := periodic_scaleH two_pos hΔ_per
    have hP_q : ∀ n, (qExpansion 1 P2).coeff n = (cP2 n : ℂ) := qExpansion_P2_eq_cP2
    have hΔ1_q : ∀ n, (qExpansion 1 Δ1).coeff n = (cDelta n : ℂ) := qExpansion_Delta_eq_cDelta
    have hΔ2_q : ∀ n, (qExpansion 1 Δ2).coeff n = (serScale 2 cDelta n : ℂ) := fun n => by
      rw [qExpansion_scaleH two_pos hΔ_per hΔ_hol hΔ_bdd]
      unfold serScale; simp only [Nat.dvd_iff_mod_eq_zero]
      split_ifs
      · exact qExpansion_Delta_eq_cDelta (n / 2)
      · simp
    have hP_an := analyticAt_cuspFunction_zero one_pos hP_per hP_hol hP_bdd
    have hΔ1_an := analyticAt_cuspFunction_zero one_pos hΔ_per hΔ_hol hΔ_bdd
    have hΔ2_an := analyticAt_cuspFunction_zero one_pos hΔ2_per hΔ2_hol hΔ2_bdd
    set cP2_2 := serMul cP2 cP2
    set cP2_4 := serMul cP2_2 cP2_2
    set cP2_6 := serMul cP2_4 cP2_2
    set cD12 := serMul cDelta (serScale 2 cDelta)
    set cS2 : ℕ → ℚ := fun k => cDelta k + 64 * serScale 2 cDelta k
    set cF : ℕ → ℚ := fun k => serMul cP2_6 cD12 k - serMul (serMul cS2 cS2) cS2 k
    have hq_F : ∀ n, (qExpansion 1 F).coeff n = (cF n : ℂ) := by
      set P2_2 := P2 * P2
      set P2_4 := P2_2 * P2_2
      set P2_6 := P2_4 * P2_2
      set D12 := Δ1 * Δ2
      set S1 := Δ1 + (64 : ℂ) • Δ2
      set S2 := S1 * S1
      set S3 := S2 * S1
      have ha2 : AnalyticAt ℂ (cuspFunction 1 P2_2) 0 := by
        rw [show P2_2 = P2 * P2 from rfl, cuspFunction_mul hP_an.continuousAt hP_an.continuousAt]; exact hP_an.mul hP_an
      have ha4 : AnalyticAt ℂ (cuspFunction 1 P2_4) 0 := by
        rw [show P2_4 = P2_2 * P2_2 from rfl, cuspFunction_mul ha2.continuousAt ha2.continuousAt]; exact ha2.mul ha2
      have haP6 : AnalyticAt ℂ (cuspFunction 1 P2_6) 0 := by
        rw [show P2_6 = P2_4 * P2_2 from rfl, cuspFunction_mul ha4.continuousAt ha2.continuousAt]; exact ha4.mul ha2
      have haD12 : AnalyticAt ℂ (cuspFunction 1 D12) 0 := by
        rw [show D12 = Δ1 * Δ2 from rfl, cuspFunction_mul hΔ1_an.continuousAt hΔ2_an.continuousAt]
        exact hΔ1_an.mul hΔ2_an
      have hL_an : AnalyticAt ℂ (cuspFunction 1 (P2_6 * D12)) 0 := by
        rw [cuspFunction_mul haP6.continuousAt haD12.continuousAt]; exact haP6.mul haD12
      have h64 : AnalyticAt ℂ (cuspFunction 1 ((64 : ℂ) • Δ2)) 0 := by
        rw [cuspFunction_smul hΔ2_an.continuousAt]; exact hΔ2_an.const_smul
      have hS1_an : AnalyticAt ℂ (cuspFunction 1 S1) 0 := by
        rw [show S1 = Δ1 + (64 : ℂ) • Δ2 from rfl, cuspFunction_add hΔ1_an.continuousAt h64.continuousAt]
        exact hΔ1_an.add h64
      have haS2 : AnalyticAt ℂ (cuspFunction 1 S2) 0 := by
        rw [show S2 = S1 * S1 from rfl, cuspFunction_mul hS1_an.continuousAt hS1_an.continuousAt]
        exact hS1_an.mul hS1_an
      have hR_an : AnalyticAt ℂ (cuspFunction 1 S3) 0 := by
        rw [show S3 = S2 * S1 from rfl, cuspFunction_mul haS2.continuousAt hS1_an.continuousAt]
        exact haS2.mul hS1_an
      have hFeq : F = P2_6 * D12 - S3 := by
        ext w; simp only [F, P2_6, P2_4, P2_2, D12, S3, S2, S1, Pi.sub_apply,
          Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hqP2 : ∀ k, (qExpansion 1 P2_2).coeff k = (cP2_2 k : ℂ) := fun k => by
        rw [show P2_2 = P2 * P2 from rfl, qExpansion_mul hP_an hP_an]
        exact coeff_mul_eq_serMul hP_q hP_q k
      have hqP4 : ∀ k, (qExpansion 1 P2_4).coeff k = (cP2_4 k : ℂ) := fun k => by
        rw [show P2_4 = P2_2 * P2_2 from rfl, qExpansion_mul ha2 ha2]
        exact coeff_mul_eq_serMul hqP2 hqP2 k
      have hqP6 : ∀ k, (qExpansion 1 P2_6).coeff k = (cP2_6 k : ℂ) := fun k => by
        rw [show P2_6 = P2_4 * P2_2 from rfl, qExpansion_mul ha4 ha2]
        exact coeff_mul_eq_serMul hqP4 hqP2 k
      have hqD12 : ∀ k, (qExpansion 1 D12).coeff k = (cD12 k : ℂ) := fun k => by
        rw [show D12 = Δ1 * Δ2 from rfl, qExpansion_mul hΔ1_an hΔ2_an]
        exact coeff_mul_eq_serMul hΔ1_q hΔ2_q k
      have hqS1 : ∀ k, (qExpansion 1 S1).coeff k = (cS2 k : ℂ) := fun k => by
        rw [show S1 = Δ1 + (64 : ℂ) • Δ2 from rfl, qExpansion_add hΔ1_an h64, qExpansion_smul hΔ2_an,
          map_add, PowerSeries.coeff_smul, smul_eq_mul, hΔ1_q k, hΔ2_q k]
        simp [cS2]
      intro n
      rw [hFeq, qExpansion_sub hL_an hR_an, qExpansion_mul haP6 haD12,
        show S3 = S2 * S1 from rfl, qExpansion_mul haS2 hS1_an,
        show S2 = S1 * S1 from rfl, qExpansion_mul hS1_an hS1_an,
        map_sub, coeff_mul_eq_serMul hqP6 hqD12 n,
        coeff_mul_eq_serMul (coeff_mul_eq_serMul hqS1 hqS1) hqS1 n]
      simp [cF]
    have hrat_all : ∀ k < 17, cF k = (l2BArr[k]! : ℚ) := by
      have hd1 : ∀ k < 17, cDelta k = (d1Arr[k]! : ℚ) := fun k hk => cDelta_eq_d1Arr hk
      have hd2 : ∀ k < 17, serScale 2 cDelta k = (d2Arr[k]! : ℚ) := fun k hk => by
        unfold serScale d2Arr
        rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
        split_ifs
        · exact hd1 (k / 2) (by omega)
        · simp
      have hp2 : ∀ k < 17, cP2 k = (p2Arr[k]! : ℚ) := fun k hk => by
        unfold cP2 cP2z serScaleZ p2Arr
        rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
        have he2k := e2Arr_ok ⟨k, hk⟩
        split_ifs
        · have he2h := e2Arr_ok ⟨k / 2, by omega⟩
          rw [he2k, he2h]
        · rw [he2k]
      have hp2_2 : ∀ k < 17, cP2_2 k = (p2_2Arr[k]! : ℚ) := fun k hk =>
        serMul_eq_arrConvZ_q (by decide) hp2 hp2 hk
      have hp2_4 : ∀ k < 17, cP2_4 k = (p2_4Arr[k]! : ℚ) := fun k hk =>
        serMul_eq_arrConvZ_q (by decide) hp2_2 hp2_2 hk
      have hp2_6 : ∀ k < 17, cP2_6 k = (p2_6Arr[k]! : ℚ) := fun k hk =>
        serMul_eq_arrConvZ_q (by decide) hp2_4 hp2_2 hk
      have hd12 : ∀ k < 17, cD12 k = (d12Arr[k]! : ℚ) := fun k hk =>
        serMul_eq_arrConvZ_q (by decide) hd1 hd2 hk
      have hs2 : ∀ k < 17, cS2 k = (s2Arr[k]! : ℚ) := fun k hk => by
        unfold s2Arr
        rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
        simp [cS2, hd1 k hk, hd2 k hk]
      have hs2_2 : ∀ k < 17, serMul cS2 cS2 k = ((arrConvZ s2Arr s2Arr)[k]! : ℚ) := fun k hk =>
        serMul_eq_arrConvZ_q (by decide) hs2 hs2 hk
      intro k hk
      unfold l2BArr
      rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
      simp only [cF, serMul_eq_arrConvZ_q (by decide) hp2_6 hd12 hk,
        serMul_eq_arrConvZ_q (by decide) hs2_2 hs2 hk, Int.cast_sub]
    intro m hm
    rw [hq_F m, hrat_all m (by omega), l2BArr_zero ⟨m, by omega⟩]
    simp
  have hz := congrFun hF_zero z
  simp only [F, P2, Δ1, Δ2, Pi.zero_apply] at hz
  linear_combination hz

/-- Master Identity `(L3-B)` 4th-power:
`((P₃⁶ - 108*(Δ₁ + 729*Δ₃))² * Δ₁ * Δ₃) = ((Δ₁ + 729*Δ₃)² + 2916*Δ₁*Δ₃)²`. -/
theorem identity_L3_B_fourth (z : ℍ) :
    ((Pm 3 (by norm_num) z / 2) ^ 6 - 108 * (ModularForm.discriminant z +
      729 * ModularForm.discriminant (scaleH 3 (by norm_num) z))) ^ 2 *
      ModularForm.discriminant z * ModularForm.discriminant (scaleH 3 (by norm_num) z) =
    ((ModularForm.discriminant z + 729 * ModularForm.discriminant (scaleH 3 (by norm_num) z)) ^ 2 +
      2916 * ModularForm.discriminant z * ModularForm.discriminant (scaleH 3 (by norm_num) z)) ^ 2 := by
  have h3 : 0 < (3 : ℕ) := by norm_num
  set P3 : ℍ → ℂ := fun w => Pm 3 h3 w / 2
  set Δ1 : ℍ → ℂ := ModularForm.discriminant
  set Δ3 : ℍ → ℂ := fun w => ModularForm.discriminant (scaleH 3 h3 w)
  set A : ℍ → ℂ := fun w => P3 w ^ 6 - 108 * (Δ1 w + 729 * Δ3 w)
  set B : ℍ → ℂ := fun w => (Δ1 w + 729 * Δ3 w) ^ 2 + 2916 * Δ1 w * Δ3 w
  set F : ℍ → ℂ := fun w => A w ^ 2 * Δ1 w * Δ3 w - B w ^ 2
  have hΔ_SL : ∀ γ : SL(2, ℤ), Δ1 ∣[(12 : ℤ)] γ = Δ1 :=
    fun γ => sl2_slash_eq CuspForm.discriminant γ
  have hΔ_hol : MDiff Δ1 := CuspFormClass.holo CuspForm.discriminant
  have hΔ_bdd : IsBoundedAtImInfty Δ1 := ModularFormClass.bdd_at_infty CuspForm.discriminant
  have hΔ_per : Function.Periodic (Δ1 ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL
  have hP3_Γ : ∀ γ : SL(2, ℤ), (3 : ℤ) ∣ γ 1 0 → P3 ∣[(2 : ℤ)] γ = P3 := by
    intro γ hγ; ext w
    have h := congrFun (Pm_Gamma0_invariant h3 γ hγ) w
    simp only [SL_slash_apply, P3] at h ⊢; linear_combination h / 2
  have hF_Γ : ∀ γ : SL(2, ℤ), (3 : ℤ) ∣ γ 1 0 → F ∣[(48 : ℤ)] γ = F := by
    intro γ hγ
    have hP := hP3_Γ γ hγ
    have h1 := hΔ_SL γ
    have h3g := scaleH_Gamma0_invariant h3 hΔ_SL γ hγ
    ext w
    have hPw := congrFun hP w
    have h1w := congrFun h1 w
    have h3w := congrFun h3g w
    simp only [SL_slash_apply, F, A, B] at hPw h1w h3w ⊢
    have hp12 : denom (mapSLR γ) w ^ (-12 : ℤ) = (denom (mapSLR γ) w ^ (-2 : ℤ)) ^ 6 := by
      rw [← zpow_natCast, ← zpow_mul]; rfl
    have hp24 : denom (mapSLR γ) w ^ (-24 : ℤ) = (denom (mapSLR γ) w ^ (-12 : ℤ)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul]; rfl
    have hp48 : denom (mapSLR γ) w ^ (-48 : ℤ) = (denom (mapSLR γ) w ^ (-12 : ℤ)) ^ 4 := by
      rw [← zpow_natCast, ← zpow_mul]; rfl
    have hAw : (P3 (γ • w) ^ 6 - 108 * (Δ1 (γ • w) + 729 * Δ3 (γ • w))) * denom (mapSLR γ) w ^ (-12 : ℤ) =
        P3 w ^ 6 - 108 * (Δ1 w + 729 * Δ3 w) := by
      rw [sub_mul, hp12]
      calc P3 (γ • w) ^ 6 * (denom (mapSLR γ) w ^ (-2 : ℤ)) ^ 6 -
            108 * (Δ1 (γ • w) + 729 * Δ3 (γ • w)) * (denom (mapSLR γ) w ^ (-2 : ℤ)) ^ 6
          = (P3 (γ • w) * denom (mapSLR γ) w ^ (-2 : ℤ)) ^ 6 -
            108 * ((Δ1 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ)) + 729 * (Δ3 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ))) := by
              rw [hp12]; ring
        _ = _ := by rw [hPw, h1w, h3w]
    have hBw : ((Δ1 (γ • w) + 729 * Δ3 (γ • w)) ^ 2 + 2916 * Δ1 (γ • w) * Δ3 (γ • w)) *
        denom (mapSLR γ) w ^ (-24 : ℤ) = (Δ1 w + 729 * Δ3 w) ^ 2 + 2916 * Δ1 w * Δ3 w := by
      rw [hp24]
      calc ((Δ1 (γ • w) + 729 * Δ3 (γ • w)) ^ 2 + 2916 * Δ1 (γ • w) * Δ3 (γ • w)) *
            (denom (mapSLR γ) w ^ (-12 : ℤ)) ^ 2
          = ((Δ1 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ)) + 729 * (Δ3 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ))) ^ 2 +
            2916 * (Δ1 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ)) * (Δ3 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ)) := by ring
        _ = _ := by rw [h1w, h3w]
    rw [sub_mul, hp48]
    congr 1
    · calc (P3 (γ • w) ^ 6 - 108 * (Δ1 (γ • w) + 729 * Δ3 (γ • w))) ^ 2 *
            Δ1 (γ • w) * Δ3 (γ • w) * (denom (mapSLR γ) w ^ (-12 : ℤ)) ^ 4
          = ((P3 (γ • w) ^ 6 - 108 * (Δ1 (γ • w) + 729 * Δ3 (γ • w))) * denom (mapSLR γ) w ^ (-12 : ℤ)) ^ 2 *
            (Δ1 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ)) * (Δ3 (γ • w) * denom (mapSLR γ) w ^ (-12 : ℤ)) := by ring
        _ = _ := by rw [hAw, h1w, h3w]
    · calc ((Δ1 (γ • w) + 729 * Δ3 (γ • w)) ^ 2 + 2916 * Δ1 (γ • w) * Δ3 (γ • w)) ^ 2 *
            (denom (mapSLR γ) w ^ (-12 : ℤ)) ^ 4
          = (((Δ1 (γ • w) + 729 * Δ3 (γ • w)) ^ 2 + 2916 * Δ1 (γ • w) * Δ3 (γ • w)) *
              denom (mapSLR γ) w ^ (-24 : ℤ)) ^ 2 := by rw [hp24]; ring
        _ = _ := by rw [hBw]
  have hP3_hol : MDiff P3 := mdiff_div_const (Pm_mdiff h3) 2
  have hΔ3_hol := scaleH_mdiff h3 hΔ_hol
  have hF_hol : MDiff F := by
    have hP6 : MDiff (fun w : ℍ => P3 w ^ 6) := mdiff_pow hP3_hol 6
    have hS : MDiff (fun w : ℍ => Δ1 w + (729 : ℂ) * Δ3 w) := hΔ_hol.add (mdifferentiable_const.mul hΔ3_hol)
    have hA : MDiff A := hP6.sub (mdifferentiable_const.mul hS)
    have hB : MDiff B := (mdiff_pow hS 2).add ((mdifferentiable_const.mul hΔ_hol).mul hΔ3_hol)
    exact (((mdiff_pow hA 2).mul hΔ_hol).mul hΔ3_hol).sub (mdiff_pow hB 2)
  have hP3_bdd : IsBoundedAtImInfty P3 := by
    have h1 := bdd_const_mul (2 : ℂ)⁻¹ (Pm_isBoundedAtImInfty h3)
    exact h1.congr (fun w => by simp [P3, div_eq_mul_inv, mul_comm]) (fun _ => rfl)
  have hΔ3_bdd := isBoundedAtImInfty_scaleH h3 hΔ_bdd
  have hF_bdd0 : IsBoundedAtImInfty F := by
    have hP6 : IsBoundedAtImInfty (fun w : ℍ => P3 w ^ 6) := bdd_pow hP3_bdd 6
    have hS := bdd_add hΔ_bdd (bdd_const_mul 729 hΔ3_bdd)
    have hA : IsBoundedAtImInfty A := bdd_sub hP6 (bdd_const_mul 108 hS)
    have hB : IsBoundedAtImInfty B := bdd_add (bdd_pow hS 2) (bdd_mul (bdd_const_mul 2916 hΔ_bdd) hΔ3_bdd)
    exact bdd_sub (bdd_mul (bdd_mul (bdd_pow hA 2) hΔ_bdd) hΔ3_bdd) (bdd_pow hB 2)
  have hF_bdd_STj : ∀ j : ℤ, IsBoundedAtImInfty (F ∣[(48 : ℤ)] (S * T ^ j)) := by
    intro j
    set g := (S * T ^ j : SL(2, ℤ))
    have heq : F ∣[(48 : ℤ)] g = fun w =>
        (((P3 ∣[(2 : ℤ)] g) w) ^ 6 - 108 * (Δ1 w + 729 * (Δ3 ∣[(12 : ℤ)] g) w)) ^ 2 *
          Δ1 w * (Δ3 ∣[(12 : ℤ)] g) w -
        ((Δ1 w + 729 * (Δ3 ∣[(12 : ℤ)] g) w) ^ 2 + 2916 * Δ1 w * (Δ3 ∣[(12 : ℤ)] g) w) ^ 2 := by
      ext w
      have h1w := congrFun (hΔ_SL g) w
      simp only [SL_slash_apply, F, A, B] at h1w ⊢
      have hp12 : denom (mapSLR g) w ^ (-12 : ℤ) = (denom (mapSLR g) w ^ (-2 : ℤ)) ^ 6 := by
        rw [← zpow_natCast, ← zpow_mul]; rfl
      have hp48 : denom (mapSLR g) w ^ (-48 : ℤ) = (denom (mapSLR g) w ^ (-12 : ℤ)) ^ 4 := by
        rw [← zpow_natCast, ← zpow_mul]; rfl
      rw [sub_mul, hp48]
      congr 1
      · calc (P3 (g • w) ^ 6 - 108 * (Δ1 (g • w) + 729 * Δ3 (g • w))) ^ 2 *
              Δ1 (g • w) * Δ3 (g • w) * (denom (mapSLR g) w ^ (-12 : ℤ)) ^ 4
            = ((P3 (g • w) * denom (mapSLR g) w ^ (-2 : ℤ)) ^ 6 -
                108 * ((Δ1 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ)) +
                  729 * (Δ3 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ)))) ^ 2 *
              (Δ1 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ)) * (Δ3 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ)) := by
                rw [hp12]; ring
          _ = _ := by rw [h1w]
      · calc ((Δ1 (g • w) + 729 * Δ3 (g • w)) ^ 2 + 2916 * Δ1 (g • w) * Δ3 (g • w)) ^ 2 *
              (denom (mapSLR g) w ^ (-12 : ℤ)) ^ 4
            = (((Δ1 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ)) + 729 * (Δ3 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ))) ^ 2 +
                2916 * (Δ1 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ)) * (Δ3 (g • w) * denom (mapSLR g) w ^ (-12 : ℤ))) ^ 2 := by ring
          _ = _ := by rw [h1w]
    rw [heq]
    have hbP : IsBoundedAtImInfty (P3 ∣[(2 : ℤ)] g) := by
      have h1 : P3 ∣[(2 : ℤ)] g = fun w => (2 : ℂ)⁻¹ * (Pm 3 h3 ∣[(2 : ℤ)] g) w := by
        ext w; simp [SL_slash_apply, P3]; ring
      rw [h1]; exact bdd_const_mul _ (Pm_slash_STj_isBoundedAtImInfty h3 j)
    have hb3 := scaleH_slash_STj_isBoundedAtImInfty h3 (hΔ_SL S) hΔ_bdd j
    have hbP6 : IsBoundedAtImInfty (fun w : ℍ => ((P3 ∣[(2 : ℤ)] g) w) ^ 6) := bdd_pow hbP 6
    have hS := bdd_add hΔ_bdd (bdd_const_mul 729 hb3)
    have hA' := bdd_sub hbP6 (bdd_const_mul 108 hS)
    have hB' := bdd_add (bdd_pow hS 2) (bdd_mul (bdd_const_mul 2916 hΔ_bdd) hb3)
    exact bdd_sub (bdd_mul (bdd_mul (bdd_pow hA' 2) hΔ_bdd) hb3) (bdd_pow hB' 2)
  have hF_bdd1 : IsBoundedAtImInfty (F ∣[(48 : ℤ)] S) := by simpa using hF_bdd_STj 0
  have hF_bdd2 : IsBoundedAtImInfty (F ∣[(48 : ℤ)] (S * T)) := by simpa using hF_bdd_STj 1
  have hF_bdd3 : IsBoundedAtImInfty (F ∣[(48 : ℤ)] (S * T * T)) := by
    have h := hF_bdd_STj 2
    rwa [show (S * T ^ (2 : ℤ) : SL(2, ℤ)) = S * T * T by rw [zpow_two, mul_assoc]] at h
  have hF_zero : F = 0 := by
    refine sturm_bound_Gamma0_three ⟨24, rfl⟩ hF_Γ hF_hol hF_bdd0 hF_bdd1 hF_bdd2 hF_bdd3 ?_
    have hP_per := periodic_of_T_invariant (hP3_Γ T (by decide))
    have hΔ3_per := periodic_scaleH h3 hΔ_per
    have hP_q : ∀ n, (qExpansion 1 P3).coeff n = (cP3 n : ℂ) := qExpansion_P3_eq_cP3
    have hΔ1_q : ∀ n, (qExpansion 1 Δ1).coeff n = (cDelta n : ℂ) := qExpansion_Delta_eq_cDelta
    have hΔ3_q : ∀ n, (qExpansion 1 Δ3).coeff n = (serScale 3 cDelta n : ℂ) := fun n => by
      rw [qExpansion_scaleH h3 hΔ_per hΔ_hol hΔ_bdd]
      unfold serScale; simp only [Nat.dvd_iff_mod_eq_zero]
      split_ifs
      · exact qExpansion_Delta_eq_cDelta (n / 3)
      · simp
    have hP_an := analyticAt_cuspFunction_zero one_pos hP_per hP3_hol hP3_bdd
    have hΔ1_an := analyticAt_cuspFunction_zero one_pos hΔ_per hΔ_hol hΔ_bdd
    have hΔ3_an := analyticAt_cuspFunction_zero one_pos hΔ3_per hΔ3_hol hΔ3_bdd
    set cP3_2 : ℕ → ℚ := serMul cP3 cP3
    set cP3_4 : ℕ → ℚ := serMul cP3_2 cP3_2
    set cP3_6 : ℕ → ℚ := serMul cP3_4 cP3_2
    set cS : ℕ → ℚ := fun k => cDelta k + 729 * serScale 3 cDelta k
    set cA : ℕ → ℚ := fun k => cP3_6 k - 108 * cS k
    set cD13 : ℕ → ℚ := serMul cDelta (serScale 3 cDelta)
    set cB : ℕ → ℚ := fun k => serMul cS cS k + 2916 * cD13 k
    set cF : ℕ → ℚ := fun k => serMul (serMul cA cA) cD13 k - serMul cB cB k
    have hq_F : ∀ n, (qExpansion 1 F).coeff n = (cF n : ℂ) := by
      set P3_2 := P3 * P3
      set P3_4 := P3_2 * P3_2
      set P3_6 := P3_4 * P3_2
      set S1 := Δ1 + (729 : ℂ) • Δ3
      set D13 := Δ1 * Δ3
      have ha2 : AnalyticAt ℂ (cuspFunction 1 P3_2) 0 := by
        rw [show P3_2 = P3 * P3 from rfl, cuspFunction_mul hP_an.continuousAt hP_an.continuousAt]
        exact hP_an.mul hP_an
      have ha4 : AnalyticAt ℂ (cuspFunction 1 P3_4) 0 := by
        rw [show P3_4 = P3_2 * P3_2 from rfl, cuspFunction_mul ha2.continuousAt ha2.continuousAt]
        exact ha2.mul ha2
      have ha6 : AnalyticAt ℂ (cuspFunction 1 P3_6) 0 := by
        rw [show P3_6 = P3_4 * P3_2 from rfl, cuspFunction_mul ha4.continuousAt ha2.continuousAt]
        exact ha4.mul ha2
      have ha729 : AnalyticAt ℂ (cuspFunction 1 ((729 : ℂ) • Δ3)) 0 := by
        rw [cuspFunction_smul hΔ3_an.continuousAt]; exact hΔ3_an.const_smul
      have haS : AnalyticAt ℂ (cuspFunction 1 S1) 0 := by
        rw [show S1 = Δ1 + (729 : ℂ) • Δ3 from rfl, cuspFunction_add hΔ1_an.continuousAt ha729.continuousAt]
        exact hΔ1_an.add ha729
      have ha108 : AnalyticAt ℂ (cuspFunction 1 ((108 : ℂ) • S1)) 0 := by
        rw [cuspFunction_smul haS.continuousAt]; exact haS.const_smul
      have hA_eq : A = P3_6 - (108 : ℂ) • S1 := by
        ext w; simp only [A, P3_6, P3_4, P3_2, S1, Pi.sub_apply, Pi.mul_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have haA : AnalyticAt ℂ (cuspFunction 1 A) 0 := by
        rw [hA_eq, cuspFunction_sub ha6.continuousAt ha108.continuousAt]; exact ha6.sub ha108
      have haA2 : AnalyticAt ℂ (cuspFunction 1 (A * A)) 0 := by
        rw [cuspFunction_mul haA.continuousAt haA.continuousAt]; exact haA.mul haA
      have haD13 : AnalyticAt ℂ (cuspFunction 1 D13) 0 := by
        rw [show D13 = Δ1 * Δ3 from rfl, cuspFunction_mul hΔ1_an.continuousAt hΔ3_an.continuousAt]
        exact hΔ1_an.mul hΔ3_an
      have haL : AnalyticAt ℂ (cuspFunction 1 ((A * A) * D13)) 0 := by
        rw [cuspFunction_mul haA2.continuousAt haD13.continuousAt]; exact haA2.mul haD13
      have haS2 : AnalyticAt ℂ (cuspFunction 1 (S1 * S1)) 0 := by
        rw [cuspFunction_mul haS.continuousAt haS.continuousAt]; exact haS.mul haS
      have ha2916 : AnalyticAt ℂ (cuspFunction 1 ((2916 : ℂ) • D13)) 0 := by
        rw [cuspFunction_smul haD13.continuousAt]; exact haD13.const_smul
      have hB_eq : B = S1 * S1 + (2916 : ℂ) • D13 := by
        ext w; simp only [B, S1, D13, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
      have haB : AnalyticAt ℂ (cuspFunction 1 B) 0 := by
        rw [hB_eq, cuspFunction_add haS2.continuousAt ha2916.continuousAt]; exact haS2.add ha2916
      have haR : AnalyticAt ℂ (cuspFunction 1 (B * B)) 0 := by
        rw [cuspFunction_mul haB.continuousAt haB.continuousAt]; exact haB.mul haB
      have hFeq : F = (A * A) * D13 - B * B := by
        ext w; simp only [F, D13, Pi.sub_apply, Pi.mul_apply]; ring
      have hqP2 : ∀ k, (qExpansion 1 P3_2).coeff k = (cP3_2 k : ℂ) := fun k => by
        rw [show P3_2 = P3 * P3 from rfl, qExpansion_mul hP_an hP_an]
        exact coeff_mul_eq_serMul hP_q hP_q k
      have hqP4 : ∀ k, (qExpansion 1 P3_4).coeff k = (cP3_4 k : ℂ) := fun k => by
        rw [show P3_4 = P3_2 * P3_2 from rfl, qExpansion_mul ha2 ha2]
        exact coeff_mul_eq_serMul hqP2 hqP2 k
      have hqP6 : ∀ k, (qExpansion 1 P3_6).coeff k = (cP3_6 k : ℂ) := fun k => by
        rw [show P3_6 = P3_4 * P3_2 from rfl, qExpansion_mul ha4 ha2]
        exact coeff_mul_eq_serMul hqP4 hqP2 k
      have hqS : ∀ k, (qExpansion 1 S1).coeff k = (cS k : ℂ) := fun k => by
        rw [show S1 = Δ1 + (729 : ℂ) • Δ3 from rfl, qExpansion_add hΔ1_an ha729,
          qExpansion_smul hΔ3_an, map_add, PowerSeries.coeff_smul, smul_eq_mul, hΔ1_q k, hΔ3_q k]
        simp [cS]
      have hqD13 : ∀ k, (qExpansion 1 D13).coeff k = (cD13 k : ℂ) := fun k => by
        rw [show D13 = Δ1 * Δ3 from rfl, qExpansion_mul hΔ1_an hΔ3_an]
        exact coeff_mul_eq_serMul hΔ1_q hΔ3_q k
      have hqA : ∀ k, (qExpansion 1 A).coeff k = (cA k : ℂ) := fun k => by
        rw [hA_eq, qExpansion_sub ha6 ha108, qExpansion_smul haS, map_sub, PowerSeries.coeff_smul,
          smul_eq_mul, hqP6 k, hqS k]
        simp [cA]
      have hqB : ∀ k, (qExpansion 1 B).coeff k = (cB k : ℂ) := fun k => by
        rw [hB_eq, qExpansion_add haS2 ha2916, qExpansion_mul haS haS, qExpansion_smul haD13,
          map_add, PowerSeries.coeff_smul, smul_eq_mul, coeff_mul_eq_serMul hqS hqS k, hqD13 k]
        simp [cB]
      intro n
      rw [hFeq, qExpansion_sub haL haR, qExpansion_mul haA2 haD13, qExpansion_mul haA haA,
        qExpansion_mul haB haB, map_sub,
        coeff_mul_eq_serMul (coeff_mul_eq_serMul hqA hqA) hqD13 n,
        coeff_mul_eq_serMul hqB hqB n]
      simp [cF]
    have hrat_all : ∀ k < 17, cF k = (l3BArr[k]! : ℚ) := by
      have hd1 : ∀ k < 17, cDelta k = (d1Arr[k]! : ℚ) := fun k hk => cDelta_eq_d1Arr hk
      have hd3 : ∀ k < 17, serScale 3 cDelta k = (d3Arr[k]! : ℚ) := fun k hk => by
        unfold serScale d3Arr
        rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
        split_ifs
        · exact hd1 (k / 3) (by omega)
        · simp
      have hp3 : ∀ k < 17, cP3 k = (p3Arr[k]! : ℚ) := fun k hk => by
        unfold cP3 p3Arr
        rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
      have hp3_2 : ∀ k < 17, cP3_2 k = (p3_2Arr[k]! : ℚ) := fun k hk =>
        serMul_eq_arrConvZ_q (by decide) hp3 hp3 hk
      have hp3_4 : ∀ k < 17, cP3_4 k = (p3_4Arr[k]! : ℚ) := fun k hk =>
        serMul_eq_arrConvZ_q (by decide) hp3_2 hp3_2 hk
      have hp3_6 : ∀ k < 17, cP3_6 k = (p3_6Arr[k]! : ℚ) := fun k hk =>
        serMul_eq_arrConvZ_q (by decide) hp3_4 hp3_2 hk
      have hs3 : ∀ k < 17, cS k = (s3Arr[k]! : ℚ) := fun k hk => by
        unfold s3Arr
        rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
        simp [cS, hd1 k hk, hd3 k hk]
      have ha3 : ∀ k < 17, cA k = (a3Arr[k]! : ℚ) := fun k hk => by
        unfold a3Arr
        rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
        simp [cA, hp3_6 k hk, hs3 k hk]
      have hd13 : ∀ k < 17, cD13 k = (d13Arr[k]! : ℚ) := fun k hk =>
        serMul_eq_arrConvZ_q (by decide) hd1 hd3 hk
      have hb3 : ∀ k < 17, cB k = (b3Arr[k]! : ℚ) := fun k hk => by
        unfold b3Arr
        rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
        simp [cB, serMul_eq_arrConvZ_q (by decide) hs3 hs3 hk, hd13 k hk]
      have ha3_2 : ∀ k < 17, serMul cA cA k = ((arrConvZ a3Arr a3Arr)[k]! : ℚ) := fun k hk =>
        serMul_eq_arrConvZ_q (by decide) ha3 ha3 hk
      intro k hk
      unfold l3BArr
      rw [getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
      simp only [cF, serMul_eq_arrConvZ_q (by decide) ha3_2 hd13 hk,
        serMul_eq_arrConvZ_q (by decide) hb3 hb3 hk, Int.cast_sub]
    intro m hm
    rw [hq_F m, hrat_all m (by omega), l3BArr_zero ⟨m, by omega⟩]
    simp
  have hz := congrFun hF_zero z
  simp only [F, A, B, P3, Δ1, Δ3, Pi.zero_apply] at hz
  linear_combination hz

end

end OMA258206


/-! === Sec3_CMAlgebraicity.lean === -/

namespace OMA258206

open Complex Real Set Filter Function ModularForm ModularFormClass MatrixGroups
  EisensteinSeries ModularGroup Polynomial
open UpperHalfPlane hiding I
open scoped Topology Real MatrixGroups ModularForm ArithmeticFunction.Moebius Manifold

noncomputable section


/-! ### Part 1: Ramanujan Sum Integrality & Galois-Free Rationality -/

def zetaN (n : ℕ) : ℂ := cexp (2 * π * I / n)

lemma zetaN_pow_n {n : ℕ} (hn : n ≠ 0) : zetaN n ^ n = 1 := by
  unfold zetaN
  rw [← Complex.exp_nat_mul]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : (n : ℂ) * (2 * π * I / (n : ℂ)) = 2 * π * I := by field_simp [hn']
  rw [harg, Complex.exp_two_pi_mul_I]

lemma zetaN_pow_mod {n : ℕ} (hn : n ≠ 0) (k : ℕ) : zetaN n ^ (k % n) = zetaN n ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, zetaN_pow_n hn, one_pow, one_mul]

lemma sum_geom_eq_int_of_pow_eq_one {m : ℕ} {w : ℂ} (hw : w ^ m = 1) :
    ∃ z : ℤ, ∑ j ∈ Finset.range m, w ^ j = (z : ℂ) := by
  by_cases h1 : w = 1
  · refine ⟨(m : ℤ), ?_⟩
    simp [h1]
  · refine ⟨0, ?_⟩
    have hmul : (w - 1) * ∑ j ∈ Finset.range m, w ^ j = w ^ m - 1 := by
      rw [mul_comm]
      exact geom_sum_mul w m
    rw [hw, sub_self] at hmul
    have hne : w - 1 ≠ 0 := sub_ne_zero.mpr h1
    simpa using (mul_eq_zero.mp hmul).resolve_left hne

lemma sum_moebius_divisors_eq_ite {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, (μ d : ℂ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => (f m : ℂ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  have hlhs : ((∑ x ∈ m.divisorsAntidiagonal, μ x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 : ℤ) : ℂ) =
      ∑ d ∈ m.divisors, (μ d : ℂ) := by
    push_cast
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y => (μ x : ℂ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) y : ℂ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hne : m / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne', Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)⟩
    simp [ArithmeticFunction.zeta_apply, hne]
  rw [← hlhs, h]
  split_ifs <;> simp

lemma ramanujan_sum_isInt {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ z : ℤ, ∑ u ∈ (Finset.range n).filter (fun u => Nat.Coprime u n), zetaN n ^ (u * k) = (z : ℂ) := by
  have hstep1 : ∑ u ∈ (Finset.range n).filter (fun u => Nat.Coprime u n), zetaN n ^ (u * k) =
      ∑ u ∈ Finset.range n, (∑ d ∈ n.divisors, if d ∣ u then (μ d : ℂ) else 0) * zetaN n ^ (u * k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hgpos : 0 < Nat.gcd u n := Nat.gcd_pos_of_pos_right u hn
    have hdiv : ∑ d ∈ n.divisors, (if d ∣ u then (μ d : ℂ) else 0) =
        ∑ d ∈ (Nat.gcd u n).divisors, (μ d : ℂ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdn, _⟩, hdu⟩; exact ⟨⟨hdu, hdn⟩, hgpos.ne'⟩
      · rintro ⟨⟨hdu, hdn⟩, _⟩; exact ⟨⟨hdn, hn.ne'⟩, hdu⟩
    rw [hdiv, sum_moebius_divisors_eq_ite hgpos]
    change (if Nat.gcd u n = 1 then zetaN n ^ (u * k) else 0) =
      (if Nat.gcd u n = 1 then (1 : ℂ) else 0) * zetaN n ^ (u * k)
    split_ifs <;> simp
  rw [hstep1]
  have hswap : ∑ u ∈ Finset.range n, (∑ d ∈ n.divisors, if d ∣ u then (μ d : ℂ) else 0) * zetaN n ^ (u * k) =
      ∑ d ∈ n.divisors, (μ d : ℂ) * ∑ u ∈ (Finset.range n).filter (fun u => d ∣ u), zetaN n ^ (u * k) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  rw [hswap]
  have hinner : ∀ d ∈ n.divisors,
      ∃ z : ℤ, ∑ u ∈ (Finset.range n).filter (fun u => d ∣ u), zetaN n ^ (u * k) = (z : ℂ) := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hbij : ∑ u ∈ (Finset.range n).filter (fun u => d ∣ u), zetaN n ^ (u * k) =
        ∑ j ∈ Finset.range (n / d), (zetaN n ^ (d * k)) ^ j := by
      refine (Finset.sum_bij (fun (j : ℕ) _ => d * j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d j⟩
        have hlt := Finset.mem_range.mp hj
        calc d * j < d * (n / d) := Nat.mul_lt_mul_of_pos_left hlt hd_pos
          _ = n := Nat.mul_div_cancel' hd_dvd
      · intro j₁ _ j₂ _ h; exact Nat.eq_of_mul_eq_mul_left hd_pos h
      · intro u hu
        rw [Finset.mem_filter, Finset.mem_range] at hu
        rcases hu.2 with ⟨j, rfl⟩
        refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        exact (Nat.lt_div_iff_mul_lt' hd_dvd j).mpr (by simpa [mul_comm] using hu.1)
      · intro j _
        rw [← pow_mul]
        congr 1; ring
    rw [hbij]
    refine sum_geom_eq_int_of_pow_eq_one ?_
    rw [← pow_mul]
    have hmul : d * k * (n / d) = n * k := by
      calc d * k * (n / d) = (d * (n / d)) * k := by ring
        _ = n * k := by rw [Nat.mul_div_cancel' hd_dvd]
    rw [hmul, pow_mul, zetaN_pow_n hn.ne', one_pow]
  choose zf hzf using hinner
  refine ⟨∑ d ∈ n.divisors.attach, μ d.1 * zf d.1 d.2, ?_⟩
  push_cast
  rw [← Finset.sum_attach n.divisors]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hzf d.1 d.2]

lemma exists_rat_of_aeval_zetaN_invariant {n : ℕ} (hn : 0 < n) (p : Polynomial ℚ)
    (hinv : ∀ u ∈ (Finset.range n).filter (fun u => Nat.Coprime u n),
      Polynomial.aeval (zetaN n ^ u) p = Polynomial.aeval (zetaN n) p) :
    ∃ q : ℚ, Polynomial.aeval (zetaN n) p = (q : ℂ) := by
  set S := (Finset.range n).filter (fun u => Nat.Coprime u n)
  have hS_pos : 0 < S.card := by
    rw [Finset.card_pos]
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, by simp [S]⟩
    · refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left n⟩⟩
  have hsum_lhs : ∑ u ∈ S, Polynomial.aeval (zetaN n ^ u) p =
      (S.card : ℂ) * Polynomial.aeval (zetaN n) p := by
    rw [Finset.sum_congr rfl hinv, Finset.sum_const, nsmul_eq_mul]
  have hsum_rhs : ∃ r : ℚ, ∑ u ∈ S, Polynomial.aeval (zetaN n ^ u) p = (r : ℂ) := by
    have hexp : ∀ u ∈ S, Polynomial.aeval (zetaN n ^ u) p =
        ∑ j ∈ p.support, (p.coeff j : ℂ) * zetaN n ^ (u * j) := by
      intro u _
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [← pow_mul, mul_comm]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hterm : ∀ j ∈ p.support, ∃ r : ℚ,
        ∑ u ∈ S, (p.coeff j : ℂ) * zetaN n ^ (u * j) = (r : ℂ) := by
      intro j _
      rw [← Finset.mul_sum]
      rcases ramanujan_sum_isInt hn j with ⟨z, hz⟩
      refine ⟨p.coeff j * (z : ℚ), ?_⟩
      rw [hz]; push_cast; rfl
    choose rf hrf using hterm
    refine ⟨∑ j ∈ p.support.attach, rf j.1 j.2, ?_⟩
    push_cast
    rw [← Finset.sum_attach p.support]
    exact Finset.sum_congr rfl fun j _ => hrf j.1 j.2
  rcases hsum_rhs with ⟨r, hr⟩
  refine ⟨r / (S.card : ℚ), ?_⟩
  have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  rw [hsum_lhs] at hr
  push_cast
  exact (eq_div_iff hcard_ne).mpr (by rw [mul_comm]; exact hr)

/-! ### Part 2: Upper-Triangular HNF Matrices `HNF n` & Right `SL₂(ℤ)` Action -/

structure HNF (n : ℕ) where
  a : ℕ
  d : ℕ
  b : ℕ
  ha : 0 < a
  hd : 0 < d
  had : a * d = n
  hb : b < d
  deriving DecidableEq

lemma HNF.a_le {n : ℕ} (r : HNF n) : r.a ≤ n := by
  calc r.a = r.a * 1 := (mul_one _).symm
    _ ≤ r.a * r.d := Nat.mul_le_mul_left _ r.hd
    _ = n := r.had

lemma HNF.d_le {n : ℕ} (r : HNF n) : r.d ≤ n := by
  calc r.d = 1 * r.d := (one_mul _).symm
    _ ≤ r.a * r.d := Nat.mul_le_mul_right _ r.ha
    _ = n := r.had

lemma HNF.b_le {n : ℕ} (r : HNF n) : r.b ≤ n := le_trans r.hb.le r.d_le

instance HNF.instFintype (n : ℕ) : Fintype (HNF n) :=
  Fintype.ofInjective
    (fun r : HNF n => ((⟨r.a, Nat.lt_succ_of_le r.a_le⟩,
      ⟨r.d, Nat.lt_succ_of_le r.d_le⟩,
      ⟨r.b, Nat.lt_succ_of_le r.b_le⟩) : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)))
    (fun r₁ r₂ h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      cases r₁; cases r₂; simp_all)

def HNF.mat {n : ℕ} (r : HNF n) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(r.a : ℤ), (r.b : ℤ); 0, (r.d : ℤ)]

lemma HNF.mat_det {n : ℕ} (r : HNF n) : r.mat.det = (n : ℤ) := by
  simp [HNF.mat, Matrix.det_fin_two, ← Nat.cast_mul, r.had]

def HNF.act {n : ℕ} (r : HNF n) (z : ℍ) : ℍ :=
  ⟨((r.a : ℂ) * z + (r.b : ℂ)) / (r.d : ℂ), by
    have hd : (0 : ℝ) < r.d := Nat.cast_pos.mpr r.hd
    have ha : (0 : ℝ) < r.a := Nat.cast_pos.mpr r.ha
    rw [show (r.d : ℂ) = ((r.d : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    simp only [add_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero]
    exact div_pos (mul_pos ha z.2) hd⟩

@[simp]
lemma HNF.act_coe {n : ℕ} (r : HNF n) (z : ℍ) :
    ((r.act z : ℍ) : ℂ) = ((r.a : ℂ) * z + (r.b : ℂ)) / (r.d : ℂ) := rfl

lemma HNF.act_im {n : ℕ} (r : HNF n) (z : ℍ) :
    (r.act z).im = (r.a : ℝ) * z.im / (r.d : ℝ) := by
  change (((r.a : ℂ) * z + (r.b : ℂ)) / (r.d : ℂ)).im = _
  rw [show (r.d : ℂ) = ((r.d : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
  simp

lemma HNF.exists_unique_left_SL2 {n : ℕ} (hn : 0 < n) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : A.det = (n : ℤ)) :
    ∃ (r : HNF n) (h : SL(2, ℤ)), (h : Matrix (Fin 2) (Fin 2) ℤ) * r.mat = A := by
  set p := A 0 0
  set q := A 0 1
  set c := A 1 0
  set e := A 1 1
  have hdet' : p * e - q * c = (n : ℤ) := by simpa [Matrix.det_fin_two, p, q, c, e] using hdet
  set g := Int.gcd p c
  have hg_pos : 0 < g := by
    by_contra hg0
    have h0 : g = 0 := by omega
    have hp0 : p = 0 := (Int.gcd_eq_zero_iff.mp h0).1
    have hc0 : c = 0 := (Int.gcd_eq_zero_iff.mp h0).2
    rw [hp0, hc0] at hdet'
    omega
  have hgp : (g : ℤ) ∣ p := Int.gcd_dvd_left p c
  have hgc : (g : ℤ) ∣ c := Int.gcd_dvd_right p c
  rcases hgp with ⟨p', hp'⟩
  rcases hgc with ⟨c', hc'⟩
  set u := Int.gcdA p c
  set v := Int.gcdB p c
  have hbez : (g : ℤ) = p * u + c * v := Int.gcd_eq_gcd_ab p c
  have hbez' : u * p' + v * c' = 1 := by
    have hmul : (g : ℤ) * (u * p' + v * c') = (g : ℤ) * 1 := by
      calc (g : ℤ) * (u * p' + v * c') = ((g : ℤ) * p') * u + ((g : ℤ) * c') * v := by ring
        _ = p * u + c * v := by rw [← hp', ← hc']
        _ = (g : ℤ) * 1 := by linarith
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne') hmul
  -- `h₁ = !![u, v; -c', p']` has `det h₁ = 1`, and `h₁ * A = !![g, b₀; 0, d_int]`
  set b0 : ℤ := u * q + v * e
  set d_int : ℤ := p' * e - c' * q
  have hgd : (g : ℤ) * d_int = (n : ℤ) := by
    calc (g : ℤ) * d_int = ((g : ℤ) * p') * e - q * ((g : ℤ) * c') := by ring
      _ = p * e - q * c := by rw [← hp', ← hc']
      _ = (n : ℤ) := hdet'
  have hd_pos : 0 < d_int := by nlinarith
  set d : ℕ := d_int.toNat
  have hd_cast : (d : ℤ) = d_int := Int.toNat_of_nonneg hd_pos.le
  have hd_nat_pos : 0 < d := by omega
  have hgd_nat : g * d = n := by exact_mod_cast (hd_cast ▸ hgd)
  set k : ℤ := b0 / (d : ℤ)
  set b_int : ℤ := b0 % (d : ℤ)
  have hb_nonneg : 0 ≤ b_int := Int.emod_nonneg b0 (by omega)
  have hb_lt : b_int < (d : ℤ) := Int.emod_lt_of_pos b0 (by omega)
  set b : ℕ := b_int.toNat
  have hb_cast : (b : ℤ) = b_int := Int.toNat_of_nonneg hb_nonneg
  have hb_nat_lt : b < d := by omega
  have hdivmod : k * (d : ℤ) + (b : ℤ) = b0 := by
    rw [hb_cast]; linarith [Int.mul_ediv_add_emod b0 (d : ℤ)]
  let r : HNF n := ⟨g, d, b, hg_pos, hd_nat_pos, hgd_nat, hb_nat_lt⟩
  -- `h₁⁻¹ = !![p', -v; c', u]`, and `h = h₁⁻¹ * T^k = !![p', p' * k - v; c', c' * k + u]`!
  let hmat : Matrix (Fin 2) (Fin 2) ℤ := !![p', p' * k - v; c', c' * k + u]
  have hhdet : hmat.det = 1 := by
    simp only [hmat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hbez']
  let h : SL(2, ℤ) := ⟨hmat, hhdet⟩
  refine ⟨r, h, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h, hmat, r, HNF.mat, Matrix.mul_apply, Fin.sum_univ_two]
  · change p' * (g : ℤ) = p; linarith [hp']
  · change p' * (b : ℤ) + (p' * k - v) * (d : ℤ) = q
    have h1 : p' * (b : ℤ) + (p' * k - v) * (d : ℤ) = p' * (k * (d : ℤ) + (b : ℤ)) - v * (d : ℤ) := by ring
    rw [h1, hdivmod, hd_cast]
    calc p' * (u * q + v * e) - v * (p' * e - c' * q)
        = (u * p' + v * c') * q := by ring
      _ = 1 * q := by rw [hbez']
      _ = q := one_mul q
  · change c' * (g : ℤ) = c; linarith [hc']
  · change c' * (b : ℤ) + (c' * k + u) * (d : ℤ) = e
    have h1 : c' * (b : ℤ) + (c' * k + u) * (d : ℤ) = c' * (k * (d : ℤ) + (b : ℤ)) + u * (d : ℤ) := by ring
    rw [h1, hdivmod, hd_cast]
    calc c' * (u * q + v * e) + u * (p' * e - c' * q)
        = (u * p' + v * c') * e := by ring
      _ = 1 * e := by rw [hbez']
      _ = e := one_mul e

lemma HNF.unique_left_SL2 {n : ℕ} {r₁ r₂ : HNF n} {h : SL(2, ℤ)}
    (heq : (h : Matrix (Fin 2) (Fin 2) ℤ) * r₁.mat = r₂.mat) : r₁ = r₂ := by
  have h10 := congrFun (congrFun heq 1) 0
  simp only [HNF.mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero] at h10
  have hc0 : (h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 :=
    (mul_eq_zero.mp h10).resolve_right (Nat.cast_ne_zero.mpr r₁.ha.ne')
  have hdet := h.2
  rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero] at hdet
  have h00 := congrFun (congrFun heq 0) 0
  simp only [HNF.mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero] at h00
  have h00_pos : 0 < (h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    nlinarith [r₁.ha, r₂.ha]
  have h00_eq_one : (h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    have hdvd : (h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ∣ 1 := ⟨_, hdet.symm⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h1 | hm1
    · exact h1
    · omega
  have h11_eq_one : (h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    rw [h00_eq_one, one_mul] at hdet; exact hdet
  have ha_eq : r₁.a = r₂.a := by
    rw [h00_eq_one, one_mul] at h00; exact_mod_cast h00
  have h11 := congrFun (congrFun heq 1) 1
  simp only [HNF.mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc0, zero_mul, zero_add] at h11
  rw [h11_eq_one, one_mul] at h11
  have hd_eq : r₁.d = r₂.d := by exact_mod_cast h11
  have h01 := congrFun (congrFun heq 0) 1
  simp only [HNF.mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  rw [h00_eq_one, one_mul] at h01
  have hb_eq : r₁.b = r₂.b := by
    have hdiff : ((r₂.b : ℤ) - (r₁.b : ℤ)) = (h : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (r₁.d : ℤ) := by
      linarith
    have hlt1 : (r₁.b : ℤ) < (r₁.d : ℤ) := Nat.cast_lt.mpr r₁.hb
    have hlt2 : (r₂.b : ℤ) < (r₁.d : ℤ) := by rw [hd_eq]; exact Nat.cast_lt.mpr r₂.hb
    have h01_zero : (h : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by nlinarith
    rw [h01_zero, zero_mul] at hdiff
    omega
  cases r₁; cases r₂; simp_all

def HNF.rightPerm {n : ℕ} (hn : 0 < n) (γ : SL(2, ℤ)) (r : HNF n) : HNF n :=
  (HNF.exists_unique_left_SL2 hn (r.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ)) (by
    rw [Matrix.det_mul, r.mat_det, γ.2, mul_one])).choose

def HNF.rightSL2 {n : ℕ} (hn : 0 < n) (γ : SL(2, ℤ)) (r : HNF n) : SL(2, ℤ) :=
  (HNF.exists_unique_left_SL2 hn (r.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ)) (by
    rw [Matrix.det_mul, r.mat_det, γ.2, mul_one])).choose_spec.choose

lemma HNF.rightSL2_mul {n : ℕ} (hn : 0 < n) (γ : SL(2, ℤ)) (r : HNF n) :
    (HNF.rightSL2 hn γ r : Matrix (Fin 2) (Fin 2) ℤ) * (HNF.rightPerm hn γ r).mat =
      r.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ) :=
  (HNF.exists_unique_left_SL2 hn (r.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ)) (by
    rw [Matrix.det_mul, r.mat_det, γ.2, mul_one])).choose_spec.choose_spec

lemma HNF.rightPerm_mul {n : ℕ} (hn : 0 < n) (γ₁ γ₂ : SL(2, ℤ)) (r : HNF n) :
    HNF.rightPerm hn γ₂ (HNF.rightPerm hn γ₁ r) = HNF.rightPerm hn (γ₁ * γ₂) r := by
  have h1 := HNF.rightSL2_mul hn γ₁ r
  have h2 := HNF.rightSL2_mul hn γ₂ (HNF.rightPerm hn γ₁ r)
  have h12 := HNF.rightSL2_mul hn (γ₁ * γ₂) r
  have hcomb : (((HNF.rightSL2 hn (γ₁ * γ₂) r)⁻¹ *
      (HNF.rightSL2 hn γ₁ r * HNF.rightSL2 hn γ₂ (HNF.rightPerm hn γ₁ r)) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *
      (HNF.rightPerm hn γ₂ (HNF.rightPerm hn γ₁ r)).mat = (HNF.rightPerm hn (γ₁ * γ₂) r).mat := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    calc (((HNF.rightSL2 hn (γ₁ * γ₂) r)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((HNF.rightSL2 hn γ₁ r : Matrix (Fin 2) (Fin 2) ℤ) *
            (HNF.rightSL2 hn γ₂ (HNF.rightPerm hn γ₁ r) : Matrix (Fin 2) (Fin 2) ℤ)) *
          (HNF.rightPerm hn γ₂ (HNF.rightPerm hn γ₁ r)).mat
        = (((HNF.rightSL2 hn (γ₁ * γ₂) r)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((HNF.rightSL2 hn γ₁ r : Matrix (Fin 2) (Fin 2) ℤ) *
            ((HNF.rightSL2 hn γ₂ (HNF.rightPerm hn γ₁ r) : Matrix (Fin 2) (Fin 2) ℤ) *
              (HNF.rightPerm hn γ₂ (HNF.rightPerm hn γ₁ r)).mat)) := by
            simp [Matrix.mul_assoc]
      _ = (((HNF.rightSL2 hn (γ₁ * γ₂) r)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (((HNF.rightSL2 hn γ₁ r : Matrix (Fin 2) (Fin 2) ℤ) * (HNF.rightPerm hn γ₁ r).mat) *
            (γ₂ : Matrix (Fin 2) (Fin 2) ℤ)) := by
            rw [h2, Matrix.mul_assoc]
      _ = (((HNF.rightSL2 hn (γ₁ * γ₂) r)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (r.mat * ((γ₁ * γ₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
            rw [h1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      _ = (((HNF.rightSL2 hn (γ₁ * γ₂) r)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((HNF.rightSL2 hn (γ₁ * γ₂) r : Matrix (Fin 2) (Fin 2) ℤ) *
            (HNF.rightPerm hn (γ₁ * γ₂) r).mat) := by rw [← h12]
      _ = (HNF.rightPerm hn (γ₁ * γ₂) r).mat := by
            rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  exact HNF.unique_left_SL2 hcomb

lemma HNF.rightPerm_one {n : ℕ} (hn : 0 < n) (r : HNF n) :
    HNF.rightPerm hn 1 r = r := by
  have h := HNF.rightSL2_mul hn 1 r
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one] at h
  exact HNF.unique_left_SL2 h

def HNF.rightEquiv {n : ℕ} (hn : 0 < n) (γ : SL(2, ℤ)) : HNF n ≃ HNF n where
  toFun := HNF.rightPerm hn γ
  invFun := HNF.rightPerm hn γ⁻¹
  left_inv r := by rw [HNF.rightPerm_mul, mul_inv_cancel, HNF.rightPerm_one]
  right_inv r := by rw [HNF.rightPerm_mul, inv_mul_cancel, HNF.rightPerm_one]

/-- Exact Möbius action and cocycle identities for `h * r'.mat = r.mat * γ`. -/
lemma HNF.act_smul_and_denom {n : ℕ} {r r' : HNF n} {h γ : SL(2, ℤ)}
    (heq : (h : Matrix (Fin 2) (Fin 2) ℤ) * r'.mat = r.mat * (γ : Matrix (Fin 2) (Fin 2) ℤ))
    (z : ℍ) :
    r.act (γ • z) = h • (r'.act z) ∧
      (r.a : ℂ) * denom (mapSLR h) (r'.act z) = (r'.a : ℂ) * denom (mapSLR γ) z := by
  have h00 := congrFun (congrFun heq 0) 0
  have h01 := congrFun (congrFun heq 0) 1
  have h10 := congrFun (congrFun heq 1) 0
  have h11 := congrFun (congrFun heq 1) 1
  simp only [HNF.mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, mul_zero,
    add_zero, zero_add] at h00 h01 h10 h11
  have hd'_ne : (r'.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r'.hd.ne'
  have hd_ne : (r.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.hd.ne'
  have hdenγ_ne : denom (mapSLR γ) z ≠ 0 := UpperHalfPlane.denom_ne_zero (mapSLR γ) z
  have hdenh_ne : denom (mapSLR h) (r'.act z) ≠ 0 := UpperHalfPlane.denom_ne_zero (mapSLR h) (r'.act z)
  have hc00 : ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * r'.a =
      r.a * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) + r.b * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) := by
    exact_mod_cast h00
  have hc01 : ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * r'.b + ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ) * r'.d =
      r.a * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ) + r.b * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) := by
    exact_mod_cast h01
  have hc10 : ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * r'.a =
      r.d * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) := by
    exact_mod_cast h10
  have hc11 : ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * r'.b + ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) * r'.d =
      r.d * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) := by
    exact_mod_cast h11
  have hden_rel' : ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * ((r'.a : ℂ) * z + r'.b) +
      ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) * r'.d =
      (r.d : ℂ) * (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * z +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by
    calc ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * ((r'.a : ℂ) * z + r'.b) +
          ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) * r'.d
        = (((h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (r'.a : ℂ)) * z +
          (((h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (r'.b : ℂ) +
            ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) * (r'.d : ℂ)) := by ring
      _ = ((r.d : ℂ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)) * z +
          ((r.d : ℂ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by rw [hc10, hc11]
      _ = (r.d : ℂ) * (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * z +
            ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by ring
  have hden_rel : (r'.d : ℂ) * denom (mapSLR h) (r'.act z) = (r.d : ℂ) * denom (mapSLR γ) z := by
    rw [denom_SL_eq, denom_SL_eq, HNF.act_coe]
    field_simp [hd'_ne]
    linear_combination hden_rel'
  have hcoc : (r.a : ℂ) * denom (mapSLR h) (r'.act z) = (r'.a : ℂ) * denom (mapSLR γ) z := by
    have had : (r.a : ℂ) * (r.d : ℂ) = (r'.a : ℂ) * (r'.d : ℂ) := by
      exact_mod_cast r.had.trans r'.had.symm
    apply mul_left_cancel₀ hd'_ne
    calc (r'.d : ℂ) * ((r.a : ℂ) * denom (mapSLR h) (r'.act z))
        = (r.a : ℂ) * ((r'.d : ℂ) * denom (mapSLR h) (r'.act z)) := by ring
      _ = (r.a : ℂ) * ((r.d : ℂ) * denom (mapSLR γ) z) := by rw [hden_rel]
      _ = ((r.a : ℂ) * (r.d : ℂ)) * denom (mapSLR γ) z := by ring
      _ = ((r'.a : ℂ) * (r'.d : ℂ)) * denom (mapSLR γ) z := by rw [had]
      _ = (r'.d : ℂ) * ((r'.a : ℂ) * denom (mapSLR γ) z) := by ring
  refine ⟨?_, hcoc⟩
  ext
  rw [HNF.act_coe, UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply, HNF.act_coe]
  simp only [eq_intCast, Complex.ofReal_intCast]
  have hdenγ_ne' : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * z +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) ≠ 0 := by
    rw [← denom_SL_eq]; exact hdenγ_ne
  have hdenh_ne' : ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (((r'.a : ℂ) * z + r'.b) / r'.d) +
      ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) ≠ 0 := by
    rw [← HNF.act_coe, ← denom_SL_eq]; exact hdenh_ne
  have hnum_rel' : ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * ((r'.a : ℂ) * z + r'.b) +
      ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ) * r'.d =
      (r.a : ℂ) * (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * z +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)) +
      (r.b : ℂ) * (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * z +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by
    calc ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * ((r'.a : ℂ) * z + r'.b) +
          ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ) * r'.d
        = (((h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * r'.a) * z +
          (((h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * r'.b +
            ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ) * r'.d) := by ring
      _ = (r.a * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) +
            r.b * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)) * z +
          (r.a * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ) +
            r.b * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by rw [hc00, hc01]
      _ = _ := by ring
  have hnum_div : ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * (((r'.a : ℂ) * z + r'.b) / r'.d) +
      ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ) =
      (((h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * ((r'.a : ℂ) * z + r'.b) +
        ((h : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ) * r'.d) / r'.d := by field_simp [hd'_ne]
  have hden_div : ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (((r'.a : ℂ) * z + r'.b) / r'.d) +
      ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) =
      (((h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * ((r'.a : ℂ) * z + r'.b) +
        ((h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) * r'.d) / r'.d := by field_simp [hd'_ne]
  have hdenγ_ne'' : (z : ℂ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) ≠ 0 := by
    rwa [mul_comm]
  rw [hnum_div, hden_div, hnum_rel', hden_rel']
  field_simp [hd_ne, hd'_ne, hdenγ_ne', hdenγ_ne'']

/-! ### Part 3: Symmetric Modular Forms for Weight-12 `F` & `q`-Expansion Rationality -/

lemma HNF.act_mdiff {n : ℕ} (r : HNF n) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (fun z => f (r.act z)) := by
  have hf' : DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet := UpperHalfPlane.mdifferentiable_iff.mp hf
  rw [UpperHalfPlane.mdifferentiable_iff]
  have heq : Set.EqOn ((fun z => f (r.act z)) ∘ ofComplex)
      (fun w => (f ∘ ofComplex) (((r.a : ℂ) * w + r.b) / r.d)) upperHalfPlaneSet := by
    intro w hw
    have hw' : 0 < (((r.a : ℂ) * w + r.b) / r.d).im := (r.act ⟨w, hw⟩).2
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw', HNF.act]
  refine (DifferentiableOn.congr ?_ heq)
  refine hf'.comp (((differentiableOn_const _).mul differentiableOn_id |>.add
    (differentiableOn_const _)).div_const _) (fun w hw => (r.act ⟨w, hw⟩).2)

lemma HNF.act_isBoundedAtImInfty {n : ℕ} (r : HNF n) {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (fun z => f (r.act z)) := by
  have htend : Tendsto r.act atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    have hcoeff : 0 < (r.a : ℝ) / (r.d : ℝ) := div_pos (Nat.cast_pos.mpr r.ha) (Nat.cast_pos.mpr r.hd)
    have hfun : (UpperHalfPlane.im ∘ r.act) = fun z => ((r.a : ℝ) / (r.d : ℝ)) * z.im := by
      ext z; simp [Function.comp_apply, HNF.act_im, div_mul_eq_mul_div]
    rw [hfun]
    exact (Filter.Tendsto.const_mul_atTop hcoeff tendsto_comap)
  exact hf.comp_tendsto htend

lemma HNF.periodic_n {n : ℕ} (r : HNF n) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) :
    Function.Periodic ((fun z => f (r.act z)) ∘ ofComplex) (n : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hwn : 0 < (w + (n : ℂ)).im := by simp [hw]
    have hact : 0 < (((r.a : ℂ) * w + r.b) / r.d).im := (r.act ⟨w, hw⟩).2
    have hactn : 0 < (((r.a : ℂ) * (w + n) + r.b) / r.d).im := (r.act ⟨w + n, hwn⟩).2
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hwn, ofComplex_apply_of_im_pos hw,
      ofReal_natCast]
    have hshift : (((r.a : ℂ) * (w + n) + r.b) / r.d) =
        (((r.a : ℂ) * w + r.b) / r.d) + ((r.a ^ 2 : ℕ) : ℂ) := by
      have hd_ne : (r.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.hd.ne'
      have hn_eq : (n : ℂ) = (r.a : ℂ) * (r.d : ℂ) := by exact_mod_cast r.had.symm
      rw [hn_eq]; push_cast; field_simp [hd_ne]; ring
    have hstep : ∀ k : ℕ, (f ∘ ofComplex) ((((r.a : ℂ) * w + r.b) / r.d) + (k : ℂ)) =
        (f ∘ ofComplex) (((r.a : ℂ) * w + r.b) / r.d) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact (hfper _).trans ih
    have hres := hstep (r.a ^ 2)
    rw [← hshift] at hres
    simp only [Function.comp_apply] at hres
    rw [ofComplex_apply_of_im_pos hactn, ofComplex_apply_of_im_pos hact] at hres
    exact hres
  · have hwn : ¬ 0 < (w + (n : ℂ)).im := by simp [hw]
    simp [ofComplex_apply_of_im_nonpos (not_lt.mp hwn), ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

lemma qExpansion_HNF_act {n : ℕ} (hn : 0 < n) (r : HNF n) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (k : ℕ) :
    (qExpansion (n : ℝ) (fun z => f (r.act z))).coeff k =
      if r.a ^ 2 ∣ k then
        (qExpansion 1 f).coeff (k / r.a ^ 2) * zetaN n ^ (r.a * r.b * (k / r.a ^ 2))
      else 0 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hper' := HNF.periodic_n r hfper
  have hhol' := HNF.act_mdiff r hfhol
  have hbdd' := HNF.act_isBoundedAtImInfty r hfbdd
  have hsum : ∀ τ : ℍ, HasSum (fun j : ℕ =>
      (if r.a ^ 2 ∣ j then
        (qExpansion 1 f).coeff (j / r.a ^ 2) * zetaN n ^ (r.a * r.b * (j / r.a ^ 2))
      else 0) • Periodic.qParam (n : ℝ) τ ^ j) (f (r.act τ)) := by
    intro τ
    have h0 := hasSum_qExpansion one_pos hfper hfhol hfbdd (r.act τ)
    have hqpow : ∀ m : ℕ, Periodic.qParam 1 (r.act τ) ^ m =
        zetaN n ^ (r.a * r.b * m) * Periodic.qParam (n : ℝ) τ ^ (r.a ^ 2 * m) := by
      intro m
      simp only [Periodic.qParam, zetaN, ofReal_one, div_one, ofReal_natCast, HNF.act_coe,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hd_ne : (r.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.hd.ne'
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have had : (n : ℂ) = (r.a : ℂ) * (r.d : ℂ) := by exact_mod_cast r.had.symm
      rw [had]; push_cast
      have ha_ne : (r.a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.ha.ne'
      field_simp [hd_ne, ha_ne]
      ring
    have hinj : Function.Injective (fun m : ℕ => r.a ^ 2 * m) :=
      mul_right_injective₀ (pow_ne_zero 2 r.ha.ne')
    refine (hinj.hasSum_iff (f := fun j : ℕ =>
      (if r.a ^ 2 ∣ j then
        (qExpansion 1 f).coeff (j / r.a ^ 2) * zetaN n ^ (r.a * r.b * (j / r.a ^ 2))
      else 0) • Periodic.qParam (n : ℝ) τ ^ j) (by
        intro j hj
        have hndvd : ¬ r.a ^ 2 ∣ j := fun ⟨m, hm⟩ => hj ⟨m, hm.symm⟩
        simp [hndvd])).mp ?_
    refine h0.congr_fun fun m => ?_
    have ha2_pos : 0 < r.a ^ 2 := pow_pos r.ha 2
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m ha2_pos,
      smul_eq_mul, hqpow m]
    ring
  exact (qExpansion_coeff_unique_fn hnR
    (analyticAt_cuspFunction_zero hnR hper' hhol' hbdd') hsum k).symm

lemma qExpansion_n_coeff_mul {n : ℕ} (hn : 0 < n) {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (m : ℕ) :
    (qExpansion (n : ℝ) f).coeff (n * m) = (qExpansion 1 f).coeff m := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hper_n : Function.Periodic (f ∘ ofComplex) (n : ℝ) := by
    intro w
    have hstep : ∀ k : ℕ, (f ∘ ofComplex) (w + (k : ℂ)) = (f ∘ ofComplex) w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact (hfper _).trans ih
    simpa [ofReal_natCast] using hstep n
  have hsum : ∀ τ : ℍ, HasSum (fun j : ℕ =>
      (if n ∣ j then (qExpansion 1 f).coeff (j / n) else 0) • Periodic.qParam (n : ℝ) τ ^ j) (f τ) := by
    intro τ
    have h0 := hasSum_qExpansion one_pos hfper hfhol hfbdd τ
    have hqpow : ∀ k : ℕ, Periodic.qParam 1 τ ^ k = Periodic.qParam (n : ℝ) τ ^ (n * k) := fun k => by
      simp only [Periodic.qParam, ofReal_one, div_one, ofReal_natCast, ← Complex.exp_nat_mul]
      congr 1
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      push_cast; field_simp [hn_ne]
    have hinj : Function.Injective (fun k : ℕ => n * k) := mul_right_injective₀ hn.ne'
    refine (hinj.hasSum_iff (f := fun j : ℕ =>
      (if n ∣ j then (qExpansion 1 f).coeff (j / n) else 0) • Periodic.qParam (n : ℝ) τ ^ j) (by
        intro j hj
        have hndvd : ¬ n ∣ j := fun ⟨k, hk⟩ => hj ⟨k, hk.symm⟩
        simp [hndvd])).mp ?_
    refine h0.congr_fun fun k => ?_
    simp [Nat.mul_div_cancel_left k hn, hqpow k]
  have hq := (qExpansion_coeff_unique_fn hnR
    (analyticAt_cuspFunction_zero hnR hper_n hfhol hfbdd) hsum (n * m)).symm
  simpa [Nat.mul_div_cancel_left m hn] using hq

/-- Scaling `b ↦ (u * b) % d` on `HNF n` is a bijection when `Nat.Coprime u n`. -/
def HNF.mulB {n : ℕ} (u : ℕ) (r : HNF n) : HNF n where
  a := r.a
  d := r.d
  b := (u * r.b) % r.d
  ha := r.ha
  hd := r.hd
  had := r.had
  hb := Nat.mod_lt _ r.hd

lemma HNF.mulB_injective {n : ℕ} {u : ℕ} (hu : Nat.Coprime u n) :
    Function.Injective (HNF.mulB (n := n) u) := by
  intro r₁ r₂ h
  have ha : r₁.a = r₂.a := by simpa [HNF.mulB] using congrArg HNF.a h
  have hd : r₁.d = r₂.d := by simpa [HNF.mulB] using congrArg HNF.d h
  have hb_mod : (u * r₁.b) % r₁.d = (u * r₂.b) % r₁.d := by
    have := congrArg HNF.b h
    simpa [HNF.mulB, hd] using this
  have hcop_d : Nat.Coprime u r₁.d := hu.coprime_dvd_right ⟨r₁.a, by linarith [r₁.had]⟩
  have hmod_eq : r₁.b % r₁.d = r₂.b % r₁.d := by
    have hcong : u * r₁.b ≡ u * r₂.b [MOD r₁.d] := hb_mod
    exact Nat.ModEq.cancel_left_of_coprime hcop_d.symm hcong
  have hb : r₁.b = r₂.b := by
    rw [Nat.mod_eq_of_lt r₁.hb, Nat.mod_eq_of_lt (hd ▸ r₂.hb)] at hmod_eq
    exact hmod_eq
  cases r₁; cases r₂; simp_all

def HNF.mulBEquiv {n : ℕ} {u : ℕ} (hu : Nat.Coprime u n) : HNF n ≃ HNF n :=
  Equiv.ofBijective (HNF.mulB u) ((Finite.injective_iff_bijective).mp (HNF.mulB_injective hu))

/-- Master symmetric modular form construction: for ANY weight-12 Level-1 `F` with rational
`q`-expansion, `symForm F n k` is a Level-1 modular form of weight `12 * k` with rational
`q`-expansion! -/
theorem symForm_modularForm_rat_qExpansion {n : ℕ} (hn : 0 < n)
    (F : ModularForm 𝒮ℒ 12)
    (hFq : ∃ cF : ℕ → ℚ, ∀ m, (qExpansion 1 (F : ℍ → ℂ)).coeff m = (cF m : ℂ))
    (k : ℕ) :
    ∃ (Sk : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ)),
      (∀ z : ℍ, Sk z = ∑ s ∈ (Finset.univ : Finset (HNF n)).powersetCard k,
        ∏ r ∈ s, (r.a : ℂ) ^ 12 * F (r.act z)) ∧
      (∀ m : ℕ, ∃ q : ℚ, (qExpansion 1 (Sk : ℍ → ℂ)).coeff m = (q : ℂ)) := by
  rcases hFq with ⟨cF, hcF⟩
  have hF_per : Function.Periodic ((F : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL
  have hF_hol : MDiff (F : ℍ → ℂ) := F.holo'
  have hF_bdd : IsBoundedAtImInfty (F : ℍ → ℂ) :=
    ModularFormClass.bdd_at_infty F
  let hr : HNF n → ℍ → ℂ := fun r z => (r.a : ℂ) ^ 12 * F (r.act z)
  let sf : ℍ → ℂ := fun z =>
    ∑ s ∈ (Finset.univ : Finset (HNF n)).powersetCard k, ∏ r ∈ s, hr r z
  -- Step 1: `SL(2, ℤ)` transformation of `hr` and `sf`
  have hhr_slash : ∀ (γ : SL(2, ℤ)) (r : HNF n) (z : ℍ),
      hr r (γ • z) = (denom (mapSLR γ) z) ^ 12 * hr (HNF.rightPerm hn γ r) z := by
    intro γ r z
    have hrel := HNF.act_smul_and_denom (HNF.rightSL2_mul hn γ r) z
    have hF_sl := sl2_slash_eq F (HNF.rightSL2 hn γ r)
    have hF_val := congrFun hF_sl (HNF.rightPerm hn γ r |>.act z)
    rw [SL_slash_apply] at hF_val
    have hF_h : F (HNF.rightSL2 hn γ r • (HNF.rightPerm hn γ r).act z) =
        (denom (mapSLR (HNF.rightSL2 hn γ r)) ((HNF.rightPerm hn γ r).act z)) ^ 12 *
          F ((HNF.rightPerm hn γ r).act z) := by
      have hne : denom (mapSLR (HNF.rightSL2 hn γ r)) ((HNF.rightPerm hn γ r).act z) ≠ 0 :=
        UpperHalfPlane.denom_ne_zero _ _
      rw [zpow_neg, zpow_ofNat] at hF_val
      have hF_val' : F (HNF.rightSL2 hn γ r • (HNF.rightPerm hn γ r).act z) *
          ((denom (mapSLR (HNF.rightSL2 hn γ r)) ((HNF.rightPerm hn γ r).act z)) ^ 12)⁻¹ =
          F ((HNF.rightPerm hn γ r).act z) := hF_val
      calc F (HNF.rightSL2 hn γ r • (HNF.rightPerm hn γ r).act z)
          = (denom (mapSLR (HNF.rightSL2 hn γ r)) ((HNF.rightPerm hn γ r).act z)) ^ 12 *
            (F (HNF.rightSL2 hn γ r • (HNF.rightPerm hn γ r).act z) *
              ((denom (mapSLR (HNF.rightSL2 hn γ r)) ((HNF.rightPerm hn γ r).act z)) ^ 12)⁻¹) := by
            field_simp [hne]
        _ = _ := by rw [hF_val']
    simp only [hr]
    rw [hrel.1, hF_h]
    calc (r.a : ℂ) ^ 12 * ((denom (mapSLR (HNF.rightSL2 hn γ r)) ((HNF.rightPerm hn γ r).act z)) ^ 12 *
          F ((HNF.rightPerm hn γ r).act z))
        = ((r.a : ℂ) * denom (mapSLR (HNF.rightSL2 hn γ r)) ((HNF.rightPerm hn γ r).act z)) ^ 12 *
          F ((HNF.rightPerm hn γ r).act z) := by ring
      _ = (((HNF.rightPerm hn γ r).a : ℂ) * denom (mapSLR γ) z) ^ 12 *
          F ((HNF.rightPerm hn γ r).act z) := by rw [hrel.2]
      _ = (denom (mapSLR γ) z) ^ 12 * (((HNF.rightPerm hn γ r).a : ℂ) ^ 12 *
          F ((HNF.rightPerm hn γ r).act z)) := by ring
  have hsf_slash : ∀ γ : SL(2, ℤ), sf ∣[((12 * k : ℕ) : ℤ)] γ = sf := by
    intro γ
    ext z
    rw [SL_slash_apply]
    simp only [sf]
    have hden_ne : denom (mapSLR γ) z ≠ 0 := UpperHalfPlane.denom_ne_zero (mapSLR γ) z
    have hterm : ∀ s ∈ (Finset.univ : Finset (HNF n)).powersetCard k,
        (∏ r ∈ s, hr r (γ • z)) * (denom (mapSLR γ) z) ^ (-((12 * k : ℕ) : ℤ)) =
          ∏ r ∈ s.map (HNF.rightEquiv hn γ).toEmbedding, hr r z := by
      intro s hs
      have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
      rw [Finset.prod_map]
      simp_rw [hhr_slash γ]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      rw [zpow_neg, zpow_natCast, ← pow_mul]
      change ((denom (mapSLR γ) z) ^ (12 * k) * ∏ r ∈ s, hr (HNF.rightPerm hn γ r) z) *
          ((denom (mapSLR γ) z) ^ (12 * k))⁻¹ = ∏ r ∈ s, hr (HNF.rightPerm hn γ r) z
      field_simp [hden_ne]
    rw [Finset.sum_mul, Finset.sum_congr rfl hterm]
    let ePow : Finset (HNF n) ≃ Finset (HNF n) :=
      Equiv.finsetCongr (HNF.rightEquiv hn γ)
    refine Finset.sum_equiv ePow ?_ ?_
    · intro s
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, ePow,
        Equiv.finsetCongr_apply, Finset.card_map]
    · intro s _
      rfl
  -- Step 2: `MDiff` and `IsBoundedAtImInfty`
  have hhr_hol : ∀ r : HNF n, MDiff (hr r) := fun r =>
    mdifferentiable_const.mul (HNF.act_mdiff r hF_hol)
  have hhr_bdd : ∀ r : HNF n, IsBoundedAtImInfty (hr r) := fun r =>
    (HNF.act_isBoundedAtImInfty r hF_bdd).const_mul_left _
  have hsf_hol : MDiff sf := by
    have hprod_hol : ∀ (t : Finset (HNF n)), MDiff (fun z => ∏ r ∈ t, hr r z) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using (mdifferentiable_const (c := (1 : ℂ)))
      | cons r t' hr' ih' =>
        have heq : (fun z => ∏ x ∈ t'.cons r hr', hr x z) = (hr r) * (fun z => ∏ x ∈ t', hr x z) := by
          ext z; exact Finset.prod_cons hr'
        rw [heq]; exact (hhr_hol r).mul ih'
    have hsum : ∀ (S : Finset (Finset (HNF n))),
        MDiff (fun z => ∑ s ∈ S, ∏ r ∈ s, hr r z) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simpa using (mdifferentiable_const (c := (0 : ℂ)))
      | cons s S hs ih =>
        have heq : (fun z => ∑ x ∈ S.cons s hs, ∏ r ∈ x, hr r z) =
            (fun z => ∏ r ∈ s, hr r z) + (fun z => ∑ x ∈ S, ∏ r ∈ x, hr r z) := by
          ext z; exact Finset.sum_cons hs
        rw [heq]; exact (hprod_hol s).add ih
    exact hsum _
  have hsf_bdd : IsBoundedAtImInfty sf := by
    have hprod_bdd : ∀ (t : Finset (HNF n)), IsBoundedAtImInfty (fun z => ∏ r ∈ t, hr r z) := by
      intro t
      induction t using Finset.cons_induction with
      | empty =>
        exact Asymptotics.isBigO_of_le atImInfty (fun _ : ℍ => by simp)
      | cons r t' hr' ih' =>
        have heq : (fun z => ∏ x ∈ t'.cons r hr', hr x z) = fun z => hr r z * ∏ x ∈ t', hr x z := by
          ext z; exact Finset.prod_cons hr'
        rw [heq]; exact bdd_mul (hhr_bdd r) ih'
    have hsum : ∀ (S : Finset (Finset (HNF n))),
        IsBoundedAtImInfty (fun z => ∑ s ∈ S, ∏ r ∈ s, hr r z) := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        change (fun _ : ℍ => (0 : ℂ)) =O[atImInfty] (1 : ℍ → ℝ)
        exact Asymptotics.isBigO_zero (1 : ℍ → ℝ) atImInfty
      | cons s S hs ih =>
        have heq : (fun z => ∑ x ∈ S.cons s hs, ∏ r ∈ x, hr r z) =
            fun z => (∏ r ∈ s, hr r z) + ∑ x ∈ S, ∏ r ∈ x, hr r z := by
          ext z; exact Finset.sum_cons hs
        rw [heq]; exact bdd_add (hprod_bdd s) ih
    exact hsum _
  let Sk : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) :=
    mkLevelOneMF ((12 * k : ℕ) : ℤ) sf (hsf_slash S) (hsf_slash T) hsf_hol hsf_bdd
  refine ⟨Sk, fun z => rfl, ?_⟩
  -- Step 3: Rationality of `q`-expansion via `PowerSeries (Polynomial ℚ)`
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhr_per : ∀ r : HNF n, Function.Periodic (hr r ∘ ofComplex) (n : ℝ) := fun r w => by
    have hp := HNF.periodic_n r hF_per w
    simp only [Function.comp_apply, hr] at hp ⊢
    rw [hp]
  have hhr_an : ∀ r : HNF n, AnalyticAt ℂ (cuspFunction (n : ℝ) (hr r)) 0 := fun r =>
    analyticAt_cuspFunction_zero hnR (hhr_per r) (hhr_hol r) (hhr_bdd r)
  -- Evaluation ring homs `evalζ u : Polynomial ℚ →+* ℂ` sending `X ↦ zetaN n ^ u`
  let evalζ (u : ℕ) : Polynomial ℚ →+* ℂ :=
    (Polynomial.aeval (zetaN n ^ u) : Polynomial ℚ →ₐ[ℚ] ℂ).toRingHom
  -- Algebraic power series `Hr r : PowerSeries (Polynomial ℚ)`
  let Hr (r : HNF n) : PowerSeries (Polynomial ℚ) :=
    PowerSeries.mk fun j =>
      if r.a ^ 2 ∣ j then
        Polynomial.C ((r.a : ℚ) ^ 12 * cF (j / r.a ^ 2)) *
          Polynomial.X ^ ((r.a * r.b * (j / r.a ^ 2)) % n)
      else 0
  have hHr_eval1 : ∀ r : HNF n,
      PowerSeries.map (evalζ 1) (Hr r) = qExpansion (n : ℝ) (hr r) := by
    intro r
    ext j
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    have hsmul : qExpansion (n : ℝ) (hr r) =
        ((r.a : ℂ) ^ 12) • qExpansion (n : ℝ) (fun z => F (r.act z)) := by
      have hfun : hr r = ((r.a : ℂ) ^ 12) • (fun z => F (r.act z)) := rfl
      rw [hfun]
      exact qExpansion_smul
        (analyticAt_cuspFunction_zero hnR (HNF.periodic_n r hF_per)
          (HNF.act_mdiff r hF_hol) (HNF.act_isBoundedAtImInfty r hF_bdd)) _
    rw [hsmul, map_smul, smul_eq_mul, qExpansion_HNF_act hn r hF_per hF_hol hF_bdd j]
    split_ifs with hdvd
    · simp only [evalζ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, pow_one, eq_ratCast, Rat.cast_natCast, hcF,
        zetaN_pow_mod hn.ne']
      ring
    · simp
  have hHr_eval_u : ∀ (u : ℕ) (r : HNF n),
      PowerSeries.map (evalζ u) (Hr r) = PowerSeries.map (evalζ 1) (Hr (HNF.mulB u r)) := by
    intro u r
    ext j
    simp only [PowerSeries.coeff_map, Hr, PowerSeries.coeff_mk, HNF.mulB]
    split_ifs with hdvd
    · simp only [evalζ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, pow_one]
      congr 1
      rw [← pow_mul, ← zetaN_pow_mod hn.ne' (u * ((r.a * r.b * (j / r.a ^ 2)) % n)),
        ← zetaN_pow_mod hn.ne' (r.a * ((u * r.b) % r.d) * (j / r.a ^ 2) % n)]
      have hcong : u * (r.a * r.b * (j / r.a ^ 2)) % n =
          r.a * ((u * r.b) % r.d) * (j / r.a ^ 2) % n := by
        have h1 : r.a * ((u * r.b) % r.d) ≡ r.a * (u * r.b) [MOD r.a * r.d] := by
          rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
        rw [r.had] at h1
        have h2 := h1.mul_right (j / r.a ^ 2)
        have h3 : r.a * (u * r.b) * (j / r.a ^ 2) = u * (r.a * r.b * (j / r.a ^ 2)) := by ring
        rw [h3] at h2
        exact h2.symm
      have hmod1 : u * ((r.a * r.b * (j / r.a ^ 2)) % n) % n =
          u * (r.a * r.b * (j / r.a ^ 2)) % n :=
        Nat.ModEq.mul_left u (Nat.mod_modEq _ n)
      rw [hmod1, Nat.mod_mod, hcong]
    · simp
  -- Algebraic symmetric sum `Ek : PowerSeries (Polynomial ℚ)`
  let Ek : PowerSeries (Polynomial ℚ) :=
    ∑ s ∈ (Finset.univ : Finset (HNF n)).powersetCard k, ∏ r ∈ s, Hr r
  have hq_sf_eq : qExpansion (n : ℝ) sf = PowerSeries.map (evalζ 1) Ek := by
    have hprod_an : ∀ (t : Finset (HNF n)),
        AnalyticAt ℂ (cuspFunction (n : ℝ) (fun z => ∏ r ∈ t, hr r z)) 0 ∧
        qExpansion (n : ℝ) (fun z => ∏ r ∈ t, hr r z) =
          ∏ r ∈ t, qExpansion (n : ℝ) (hr r) := by
      intro t
      induction t using Finset.cons_induction with
      | empty =>
        have h1_per : Function.Periodic ((fun _ : ℍ => (1 : ℂ)) ∘ ofComplex) (n : ℝ) := fun _ => rfl
        have h1_hol : MDiff (fun _ : ℍ => (1 : ℂ)) := mdifferentiable_const
        have h1_bdd : IsBoundedAtImInfty (fun _ : ℍ => (1 : ℂ)) :=
          Asymptotics.isBigO_of_le atImInfty (fun _ => by simp)
        refine ⟨analyticAt_cuspFunction_zero hnR h1_per h1_hol h1_bdd, ?_⟩
        ext m
        have hsum1 : ∀ τ : ℍ, HasSum (fun j : ℕ =>
            ((1 : PowerSeries ℂ).coeff j) • Periodic.qParam (n : ℝ) τ ^ j) (1 : ℂ) := fun τ => by
          simpa [PowerSeries.coeff_one] using
            (hasSum_single 0 (f := fun j : ℕ => ((1 : PowerSeries ℂ).coeff j) • Periodic.qParam (n : ℝ) τ ^ j)
              fun j hj => by simp [PowerSeries.coeff_one, hj])
        have hq1 := (qExpansion_coeff_unique_fn hnR
          (analyticAt_cuspFunction_zero hnR h1_per h1_hol h1_bdd) hsum1 m).symm
        simpa using hq1
      | cons r t' hr' iht =>
        have heq : (fun z => ∏ x ∈ t'.cons r hr', hr x z) =
            (hr r) * (fun z => ∏ x ∈ t', hr x z) := by
          ext z; exact Finset.prod_cons hr'
        refine ⟨?_, ?_⟩
        · rw [heq, cuspFunction_mul (hhr_an r).continuousAt iht.1.continuousAt]
          exact (hhr_an r).mul iht.1
        · rw [heq, qExpansion_mul (hhr_an r) iht.1, iht.2, Finset.prod_cons]
    have hS_an : ∀ (S : Finset (Finset (HNF n))),
        AnalyticAt ℂ (cuspFunction (n : ℝ) (fun z => ∑ s' ∈ S, ∏ r ∈ s', hr r z)) 0 := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        have h0_per : Function.Periodic ((fun _ : ℍ => (0 : ℂ)) ∘ ofComplex) (n : ℝ) := fun _ => rfl
        have h0_hol : MDiff (fun _ : ℍ => (0 : ℂ)) := mdifferentiable_const
        have h0_bdd : IsBoundedAtImInfty (fun _ : ℍ => (0 : ℂ)) :=
          Asymptotics.isBigO_zero (1 : ℍ → ℝ) atImInfty
        simpa using analyticAt_cuspFunction_zero hnR h0_per h0_hol h0_bdd
      | cons s' S' hs' ihS =>
        have heq : (fun z => ∑ t ∈ S'.cons s' hs', ∏ r ∈ t, hr r z) =
            (fun z => ∏ r ∈ s', hr r z) + (fun z => ∑ t ∈ S', ∏ r ∈ t, hr r z) := by
          ext z; exact Finset.sum_cons hs'
        rw [heq, cuspFunction_add (hprod_an s').1.continuousAt ihS.continuousAt]
        exact (hprod_an s').1.add ihS
    have hsum_q : ∀ (S : Finset (Finset (HNF n))),
        qExpansion (n : ℝ) (fun z => ∑ s ∈ S, ∏ r ∈ s, hr r z) =
          ∑ s ∈ S, ∏ r ∈ s, qExpansion (n : ℝ) (hr r) := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        change qExpansion (n : ℝ) (0 : ℍ → ℂ) = 0
        exact qExpansion_zero (n : ℝ)
      | cons s S hs ih =>
        have heq : (fun z => ∑ t ∈ S.cons s hs, ∏ r ∈ t, hr r z) =
            (fun z => ∏ r ∈ s, hr r z) + (fun z => ∑ t ∈ S, ∏ r ∈ t, hr r z) := by
          ext z; exact Finset.sum_cons hs
        rw [heq, qExpansion_add (hprod_an s).1 (hS_an S), (hprod_an s).2, ih, Finset.sum_cons]
    rw [show sf = fun z => ∑ s ∈ (Finset.univ : Finset (HNF n)).powersetCard k, ∏ r ∈ s, hr r z from rfl,
      hsum_q, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => (hHr_eval1 r).symm
  have hEk_inv : ∀ u ∈ (Finset.range n).filter (fun u => Nat.Coprime u n),
      PowerSeries.map (evalζ u) Ek = PowerSeries.map (evalζ 1) Ek := by
    intro u hu
    have hcop : Nat.Coprime u n := (Finset.mem_filter.mp hu).2
    simp only [Ek, map_sum, map_prod]
    let ePow : Finset (HNF n) ≃ Finset (HNF n) :=
      Equiv.finsetCongr (HNF.mulBEquiv hcop)
    refine Finset.sum_equiv ePow ?_ ?_
    · intro s
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, ePow,
        Equiv.finsetCongr_apply, Finset.card_map]
    · intro s _
      change ∏ r ∈ s, PowerSeries.map (evalζ u) (Hr r) =
        ∏ r ∈ s.map (HNF.mulBEquiv hcop).toEmbedding, PowerSeries.map (evalζ 1) (Hr r)
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun r _ => hHr_eval_u u r
  -- Conclude every `1`-periodic `q`-expansion coefficient of `Sk` is rational!
  intro m
  have hSk_per : Function.Periodic ((Sk : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex Sk one_mem_strictPeriods_SL
  rw [← qExpansion_n_coeff_mul hn hSk_per hsf_hol hsf_bdd m]
  change ∃ q : ℚ, (qExpansion (n : ℝ) sf).coeff (n * m) = (q : ℂ)
  rw [hq_sf_eq, PowerSeries.coeff_map]
  have hinv_p : ∀ u ∈ (Finset.range n).filter (fun u => Nat.Coprime u n),
      Polynomial.aeval (zetaN n ^ u) (Ek.coeff (n * m)) =
        Polynomial.aeval (zetaN n) (Ek.coeff (n * m)) := by
    intro u hu
    have h := congrArg (fun ps : PowerSeries ℂ => ps.coeff (n * m)) (hEk_inv u hu)
    simpa [PowerSeries.coeff_map, evalζ] using h
  simpa [evalζ] using exists_rat_of_aeval_zetaN_invariant hn (Ek.coeff (n * m)) hinv_p

/-! ### Part 4: Level-1 `ℚ[j]` Polynomial Theorem & Monic Algebraicity -/

lemma levelOne_eq_zero_of_qExpansion_zero {k : ℕ} (f : ModularForm 𝒮ℒ k)
    (h : ∀ m ≤ k / 12, (qExpansion 1 (f : ℍ → ℂ)).coeff m = 0) : f = 0 := by
  apply ModularForm.sturm_bound_levelOne_nat (k := k)
  rw [lt_iff_not_ge]
  intro hle
  have hne_top : (qExpansion 1 (f : ℍ → ℂ)).order ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  set r := (qExpansion 1 (f : ℍ → ℂ)).order.toNat
  have hr_eq : (r : ℕ∞) = (qExpansion 1 (f : ℍ → ℂ)).order := ENat.natCast_toNat hne_top
  have hr_le : r ≤ k / 12 := by exact_mod_cast (hr_eq ▸ hle)
  have hcoeff_ne := PowerSeries.coeff_order (PowerSeries.order_eq_top.not.mp hne_top)
  rw [← hr_eq] at hcoeff_ne
  exact hcoeff_ne (h r hr_le)

lemma qExpansion_pow_rat_and_lead {f : ℍ → ℂ} {c : ℕ → ℚ}
    (hfan : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hfq : ∀ n, (qExpansion 1 f).coeff n = (c n : ℂ))
    (k : ℕ) :
    ∃ ck : ℕ → ℚ, ∀ n, (qExpansion 1 (f ^ k)).coeff n = (ck n : ℂ) := by
  induction k with
  | zero =>
    refine ⟨fun n => if n = 0 then 1 else 0, fun n => ?_⟩
    have h1_per : Function.Periodic ((fun _ : ℍ => (1 : ℂ)) ∘ ofComplex) 1 := fun _ => rfl
    have h1_hol : MDiff (fun _ : ℍ => (1 : ℂ)) := mdifferentiable_const
    have h1_bdd : IsBoundedAtImInfty (fun _ : ℍ => (1 : ℂ)) :=
      Asymptotics.isBigO_of_le atImInfty (fun _ => by simp)
    have hsum1 : ∀ τ : ℍ, HasSum (fun j : ℕ =>
        ((1 : PowerSeries ℂ).coeff j) • Periodic.qParam 1 τ ^ j) (1 : ℂ) := fun τ => by
      simpa [PowerSeries.coeff_one] using
        (hasSum_single 0 (f := fun j : ℕ => ((1 : PowerSeries ℂ).coeff j) • Periodic.qParam 1 τ ^ j)
          fun j hj => by simp [PowerSeries.coeff_one, hj])
    have hq1 := (qExpansion_coeff_unique_fn one_pos
      (analyticAt_cuspFunction_zero one_pos h1_per h1_hol h1_bdd) hsum1 n).symm
    change (qExpansion 1 (fun _ : ℍ => (1 : ℂ))).coeff n = _
    rw [hq1, PowerSeries.coeff_one]
    by_cases hn0 : n = 0 <;> simp [hn0]
  | succ k ih =>
    rcases ih with ⟨ck, hck⟩
    have hpow_an : AnalyticAt ℂ (cuspFunction 1 (f ^ k)) 0 := by
      clear hck
      induction k with
      | zero =>
        have h1_per : Function.Periodic ((fun _ : ℍ => (1 : ℂ)) ∘ ofComplex) 1 := fun _ => rfl
        have h1_hol : MDiff (fun _ : ℍ => (1 : ℂ)) := mdifferentiable_const
        have h1_bdd : IsBoundedAtImInfty (fun _ : ℍ => (1 : ℂ)) :=
          Asymptotics.isBigO_of_le atImInfty (fun _ => by simp)
        exact analyticAt_cuspFunction_zero one_pos h1_per h1_hol h1_bdd
      | succ k ih' =>
        rw [pow_succ, cuspFunction_mul ih'.continuousAt hfan.continuousAt]
        exact ih'.mul hfan
    refine ⟨serMul ck c, fun n => ?_⟩
    rw [pow_succ, qExpansion_mul hpow_an hfan]
    exact coeff_mul_eq_serMul hck hfq n

lemma qExpansion_pow_eq_pow {f : ℍ → ℂ} (hfan : AnalyticAt ℂ (cuspFunction 1 f) 0) (k : ℕ) :
    AnalyticAt ℂ (cuspFunction 1 (f ^ k)) 0 ∧
      qExpansion 1 (f ^ k) = (qExpansion 1 f) ^ k := by
  induction k with
  | zero =>
    have h1_per : Function.Periodic ((fun _ : ℍ => (1 : ℂ)) ∘ ofComplex) 1 := fun _ => rfl
    have h1_hol : MDiff (fun _ : ℍ => (1 : ℂ)) := mdifferentiable_const
    have h1_bdd : IsBoundedAtImInfty (fun _ : ℍ => (1 : ℂ)) :=
      Asymptotics.isBigO_of_le atImInfty (fun _ => by simp)
    refine ⟨analyticAt_cuspFunction_zero one_pos h1_per h1_hol h1_bdd, ?_⟩
    ext n
    have hsum1 : ∀ τ : ℍ, HasSum (fun j : ℕ =>
        ((1 : PowerSeries ℂ).coeff j) • Periodic.qParam 1 τ ^ j) (1 : ℂ) := fun τ => by
      simpa [PowerSeries.coeff_one] using
        (hasSum_single 0 (f := fun j : ℕ => ((1 : PowerSeries ℂ).coeff j) • Periodic.qParam 1 τ ^ j)
          fun j hj => by simp [PowerSeries.coeff_one, hj])
    have hq1 := (qExpansion_coeff_unique_fn one_pos
      (analyticAt_cuspFunction_zero one_pos h1_per h1_hol h1_bdd) hsum1 n).symm
    change (qExpansion 1 (fun _ : ℍ => (1 : ℂ))).coeff n = ((1 : PowerSeries ℂ).coeff n)
    exact hq1
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [pow_succ, cuspFunction_mul ih.1.continuousAt hfan.continuousAt]
      exact ih.1.mul hfan
    · rw [pow_succ, qExpansion_mul ih.1 hfan, ih.2, pow_succ]

lemma powerSeries_coeff_pow_zero_lead {p : PowerSeries ℂ} (hp0 : p.coeff 0 = 0)
    (hp1 : p.coeff 1 = 1) (j : ℕ) :
    (∀ t < j, (p ^ j).coeff t = 0) ∧ (p ^ j).coeff j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    constructor
    · intro t ht
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (p ^ j).coeff a * p.coeff b)]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hilt : i < t + 1 := Finset.mem_range.mp hi
      by_cases hsub : t - i = 0
      · rw [hsub, hp0, mul_zero]
      · rw [ih.1 i (by omega), zero_mul]
    · rw [pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (p ^ j).coeff a * p.coeff b)]
      rw [Finset.sum_eq_single j]
      · rw [ih.2, show j + 1 - j = 1 by omega, hp1, mul_one]
      · intro i hi hne
        have hilt : i < j + 2 := Finset.mem_range.mp hi
        by_cases hsub : j + 1 - i = 0
        · rw [hsub, hp0, mul_zero]
        · rw [ih.1 i (by omega), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim

lemma powerSeries_coeff_mul_shift {p q : PowerSeries ℂ} {j : ℕ}
    (hp0 : p.coeff 0 = 1) (hq_lt : ∀ t < j, q.coeff t = 0) (hq_j : q.coeff j = 1) :
    (∀ t < j, (p * q).coeff t = 0) ∧ (p * q).coeff j = 1 := by
  constructor
  · intro t ht
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hilt : i < t + 1 := Finset.mem_range.mp hi
    rw [hq_lt (t - i) (by omega), mul_zero]
  · rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b),
      Finset.sum_eq_single 0]
    · rw [hp0, Nat.sub_zero, hq_j, mul_one]
    · intro i hi hne
      have hilt : i < j + 1 := Finset.mem_range.mp hi
      rw [hq_lt (j - i) (by omega), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.succ_pos j))).elim

/-- Build the basis modular form `B m j = E₄^(3*(m-j)) * Δ^j ∈ ModularForm 𝒮ℒ (12*m)`. -/
def basisFormOfLe {m j : ℕ} (hj : j ≤ m) : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) :=
  let f : ℍ → ℂ := fun z =>
    (ModularForm.E₄ z) ^ (3 * (m - j)) * (ModularForm.discriminant z) ^ j
  have hE4_sl : ∀ γ : SL(2, ℤ), (ModularForm.E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ = ModularForm.E₄ :=
    fun γ => sl2_slash_eq ModularForm.E₄ γ
  have hΔ_sl : ∀ γ : SL(2, ℤ), (ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] γ = ModularForm.discriminant :=
    fun γ => sl2_slash_eq CuspForm.discriminant γ
  have hsl : ∀ γ : SL(2, ℤ), f ∣[((12 * m : ℕ) : ℤ)] γ = f := by
    intro γ
    ext z
    rw [SL_slash_apply]
    have hE4_z := congrFun (hE4_sl γ) z
    have hΔ_z := congrFun (hΔ_sl γ) z
    rw [SL_slash_apply] at hE4_z hΔ_z
    have hden_ne : denom (mapSLR γ) z ≠ 0 := UpperHalfPlane.denom_ne_zero (mapSLR γ) z
    have hE4_g : ModularForm.E₄ (γ • z) = (denom (mapSLR γ) z) ^ 4 * ModularForm.E₄ z := by
      rw [zpow_neg, zpow_ofNat] at hE4_z
      have hE4_z' : ModularForm.E₄ (γ • z) * ((denom (mapSLR γ) z) ^ 4)⁻¹ = ModularForm.E₄ z := hE4_z
      calc ModularForm.E₄ (γ • z)
          = (denom (mapSLR γ) z) ^ 4 * (ModularForm.E₄ (γ • z) * ((denom (mapSLR γ) z) ^ 4)⁻¹) := by
            field_simp [hden_ne]
        _ = _ := by rw [hE4_z']
    have hΔ_g : ModularForm.discriminant (γ • z) = (denom (mapSLR γ) z) ^ 12 * ModularForm.discriminant z := by
      rw [zpow_neg, zpow_ofNat] at hΔ_z
      have hΔ_z' : ModularForm.discriminant (γ • z) * ((denom (mapSLR γ) z) ^ 12)⁻¹ = ModularForm.discriminant z := hΔ_z
      calc ModularForm.discriminant (γ • z)
          = (denom (mapSLR γ) z) ^ 12 * (ModularForm.discriminant (γ • z) * ((denom (mapSLR γ) z) ^ 12)⁻¹) := by
            field_simp [hden_ne]
        _ = _ := by rw [hΔ_z']
    simp only [f, hE4_g, hΔ_g, mul_pow, ← pow_mul, zpow_neg, zpow_natCast]
    have hexp : 4 * (3 * (m - j)) + 12 * j = 12 * m := by omega
    calc (denom (mapSLR γ) z ^ (4 * (3 * (m - j))) * ModularForm.E₄ z ^ (3 * (m - j))) *
          (denom (mapSLR γ) z ^ (12 * j) * ModularForm.discriminant z ^ j) * (denom (mapSLR γ) z ^ (12 * m))⁻¹
        = (denom (mapSLR γ) z ^ (4 * (3 * (m - j)) + 12 * j) * (denom (mapSLR γ) z ^ (12 * m))⁻¹) *
          (ModularForm.E₄ z ^ (3 * (m - j)) * ModularForm.discriminant z ^ j) := by
          rw [pow_add]; ring
      _ = ModularForm.E₄ z ^ (3 * (m - j)) * ModularForm.discriminant z ^ j := by
          rw [hexp, mul_inv_cancel₀ (pow_ne_zero _ hden_ne), one_mul]
  have hhol : MDiff f :=
    (mdiff_pow (ModularFormClass.holo ModularForm.E₄) _).mul
      (mdiff_pow (CuspFormClass.holo CuspForm.discriminant) _)
  have hbdd : IsBoundedAtImInfty f :=
    bdd_mul (bdd_pow (ModularFormClass.bdd_at_infty ModularForm.E₄) _)
      (bdd_pow (ModularFormClass.bdd_at_infty CuspForm.discriminant) _)
  mkLevelOneMF ((12 * m : ℕ) : ℤ) f (hsl S) (hsl T) hhol hbdd

lemma basisFormOfLe_apply {m j : ℕ} (hj : j ≤ m) (z : ℍ) :
    basisFormOfLe hj z =
      ModularForm.E₄ z ^ (3 * (m - j)) * ModularForm.discriminant z ^ j := rfl

lemma basisFormOfLe_qExpansion {m j : ℕ} (hj : j ≤ m) :
    (∀ t < j, (qExpansion 1 (basisFormOfLe hj : ℍ → ℂ)).coeff t = 0) ∧
    (qExpansion 1 (basisFormOfLe hj : ℍ → ℂ)).coeff j = 1 ∧
    (∀ n : ℕ, ∃ q : ℚ, (qExpansion 1 (basisFormOfLe hj : ℍ → ℂ)).coeff n = (q : ℂ)) := by
  have hE4_an : AnalyticAt ℂ (cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos one_mem_strictPeriods_SL
  have hΔ_an : AnalyticAt ℂ (cuspFunction 1 (ModularForm.discriminant : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hE4p := qExpansion_pow_eq_pow hE4_an (3 * (m - j))
  have hΔp := qExpansion_pow_eq_pow hΔ_an j
  have hqB : qExpansion 1 (basisFormOfLe hj : ℍ → ℂ) =
      (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)) ^ (3 * (m - j)) *
        (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)) ^ j := by
    have hfun : (basisFormOfLe hj : ℍ → ℂ) =
        ((ModularForm.E₄ : ℍ → ℂ) ^ (3 * (m - j))) *
          ((ModularForm.discriminant : ℍ → ℂ) ^ j) := rfl
    rw [hfun, qExpansion_mul hE4p.1 hΔp.1, hE4p.2, hΔp.2]
  have hE4_0 : ((qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)) ^ (3 * (m - j))).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      qExpansion_E4_eq_cE4 0]
    simp [cE4, cE4z]
  have hΔ_0 : (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff 0 = 0 := by
    rw [qExpansion_Delta_eq_cDelta 0, cDelta_eq_d1Arr (by omega)]; norm_num [d1Arr]
  have hΔ_1 : (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff 1 = 1 := by
    rw [qExpansion_Delta_eq_cDelta 1, cDelta_eq_d1Arr (by omega)]; norm_num [d1Arr]
  have hΔj := powerSeries_coeff_pow_zero_lead hΔ_0 hΔ_1 j
  have hshift := powerSeries_coeff_mul_shift hE4_0 hΔj.1 hΔj.2
  refine ⟨fun t ht => by rw [hqB]; exact hshift.1 t ht, by rw [hqB]; exact hshift.2, ?_⟩
  rcases qExpansion_pow_rat_and_lead hE4_an qExpansion_E4_eq_cE4 (3 * (m - j)) with ⟨c1, hc1⟩
  rcases qExpansion_pow_rat_and_lead hΔ_an qExpansion_Delta_eq_cDelta j with ⟨c2, hc2⟩
  intro n
  refine ⟨serMul c1 c2 n, ?_⟩
  have hfun : (basisFormOfLe hj : ℍ → ℂ) =
      ((ModularForm.E₄ : ℍ → ℂ) ^ (3 * (m - j))) *
        ((ModularForm.discriminant : ℍ → ℂ) ^ j) := rfl
  rw [hfun, qExpansion_mul hE4p.1 hΔp.1]
  exact coeff_mul_eq_serMul hc1 hc2 n

/-- Level-1 `ℚ[j]` polynomial theorem: any `G ∈ ModularForm 𝒮ℒ (12*m)` with rational
`q`-expansion satisfies `G z / Δ z ^ m = aeval (jInv z) p` for some `p ∈ ℚ[X]`. -/
theorem levelOne_div_Delta_pow_eq_aeval_jInv {m : ℕ}
    (G : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ))
    (hGq : ∀ t : ℕ, ∃ q : ℚ, (qExpansion 1 (G : ℍ → ℂ)).coeff t = (q : ℂ)) :
    ∃ p : Polynomial ℚ, ∀ z : ℍ,
      G z / (ModularForm.discriminant z) ^ m =
        Polynomial.aeval (OMA.S_mo_258206.jInv (z : ℂ)) p := by
  have hind : ∀ r : ℕ, r ≤ m + 1 →
      ∃ (coeffs : Fin r → ℚ) (H : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)),
        (∀ z : ℍ, G z = H z + ∑ j : Fin r, (coeffs j : ℂ) *
          (ModularForm.E₄ z ^ (3 * (m - j.1)) * ModularForm.discriminant z ^ j.1)) ∧
        (∀ t < r, (qExpansion 1 (H : ℍ → ℂ)).coeff t = 0) ∧
        (∀ t : ℕ, ∃ q : ℚ, (qExpansion 1 (H : ℍ → ℂ)).coeff t = (q : ℂ)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨Fin.elim0, G, fun z => by simp, fun t ht => by omega, hGq⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨coeffs, H, hGH, hH_zero, hH_rat⟩
      have hrm : r ≤ m := by omega
      rcases hH_rat r with ⟨α, hα⟩
      let B := basisFormOfLe hrm
      have hB := basisFormOfLe_qExpansion hrm
      let H' : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := H - (α : ℂ) • B
      have hH_an : AnalyticAt ℂ (cuspFunction 1 (H : ℍ → ℂ)) 0 :=
        ModularFormClass.analyticAt_cuspFunction_zero H one_pos one_mem_strictPeriods_SL
      have hB_an : AnalyticAt ℂ (cuspFunction 1 (B : ℍ → ℂ)) 0 :=
        ModularFormClass.analyticAt_cuspFunction_zero B one_pos one_mem_strictPeriods_SL
      have hαB_an : AnalyticAt ℂ (cuspFunction 1 ((α : ℂ) • (B : ℍ → ℂ))) 0 := by
        rw [cuspFunction_smul hB_an.continuousAt]; exact hB_an.const_smul
      have hqH' : ∀ t : ℕ, (qExpansion 1 (H' : ℍ → ℂ)).coeff t =
          (qExpansion 1 (H : ℍ → ℂ)).coeff t - (α : ℂ) * (qExpansion 1 (B : ℍ → ℂ)).coeff t := by
        intro t
        have hcoe : (H' : ℍ → ℂ) = (H : ℍ → ℂ) - (α : ℂ) • (B : ℍ → ℂ) := rfl
        rw [hcoe, qExpansion_sub hH_an hαB_an, qExpansion_smul hB_an]
        simp
      refine ⟨Fin.snoc (α := fun _ => ℚ) coeffs α, H', ?_, ?_, ?_⟩
      · intro z
        rw [hGH z, Fin.sum_univ_castSucc]
        have hsnoc : ∀ i : Fin r, Fin.snoc (α := fun _ => ℚ) coeffs α i.castSucc = coeffs i := by
          intro i; simp [Fin.snoc_castSucc]
        simp only [hsnoc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        have hH'z : H' z = H z - (α : ℂ) * B z := rfl
        rw [hH'z, basisFormOfLe_apply hrm z]
        ring
      · intro t ht
        rw [hqH' t]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · rw [hH_zero t hlt, hB.1 t hlt, mul_zero, sub_zero]
        · rw [hα, hB.2.1, mul_one, sub_self]
      · intro t
        rcases hH_rat t with ⟨q1, hq1⟩
        rcases hB.2.2 t with ⟨q2, hq2⟩
        refine ⟨q1 - α * q2, ?_⟩
        rw [hqH' t, hq1, hq2]; push_cast; rfl
  rcases hind (m + 1) le_rfl with ⟨coeffs, H, hGH, hH_zero, _⟩
  have hH_eq_zero : H = 0 := by
    refine levelOne_eq_zero_of_qExpansion_zero H fun t ht => ?_
    have hm12 : (12 * m) / 12 = m := by omega
    rw [hm12] at ht
    exact hH_zero t (Nat.lt_succ_of_le ht)
  let p : Polynomial ℚ :=
    ∑ j : Fin (m + 1), Polynomial.C (coeffs j) * Polynomial.X ^ (m - j.1)
  refine ⟨p, fun z => ?_⟩
  rw [hGH z, hH_eq_zero]
  simp only [FunLike.coe_zero, Pi.zero_apply, zero_add, p, map_sum, map_mul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hΔ_ne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  rw [jInv_eq_E4_cube_div_Δ z, div_pow, ← pow_mul]
  have hjm : j.1 ≤ m := Nat.le_of_lt_succ j.2
  have hexp : m - j.1 + j.1 = m := Nat.sub_add_cancel hjm
  have hΔm : ModularForm.discriminant z ^ m =
      ModularForm.discriminant z ^ (m - j.1) * ModularForm.discriminant z ^ j.1 := by
    rw [← pow_add, hexp]
  rw [hΔm]
  field_simp [hΔ_ne]

/-- If `x` is algebraic over `ℚ` and `y` is a root of a monic polynomial over `ℚ[x]`, then `y` is
algebraic over `ℚ`. -/
lemma isAlgebraic_of_monic_poly_in_algebraic {x y : ℂ} (hx : IsAlgebraic ℚ x)
    {d : ℕ} (p : Fin d → Polynomial ℚ)
    (hroot : y ^ d + ∑ i : Fin d, Polynomial.aeval x (p i) * y ^ (i : ℕ) = 0) :
    IsAlgebraic ℚ y := by
  let S : Subalgebra ℚ ℂ := Algebra.adjoin ℚ ({x} : Set ℂ)
  have hx_int : IsIntegral ℚ x := isAlgebraic_iff_isIntegral.mp hx
  have : Algebra.IsIntegral ℚ S := by
    have hmem : ∀ s ∈ ({x} : Set ℂ), IsIntegral ℚ s := by rintro _ rfl; exact hx_int
    exact Algebra.IsIntegral.adjoin hmem
  have haeval_mem : ∀ q : Polynomial ℚ, Polynomial.aeval x q ∈ S := fun q =>
    Polynomial.aeval_mem_adjoin_singleton (R := ℚ) (x := x) (p := q)
  let cS : Fin d → S := fun i => ⟨Polynomial.aeval x (p i), haeval_mem (p i)⟩
  let tail : Polynomial S := ∑ i : Fin d, Polynomial.C (cS i) * Polynomial.X ^ (i : ℕ)
  let Q : Polynomial S := Polynomial.X ^ d + tail
  have hQ_monic : Q.Monic := by
    refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow d) ?_
    rw [Polynomial.degree_X_pow]
    have hdeg : ∀ (s : Finset (Fin d)),
        (∑ i ∈ s, Polynomial.C (cS i) * Polynomial.X ^ (i : ℕ)).degree < (d : WithBot ℕ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s' hi ih =>
        rw [Finset.sum_cons]
        exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
          ((Polynomial.degree_C_mul_X_pow_le (i : ℕ) (cS i)).trans_lt (WithBot.coe_lt_coe.mpr i.2)) ih)
    exact hdeg Finset.univ
  have hQ_eval : Polynomial.aeval y Q = 0 := by
    simp only [Q, tail, cS, map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    exact hroot
  have hy_intS : IsIntegral S y := ⟨Q, hQ_monic, hQ_eval⟩
  exact isAlgebraic_iff_isIntegral.mpr (isIntegral_trans (R := ℚ) (A := S) y hy_intS)

/-- Vieta's expansion for `∏ r ∈ s, (y - f r)` in terms of `powersetCard`. -/
lemma prod_sub_eq_sum_powersetCard {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ℂ) (f : ι → ℂ) :
    ∏ r ∈ s, (y - f r) =
      ∑ k ∈ Finset.range (s.card + 1),
        (-1 : ℂ) ^ k * (∑ t ∈ s.powersetCard k, ∏ r ∈ t, f r) * y ^ (s.card - k) := by
  have hexp : ∏ r ∈ s, (y - f r) =
      ∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * (∏ r ∈ t, f r) * y ^ (s.card - t.card) := by
    have h1 : ∀ r ∈ s, y - f r = (-f r) + y := fun r _ => by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t ⊆ s := Finset.mem_powerset.mp ht
    rw [Finset.prod_neg, Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hts]
  rw [hexp]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (s.card + 1))
    (fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp ht))))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfib : s.powerset.filter (fun t => t.card = k) = s.powersetCard k := by
    ext t; simp [Finset.mem_powersetCard]
  rw [hfib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_powersetCard.mp ht).2]

/-- Unified Master Isogeny Algebraicity Theorem: for ANY Level-1 weight-12 `F` with rational
`q`-expansion, ANY `z : ℍ` with `IsAlgebraic ℚ (jInv z)`, and ANY `r₀ : HNF n`,
`F (r₀.act z) / Δ z` is algebraic over `ℚ`! -/
theorem isAlgebraic_div_Delta_HNF {n : ℕ} (hn : 0 < n)
    (F : ModularForm 𝒮ℒ 12)
    (hFq : ∃ cF : ℕ → ℚ, ∀ m, (qExpansion 1 (F : ℍ → ℂ)).coeff m = (cF m : ℂ))
    (r₀ : HNF n) {z : ℍ} (hj : IsAlgebraic ℚ (OMA.S_mo_258206.jInv (z : ℂ))) :
    IsAlgebraic ℚ (F (r₀.act z) / ModularForm.discriminant z) := by
  set D := Fintype.card (HNF n)
  have hD_pos : 0 < D := Fintype.card_pos_iff.mpr ⟨r₀⟩
  let f : HNF n → ℂ := fun r => ((r.a : ℂ) ^ 12 * F (r.act z)) / ModularForm.discriminant z
  have hprod_zero : ∏ r : HNF n, (f r₀ - f r) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ r₀) (sub_self _)
  rw [prod_sub_eq_sum_powersetCard Finset.univ (f r₀) f] at hprod_zero
  simp only [Finset.card_univ] at hprod_zero
  -- For each `k : ℕ`, express `∑ t ∈ univ.powersetCard k, ∏ r ∈ t, f r` as `aeval (jInv z) (pk k)`
  have hsym_poly : ∀ k : ℕ, ∃ p : Polynomial ℚ,
      ∑ t ∈ (Finset.univ : Finset (HNF n)).powersetCard k, ∏ r ∈ t, f r =
        Polynomial.aeval (OMA.S_mo_258206.jInv (z : ℂ)) p := by
    intro k
    rcases symForm_modularForm_rat_qExpansion hn F hFq k with ⟨Sk, hSk_val, hSk_rat⟩
    rcases levelOne_div_Delta_pow_eq_aeval_jInv Sk hSk_rat with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    rw [← hp z, hSk_val z, Finset.sum_div]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
    simp only [f, Finset.prod_div_distrib, Finset.prod_const, hcard]
  choose pk hpk using hsym_poly
  -- Peel off the `k = 0` term (`y ^ D`), and shift remaining `k = 1..D` to `i = D - k : Fin D`
  rw [Finset.sum_range_succ'] at hprod_zero
  have hk0 : (-1 : ℂ) ^ 0 *
      (∑ t ∈ (Finset.univ : Finset (HNF n)).powersetCard 0, ∏ r ∈ t, f r) * f r₀ ^ (D - 0) =
      f r₀ ^ D := by
    simp
  rw [hk0, add_comm] at hprod_zero
  -- Reindex `j ∈ range D` (where `k = j + 1`, exponent `D - (j + 1)`) to `i : Fin D` (`i = D - 1 - j`)
  let qCoeff : Fin D → Polynomial ℚ := fun i =>
    Polynomial.C ((-1 : ℚ) ^ (D - i.1)) * pk (D - i.1)
  have hsum_eq : ∑ j ∈ Finset.range D,
      (-1 : ℂ) ^ (j + 1) * (∑ t ∈ (Finset.univ : Finset (HNF n)).powersetCard (j + 1), ∏ r ∈ t, f r) *
        f r₀ ^ (D - (j + 1)) =
      ∑ i : Fin D, Polynomial.aeval (OMA.S_mo_258206.jInv (z : ℂ)) (qCoeff i) * f r₀ ^ (i : ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range (n := D)]
    refine Finset.sum_equiv (Fin.revPerm) (fun _ => by simp) fun j _ => ?_
    have hrev : (Fin.revPerm j).1 = D - (j.1 + 1) := by simp [Fin.revPerm, Fin.val_rev]
    have hsub : D - (Fin.revPerm j).1 = j.1 + 1 := by omega
    rw [hpk (j.1 + 1), hrev]
    simp only [qCoeff, hsub, map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one]
  rw [hsum_eq] at hprod_zero
  have hf_alg : IsAlgebraic ℚ (f r₀) := isAlgebraic_of_monic_poly_in_algebraic hj qCoeff hprod_zero
  -- Divide out the positive rational `(r₀.a : ℂ) ^ 12`!
  have ha_ne : ((r₀.a : ℚ) ^ 12 : ℚ) ≠ 0 := pow_ne_zero 12 (Nat.cast_ne_zero.mpr r₀.ha.ne')
  have hinv_alg : IsAlgebraic ℚ ((((r₀.a : ℚ) ^ 12)⁻¹ : ℚ) : ℂ) := isAlgebraic_ratCast ℚ _
  have hmul_alg : IsAlgebraic ℚ (((((r₀.a : ℚ) ^ 12)⁻¹ : ℚ) : ℂ) * f r₀) :=
    isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp hinv_alg).mul (isAlgebraic_iff_isIntegral.mp hf_alg))
  have heq_val : (((((r₀.a : ℚ) ^ 12)⁻¹ : ℚ) : ℂ) * f r₀) =
      F (r₀.act z) / ModularForm.discriminant z := by
    simp only [f]
    push_cast
    have haC : (r₀.a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r₀.ha.ne'
    field_simp [haC]
  rwa [heq_val] at hmul_alg

/-- Helper: any upper-triangular isogeny `((a*z + b) / d)` (`0 < a`, `0 < d`, `b : ℤ`) differs
from some `r₀.act z` (`r₀ : HNF (a * d)`) by an integer translation! -/
lemma isogeny_eq_HNF_add_int {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℤ) (z : ℍ) :
    ∃ (r₀ : HNF (a * d)) (k : ℤ),
      ((a : ℂ) * z + (b : ℂ)) / (d : ℂ) = (r₀.act z : ℂ) + (k : ℂ) := by
  set k : ℤ := b / (d : ℤ)
  set rem : ℤ := b % (d : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg b (by omega)
  have hrem_lt : rem < (d : ℤ) := Int.emod_lt_of_pos b (by omega)
  set b' : ℕ := rem.toNat
  have hb'_cast : (b' : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
  have hb'_lt : b' < d := by omega
  let r₀ : HNF (a * d) := ⟨a, d, b', ha, hd, rfl, hb'_lt⟩
  refine ⟨r₀, k, ?_⟩
  have hdiv : (b : ℤ) = (d : ℤ) * k + (b' : ℤ) := by
    rw [hb'_cast]; linarith [Int.mul_ediv_add_emod b (d : ℤ)]
  have hdivC : (b : ℂ) = (d : ℂ) * (k : ℂ) + (b' : ℂ) := by exact_mod_cast hdiv
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [HNF.act_coe, hdivC]
  simp only [r₀]
  field_simp [hd_ne]
  ring

lemma levelOne_shift_int {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F 𝒮ℒ k]
    (f : F) (z : ℍ) (m : ℤ) (hz' : 0 < ((z : ℂ) + (m : ℂ)).im) :
    f ⟨(z : ℂ) + (m : ℂ), hz'⟩ = f z := by
  have hper : Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  have hstep : ∀ n : ℤ, ((f : ℍ → ℂ) ∘ ofComplex) ((z : ℂ) + (n : ℂ)) = ((f : ℍ → ℂ) ∘ ofComplex) (z : ℂ) := by
    intro n
    have := hper.int_mul n (z : ℂ)
    simpa [add_comm] using this
  have h := hstep m
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz', ofComplex_apply_of_im_pos z.2] at h
  exact h

/-- `E₄³` packaged as a `ModularForm 𝒮ℒ 12` with rational `q`-expansion. -/
def E4CubeMF : ModularForm 𝒮ℒ 12 := basisFormOfLe (m := 1) (j := 0) (Nat.zero_le 1)

lemma E4CubeMF_apply (z : ℍ) : E4CubeMF z = ModularForm.E₄ z ^ 3 := by
  unfold E4CubeMF
  rw [basisFormOfLe_apply]
  simp

lemma E4CubeMF_rat_qExpansion :
    ∃ c : ℕ → ℚ, ∀ m, (qExpansion 1 (E4CubeMF : ℍ → ℂ)).coeff m = (c m : ℂ) := by
  have h := (basisFormOfLe_qExpansion (m := 1) (j := 0) (Nat.zero_le 1)).2.2
  choose c hc using h
  exact ⟨c, hc⟩

/-- `Δ` packaged as a `ModularForm 𝒮ℒ 12` with rational `q`-expansion. -/
def DeltaMF : ModularForm 𝒮ℒ 12 :=
  mkLevelOneMF 12 ModularForm.discriminant
    (sl2_slash_eq CuspForm.discriminant S)
    (sl2_slash_eq CuspForm.discriminant T)
    (CuspFormClass.holo CuspForm.discriminant)
    (ModularFormClass.bdd_at_infty CuspForm.discriminant)

lemma DeltaMF_apply (z : ℍ) : DeltaMF z = ModularForm.discriminant z := rfl

lemma DeltaMF_rat_qExpansion :
    ∃ c : ℕ → ℚ, ∀ m, (qExpansion 1 (DeltaMF : ℍ → ℂ)).coeff m = (c m : ℂ) :=
  ⟨cDelta, qExpansion_Delta_eq_cDelta⟩

/-- For ANY `z : ℍ` with `IsAlgebraic ℚ (jInv z)` and ANY upper-triangular isogeny
`w = (a * z + b) / d` (`0 < a, d`, `b : ℤ`), BOTH `eta w / eta z` AND `jInv w` are algebraic! -/
theorem isAlgebraic_eta_ratio_and_jInv_of_isogeny {z : ℍ}
    (hj : IsAlgebraic ℚ (OMA.S_mo_258206.jInv (z : ℂ)))
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℤ) :
    IsAlgebraic ℚ (ModularForm.eta (((a : ℂ) * z + (b : ℂ)) / (d : ℂ)) / ModularForm.eta (z : ℂ)) ∧
    IsAlgebraic ℚ (OMA.S_mo_258206.jInv (((a : ℂ) * z + (b : ℂ)) / (d : ℂ))) := by
  rcases isogeny_eq_HNF_add_int ha hd b z with ⟨r₀, k, hwk⟩
  have hw_im : 0 < (((a : ℂ) * z + (b : ℂ)) / (d : ℂ)).im := by
    rw [hwk]; simpa using (r₀.act z).2
  let w : ℍ := ⟨((a : ℂ) * z + (b : ℂ)) / (d : ℂ), hw_im⟩
  have hn : 0 < a * d := Nat.mul_pos ha hd
  have hΔ_alg : IsAlgebraic ℚ (DeltaMF (r₀.act z) / ModularForm.discriminant z) :=
    isAlgebraic_div_Delta_HNF hn DeltaMF DeltaMF_rat_qExpansion r₀ hj
  have hE4_alg : IsAlgebraic ℚ (E4CubeMF (r₀.act z) / ModularForm.discriminant z) :=
    isAlgebraic_div_Delta_HNF hn E4CubeMF E4CubeMF_rat_qExpansion r₀ hj
  have hΔ_shift : ModularForm.discriminant w = ModularForm.discriminant (r₀.act z) := by
    have h1 := levelOne_shift_int CuspForm.discriminant (r₀.act z) k (by rw [← hwk]; exact hw_im)
    have hweq : w = ⟨(r₀.act z : ℂ) + (k : ℂ), by rw [← hwk]; exact hw_im⟩ := by ext; exact hwk
    rw [hweq]; exact h1
  have hE4_shift : ModularForm.E₄ w = ModularForm.E₄ (r₀.act z) := by
    have h1 := levelOne_shift_int ModularForm.E₄ (r₀.act z) k (by rw [← hwk]; exact hw_im)
    have hweq : w = ⟨(r₀.act z : ℂ) + (k : ℂ), by rw [← hwk]; exact hw_im⟩ := by ext; exact hwk
    rw [hweq]; exact h1
  have hΔ_ratio_alg : IsAlgebraic ℚ (ModularForm.discriminant w / ModularForm.discriminant z) := by
    rw [hΔ_shift]; exact hΔ_alg
  have hE4_ratio_alg : IsAlgebraic ℚ (ModularForm.E₄ w ^ 3 / ModularForm.discriminant z) := by
    rw [hE4_shift]; simpa [E4CubeMF_apply] using hE4_alg
  constructor
  · -- `eta w / eta z` is a 24th root of `Δ w / Δ z`!
    refine IsAlgebraic.of_pow (n := 24) (by norm_num) ?_
    rw [div_pow]
    exact hΔ_ratio_alg
  · -- `jInv w = (E₄ w ^ 3 / Δ z) / (Δ w / Δ z)`!
    have hjeq : OMA.S_mo_258206.jInv (w : ℂ) =
        (ModularForm.E₄ w ^ 3 / ModularForm.discriminant z) *
          (ModularForm.discriminant w / ModularForm.discriminant z)⁻¹ := by
      rw [jInv_eq_E4_cube_div_Δ w]
      have hΔz_ne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
      have hΔw_ne : ModularForm.discriminant w ≠ 0 := ModularForm.discriminant_ne_zero w
      field_simp [hΔz_ne, hΔw_ne]
    change IsAlgebraic ℚ (OMA.S_mo_258206.jInv (w : ℂ))
    rw [hjeq]
    exact isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp hE4_ratio_alg).mul
        (isAlgebraic_iff_isIntegral.mp (IsAlgebraic.inv_iff.mpr hΔ_ratio_alg)))

/-! ### Part 5: Base Points `j(τ₃ 1) = 0`, `j(τ₁ 1) = 1728` and All Target Algebraicity Lemmas -/

lemma tau3_im_pos (N : ℕ) (hN : 0 < N) : 0 < (OMA.S_mo_258206.τ₃ N).im := by
  unfold OMA.S_mo_258206.τ₃
  simp only [div_ofNat_im, add_im, one_im, mul_im, natCast_re, natCast_im, ofReal_re, ofReal_im,
    Complex.I_re, Complex.I_im, mul_re, zero_mul, add_zero, mul_zero, mul_one, zero_add, sub_zero]
  exact div_pos (mul_pos (Nat.cast_pos.mpr hN) (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)

lemma tau1_im_pos (N : ℕ) (hN : 0 < N) : 0 < (OMA.S_mo_258206.τ₁ N).im := by
  unfold OMA.S_mo_258206.τ₁
  simp only [div_ofNat_im, add_im, one_im, mul_im, natCast_re, natCast_im,
    Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  exact div_pos (Nat.cast_pos.mpr hN) (by norm_num)

def tau3H (N : ℕ) (hN : 0 < N) : ℍ := ⟨OMA.S_mo_258206.τ₃ N, tau3_im_pos N hN⟩
def tau1H (N : ℕ) (hN : 0 < N) : ℍ := ⟨OMA.S_mo_258206.τ₁ N, tau1_im_pos N hN⟩

lemma E4_tau3_one : ModularForm.E₄ (tau3H 1 one_pos) = 0 := by
  let z := tau3H 1 one_pos
  have hz_sq : (z : ℂ) ^ 2 = (z : ℂ) - 1 := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    change ((1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2) ^ 2 =
      (1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2 - 1
    push_cast
    linear_combination (I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * I_sq
  have hTS_smul : (T * S) • z = z := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    have hTS : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have h00 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by rw [hTS]; rfl
    have h01 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := by rw [hTS]; rfl
    have h10 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by rw [hTS]; rfl
    have h11 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by rw [hTS]; rfl
    simp only [eq_intCast, h00, h01, h10, h11]
    push_cast
    have hzne : (z : ℂ) ≠ 0 := z.ne_zero
    field_simp [hzne]
    linear_combination -hz_sq
  have hden : denom (mapSLR (T * S)) z = (z : ℂ) := by
    rw [denom_SL_eq]
    have hTS : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have h10 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by rw [hTS]; rfl
    have h11 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by rw [hTS]; rfl
    rw [h10, h11]; simp
  have hsl := congrFun (sl2_slash_eq ModularForm.E₄ (T * S)) z
  rw [SL_slash_apply, hTS_smul, hden, zpow_neg, zpow_ofNat] at hsl
  have hzne : (z : ℂ) ≠ 0 := z.ne_zero
  have hmul : ModularForm.E₄ z * ((z : ℂ) ^ 4 - 1) = 0 := by
    have h1 : ModularForm.E₄ z = ModularForm.E₄ z * (z : ℂ) ^ 4 := by
      calc ModularForm.E₄ z = (ModularForm.E₄ z * ((z : ℂ) ^ 4)⁻¹) * (z : ℂ) ^ 4 := by
            field_simp [hzne]
        _ = ModularForm.E₄ z * (z : ℂ) ^ 4 := by rw [hsl]
    linear_combination -h1
  have hz4_ne : (z : ℂ) ^ 4 - 1 ≠ 0 := by
    have hz4 : (z : ℂ) ^ 4 = -(z : ℂ) := by
      calc (z : ℂ) ^ 4 = ((z : ℂ) ^ 2) ^ 2 := by ring
        _ = ((z : ℂ) - 1) ^ 2 := by rw [hz_sq]
        _ = (z : ℂ) ^ 2 - 2 * (z : ℂ) + 1 := by ring
        _ = ((z : ℂ) - 1) - 2 * (z : ℂ) + 1 := by rw [hz_sq]
        _ = -(z : ℂ) := by ring
    rw [hz4]
    intro h0
    have him := congrArg Complex.im h0
    simp only [sub_im, neg_im, one_im, sub_zero, zero_im, neg_eq_zero] at him
    exact z.2.ne' him
  exact (mul_eq_zero.mp hmul).resolve_right hz4_ne

lemma jInv_tau3_one : OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₃ 1) = 0 := by
  change OMA.S_mo_258206.jInv (tau3H 1 one_pos : ℂ) = 0
  rw [jInv_eq_E4_cube_div_Δ, E4_tau3_one]
  simp

lemma jInv_tau1_one : OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₁ 1) = 1728 := by
  let z := tau1H 1 one_pos
  let zI : ℍ := ⟨I, by simp⟩
  have hTS_smul : (T * S) • z = zI := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    have hTS : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have h00 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by rw [hTS]; rfl
    have h01 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := by rw [hTS]; rfl
    have h10 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by rw [hTS]; rfl
    have h11 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by rw [hTS]; rfl
    simp only [eq_intCast, h00, h01, h10, h11]
    push_cast
    have hzne : (z : ℂ) ≠ 0 := z.ne_zero
    field_simp [hzne]
    change (1 + (1 : ℕ) * I) / 2 + -1 = ((1 + (1 : ℕ) * I) / 2 + 0) * I
    push_cast
    linear_combination -(1 / 2 : ℂ) * I_sq
  have hj_eq : OMA.S_mo_258206.jInv (z : ℂ) = OMA.S_mo_258206.jInv (zI : ℂ) := by
    rw [jInv_eq_E4_cube_div_Δ z, jInv_eq_E4_cube_div_Δ zI, ← hTS_smul]
    have hE4_sl := congrFun (sl2_slash_eq ModularForm.E₄ (T * S)) z
    have hΔ_sl := congrFun (sl2_slash_eq CuspForm.discriminant (T * S)) z
    rw [SL_slash_apply, zpow_neg, zpow_ofNat] at hE4_sl hΔ_sl
    have hE4_sl' : ModularForm.E₄ ((T * S) • z) * (denom (mapSLR (T * S)) z ^ 4)⁻¹ = ModularForm.E₄ z := hE4_sl
    have hΔ_sl' : ModularForm.discriminant ((T * S) • z) * (denom (mapSLR (T * S)) z ^ 12)⁻¹ =
        ModularForm.discriminant z := hΔ_sl
    have hden_ne : denom (mapSLR (T * S)) z ≠ 0 := UpperHalfPlane.denom_ne_zero (mapSLR (T * S)) z
    have hE4_val : ModularForm.E₄ ((T * S) • z) = denom (mapSLR (T * S)) z ^ 4 * ModularForm.E₄ z := by
      calc ModularForm.E₄ ((T * S) • z)
          = denom (mapSLR (T * S)) z ^ 4 * (ModularForm.E₄ ((T * S) • z) * (denom (mapSLR (T * S)) z ^ 4)⁻¹) := by
            field_simp [hden_ne]
        _ = _ := by rw [hE4_sl']
    have hΔ_val : ModularForm.discriminant ((T * S) • z) =
        denom (mapSLR (T * S)) z ^ 12 * ModularForm.discriminant z := by
      calc ModularForm.discriminant ((T * S) • z)
          = denom (mapSLR (T * S)) z ^ 12 * (ModularForm.discriminant ((T * S) • z) * (denom (mapSLR (T * S)) z ^ 12)⁻¹) := by
            field_simp [hden_ne]
        _ = _ := by rw [hΔ_sl']
    rw [hE4_val, hΔ_val, mul_pow, ← pow_mul]
    have hΔ_ne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
    field_simp [hden_ne, hΔ_ne]
  have hE6_I : ModularForm.E₆ zI = 0 := by
    have hS_smul : S • zI = zI := by
      ext
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [eq_intCast, ModularGroup.S, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      change (0 * I + -1) / (1 * I + 0) = I
      field_simp [I_ne_zero]
      linear_combination -I_sq
    have hsl := congrFun (sl2_slash_eq ModularForm.E₆ S) zI
    rw [SL_slash_apply, hS_smul, ModularGroup.denom_S, zpow_neg, zpow_ofNat] at hsl
    have hI6 : (zI : ℂ) ^ 6 = -1 := by
      change I ^ 6 = -1
      calc I ^ 6 = (I ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [I_sq]
        _ = -1 := by norm_num
    rw [hI6] at hsl
    norm_num at hsl
    linear_combination -hsl / 2
  change OMA.S_mo_258206.jInv (z : ℂ) = 1728
  rw [hj_eq, jInv_eq_E4_cube_div_Δ zI]
  have hΔ_I := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq zI
  rw [hE6_I] at hΔ_I
  have hΔ_ne : ModularForm.discriminant zI ≠ 0 := ModularForm.discriminant_ne_zero zI
  have hE4_cube : ModularForm.E₄ zI ^ 3 = 1728 * ModularForm.discriminant zI := by
    linear_combination -1728 * hΔ_I
  rw [hE4_cube]
  field_simp [hΔ_ne]

/-! ### All 8 Algebraicity Exports Needed for `Sec4_ThreeCases` -/

lemma isAlgebraic_of_rat_mul_add_div_helpers_sqrt (n : ℕ) :
    IsAlgebraic ℚ ((Real.sqrt n : ℝ) : ℂ) := by
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact isAlgebraic_natCast n

lemma isAlgebraic_zeta48 : IsAlgebraic ℚ (cexp (2 * π * I / 48)) := by
  refine IsAlgebraic.of_pow (n := 48) (by norm_num) ?_
  rw [← Complex.exp_nat_mul]
  have harg : ((48 : ℕ) : ℂ) * (2 * π * I / 48) = 2 * π * I := by push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]
  exact isAlgebraic_one

lemma isAlgebraic_add_complex {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x + y) :=
  isAlgebraic_iff_isIntegral.mpr
    ((isAlgebraic_iff_isIntegral.mp hx).add (isAlgebraic_iff_isIntegral.mp hy))

lemma isAlgebraic_sub_complex {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x - y) :=
  isAlgebraic_iff_isIntegral.mpr
    ((isAlgebraic_iff_isIntegral.mp hx).sub (isAlgebraic_iff_isIntegral.mp hy))

lemma isAlgebraic_mul_complex {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x * y) :=
  isAlgebraic_iff_isIntegral.mpr
    ((isAlgebraic_iff_isIntegral.mp hx).mul (isAlgebraic_iff_isIntegral.mp hy))

lemma isAlgebraic_div_complex {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (x / y) := by
  rw [div_eq_mul_inv]
  exact isAlgebraic_mul_complex hx (IsAlgebraic.inv_iff.mpr hy)

lemma isAlgebraic_pow_complex {x : ℂ} (hx : IsAlgebraic ℚ x) (k : ℕ) :
    IsAlgebraic ℚ (x ^ k) :=
  isAlgebraic_iff_isIntegral.mpr ((isAlgebraic_iff_isIntegral.mp hx).pow k)

lemma tau3_eq_isogeny (N : ℕ) :
    OMA.S_mo_258206.τ₃ N =
      (((2 * N : ℕ) : ℂ) * (tau3H 1 one_pos : ℂ) + ((1 - (N : ℤ) : ℤ) : ℂ)) / ((2 : ℕ) : ℂ) := by
  change (1 + (N : ℂ) * (Real.sqrt 3 : ℂ) * I) / 2 =
    (((2 * N : ℕ) : ℂ) * ((1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2) + ((1 - (N : ℤ) : ℤ) : ℂ)) / ((2 : ℕ) : ℂ)
  push_cast; ring

lemma w3_eq_isogeny (N : ℕ) :
    (OMA.S_mo_258206.τ₃ N + 1) / 3 =
      (((2 * N : ℕ) : ℂ) * (tau3H 1 one_pos : ℂ) + ((3 - (N : ℤ) : ℤ) : ℂ)) / ((6 : ℕ) : ℂ) := by
  change ((1 + (N : ℂ) * (Real.sqrt 3 : ℂ) * I) / 2 + 1) / 3 =
    (((2 * N : ℕ) : ℂ) * ((1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2) + ((3 - (N : ℤ) : ℤ) : ℂ)) / ((6 : ℕ) : ℂ)
  push_cast; ring

lemma tau1_eq_isogeny (N : ℕ) :
    OMA.S_mo_258206.τ₁ N =
      (((2 * N : ℕ) : ℂ) * (tau1H 1 one_pos : ℂ) + ((1 - (N : ℤ) : ℤ) : ℂ)) / ((2 : ℕ) : ℂ) := by
  change (1 + (N : ℂ) * I) / 2 =
    (((2 * N : ℕ) : ℂ) * ((1 + (1 : ℕ) * I) / 2) + ((1 - (N : ℤ) : ℤ) : ℂ)) / ((2 : ℕ) : ℂ)
  push_cast; ring

lemma two_tau1_eq_isogeny (N : ℕ) :
    2 * OMA.S_mo_258206.τ₁ N =
      (((2 * N : ℕ) : ℂ) * (tau1H 1 one_pos : ℂ) + ((1 - (N : ℤ) : ℤ) : ℂ)) / ((1 : ℕ) : ℂ) := by
  change 2 * ((1 + (N : ℂ) * I) / 2) =
    (((2 * N : ℕ) : ℂ) * ((1 + (1 : ℕ) * I) / 2) + ((1 - (N : ℤ) : ℤ) : ℂ)) / ((1 : ℕ) : ℂ)
  push_cast; ring

theorem isAlgebraic_jInv_tau3 (N : ℕ) (hN : 0 < N) :
    IsAlgebraic ℚ (OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₃ N)) := by
  rw [tau3_eq_isogeny N]
  have hj0 : IsAlgebraic ℚ (OMA.S_mo_258206.jInv (tau3H 1 one_pos : ℂ)) := by
    change IsAlgebraic ℚ (OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₃ 1))
    rw [jInv_tau3_one]; exact isAlgebraic_zero
  exact (isAlgebraic_eta_ratio_and_jInv_of_isogeny hj0 (by omega : 0 < 2 * N) (by norm_num) (1 - (N : ℤ))).2

theorem isAlgebraic_eta_ratio_tau3 (N : ℕ) (hN : 0 < N) :
    IsAlgebraic ℚ (ModularForm.eta (OMA.S_mo_258206.τ₃ N) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)) := by
  rw [tau3_eq_isogeny N]
  have hj0 : IsAlgebraic ℚ (OMA.S_mo_258206.jInv (tau3H 1 one_pos : ℂ)) := by
    change IsAlgebraic ℚ (OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₃ 1))
    rw [jInv_tau3_one]; exact isAlgebraic_zero
  exact (isAlgebraic_eta_ratio_and_jInv_of_isogeny hj0 (by omega : 0 < 2 * N) (by norm_num) (1 - (N : ℤ))).1

theorem isAlgebraic_eta_ratio_w3 (N : ℕ) (hN : 0 < N) :
    IsAlgebraic ℚ (ModularForm.eta ((OMA.S_mo_258206.τ₃ N + 1) / 3) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)) := by
  rw [w3_eq_isogeny N]
  have hj0 : IsAlgebraic ℚ (OMA.S_mo_258206.jInv (tau3H 1 one_pos : ℂ)) := by
    change IsAlgebraic ℚ (OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₃ 1))
    rw [jInv_tau3_one]; exact isAlgebraic_zero
  exact (isAlgebraic_eta_ratio_and_jInv_of_isogeny hj0 (by omega : 0 < 2 * N) (by norm_num) (3 - (N : ℤ))).1

theorem isAlgebraic_eta_ratio_tau1 (N : ℕ) (hN : 0 < N) :
    IsAlgebraic ℚ (ModularForm.eta (OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ 1)) := by
  rw [tau1_eq_isogeny N]
  have hj1 : IsAlgebraic ℚ (OMA.S_mo_258206.jInv (tau1H 1 one_pos : ℂ)) := by
    change IsAlgebraic ℚ (OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₁ 1))
    rw [jInv_tau1_one]; exact isAlgebraic_natCast 1728
  exact (isAlgebraic_eta_ratio_and_jInv_of_isogeny hj1 (by omega : 0 < 2 * N) (by norm_num) (1 - (N : ℤ))).1

theorem isAlgebraic_eta_ratio_two_tau1 (N : ℕ) (hN : 0 < N) :
    IsAlgebraic ℚ (ModularForm.eta (2 * OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ 1)) := by
  rw [two_tau1_eq_isogeny N]
  have hj1 : IsAlgebraic ℚ (OMA.S_mo_258206.jInv (tau1H 1 one_pos : ℂ)) := by
    change IsAlgebraic ℚ (OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₁ 1))
    rw [jInv_tau1_one]; exact isAlgebraic_natCast 1728
  exact (isAlgebraic_eta_ratio_and_jInv_of_isogeny hj1 (by omega : 0 < 2 * N) one_pos (1 - (N : ℤ))).1

theorem isAlgebraic_αI (N : ℕ) (hN : 0 < N) : IsAlgebraic ℚ (OMA.S_mo_258206.αI N) := by
  unfold OMA.S_mo_258206.αI
  have hη1_ne : ModularForm.eta (OMA.S_mo_258206.τ₃ 1) ≠ 0 :=
    ModularForm.eta_ne_zero (tau3_im_pos 1 one_pos)
  have hlam : ModularForm.eta ((OMA.S_mo_258206.τ₃ N + 1) / 3) / ModularForm.eta (OMA.S_mo_258206.τ₃ N) =
      (ModularForm.eta ((OMA.S_mo_258206.τ₃ N + 1) / 3) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)) /
      (ModularForm.eta (OMA.S_mo_258206.τ₃ N) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)) := by
    have hηN_ne : ModularForm.eta (OMA.S_mo_258206.τ₃ N) ≠ 0 :=
      ModularForm.eta_ne_zero (tau3_im_pos N hN)
    field_simp [hη1_ne, hηN_ne]
  have hlam_alg : IsAlgebraic ℚ
      (ModularForm.eta ((OMA.S_mo_258206.τ₃ N + 1) / 3) / ModularForm.eta (OMA.S_mo_258206.τ₃ N)) := by
    rw [hlam]
    exact isAlgebraic_div_complex (isAlgebraic_eta_ratio_w3 N hN) (isAlgebraic_eta_ratio_tau3 N hN)
  have hsq27 : IsAlgebraic ℚ ((Real.sqrt 27 : ℝ) : ℂ) := isAlgebraic_of_rat_mul_add_div_helpers_sqrt 27
  exact isAlgebraic_div_complex
    (isAlgebraic_pow_complex
      (isAlgebraic_sub_complex (isAlgebraic_pow_complex hlam_alg 3)
        (isAlgebraic_mul_complex hsq27 (isAlgebraic_pow_complex (IsAlgebraic.inv_iff.mpr hlam_alg) 3))) 2)
    (isAlgebraic_mul_complex (isAlgebraic_natCast 4) hsq27)

theorem isAlgebraic_αII (N : ℕ) (hN : 0 < N) : IsAlgebraic ℚ (OMA.S_mo_258206.αII N) := by
  unfold OMA.S_mo_258206.αII
  have hη1_ne : ModularForm.eta (OMA.S_mo_258206.τ₁ 1) ≠ 0 :=
    ModularForm.eta_ne_zero (tau1_im_pos 1 one_pos)
  have hratio : ModularForm.eta (2 * OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ N) =
      (ModularForm.eta (2 * OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ 1)) /
      (ModularForm.eta (OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ 1)) := by
    have hηN_ne : ModularForm.eta (OMA.S_mo_258206.τ₁ N) ≠ 0 :=
      ModularForm.eta_ne_zero (tau1_im_pos N hN)
    field_simp [hη1_ne, hηN_ne]
  have hratio_alg : IsAlgebraic ℚ
      (ModularForm.eta (2 * OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ N)) := by
    rw [hratio]
    exact isAlgebraic_div_complex (isAlgebraic_eta_ratio_two_tau1 N hN) (isAlgebraic_eta_ratio_tau1 N hN)
  have hlam_eq : ((Real.sqrt 2 : ℂ) * ModularForm.eta (2 * OMA.S_mo_258206.τ₁ N)) /
      (cexp (2 * π * I / 48) * ModularForm.eta (OMA.S_mo_258206.τ₁ N)) =
      ((Real.sqrt 2 : ℂ) / cexp (2 * π * I / 48)) *
        (ModularForm.eta (2 * OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ N)) := by
    ring
  have hlam_alg : IsAlgebraic ℚ
      ((Real.sqrt 2 : ℂ) * ModularForm.eta (2 * OMA.S_mo_258206.τ₁ N) /
        (cexp (2 * π * I / 48) * ModularForm.eta (OMA.S_mo_258206.τ₁ N))) := by
    rw [hlam_eq]
    exact isAlgebraic_mul_complex
      (isAlgebraic_div_complex (isAlgebraic_of_rat_mul_add_div_helpers_sqrt 2) isAlgebraic_zeta48)
      hratio_alg
  have hsq64 : IsAlgebraic ℚ ((Real.sqrt 64 : ℝ) : ℂ) := isAlgebraic_of_rat_mul_add_div_helpers_sqrt 64
  exact isAlgebraic_div_complex
    (isAlgebraic_pow_complex
      (isAlgebraic_sub_complex (isAlgebraic_pow_complex hlam_alg 6)
        (isAlgebraic_mul_complex hsq64 (isAlgebraic_pow_complex (IsAlgebraic.inv_iff.mpr hlam_alg) 6))) 2)
    (isAlgebraic_mul_complex (isAlgebraic_natCast 4) hsq64)

theorem isAlgebraic_αIII (N : ℕ) (hN : 0 < N) (α : ℂ)
    (hα : 16 * 432 * α * (1 + α) = -OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₃ N)) :
    IsAlgebraic ℚ α := by
  have hj := isAlgebraic_jInv_tau3 N hN
  let p : Fin 2 → Polynomial ℚ := fun i =>
    match i with
    | ⟨0, _⟩ => Polynomial.C (1 / (16 * 432 : ℚ)) * Polynomial.X
    | ⟨1, _⟩ => Polynomial.C 1
  refine isAlgebraic_of_monic_poly_in_algebraic hj p ?_
  rw [Fin.sum_univ_two]
  simp only [p, Fin.val_zero, Fin.val_one, pow_zero, pow_one, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, eq_ratCast, mul_one]
  push_cast
  linear_combination hα / (16 * 432 : ℂ)

end

end OMA258206


/-! === Sec4_ThreeCases.lean === -/

namespace OMA258206

open Complex Real Set Filter Function ModularForm ModularFormClass MatrixGroups
  EisensteinSeries Derivative ModularGroup
open UpperHalfPlane hiding I
open scoped Topology Real MatrixGroups ModularForm ArithmeticFunction.sigma Manifold

noncomputable section


/-! ### Part 1: Universal Positivity & Real-Ray Differential Calculus -/

/-- Zero-derivative positivity principle: if `f` is continuous on `[1, ∞)`, differentiable on
`(1, ∞)` (and has positive derivative at `1`), `f 1 = 0`, and `deriv f y > 0` at every zero
`y > 1`, then `f y > 0` for all `y > 1`. -/
lemma pos_of_pos_nhds_and_zero_deriv_pos {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 1))
    (hpos_near : ∃ δ > 0, ∀ t ∈ Set.Ioc 1 (1 + δ), 0 < f t)
    (hzero_deriv : ∀ y > 1, f y = 0 → ∃ d > 0, HasDerivAt f d y) :
    ∀ y > 1, 0 < f y := by
  intro y hy
  by_contra hle
  push Not at hle
  rcases hpos_near with ⟨δ, hδ_pos, hδ⟩
  set δ' := min δ ((y - 1) / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith)
  have hδ'_le : 1 + δ' < y := by
    have : δ' ≤ (y - 1) / 2 := min_le_right _ _
    linarith
  have hpos_a : 0 < f (1 + δ') := hδ (1 + δ') ⟨by linarith, by linarith [min_le_left δ ((y - 1) / 2)]⟩
  let S : Set ℝ := {t ∈ Set.Icc (1 + δ') y | f t ≤ 0}
  have hS_ne : S.Nonempty := ⟨y, ⟨hδ'_le.le, le_rfl⟩, hle⟩
  have hS_bdd : BddBelow S := ⟨1 + δ', fun _ ht => ht.1.1⟩
  have hS_closed : IsClosed S := by
    have hcont_sub : ContinuousOn f (Set.Icc (1 + δ') y) :=
      hcont.mono (fun t ht => by change 1 ≤ t; linarith [ht.1, hδ'_pos])
    exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set y₀ := sInf S
  have hy₀_mem : y₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hy₀_gt_a : 1 + δ' < y₀ := by
    refine lt_of_le_of_ne hy₀_mem.1.1 ?_
    intro heq
    have := hy₀_mem.2
    rw [← heq] at this
    linarith
  have hy₀_gt1 : 1 < y₀ := by linarith
  have hpos_left : ∀ t ∈ Set.Ico (1 + δ') y₀, 0 < f t := by
    intro t ht
    by_contra hft
    push Not at hft
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hy₀_mem.1.2⟩, hft⟩
    have := csInf_le hS_bdd htS
    linarith [ht.2]
  have hy₀_zero : f y₀ = 0 := by
    refine le_antisymm hy₀_mem.2 ?_
    have hlim : Tendsto f (𝓝[<] y₀) (𝓝 (f y₀)) :=
      (hcont.continuousAt (Ici_mem_nhds hy₀_gt1)).tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hy₀_gt_a] with t ht
    exact (hpos_left t ⟨ht.1.le, ht.2⟩).le
  rcases hzero_deriv y₀ hy₀_gt1 hy₀_zero with ⟨d, hd_pos, hd⟩
  -- Since `f y₀ = 0` and `f'(y₀) = d > 0`, for `t` slightly below `y₀`, `f t < 0`!
  have hslope := hd.tendsto_slope_zero_left
  have hev : ∀ᶠ h in 𝓝[<] (0 : ℝ), d / 2 < h⁻¹ • (f (y₀ + h) - f y₀) :=
    hslope.eventually (Ioi_mem_nhds (by linarith))
  have hev2 : ∀ᶠ h in 𝓝[<] (0 : ℝ), (1 + δ' - y₀ < h) ∧ h < 0 :=
    Ioo_mem_nhdsLT (by linarith)
  obtain ⟨h, hh1, hh2, hh_neg⟩ := (hev.and hev2).exists
  rw [hy₀_zero, sub_zero, smul_eq_mul] at hh1
  have hfy_neg : f (y₀ + h) < 0 := by
    have hmul := mul_lt_mul_of_neg_right hh1 hh_neg
    have hsimp : h⁻¹ * f (y₀ + h) * h = f (y₀ + h) := by field_simp [hh_neg.ne]
    nlinarith
  have hfy_pos : 0 < f (y₀ + h) := hpos_left (y₀ + h) ⟨by linarith, by linarith⟩
  linarith

/-- Rays `z(y) = x₀ + (b * y) * I` (`b > 0`). -/
def rayH (x₀ b : ℝ) (hb : 0 < b) (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(x₀ : ℂ) + ((b * y : ℝ) : ℂ) * I, by simp [mul_pos hb hy]⟩

@[simp]
lemma rayH_coe (x₀ b : ℝ) (hb : 0 < b) (y : ℝ) (hy : 0 < y) :
    (rayH x₀ b hb y hy : ℂ) = (x₀ : ℂ) + ((b * y : ℝ) : ℂ) * I := rfl

/-- Universal ray derivative: for `MDiff g`, `d/dy g(x₀ + b y I) = -(2 π b) * D g (z y)`. -/
lemma hasDerivAt_rayH {g : ℍ → ℂ} (hg : MDiff g) {x₀ b : ℝ} (hb : 0 < b) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (g ∘ ofComplex) ((x₀ : ℂ) + ((b * t : ℝ) : ℂ) * I))
      (-(2 * π * b : ℂ) * D g (rayH x₀ b hb y hy)) y := by
  have hz : (rayH x₀ b hb y hy : ℂ) ∈ upperHalfPlaneSet := (rayH x₀ b hb y hy).2
  have hg_diff : HasDerivAt (g ∘ ofComplex) (deriv (g ∘ ofComplex) (rayH x₀ b hb y hy : ℂ))
      (rayH x₀ b hb y hy : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (hg (rayH x₀ b hb y hy))).hasDerivAt
  have harg : HasDerivAt (fun t : ℝ => (x₀ : ℂ) + ((b * t : ℝ) : ℂ) * I) ((b : ℂ) * I) y := by
    have h1 : HasDerivAt (fun t : ℝ => (b * t : ℝ)) b y := by
      simpa using (hasDerivAt_id y).const_mul b
    have h2 : HasDerivAt (fun t : ℝ => ((b * t : ℝ) : ℂ)) (b : ℂ) y := h1.ofReal_comp
    simpa using (h2.mul_const I).const_add (x₀ : ℂ)
  have hcomp' : HasDerivAt (fun t : ℝ => (g ∘ ofComplex) ((x₀ : ℂ) + ((b * t : ℝ) : ℂ) * I))
      (((b : ℂ) * I) * deriv (g ∘ ofComplex) (rayH x₀ b hb y hy : ℂ)) y :=
    (hg_diff.scomp y harg).congr_deriv (by simp [smul_eq_mul])
  have hval : ((b : ℂ) * I) * deriv (g ∘ ofComplex) (rayH x₀ b hb y hy : ℂ) =
      -(2 * π * b : ℂ) * D g (rayH x₀ b hb y hy) := by
    unfold Derivative.normalizedDerivOfComplex
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    field_simp [h2pi]
    ring_nf
    rw [I_sq]; ring
  rwa [hval] at hcomp'

/-- Extract real `HasDerivAt` from complex `HasDerivAt` of a real-valued function! -/
lemma hasDerivAt_real_of_complex {f : ℝ → ℝ} {d y : ℝ}
    (h : HasDerivAt (fun t : ℝ => (f t : ℂ)) (d : ℂ) y) :
    HasDerivAt f d y :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h

lemma hasDerivAt_eta_rayH {x₀ b : ℝ} (hb : 0 < b) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => ModularForm.eta ((x₀ : ℂ) + ((b * t : ℝ) : ℂ) * I))
      (-(π * b / 12 : ℂ) * E2 (rayH x₀ b hb y hy) * ModularForm.eta (rayH x₀ b hb y hy : ℂ)) y := by
  have hz : (rayH x₀ b hb y hy : ℂ) ∈ upperHalfPlaneSet := (rayH x₀ b hb y hy).2
  have hη_diff := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
  have harg : HasDerivAt (fun t : ℝ => (x₀ : ℂ) + ((b * t : ℝ) : ℂ) * I) ((b : ℂ) * I) y := by
    have h1 : HasDerivAt (fun t : ℝ => ((b * t : ℝ) : ℂ)) (b : ℂ) y :=
      (by simpa using (hasDerivAt_id y).const_mul b : HasDerivAt (fun t : ℝ => b * t) b y).ofReal_comp
    simpa using (h1.mul_const I).const_add (x₀ : ℂ)
  have hη_hd : HasDerivAt ModularForm.eta (deriv ModularForm.eta (rayH x₀ b hb y hy : ℂ))
      (rayH x₀ b hb y hy : ℂ) := hη_diff.hasDerivAt
  have hcomp0 : HasDerivAt (ModularForm.eta ∘ fun t : ℝ => (x₀ : ℂ) + ((b * t : ℝ) : ℂ) * I)
      (((b : ℂ) * I) • deriv ModularForm.eta (rayH x₀ b hb y hy : ℂ)) y :=
    HasDerivAt.scomp y hη_hd harg
  have hcomp : HasDerivAt (fun t : ℝ => ModularForm.eta ((x₀ : ℂ) + ((b * t : ℝ) : ℂ) * I))
      (((b : ℂ) * I) * deriv ModularForm.eta (rayH x₀ b hb y hy : ℂ)) y :=
    hcomp0.congr_deriv (smul_eq_mul _ _)
  have hlog := ModularForm.logDeriv_eta_eq_E2 (rayH x₀ b hb y hy)
  rw [logDeriv_apply] at hlog
  have hη_ne := ModularForm.eta_ne_zero hz
  have hderiv : deriv ModularForm.eta (rayH x₀ b hb y hy : ℂ) =
      (π * I / 12) * E2 (rayH x₀ b hb y hy) * ModularForm.eta (rayH x₀ b hb y hy : ℂ) := by
    calc deriv ModularForm.eta (rayH x₀ b hb y hy : ℂ)
        = (deriv ModularForm.eta (rayH x₀ b hb y hy : ℂ) / ModularForm.eta (rayH x₀ b hb y hy : ℂ)) *
          ModularForm.eta (rayH x₀ b hb y hy : ℂ) := (div_mul_cancel₀ _ hη_ne).symm
      _ = _ := by rw [hlog]
  rw [hderiv] at hcomp
  have hsimp : ((b : ℂ) * I) * ((π * I / 12) * E2 (rayH x₀ b hb y hy) * ModularForm.eta (rayH x₀ b hb y hy : ℂ)) =
      -(π * b / 12 : ℂ) * E2 (rayH x₀ b hb y hy) * ModularForm.eta (rayH x₀ b hb y hy : ℂ) := by
    ring_nf; rw [I_sq]; ring
  rwa [hsimp] at hcomp

/-! ### Part 2: Positive Real Eta Functions `R_half` and `R_one` & Reality of `E₂, E₄, E₆` -/

/-- Positive real eta on `Re(τ) = 1/2`: `R_half t = e^{-πi/24} η(1/2 + i t) > 0`. -/
def R_half (t : ℝ) : ℝ := (cexp (-(π * I / 24)) * ModularForm.eta (1 / 2 + (t : ℂ) * I)).re

/-- Positive real eta on `Re(τ) = 1`: `R_one t = e^{-πi/12} η(1 + i t) > 0`. -/
def R_one (t : ℝ) : ℝ := (cexp (-(π * I / 12)) * ModularForm.eta (1 + (t : ℂ) * I)).re

lemma tprod_pos_of_pos_and_ne_zero {f : ℕ → ℝ} (hf : Multipliable f)
    (hpos : ∀ n, 0 < f n) (hne : (∏' n, f n) ≠ 0) : 0 < ∏' n, f n := by
  refine lt_of_le_of_ne ?_ hne.symm
  have hlim : Tendsto (fun s : Finset ℕ => ∏ n ∈ s, f n) atTop (𝓝 (∏' n, f n)) := hf.hasProd
  exact ge_of_tendsto' hlim fun s => Finset.prod_nonneg fun n _ => (hpos n).le

lemma eta_half_eq_R_half {t : ℝ} (ht : 0 < t) :
    cexp (-(π * I / 24)) * ModularForm.eta (1 / 2 + (t : ℂ) * I) = (R_half t : ℂ) ∧ 0 < R_half t := by
  have hz : (1 / 2 + (t : ℂ) * I : ℂ) ∈ upperHalfPlaneSet := by simp [ht]
  set r : ℝ := Real.exp (-2 * π * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq : cexp (2 * π * I * (1 / 2 + (t : ℂ) * I)) = ((-r : ℝ) : ℂ) := by
    have harg : 2 * π * I * (1 / 2 + (t : ℂ) * I) = π * I + ((-2 * π * t : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    simp [r]
  have hq_eta : ∀ n : ℕ, ModularForm.eta_q n (1 / 2 + (t : ℂ) * I) = (((-r) ^ (n + 1) : ℝ) : ℂ) := by
    intro n
    rw [ModularForm.eta_q_eq_pow, hq, ← Complex.ofReal_pow]
  have hpref : cexp (-(π * I / 24)) * Periodic.qParam 24 (1 / 2 + (t : ℂ) * I) =
      (Real.exp (-π * t / 12) : ℂ) := by
    rw [Periodic.qParam, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring_nf; rw [I_sq]; ring
  have hreal_prod : Multipliable (fun n : ℕ => (1 - (-r) ^ (n + 1) : ℝ)) := by
    have hsum : Summable (fun n : ℕ => ‖-((-r) ^ (n + 1) : ℝ)‖) := by
      have hgeom : Summable (fun n : ℕ => r ^ (n + 1)) :=
        (summable_geometric_of_lt_one hr_pos.le hr_lt1).comp_injective Nat.succ_injective
      refine hgeom.congr fun n => ?_
      simp [abs_of_pos hr_pos]
    have h1 := multipliable_one_add_of_summable (f := fun n => -((-r) ^ (n + 1) : ℝ))
      (by simpa [Real.norm_eq_abs] using hsum)
    simpa [sub_eq_add_neg] using h1
  have hprod_eq : ∏' n : ℕ, (1 - ModularForm.eta_q n (1 / 2 + (t : ℂ) * I)) =
      ((∏' n : ℕ, (1 - (-r) ^ (n + 1) : ℝ) : ℝ) : ℂ) := by
    have hterm : (fun n : ℕ => (1 - ModularForm.eta_q n (1 / 2 + (t : ℂ) * I))) =
        fun n => ((1 - (-r) ^ (n + 1) : ℝ) : ℂ) := by
      ext n; rw [hq_eta n]; push_cast; rfl
    rw [hterm]
    have hhp : HasProd (fun n : ℕ => ((1 - (-r) ^ (n + 1) : ℝ) : ℂ))
        ((∏' n : ℕ, (1 - (-r) ^ (n + 1) : ℝ) : ℝ) : ℂ) := by
      simpa [HasProd, Function.comp_def, Complex.ofReal_prod] using
        (Complex.continuous_ofReal.tendsto _).comp hreal_prod.hasProd
    exact hhp.tprod_eq
  have hval : cexp (-(π * I / 24)) * ModularForm.eta (1 / 2 + (t : ℂ) * I) =
      ((Real.exp (-π * t / 12) * ∏' n : ℕ, (1 - (-r) ^ (n + 1) : ℝ) : ℝ) : ℂ) := by
    unfold ModularForm.eta
    rw [← mul_assoc, hpref, hprod_eq]
    push_cast; rfl
  have hR_eq : R_half t = Real.exp (-π * t / 12) * ∏' n : ℕ, (1 - (-r) ^ (n + 1) : ℝ) := by
    unfold R_half; rw [hval, Complex.ofReal_re]
  have hne : (∏' n : ℕ, (1 - (-r) ^ (n + 1) : ℝ)) ≠ 0 := by
    intro h0
    have := ModularForm.eta_tprod_ne_zero hz
    rw [hprod_eq, h0, Complex.ofReal_zero] at this
    exact this rfl
  have hpos_fac : ∀ n : ℕ, 0 < 1 - (-r) ^ (n + 1) := by
    intro n
    have habs : |(-r) ^ (n + 1)| < 1 := by
      rw [abs_pow, abs_neg, abs_of_pos hr_pos]
      exact pow_lt_one₀ hr_pos.le hr_lt1 (Nat.succ_ne_zero n)
    linarith [(abs_lt.mp habs).2]
  have hprod_pos : 0 < ∏' n : ℕ, (1 - (-r) ^ (n + 1) : ℝ) :=
    tprod_pos_of_pos_and_ne_zero hreal_prod hpos_fac hne
  refine ⟨by rw [hval, hR_eq], by rw [hR_eq]; exact mul_pos (Real.exp_pos _) hprod_pos⟩

lemma eta_one_eq_R_one {t : ℝ} (ht : 0 < t) :
    cexp (-(π * I / 12)) * ModularForm.eta (1 + (t : ℂ) * I) = (R_one t : ℂ) ∧ 0 < R_one t := by
  have hz : (1 + (t : ℂ) * I : ℂ) ∈ upperHalfPlaneSet := by simp [ht]
  set r : ℝ := Real.exp (-2 * π * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq : cexp (2 * π * I * (1 + (t : ℂ) * I)) = (r : ℂ) := by
    have harg : 2 * π * I * (1 + (t : ℂ) * I) = 2 * π * I + ((-2 * π * t : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, ← Complex.ofReal_exp]
  have hq_eta : ∀ n : ℕ, ModularForm.eta_q n (1 + (t : ℂ) * I) = ((r ^ (n + 1) : ℝ) : ℂ) := by
    intro n; rw [ModularForm.eta_q_eq_pow, hq, ← Complex.ofReal_pow]
  have hpref : cexp (-(π * I / 12)) * Periodic.qParam 24 (1 + (t : ℂ) * I) =
      (Real.exp (-π * t / 12) : ℂ) := by
    rw [Periodic.qParam, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring_nf; rw [I_sq]; ring
  have hreal_prod : Multipliable (fun n : ℕ => (1 - r ^ (n + 1) : ℝ)) := by
    have hsum : Summable (fun n : ℕ => |-(r ^ (n + 1) : ℝ)|) := by
      have hgeom : Summable (fun n : ℕ => r ^ (n + 1)) :=
        (summable_geometric_of_lt_one hr_pos.le hr_lt1).comp_injective Nat.succ_injective
      refine hgeom.congr fun n => by simp [abs_of_pos (pow_pos hr_pos _)]
    have h1 := multipliable_one_add_of_summable (f := fun n => -(r ^ (n + 1) : ℝ))
      (by simpa [Real.norm_eq_abs] using hsum)
    simpa [sub_eq_add_neg] using h1
  have hprod_eq : ∏' n : ℕ, (1 - ModularForm.eta_q n (1 + (t : ℂ) * I)) =
      ((∏' n : ℕ, (1 - r ^ (n + 1) : ℝ) : ℝ) : ℂ) := by
    have hterm : (fun n : ℕ => (1 - ModularForm.eta_q n (1 + (t : ℂ) * I))) =
        fun n => ((1 - r ^ (n + 1) : ℝ) : ℂ) := by
      ext n; rw [hq_eta n]; push_cast; rfl
    rw [hterm]
    have hhp : HasProd (fun n : ℕ => ((1 - r ^ (n + 1) : ℝ) : ℂ))
        ((∏' n : ℕ, (1 - r ^ (n + 1) : ℝ) : ℝ) : ℂ) := by
      simpa [HasProd, Function.comp_def, Complex.ofReal_prod] using
        (Complex.continuous_ofReal.tendsto _).comp hreal_prod.hasProd
    exact hhp.tprod_eq
  have hval : cexp (-(π * I / 12)) * ModularForm.eta (1 + (t : ℂ) * I) =
      ((Real.exp (-π * t / 12) * ∏' n : ℕ, (1 - r ^ (n + 1) : ℝ) : ℝ) : ℂ) := by
    unfold ModularForm.eta
    rw [← mul_assoc, hpref, hprod_eq]
    push_cast; rfl
  have hR_eq : R_one t = Real.exp (-π * t / 12) * ∏' n : ℕ, (1 - r ^ (n + 1) : ℝ) := by
    unfold R_one; rw [hval, Complex.ofReal_re]
  have hne : (∏' n : ℕ, (1 - r ^ (n + 1) : ℝ)) ≠ 0 := by
    intro h0
    have := ModularForm.eta_tprod_ne_zero hz
    rw [hprod_eq, h0, Complex.ofReal_zero] at this
    exact this rfl
  have hpos_fac : ∀ n : ℕ, 0 < 1 - r ^ (n + 1) := fun n =>
    sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt1 (Nat.succ_ne_zero n))
  have hprod_pos : 0 < ∏' n : ℕ, (1 - r ^ (n + 1) : ℝ) :=
    tprod_pos_of_pos_and_ne_zero hreal_prod hpos_fac hne
  refine ⟨by rw [hval, hR_eq], by rw [hR_eq]; exact mul_pos (Real.exp_pos _) hprod_pos⟩

lemma Delta_rayHalf_eq {t : ℝ} (ht : 0 < t) :
    ModularForm.discriminant ⟨1 / 2 + (t : ℂ) * I, by simp [ht]⟩ = -((R_half t : ℂ) ^ 24) := by
  have h := (eta_half_eq_R_half ht).1
  have h24 : (cexp (-(π * I / 24)) * ModularForm.eta (1 / 2 + (t : ℂ) * I)) ^ 24 = (R_half t : ℂ) ^ 24 :=
    congrArg (· ^ 24) h
  rw [mul_pow, ← Complex.exp_nat_mul] at h24
  push_cast at h24
  have hexp : (24 : ℂ) * -(π * I / 24) = -(π * I) := by ring
  rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I] at h24
  change ModularForm.eta (1 / 2 + (t : ℂ) * I) ^ 24 = _
  linear_combination -h24

lemma Delta_rayOne_eq {t : ℝ} (ht : 0 < t) :
    ModularForm.discriminant ⟨1 + (t : ℂ) * I, by simp [ht]⟩ = (R_one t : ℂ) ^ 24 := by
  have h := (eta_one_eq_R_one ht).1
  have h24 : (cexp (-(π * I / 12)) * ModularForm.eta (1 + (t : ℂ) * I)) ^ 24 = (R_one t : ℂ) ^ 24 :=
    congrArg (· ^ 24) h
  rw [mul_pow, ← Complex.exp_nat_mul] at h24
  push_cast at h24
  have hexp : (24 : ℂ) * -(π * I / 12) = -(2 * π * I) := by ring
  rw [hexp, Complex.exp_neg, Complex.exp_two_pi_mul_I] at h24
  change ModularForm.eta (1 + (t : ℂ) * I) ^ 24 = _
  simpa using h24

/-- Any `1`-periodic `MDiff` `IsBoundedAtImInfty` function with real `q`-expansion coefficients is
real-valued on `Re(z) = 1/2` and `Re(z) = 1`! -/
lemma im_eq_zero_of_real_qExpansion {f : ℍ → ℂ} {c : ℕ → ℚ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (hfq : ∀ n, (qExpansion 1 f).coeff n = (c n : ℂ))
    {z : ℍ} (hq_im : (Periodic.qParam 1 z).im = 0) : (f z).im = 0 := by
  have hsum := hasSum_qExpansion one_pos hfper hfhol hfbdd z
  have hterm : ∀ n : ℕ, (((qExpansion 1 f).coeff n • Periodic.qParam 1 z ^ n)).im = 0 := fun n => by
    rw [hfq n, smul_eq_mul]
    have hq_real : Periodic.qParam 1 z = ((Periodic.qParam 1 z).re : ℂ) := Complex.ext rfl (by simp [hq_im])
    rw [hq_real, ← Complex.ofReal_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul]
    exact Complex.ofReal_im _
  have him_sum : HasSum (fun n : ℕ => ((qExpansion 1 f).coeff n • Periodic.qParam 1 z ^ n).im) (f z).im :=
    Complex.imCLM.hasSum hsum
  simp_rw [hterm] at him_sum
  exact him_sum.unique hasSum_zero

lemma qParam_im_zero_half {t : ℝ} (ht : 0 < t) :
    (Periodic.qParam 1 (⟨1 / 2 + (t : ℂ) * I, by simp [ht]⟩ : ℍ)).im = 0 := by
  simp only [Periodic.qParam, ofReal_one, div_one]
  have harg : 2 * π * I * (1 / 2 + (t : ℂ) * I) = π * I + ((-2 * π * t : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, neg_one_mul,
    Complex.neg_im, Complex.ofReal_im, neg_zero]

lemma qParam_im_zero_one {t : ℝ} (ht : 0 < t) :
    (Periodic.qParam 1 (⟨1 + (t : ℂ) * I, by simp [ht]⟩ : ℍ)).im = 0 := by
  simp only [Periodic.qParam, ofReal_one, div_one]
  have harg : 2 * π * I * (1 + (t : ℂ) * I) = 2 * π * I + ((-2 * π * t : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, ← Complex.ofReal_exp,
    Complex.ofReal_im]

lemma qParam_im_zero_rayH_half {b : ℝ} (hb : 0 < b) {y : ℝ} (hy : 0 < y) :
    (Periodic.qParam 1 (rayH (1 / 2) b hb y hy)).im = 0 := by
  have heq : (rayH (1 / 2) b hb y hy : ℂ) = 1 / 2 + ((b * y : ℝ) : ℂ) * I := by
    simp [rayH]
  simpa [Periodic.qParam, heq] using qParam_im_zero_half (mul_pos hb hy)

lemma qParam_im_zero_rayH_one {b : ℝ} (hb : 0 < b) {y : ℝ} (hy : 0 < y) :
    (Periodic.qParam 1 (rayH 1 b hb y hy)).im = 0 := by
  have heq : (rayH 1 b hb y hy : ℂ) = 1 + ((b * y : ℝ) : ℂ) * I := by
    simp [rayH]
  simpa [Periodic.qParam, heq] using qParam_im_zero_one (mul_pos hb hy)

lemma E2_im_zero_of_qParam_im_zero {z : ℍ} (hq : (Periodic.qParam 1 z).im = 0) : (E2 z).im = 0 :=
  im_eq_zero_of_real_qExpansion periodic_E2 E2_mdifferentiable isBoundedAtImInfty_E2
    qExpansion_E2_eq_cE2 hq

lemma E4_im_zero_of_qParam_im_zero {z : ℍ} (hq : (Periodic.qParam 1 z).im = 0) : (ModularForm.E₄ z).im = 0 :=
  im_eq_zero_of_real_qExpansion
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL)
    (ModularFormClass.holo ModularForm.E₄) (ModularFormClass.bdd_at_infty ModularForm.E₄)
    qExpansion_E4_eq_cE4 hq

lemma E6_im_zero_of_qParam_im_zero {z : ℍ} (hq : (Periodic.qParam 1 z).im = 0) : (ModularForm.E₆ z).im = 0 :=
  im_eq_zero_of_real_qExpansion
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆ one_mem_strictPeriods_SL)
    (ModularFormClass.holo ModularForm.E₆) (ModularFormClass.bdd_at_infty ModularForm.E₆)
    qExpansion_E6_eq_cE6 hq

lemma ofReal_re_of_im_zero {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z :=
  Complex.ext rfl (by simp [h])

lemma hasDerivAt_R_half {b : ℝ} (hb : 0 < b) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => R_half (b * t))
      (-(π * b / 12) * (E2 (rayH (1 / 2) b hb y hy)).re * R_half (b * y)) y := by
  have hd_eta := hasDerivAt_eta_rayH (x₀ := 1 / 2) hb hy
  have hd_c := hd_eta.const_mul (cexp (-(π * I / 24)))
  have hev : (fun t : ℝ => (R_half (b * t) : ℂ)) =ᶠ[𝓝 y]
      fun t : ℝ => cexp (-(π * I / 24)) * ModularForm.eta ((1 / 2 : ℝ) + ((b * t : ℝ) : ℂ) * I) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    have h1 := (eta_half_eq_R_half (mul_pos hb ht)).1
    simpa using h1.symm
  have hd_real_c := hd_c.congr_of_eventuallyEq hev
  have hE2_re : ((E2 (rayH (1 / 2) b hb y hy)).re : ℂ) = E2 (rayH (1 / 2) b hb y hy) :=
    ofReal_re_of_im_zero (E2_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half hb hy))
  have hR_eq : cexp (-(π * I / 24)) * ModularForm.eta (rayH (1 / 2) b hb y hy : ℂ) =
      (R_half (b * y) : ℂ) := by
    simpa [rayH] using (eta_half_eq_R_half (mul_pos hb hy)).1
  have hderiv_eq : cexp (-(π * I / 24)) *
      (-(π * b / 12 : ℂ) * E2 (rayH (1 / 2) b hb y hy) * ModularForm.eta (rayH (1 / 2) b hb y hy : ℂ)) =
      ((-(π * b / 12) * (E2 (rayH (1 / 2) b hb y hy)).re * R_half (b * y) : ℝ) : ℂ) := by
    push_cast
    rw [hE2_re, ← hR_eq]; ring
  rw [hderiv_eq] at hd_real_c
  exact hasDerivAt_real_of_complex hd_real_c

lemma hasDerivAt_R_one {b : ℝ} (hb : 0 < b) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => R_one (b * t))
      (-(π * b / 12) * (E2 (rayH 1 b hb y hy)).re * R_one (b * y)) y := by
  have hd_eta := hasDerivAt_eta_rayH (x₀ := 1) hb hy
  have hd_c := hd_eta.const_mul (cexp (-(π * I / 12)))
  have hev : (fun t : ℝ => (R_one (b * t) : ℂ)) =ᶠ[𝓝 y]
      fun t : ℝ => cexp (-(π * I / 12)) * ModularForm.eta ((1 : ℝ) + ((b * t : ℝ) : ℂ) * I) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    have h1 := (eta_one_eq_R_one (mul_pos hb ht)).1
    simpa using h1.symm
  have hd_real_c := hd_c.congr_of_eventuallyEq hev
  have hE2_re : ((E2 (rayH 1 b hb y hy)).re : ℂ) = E2 (rayH 1 b hb y hy) :=
    ofReal_re_of_im_zero (E2_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_one hb hy))
  have hR_eq : cexp (-(π * I / 12)) * ModularForm.eta (rayH 1 b hb y hy : ℂ) =
      (R_one (b * y) : ℂ) := by
    simpa [rayH] using (eta_one_eq_R_one (mul_pos hb hy)).1
  have hderiv_eq : cexp (-(π * I / 12)) *
      (-(π * b / 12 : ℂ) * E2 (rayH 1 b hb y hy) * ModularForm.eta (rayH 1 b hb y hy : ℂ)) =
      ((-(π * b / 12) * (E2 (rayH 1 b hb y hy)).re * R_one (b * y) : ℝ) : ℂ) := by
    push_cast
    rw [hE2_re, ← hR_eq]; ring
  rw [hderiv_eq] at hd_real_c
  exact hasDerivAt_real_of_complex hd_real_c

/-! ### Part 3: Positivity Bounds (`E₆(τ₃ y) > 0` for `y ≥ 1` and `E₄(1 + i y) > 0` for `y > 0`) -/

lemma sigma_five_le_pow_six (n : ℕ) : (σ 5 n : ℝ) ≤ (n : ℝ) ^ 6 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hcard : n.divisors.card ≤ n := by
    have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd => by
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)⟩
    calc n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
      _ = n := by simp
  rw [ArithmeticFunction.sigma_apply]
  push_cast
  calc ∑ d ∈ n.divisors, (d : ℝ) ^ 5
      ≤ ∑ _d ∈ n.divisors, (n : ℝ) ^ 5 := by
        refine Finset.sum_le_sum fun d hd => ?_
        exact pow_le_pow_left₀ (Nat.cast_nonneg d)
          (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd))) 5
    _ = (n.divisors.card : ℝ) * (n : ℝ) ^ 5 := by simp
    _ ≤ (n : ℝ) * (n : ℝ) ^ 5 := by gcongr
    _ = (n : ℝ) ^ 6 := by ring

lemma nat_pow_six_le_geom {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ^ 6 ≤ 64 * (12 : ℝ) ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) ^ 6 ≤ 12 * (k : ℝ) ^ 6 := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hratio : ((k : ℝ) + 1) / (k : ℝ) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hpow : (((k : ℝ) + 1) / (k : ℝ)) ^ 6 ≤ (3 / 2 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hratio 6
      rw [div_pow] at hpow
      have hnum : (3 / 2 : ℝ) ^ 6 ≤ 12 := by norm_num
      have hle := hpow.trans hnum
      rw [div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < k) 6)] at hle
      simpa [Nat.cast_succ] using hle
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hsub, pow_succ]
    calc ((k + 1 : ℕ) : ℝ) ^ 6 ≤ 12 * (k : ℝ) ^ 6 := hstep
      _ ≤ 12 * (64 * 12 ^ (k - 2)) := by linarith
      _ = 64 * (12 ^ (k - 2) * 12) := by ring

lemma E6_tau3_pos {y : ℝ} (hy : 1 ≤ y) :
    0 < (ModularForm.E₆ (rayH (1 / 2) (Real.sqrt 3 / 2)
      (div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos) y (by linarith))).re := by
  have hb3 : 0 < Real.sqrt 3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos
  set z := rayH (1 / 2) (Real.sqrt 3 / 2) hb3 y (by linarith)
  set r : ℝ := Real.exp (-(π * Real.sqrt 3 * y))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 / 200 := by
    have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
    have hsq3 : (1.73 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h543 : (5.43 : ℝ) < π * Real.sqrt 3 := by nlinarith
    have hexp_arg : 5.43 < π * Real.sqrt 3 * y := by nlinarith
    have he5 : (200 : ℝ) < Real.exp 5.43 := by
      have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h5 : (2.718 : ℝ) ^ 5 < Real.exp 5 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have h043 : (1.43 : ℝ) < Real.exp 0.43 := by linarith [Real.add_one_lt_exp (by norm_num : (0.43 : ℝ) ≠ 0)]
      have hmul := mul_lt_mul'' h5 h043 (by norm_num) (by norm_num)
      rw [← Real.exp_add, show (5 : ℝ) + 0.43 = 5.43 by norm_num] at hmul
      linarith [show (200 : ℝ) < 2.718 ^ 5 * 1.43 by norm_num]
    have hbig : (200 : ℝ) < Real.exp (π * Real.sqrt 3 * y) :=
      he5.trans (Real.exp_lt_exp.mpr hexp_arg)
    rw [show r = (Real.exp (π * Real.sqrt 3 * y))⁻¹ from Real.exp_neg _, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hbig
  have hq_val : Periodic.qParam 1 z = ((-r : ℝ) : ℂ) := by
    simp only [Periodic.qParam, ofReal_one, div_one, z, rayH_coe]
    have harg : 2 * π * I * ((1 / 2 : ℝ) + ((Real.sqrt 3 / 2 * y : ℝ) : ℂ) * I) =
        π * I + ((-(π * Real.sqrt 3 * y) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    simp [r]
  have hsum := hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆ one_mem_strictPeriods_SL)
    (ModularFormClass.holo ModularForm.E₆) (ModularFormClass.bdd_at_infty ModularForm.E₆) z
  have hre_sum : HasSum (fun n : ℕ => ((cE6 n : ℝ) * (-r) ^ n)) (ModularForm.E₆ z).re := by
    have h1 := Complex.reCLM.hasSum hsum
    refine h1.congr_fun fun n => ?_
    simp only [Complex.reCLM_apply, qExpansion_E6_eq_cE6 n, hq_val, smul_eq_mul]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Split off `n = 0` (`1`) and `n = 1` (`+504 r`) from tail `n ≥ 2`!
  have hshift := (hasSum_nat_add_iff' 2).mpr hre_sum
  have htail_bound : |∑' k : ℕ, (cE6 (k + 2) : ℝ) * (-r) ^ (k + 2)| < 1 := by
    have hmaj : Summable (fun k : ℕ => 504 * 64 * r ^ 2 * (12 * r) ^ k) := by
      have h12r : 12 * r < 1 := by linarith
      exact (summable_geometric_of_lt_one (by positivity) h12r).mul_left _
    have hle_term : ∀ k : ℕ, ‖(cE6 (k + 2) : ℝ) * (-r) ^ (k + 2)‖ ≤ 504 * 64 * r ^ 2 * (12 * r) ^ k := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos hr_pos]
      have hc : |(cE6 (k + 2) : ℝ)| = 504 * (σ 5 (k + 2) : ℝ) := by
        have hcz : cE6z (k + 2) = -504 * (σ 5 (k + 2) : ℤ) := by
          simp [cE6z, sigNat_eq_sigma]
        rw [cE6, hcz]
        push_cast
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 504),
          abs_of_nonneg (Nat.cast_nonneg _)]
      rw [hc]
      have hsig : (σ 5 (k + 2) : ℝ) ≤ 64 * (12 : ℝ) ^ k := by
        have h1 := sigma_five_le_pow_six (k + 2)
        have h2 := nat_pow_six_le_geom (n := k + 2) (by omega)
        simpa using h1.trans h2
      have hrk : r ^ (k + 2) = r ^ 2 * r ^ k := by rw [pow_add]; ring
      rw [hrk, mul_pow]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsig (by norm_num : (0 : ℝ) ≤ 504))
        (by positivity : 0 ≤ r ^ 2 * r ^ k)
      linarith
    have hsumm : Summable (fun k : ℕ => (cE6 (k + 2) : ℝ) * (-r) ^ (k + 2)) :=
      hmaj.of_norm_bounded hle_term
    have hnorm : |∑' k : ℕ, (cE6 (k + 2) : ℝ) * (-r) ^ (k + 2)| ≤
        ∑' k : ℕ, ‖(cE6 (k + 2) : ℝ) * (-r) ^ (k + 2)‖ := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm.norm
    have htsum_le := hsumm.norm.tsum_le_tsum hle_term hmaj
    have hgeom_val : ∑' k : ℕ, 504 * 64 * r ^ 2 * (12 * r) ^ k =
        504 * 64 * r ^ 2 * (1 - 12 * r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    have hlt1 : 504 * 64 * r ^ 2 * (1 - 12 * r)⁻¹ < 1 := by
      have h12r : 0 < 1 - 12 * r := by linarith
      rw [← div_eq_mul_inv, div_lt_one h12r]
      have hr2 : r ^ 2 < (1 / 200 : ℝ) ^ 2 := pow_lt_pow_left₀ hr_lt hr_pos.le (by norm_num)
      nlinarith
    exact (hnorm.trans htsum_le).trans_lt (hgeom_val ▸ hlt1)
  have hsum_eq : (ModularForm.E₆ z).re =
      (1 + 504 * r) + ∑' k : ℕ, (cE6 (k + 2) : ℝ) * (-r) ^ (k + 2) := by
    have h01 : ∑ i ∈ Finset.range 2, (cE6 i : ℝ) * (-r) ^ i = 1 + 504 * r := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : (cE6 0 : ℝ) = 1 := by norm_num [cE6, cE6z]
      have h1 : (cE6 1 : ℝ) = -504 := by
        have hz : cE6z 1 = -504 := by decide
        simp [cE6, hz]
      rw [h0, h1]; ring
    have ht := hshift.tsum_eq
    linarith
  rw [hsum_eq]
  linarith [(abs_lt.mp htail_bound).1]

lemma E4_rayOne_pos {t : ℝ} (ht : 0 < t) :
    0 < (ModularForm.E₄ (⟨1 + (t : ℂ) * I, by simp [ht]⟩ : ℍ)).re := by
  set z : ℍ := ⟨1 + (t : ℂ) * I, by simp [ht]⟩
  set r : ℝ := Real.exp (-2 * π * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hq : Periodic.qParam 1 z = (r : ℂ) := by
    simp only [Periodic.qParam, ofReal_one, div_one, z]
    have harg : 2 * π * I * (1 + (t : ℂ) * I) = 2 * π * I + ((-2 * π * t : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, ← Complex.ofReal_exp]
  have hsum := hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL)
    (ModularFormClass.holo ModularForm.E₄) (ModularFormClass.bdd_at_infty ModularForm.E₄) z
  have hre : HasSum (fun n : ℕ => (cE4 n : ℝ) * r ^ n) (ModularForm.E₄ z).re := by
    refine (Complex.reCLM.hasSum hsum).congr_fun fun n => ?_
    simp only [Complex.reCLM_apply, qExpansion_E4_eq_cE4 n, hq, smul_eq_mul]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnn : ∀ n : ℕ, 0 ≤ (cE4 n : ℝ) * r ^ n := fun n => by
    apply mul_nonneg _ (pow_nonneg hr_pos.le n)
    unfold cE4 cE4z
    split_ifs
    · norm_num
    · positivity
  have hle := hre.tsum_eq ▸ Summable.le_tsum hre.summable 0 (fun n _ => hnn n)
  have h0 : (cE4 0 : ℝ) * r ^ 0 = 1 := by simp [cE4, cE4z]
  linarith

/-! ### Part 4: Exact Boundary Values of `E₂` at `τ₃ 1`, `w₃ 1`, `τ₁ 1`, `2 τ₁ 1` -/

lemma E2_tau3_one : E2 (tau3H 1 one_pos) = 2 * (Real.sqrt 3 : ℂ) / π := by
  let z := tau3H 1 one_pos
  have hz_sq : (z : ℂ) ^ 2 = (z : ℂ) - 1 := by
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    change ((1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2) ^ 2 =
      (1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2 - 1
    push_cast; linear_combination (I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * I_sq
  have hTS_smul : (T * S) • z = z := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    have hTS : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have h00 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by rw [hTS]; rfl
    have h01 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := by rw [hTS]; rfl
    have h10 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by rw [hTS]; rfl
    have h11 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by rw [hTS]; rfl
    simp only [h00, h01, h10, h11]
    push_cast
    field_simp [z.ne_zero]; linear_combination -hz_sq
  have hsl : (E2 ∣[(2 : ℤ)] (T * S)) z = E2 z - (1 / (2 * riemannZeta 2)) * (2 * π * I / (z : ℂ)) := by
    rw [sl_slash_mul, E2_T_invariant]
    have h := congrFun (E2_slash_action S) z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2_S] at h
    exact h
  have hden : denom (mapSLR (T * S)) z = (z : ℂ) := by
    rw [denom_SL_eq]
    have hTS : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have h10 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by rw [hTS]; rfl
    have h11 : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by rw [hTS]; rfl
    rw [h10, h11]; simp
  rw [SL_slash_apply, hTS_smul, hden, riemannZeta_two, zpow_neg, zpow_ofNat] at hsl
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (1 - (z : ℂ) ^ 2) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im (by linear_combination -h0 - hz_sq : (z : ℂ) = 2)
    simp at him
    exact z.2.ne' him
  have heq1 : E2 z * (1 - (z : ℂ) ^ 2) = -(6 * I / π) * (z : ℂ) := by
    field_simp [hpi, z.ne_zero] at hsl ⊢
    linear_combination hsl
  have hfac : 1 - (z : ℂ) ^ 2 = -((Real.sqrt 3 : ℂ) * I) * (z : ℂ) := by
    rw [hz_sq]
    change 1 - ((1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2 - 1) =
      -((Real.sqrt 3 : ℂ) * I) * ((1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2)
    push_cast
    ring_nf; rw [h3, I_sq]; ring
  rw [hfac] at heq1
  have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcancel : -((Real.sqrt 3 : ℂ) * I) * (z : ℂ) ≠ 0 := by
    simp [hsqrt3_ne, I_ne_zero, z.ne_zero]
  apply mul_right_cancel₀ hcancel
  rw [heq1]
  field_simp [hpi, hsqrt3_ne]
  ring_nf; rw [h3]; ring

lemma E2_w3_one :
    E2 (⟨1 / 2 + (1 / (2 * Real.sqrt 3) : ℝ) * I, by simp⟩ : ℍ) =
    6 * (Real.sqrt 3 : ℂ) / π := by
  let w : ℍ := ⟨1 / 2 + (1 / (2 * Real.sqrt 3) : ℝ) * I, by simp⟩
  let w' : ℍ := ⟨-1 / 2 + (1 / (2 * Real.sqrt 3) : ℝ) * I, by simp⟩
  have hw_T : T • w' = w := by
    ext
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    simp only [w, w']; push_cast; ring
  have hE2_w : E2 w = E2 w' := by
    have h := congrFun E2_T_invariant w'
    rw [SL_slash_apply, hw_T, denom_T_eq_one] at h
    simpa using h
  have hS_w' : S • w' = T • tau3H 1 one_pos := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.modular_T_smul]
    simp only [ModularGroup.S, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      UpperHalfPlane.coe_vadd]
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast
    field_simp [w'.ne_zero]
    simp only [w', tau3H, UpperHalfPlane.coe_mk, OMA.S_mo_258206.τ₃]
    push_cast
    field_simp [hsq3]
    ring_nf; rw [h3, I_sq]; ring
  have hE2_S := congrFun (E2_slash_action S) w'
  rw [SL_slash_apply, hS_w', ModularGroup.denom_S, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    D2_S, riemannZeta_two, zpow_neg, zpow_ofNat] at hE2_S
  have hE2_Ttau : E2 (T • tau3H 1 one_pos) = E2 (tau3H 1 one_pos) := by
    have h := congrFun E2_T_invariant (tau3H 1 one_pos)
    rw [SL_slash_apply, denom_T_eq_one] at h
    simpa using h
  rw [hE2_Ttau, E2_tau3_one, ← hE2_w] at hE2_S
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hw'_inv : (w' : ℂ)⁻¹ = -(3 + (Real.sqrt 3 : ℂ) * I) / 2 := by
    have hmul : (w' : ℂ) * (-(3 + (Real.sqrt 3 : ℂ) * I) / 2) = 1 := by
      simp only [w']
      push_cast; field_simp [hsq3]; ring_nf; rw [h3, I_sq]; ring
    exact inv_eq_of_mul_eq_one_right hmul
  have hw'_inv2 : ((w' : ℂ) ^ 2)⁻¹ = 3 / 2 + (3 * (Real.sqrt 3 : ℂ) / 2) * I := by
    rw [← inv_pow, hw'_inv]
    ring_nf; rw [h3, I_sq]; ring
  rw [hw'_inv2, div_eq_mul_inv (2 * π * I), hw'_inv] at hE2_S
  have hL : (2 * (Real.sqrt 3 : ℂ) / π) * (3 / 2 + 3 * (Real.sqrt 3 : ℂ) / 2 * I) =
      (3 * (Real.sqrt 3 : ℂ) + 9 * I) / π := by
    field_simp [hpi]; ring_nf; rw [h3]; ring
  have hR : (1 / (2 * ((π : ℂ) ^ 2 / 6))) * (2 * π * I * (-(3 + (Real.sqrt 3 : ℂ) * I) / 2)) =
      (3 * (Real.sqrt 3 : ℂ) - 9 * I) / π := by
    field_simp [hpi]; ring_nf; rw [I_sq]; ring
  rw [hL, hR] at hE2_S
  linear_combination -hE2_S

lemma E2_tau1_one_and_two_tau1_one :
    E2 (tau1H 1 one_pos) = 6 / π ∧
    E2 (scaleH 2 two_pos (tau1H 1 one_pos)) = 3 / π := by
  let z := tau1H 1 one_pos
  let z2 := scaleH 2 two_pos z
  have hS_z : S • z = (T⁻¹ * T⁻¹) • z2 := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    have hT2 : ((T⁻¹ * T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -2; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have h00 : ((T⁻¹ * T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by rw [hT2]; rfl
    have h01 : ((T⁻¹ * T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -2 := by rw [hT2]; rfl
    have h10 : ((T⁻¹ * T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by rw [hT2]; rfl
    have h11 : ((T⁻¹ * T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by rw [hT2]; rfl
    simp only [ModularGroup.S, h00, h01, h10, h11,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast
    field_simp [z.ne_zero]
    simp only [z, z2, tau1H, scaleH, UpperHalfPlane.coe_mk, OMA.S_mo_258206.τ₁]
    norm_num; ring_nf; rw [I_sq]; ring
  have hE2_Tinv : E2 ((T⁻¹ * T⁻¹) • z2) = E2 z2 := by
    have hT1 : E2 ∣[(2 : ℤ)] T⁻¹ = E2 := by
      calc E2 ∣[(2 : ℤ)] T⁻¹ = (E2 ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] T⁻¹ := by rw [E2_T_invariant]
        _ = E2 ∣[(2 : ℤ)] (T * T⁻¹) := (sl_slash_mul 2 E2 T T⁻¹).symm
        _ = E2 := by simp
    have hTinv : E2 ∣[(2 : ℤ)] (T⁻¹ * T⁻¹) = E2 := by
      rw [sl_slash_mul, hT1, hT1]
    have h := congrFun hTinv z2
    rw [SL_slash_apply] at h
    have hT2 : ((T⁻¹ * T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -2; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have hd : denom (mapSLR (T⁻¹ * T⁻¹)) z2 = 1 := by
      rw [denom_SL_eq]
      have h10 : ((T⁻¹ * T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by rw [hT2]; rfl
      have h11 : ((T⁻¹ * T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by rw [hT2]; rfl
      rw [h10, h11]; simp
    rw [hd, one_zpow, mul_one] at h
    exact h
  have hsl := congrFun (E2_slash_action S) z
  rw [SL_slash_apply, hS_z, hE2_Tinv, ModularGroup.denom_S, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, D2_S, riemannZeta_two, zpow_neg, zpow_ofNat] at hsl
  have hz_inv : (z : ℂ)⁻¹ = 1 - I := by
    refine inv_eq_of_mul_eq_one_right ?_
    change ((1 + (1 : ℕ) * I) / 2) * (1 - I) = 1
    push_cast; linear_combination -(1 / 2 : ℂ) * I_sq
  have hz_inv2 : ((z : ℂ) ^ 2)⁻¹ = -2 * I := by
    rw [← inv_pow, hz_inv]; ring_nf; rw [I_sq]; ring
  rw [hz_inv2, div_eq_mul_inv (2 * π * I), hz_inv] at hsl
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hR : (1 / (2 * ((π : ℂ) ^ 2 / 6))) * (2 * π * I * (1 - I)) =
      ((6 / π : ℝ) : ℂ) + ((6 / π : ℝ) : ℂ) * I := by
    push_cast; field_simp [hpi]; ring_nf; rw [I_sq]; ring
  rw [hR] at hsl
  have heq : E2 z2 * (-2 * I) = E2 z - ((6 / π : ℝ) : ℂ) - ((6 / π : ℝ) : ℂ) * I := by
    linear_combination hsl
  -- Both `E2 z` and `E2 z2` are real (`im = 0`)!
  have hz_im : (E2 z).im = 0 := by
    have hz_eq : z = ⟨1 / 2 + (1 / 2 : ℝ) * I, by simp⟩ := by
      ext; change (1 + (1 : ℕ) * I) / 2 = 1 / 2 + (1 / 2 : ℝ) * I; push_cast; ring
    rw [hz_eq]; exact E2_im_zero_of_qParam_im_zero (qParam_im_zero_half (by norm_num))
  have hz2_im : (E2 z2).im = 0 := by
    have hz2_eq : z2 = ⟨1 + (1 : ℝ) * I, by simp⟩ := by
      ext; change 2 * ((1 + (1 : ℕ) * I) / 2) = 1 + (1 : ℝ) * I; push_cast; ring
    rw [hz2_eq]; exact E2_im_zero_of_qParam_im_zero (qParam_im_zero_one one_pos)
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
    hz_im, hz2_im, re_ofNat, im_ofNat, neg_re, neg_im] at hre him
  dsimp only [z, z2] at hre him
  constructor
  · apply Complex.ext
    · rw [show (6 / (π : ℂ)) = ((6 / π : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; linarith
    · rw [show (6 / (π : ℂ)) = ((6 / π : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im, hz_im]
  · apply Complex.ext
    · rw [show (3 / (π : ℂ)) = ((3 / π : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      have h63 : 6 / π = 2 * (3 / π) := by ring
      linarith
    · rw [show (3 / (π : ℂ)) = ((3 / π : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im, hz2_im]

/-! ### Part 5: CASE III (`a = 1/6`) Exact Evaluation & Algebraicity -/

theorem caseIII_eval_and_alg (N : ℕ) (hN : 1 < N) (α : ℂ)
    (hα : 16 * 432 * α * (1 + α) = -OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₃ N))
    (hα_re : 0 < α.re) :
    IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (OMA.S_mo_258206.F (1 / 6) (-α)) := by
  have hN_pos : 0 < N := by omega
  refine ⟨isAlgebraic_αIII N hN_pos α hα, ?_⟩
  set b : ℝ := Real.sqrt 3 / 2
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos
  let zH : ∀ y : ℝ, 0 < y → ℍ := fun y hy => rayH (1 / 2) b hb y hy
  let R : ℝ → ℝ := fun y => R_half (b * y)
  let φ : ℝ → ℝ := fun y => R y ^ 2
  let e₂ : ℝ → ℝ := fun y => if hy : 0 < y then (E2 (zH y hy)).re else 0
  let e₄ : ℝ → ℝ := fun y => if hy : 0 < y then (ModularForm.E₄ (zH y hy)).re else 0
  let e₆ : ℝ → ℝ := fun y => if hy : 0 < y then (ModularForm.E₆ (zH y hy)).re else 0
  let u : ℝ → ℝ := fun y => (e₆ y / (24 * Real.sqrt 3 * R y ^ 12) - 1) / 2
  have hR_pos : ∀ y > 0, 0 < R y := fun y hy => (eta_half_eq_R_half (mul_pos hb hy)).2
  have hφ_pos : ∀ y > 0, 0 < φ y := fun y hy => sq_pos_of_pos (hR_pos y hy)
  have hE2_re : ∀ y (hy : 0 < y), (e₂ y : ℂ) = E2 (zH y hy) := fun y hy => by
    simp only [e₂, dif_pos hy]
    exact ofReal_re_of_im_zero (E2_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half hb hy))
  have hE4_re : ∀ y (hy : 0 < y), (e₄ y : ℂ) = ModularForm.E₄ (zH y hy) := fun y hy => by
    simp only [e₄, dif_pos hy]
    exact ofReal_re_of_im_zero (E4_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half hb hy))
  have hE6_re : ∀ y (hy : 0 < y), (e₆ y : ℂ) = ModularForm.E₆ (zH y hy) := fun y hy => by
    simp only [e₆, dif_pos hy]
    exact ofReal_re_of_im_zero (E6_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half hb hy))
  -- Derivatives of `R, e₂, e₄, e₆` for all `y > 0`
  have hdR : ∀ y > 0, HasDerivAt R (-(π * Real.sqrt 3 / 24) * e₂ y * R y) y := by
    intro y hy
    have h := hasDerivAt_R_half hb hy
    have he : (E2 (rayH (1 / 2) b hb y hy)).re = e₂ y := by simp [e₂, zH, dif_pos hy]
    rw [he] at h
    exact h.congr_deriv (by simp only [b]; ring)
  have hde₂ : ∀ y > 0, HasDerivAt e₂ (-(π * Real.sqrt 3 / 12) * (e₂ y ^ 2 - e₄ y)) y := by
    intro y hy
    have hc := hasDerivAt_rayH (x₀ := 1 / 2) E2_mdifferentiable hb hy
    have hev : (fun t : ℝ => (e₂ t : ℂ)) =ᶠ[𝓝 y]
        fun t : ℝ => (E2 ∘ ofComplex) ((1 / 2 : ℝ) + ((b * t : ℝ) : ℂ) * I) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [hE2_re t ht, Function.comp_apply]
      change E2 (zH t ht) = E2 (ofComplex (zH t ht : ℂ))
      rw [ofComplex_apply_of_im_pos (zH t ht).2]
    have hc' := hc.congr_of_eventuallyEq hev
    rw [ramanujan_D_E2, ← hE2_re y hy, ← hE4_re y hy] at hc'
    have hval : -(2 * π * b : ℂ) * (((e₂ y : ℂ) ^ 2 - (e₄ y : ℂ)) / 12) =
        ((-(π * Real.sqrt 3 / 12) * (e₂ y ^ 2 - e₄ y) : ℝ) : ℂ) := by
      simp only [b]; push_cast; ring
    rw [hval] at hc'
    exact hasDerivAt_real_of_complex hc'
  have hde₄ : ∀ y > 0, HasDerivAt e₄ (-(π * Real.sqrt 3 / 3) * (e₂ y * e₄ y - e₆ y)) y := by
    intro y hy
    have hc := hasDerivAt_rayH (x₀ := 1 / 2) (ModularFormClass.holo ModularForm.E₄) hb hy
    have hev : (fun t : ℝ => (e₄ t : ℂ)) =ᶠ[𝓝 y]
        fun t : ℝ => ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) ((1 / 2 : ℝ) + ((b * t : ℝ) : ℂ) * I) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [hE4_re t ht, Function.comp_apply]
      change ModularForm.E₄ (zH t ht) = ModularForm.E₄ (ofComplex (zH t ht : ℂ))
      rw [ofComplex_apply_of_im_pos (zH t ht).2]
    have hc' := hc.congr_of_eventuallyEq hev
    rw [ramanujan_D_E4, ← hE2_re y hy, ← hE4_re y hy, ← hE6_re y hy] at hc'
    have hval : -(2 * π * b : ℂ) * (((e₂ y : ℂ) * (e₄ y : ℂ) - (e₆ y : ℂ)) / 3) =
        ((-(π * Real.sqrt 3 / 3) * (e₂ y * e₄ y - e₆ y) : ℝ) : ℂ) := by
      simp only [b]; push_cast; ring
    rw [hval] at hc'
    exact hasDerivAt_real_of_complex hc'
  have hde₆ : ∀ y > 0, HasDerivAt e₆ (-(π * Real.sqrt 3 / 2) * (e₂ y * e₆ y - e₄ y ^ 2)) y := by
    intro y hy
    have hc := hasDerivAt_rayH (x₀ := 1 / 2) (ModularFormClass.holo ModularForm.E₆) hb hy
    have hev : (fun t : ℝ => (e₆ t : ℂ)) =ᶠ[𝓝 y]
        fun t : ℝ => ((ModularForm.E₆ : ℍ → ℂ) ∘ ofComplex) ((1 / 2 : ℝ) + ((b * t : ℝ) : ℂ) * I) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [hE6_re t ht, Function.comp_apply]
      change ModularForm.E₆ (zH t ht) = ModularForm.E₆ (ofComplex (zH t ht : ℂ))
      rw [ofComplex_apply_of_im_pos (zH t ht).2]
    have hc' := hc.congr_of_eventuallyEq hev
    rw [ramanujan_D_E6, ← hE2_re y hy, ← hE4_re y hy, ← hE6_re y hy] at hc'
    have hval : -(2 * π * b : ℂ) * (((e₂ y : ℂ) * (e₆ y : ℂ) - (e₄ y : ℂ) ^ 2) / 2) =
        ((-(π * Real.sqrt 3 / 2) * (e₂ y * e₆ y - e₄ y ^ 2) : ℝ) : ℂ) := by
      simp only [b]; push_cast; ring
    rw [hval] at hc'
    exact hasDerivAt_real_of_complex hc'
  -- Fundamental algebraic relation: `e₆ y ^ 2 - e₄ y ^ 3 = 1728 * R y ^ 24`
  have hdisc : ∀ y > 0, e₆ y ^ 2 - e₄ y ^ 3 = 1728 * R y ^ 24 := by
    intro y hy
    have h1 := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (zH y hy)
    have h2 : ModularForm.discriminant (zH y hy) = -((R y : ℂ) ^ 24) := by
      simpa [zH, rayH, R] using Delta_rayHalf_eq (mul_pos hb hy)
    rw [h2, ← hE4_re y hy, ← hE6_re y hy] at h1
    have h1' : (((e₆ y ^ 2 - e₄ y ^ 3 : ℝ) : ℂ)) = ((1728 * R y ^ 24 : ℝ) : ℂ) := by
      push_cast; linear_combination 1728 * h1
    exact_mod_cast h1'
  -- `e₆ y > 0` for `y ≥ 1`, `e₄ 1 = 0`, and `e₄ y > 0` for `y > 1`
  have he₆_pos : ∀ y ≥ 1, 0 < e₆ y := fun y hy => by
    simp only [e₆, dif_pos (by linarith : 0 < y), zH]
    exact E6_tau3_pos hy
  have hz1_eq : zH 1 one_pos = tau3H 1 one_pos := by
    ext; change (1 / 2 : ℝ) + ((Real.sqrt 3 / 2 * 1 : ℝ) : ℂ) * I =
      (1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2
    push_cast; ring
  have he₄_1 : e₄ 1 = 0 := by
    simp only [e₄, dif_pos one_pos, hz1_eq, E4_tau3_one, zero_re]
  have he₄_pos : ∀ y > 1, 0 < e₄ y := by
    have hcont : ContinuousOn e₄ (Set.Ici 1) := fun y hy =>
      (hde₄ y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
    have hd1 : HasDerivAt e₄ ((π * Real.sqrt 3 / 3) * e₆ 1) 1 := by
      have h := hde₄ 1 one_pos; rw [he₄_1] at h; exact h.congr_deriv (by ring)
    have hpos_near : ∃ δ > 0, ∀ t ∈ Set.Ioc 1 (1 + δ), 0 < e₄ t := by
      have hd1_pos : 0 < (π * Real.sqrt 3 / 3) * e₆ 1 := by
        exact mul_pos (div_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))) (by norm_num))
          (he₆_pos 1 le_rfl)
      have hev := hd1.tendsto_slope_zero_right.eventually
        (Ioi_mem_nhds (by linarith : (π * Real.sqrt 3 / 3) * e₆ 1 / 2 < (π * Real.sqrt 3 / 3) * e₆ 1))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, h⟩
      refine ⟨δ / 2, half_pos hδ, fun t ht => ?_⟩
      have hsub_pos : 0 < t - 1 := by linarith [ht.1]
      have hsub_lt : dist (t - 1) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hsub_pos]; linarith [ht.2]
      have h1 := h hsub_lt hsub_pos
      rw [he₄_1, sub_zero, smul_eq_mul, add_sub_cancel] at h1
      have h2 := mul_lt_mul_of_pos_left h1 hsub_pos
      rw [← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul] at h2
      nlinarith
    refine pos_of_pos_nhds_and_zero_deriv_pos hcont hpos_near ?_
    intro y hy hzero
    refine ⟨(π * Real.sqrt 3 / 3) * e₆ y,
      mul_pos (div_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))) (by norm_num))
        (he₆_pos y hy.le), ?_⟩
    have h := hde₄ y (by linarith); rw [hzero] at h; exact h.congr_deriv (by ring)
  -- Express `u (1+u)` and verify `u 1 = 0`, `u y > 0` for `y > 1`
  have hu_mul : ∀ y > 0, u y * (1 + u y) = e₄ y ^ 3 / (6912 * R y ^ 24) := by
    intro y hy
    have hRne : R y ≠ 0 := (hR_pos y hy).ne'
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hd := hdisc y hy
    simp only [u]
    field_simp [hRne, hsq3ne]
    calc (e₆ y - 24 * Real.sqrt 3 * R y ^ 12) * (24 * Real.sqrt 3 * R y ^ 12 * 2 + (e₆ y - 24 * Real.sqrt 3 * R y ^ 12)) * 6912
        = 6912 * (e₆ y ^ 2 - 576 * Real.sqrt 3 ^ 2 * R y ^ 24) := by ring
      _ = 6912 * (e₆ y ^ 2 - 1728 * R y ^ 24) := by rw [h3]; ring
      _ = 6912 * e₄ y ^ 3 := by linarith
      _ = 24 ^ 2 * Real.sqrt 3 ^ 2 * 2 ^ 2 * e₄ y ^ 3 := by rw [h3]; ring
  have hu1 : u 1 = 0 := by
    have h6sq : e₆ 1 ^ 2 = (24 * Real.sqrt 3 * R 1 ^ 12) ^ 2 := by
      have hd := hdisc 1 one_pos
      rw [he₄_1] at hd
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc e₆ 1 ^ 2 = 1728 * R 1 ^ 24 := by linarith
        _ = 576 * Real.sqrt 3 ^ 2 * R 1 ^ 24 := by rw [h3]; ring
        _ = (24 * Real.sqrt 3 * R 1 ^ 12) ^ 2 := by ring
    have hpos_r : 0 < 24 * Real.sqrt 3 * R 1 ^ 12 :=
      mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (pow_pos (hR_pos 1 one_pos) 12)
    have h6eq : e₆ 1 = 24 * Real.sqrt 3 * R 1 ^ 12 := by
      nlinarith [he₆_pos 1 le_rfl]
    simp only [u]
    rw [h6eq, div_self hpos_r.ne', sub_self, zero_div]
  have hu_pos : ∀ y > 1, 0 < u y := by
    intro y hy
    have h6sq : (24 * Real.sqrt 3 * R y ^ 12) ^ 2 < e₆ y ^ 2 := by
      have hd := hdisc y (by linarith)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have he4_3 : 0 < e₄ y ^ 3 := pow_pos (he₄_pos y hy) 3
      have h24 : (24 * Real.sqrt 3 * R y ^ 12) ^ 2 = 1728 * R y ^ 24 := by
        calc (24 * Real.sqrt 3 * R y ^ 12) ^ 2 = 576 * Real.sqrt 3 ^ 2 * R y ^ 24 := by ring
          _ = 1728 * R y ^ 24 := by rw [h3]; ring
      linarith
    have hpos_r : 0 < 24 * Real.sqrt 3 * R y ^ 12 :=
      mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (pow_pos (hR_pos y (by linarith)) 12)
    have h6gt : 24 * Real.sqrt 3 * R y ^ 12 < e₆ y := by nlinarith [he₆_pos y hy.le]
    simp only [u]
    have hdiv : 1 < e₆ y / (24 * Real.sqrt 3 * R y ^ 12) := (one_lt_div hpos_r).mpr h6gt
    linarith
  -- Derivative of `u`: `u' y = (π / 96) * e₄ y ^ 2 / R y ^ 12` for all `y > 0`
  have hdu : ∀ y > 0, HasDerivAt u ((π / 96) * (e₄ y ^ 2 / R y ^ 12)) y := by
    intro y hy
    have hRne : R y ≠ 0 := (hR_pos y hy).ne'
    have hsq3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hdR12 : HasDerivAt (fun t => R t ^ 12)
        (-(π * Real.sqrt 3 / 2) * e₂ y * R y ^ 12) y :=
      ((hdR y hy).pow 12).congr_deriv (by ring)
    have hd_div := (hde₆ y hy).div (hdR12.const_mul (24 * Real.sqrt 3))
      (mul_ne_zero (mul_ne_zero (by norm_num) hsq3ne) (pow_ne_zero 12 hRne))
    have hdu' := (hd_div.sub_const 1).div_const 2
    refine hdu'.congr_deriv ?_
    field_simp [hRne, hsq3ne]; ring
  -- Check ODE (E1) and (E2) with `K = 3 * 2^(1/3) * π`
  set K : ℝ := 3 * (2 : ℝ) ^ (1 / 3 : ℝ) * π
  have hK : 0 < K := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)) Real.pi_pos
  have hu_ode : ∀ y > 1, HasDerivAt u (K * φ y ^ 2 * (u y * (1 + u y)) ^ ((1 / 6 : ℝ) + 1 / 2)) y := by
    intro y hy
    refine (hdu y (by linarith)).congr_deriv ?_
    rw [hu_mul y (by linarith), show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num]
    have hR_pos' : 0 < R y := hR_pos y (by linarith)
    have he4_pos' : 0 < e₄ y := he₄_pos y hy
    rw [Real.div_rpow (pow_nonneg he4_pos'.le 3) (by positivity)]
    have hnum : (e₄ y ^ 3) ^ (2 / 3 : ℝ) = e₄ y ^ 2 := by
      rw [← Real.rpow_natCast (e₄ y) 3, ← Real.rpow_mul he4_pos'.le]
      norm_num
    have hden : (6912 * R y ^ 24) ^ (2 / 3 : ℝ) = 288 * (2 : ℝ) ^ (1 / 3 : ℝ) * R y ^ 16 := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have hR24 : (R y ^ 24) ^ (2 / 3 : ℝ) = R y ^ 16 := by
        rw [← Real.rpow_natCast (R y) 24, ← Real.rpow_mul hR_pos'.le]; norm_num
      have h6912 : (6912 : ℝ) ^ (2 / 3 : ℝ) = 288 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (6912 : ℝ) = 12 ^ 3 * 2 ^ 2 by norm_num,
          Real.mul_rpow (by norm_num) (by norm_num),
          ← Real.rpow_natCast (12 : ℝ) 3, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
        push_cast
        rw [show (3 : ℝ) * (2 / 3) = 2 by norm_num, show (2 : ℝ) * (2 / 3) = 1 + 1 / 3 by norm_num,
          Real.rpow_add two_pos, Real.rpow_one]
        norm_num; ring
      rw [hR24, h6912]
    rw [hnum, hden]
    simp only [K, φ]
    have h2ne : (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hRne : R y ≠ 0 := hR_pos'.ne'
    field_simp [h2ne, hRne]; ring
  have hdφ : ∀ y > 0, HasDerivAt φ (-(π * Real.sqrt 3 / 12) * e₂ y * φ y) y := by
    intro y hy
    exact ((hdR y hy).pow 2).congr_deriv (by simp only [φ]; ring)
  have hφ_d1 : HasDerivWithinAt φ (-(φ 1) / 2) (Set.Ici 1) 1 := by
    have he2_1 : e₂ 1 = 2 * Real.sqrt 3 / π := by
      simp only [e₂, dif_pos one_pos, hz1_eq, E2_tau3_one]
      rw [show (2 * (Real.sqrt 3 : ℂ) / (π : ℂ)) = ((2 * Real.sqrt 3 / π : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    refine ((hdφ 1 one_pos).congr_deriv ?_).hasDerivWithinAt
    rw [he2_1]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [Real.pi_ne_zero]
    ring_nf; rw [h3]; ring
  have hφ_ode : ∀ y > 1, HasDerivAt (fun t => deriv φ t / φ t ^ 2)
      (-((1 / 6 : ℝ) ^ 2 * K ^ 2 * φ y ^ 3 * (u y * (1 + u y)) ^ (2 * (1 / 6 : ℝ)))) y := by
    intro y hy
    have hev : (fun t => deriv φ t / φ t ^ 2) =ᶠ[𝓝 y] fun t => -(π * Real.sqrt 3 / 12) * (e₂ t / φ t) := by
      filter_upwards [Ioi_mem_nhds (by linarith : 0 < y)] with t ht
      rw [(hdφ t ht).deriv]
      have hφne : φ t ≠ 0 := (hφ_pos t ht).ne'
      field_simp [hφne]
    have hd_div := (hde₂ y (by linarith)).div (hdφ y (by linarith)) (hφ_pos y (by linarith)).ne'
    have hd_all := (hd_div.const_mul (-(π * Real.sqrt 3 / 12))).congr_of_eventuallyEq hev
    refine hd_all.congr_deriv ?_
    rw [hu_mul y (by linarith), show 2 * (1 / 6 : ℝ) = 1 / 3 by norm_num]
    have hR_pos' : 0 < R y := hR_pos y (by linarith)
    have he4_pos' : 0 < e₄ y := he₄_pos y hy
    rw [Real.div_rpow (pow_nonneg he4_pos'.le 3) (by positivity)]
    have hnum : (e₄ y ^ 3) ^ (1 / 3 : ℝ) = e₄ y := by
      rw [← Real.rpow_natCast (e₄ y) 3, ← Real.rpow_mul he4_pos'.le]; norm_num
    have hden : (6912 * R y ^ 24) ^ (1 / 3 : ℝ) = 12 * (2 : ℝ) ^ (2 / 3 : ℝ) * R y ^ 8 := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have hR24 : (R y ^ 24) ^ (1 / 3 : ℝ) = R y ^ 8 := by
        rw [← Real.rpow_natCast (R y) 24, ← Real.rpow_mul hR_pos'.le]; norm_num
      have h6912 : (6912 : ℝ) ^ (1 / 3 : ℝ) = 12 * (2 : ℝ) ^ (2 / 3 : ℝ) := by
        rw [show (6912 : ℝ) = 12 ^ 3 * 2 ^ 2 by norm_num,
          Real.mul_rpow (by norm_num) (by norm_num),
          ← Real.rpow_natCast (12 : ℝ) 3, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hR24, h6912]
    rw [hnum, hden]
    simp only [K, φ]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2sq : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]; norm_num
    have h2ne : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hRne : R y ≠ 0 := hR_pos'.ne'
    rw [mul_pow, mul_pow, h2sq]
    field_simp [h2ne, hRne]
    ring_nf; rw [h3]; ring
  -- Apply Master Wronskian Theorem `hypergeom_eq_linear_phi`!
  have hmain := hypergeom_eq_linear_phi (a := 1 / 6) (K := K) (u := u) (φ := φ)
    (by norm_num) hK
    (fun y hy => (hdu y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt)
    (fun y hy => (hdφ y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt)
    hu1 hu_pos (fun y hy => hφ_pos y (by linarith)) hφ_d1
    ((hdu 1 one_pos).congr_deriv (show _ = (0 : ℝ) by rw [he₄_1]; ring)).hasDerivWithinAt
    hu_ode (fun y hy => (hdφ y (by linarith)).differentiableAt) hφ_ode
  -- Identify `α = (u N : ℂ)`!
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  have hzN_eq : zH (N : ℝ) (by linarith) = tau3H N hN_pos := by
    ext; change (1 / 2 : ℝ) + ((Real.sqrt 3 / 2 * (N : ℝ) : ℝ) : ℂ) * I =
      (1 + (N : ℂ) * (Real.sqrt 3 : ℂ) * I) / 2
    push_cast; ring
  have huN_root : 16 * 432 * (u N : ℂ) * (1 + (u N : ℂ)) =
      -OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₃ N) := by
    have h1 := hu_mul (N : ℝ) (by linarith)
    have h1C : ((u N * (1 + u N) : ℝ) : ℂ) = ((e₄ N ^ 3 / (6912 * R N ^ 24) : ℝ) : ℂ) :=
      congrArg (fun x : ℝ => (x : ℂ)) h1
    push_cast at h1C
    change 16 * 432 * (u N : ℂ) * (1 + (u N : ℂ)) = -OMA.S_mo_258206.jInv (tau3H N hN_pos : ℂ)
    rw [jInv_eq_E4_cube_div_Δ, ← hzN_eq, ← hE4_re (N : ℝ) (by linarith)]
    have hΔN : ModularForm.discriminant (zH (N : ℝ) (by linarith)) = -((R N : ℂ) ^ 24) := by
      simpa [zH, rayH, R] using Delta_rayHalf_eq (mul_pos hb (by linarith : (0 : ℝ) < N))
    rw [hΔN]
    have hRne : (R N : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hR_pos N (by linarith)).ne'
    calc 16 * 432 * (u N : ℂ) * (1 + (u N : ℂ))
        = 6912 * ((u N : ℂ) * (1 + (u N : ℂ))) := by ring
      _ = 6912 * ((e₄ N : ℂ) ^ 3 / (6912 * (R N : ℂ) ^ 24)) := by rw [h1C]
      _ = -((e₄ N : ℂ) ^ 3 / -((R N : ℂ) ^ 24)) := by field_simp [hRne]
  have hα_eq : α = (u N : ℂ) := by
    have hdiff : (α - (u N : ℂ)) * (α + 1 + (u N : ℂ)) = 0 := by
      linear_combination (hα - huN_root) / (16 * 432 : ℂ)
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hre := congrArg Complex.re h2
      simp only [add_re, one_re, ofReal_re, zero_re] at hre
      linarith [hu_pos (N : ℝ) hN_gt1]
  -- Evaluate `F (1/6) (-α)` and conclude algebraicity from `Sec3`!
  rw [hα_eq, hmain (N : ℝ) hN_gt1.le]
  have hφ_ratio : (((φ N / φ 1 : ℝ) : ℂ)) =
      (ModularForm.eta (OMA.S_mo_258206.τ₃ N) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)) ^ 2 := by
    have hRN := (eta_half_eq_R_half (mul_pos hb (by linarith : (0 : ℝ) < N))).1
    have hR1 := (eta_half_eq_R_half (mul_pos hb one_pos)).1
    have hτN : (1 / 2 + ((b * (N : ℝ) : ℝ) : ℂ) * I) = OMA.S_mo_258206.τ₃ N := by
      simpa [zH, rayH, tau3H] using congrArg UpperHalfPlane.coe hzN_eq
    have hτ1 : (1 / 2 + ((b * 1 : ℝ) : ℂ) * I) = OMA.S_mo_258206.τ₃ 1 := by
      simpa [zH, rayH, tau3H] using congrArg UpperHalfPlane.coe hz1_eq
    rw [hτN] at hRN; rw [hτ1] at hR1
    simp only [φ]
    push_cast
    rw [← hRN, ← hR1]
    have hcexp_ne : cexp (-(π * I / 24)) ≠ 0 := Complex.exp_ne_zero _
    have hη1_ne : ModularForm.eta (OMA.S_mo_258206.τ₃ 1) ≠ 0 :=
      ModularForm.eta_ne_zero (tau3_im_pos 1 one_pos)
    field_simp [hcexp_ne, hη1_ne]
  have heval : (((((N : ℝ) + 1) / 2) * (φ N / φ 1) : ℝ) : ℂ) =
      ((((N : ℚ) + 1) / 2 : ℚ) : ℂ) *
        (ModularForm.eta (OMA.S_mo_258206.τ₃ N) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)) ^ 2 := by
    rw [Complex.ofReal_mul, hφ_ratio]; push_cast; rfl
  rw [heval]
  exact isAlgebraic_mul_complex (isAlgebraic_ratCast ℚ _)
    (isAlgebraic_pow_complex (isAlgebraic_eta_ratio_tau3 N hN_pos) 2)

/-! ### Part 6: CASE II (`a = 1/4`) Exact Evaluation & Algebraicity -/

theorem caseII_eval_and_alg (N : ℕ) (hN : 1 < N) :
    IsAlgebraic ℚ (OMA.S_mo_258206.αII N) ∧ IsAlgebraic ℚ (OMA.S_mo_258206.F (1 / 4) (-OMA.S_mo_258206.αII N)) := by
  have hN_pos : 0 < N := by omega
  refine ⟨isAlgebraic_αII N hN_pos, ?_⟩
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  let zH : ∀ y : ℝ, 0 < y → ℍ := fun y hy => rayH (1 / 2) (1 / 2) hb y hy
  let z2H : ∀ y : ℝ, 0 < y → ℍ := fun y hy => rayH 1 1 one_pos y hy
  have hz2_eq : ∀ y (hy : 0 < y), z2H y hy = scaleH 2 two_pos (zH y hy) := fun y hy => by
    ext; simp [z2H, zH, scaleH, rayH]; ring
  let R₁ : ℝ → ℝ := fun y => R_half ((1 / 2) * y)
  let R₂ : ℝ → ℝ := fun y => R_one (1 * y)
  let φ : ℝ → ℝ := fun y => R₁ y * R₂ y
  let e₂₁ : ℝ → ℝ := fun y => if hy : 0 < y then (E2 (zH y hy)).re else 0
  let e₂₂ : ℝ → ℝ := fun y => if hy : 0 < y then (E2 (z2H y hy)).re else 0
  let e₄₁ : ℝ → ℝ := fun y => if hy : 0 < y then (ModularForm.E₄ (zH y hy)).re else 0
  let e₄₂ : ℝ → ℝ := fun y => if hy : 0 < y then (ModularForm.E₄ (z2H y hy)).re else 0
  let p₂ : ℝ → ℝ := fun y => 2 * e₂₂ y - e₂₁ y
  let u : ℝ → ℝ := fun y => (R₁ y ^ 12 - 8 * R₂ y ^ 12) ^ 2 / (32 * R₁ y ^ 12 * R₂ y ^ 12)
  have hR1_pos : ∀ y > 0, 0 < R₁ y := fun y hy => (eta_half_eq_R_half (mul_pos hb hy)).2
  have hR2_pos : ∀ y > 0, 0 < R₂ y := fun y hy => (eta_one_eq_R_one (by simpa using hy)).2
  have hφ_pos : ∀ y > 0, 0 < φ y := fun y hy => mul_pos (hR1_pos y hy) (hR2_pos y hy)
  have hE21_re : ∀ y (hy : 0 < y), (e₂₁ y : ℂ) = E2 (zH y hy) := fun y hy => by
    simp only [e₂₁, dif_pos hy]
    exact ofReal_re_of_im_zero (E2_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half hb hy))
  have hE22_re : ∀ y (hy : 0 < y), (e₂₂ y : ℂ) = E2 (z2H y hy) := fun y hy => by
    simp only [e₂₂, dif_pos hy]
    exact ofReal_re_of_im_zero (E2_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_one one_pos hy))
  have hE41_re : ∀ y (hy : 0 < y), (e₄₁ y : ℂ) = ModularForm.E₄ (zH y hy) := fun y hy => by
    simp only [e₄₁, dif_pos hy]
    exact ofReal_re_of_im_zero (E4_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half hb hy))
  have hE42_re : ∀ y (hy : 0 < y), (e₄₂ y : ℂ) = ModularForm.E₄ (z2H y hy) := fun y hy => by
    simp only [e₄₂, dif_pos hy]
    exact ofReal_re_of_im_zero (E4_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_one one_pos hy))
  -- Level-2 real identities from `Sec2`:
  have hL2A : ∀ y > 0, e₄₁ y + 4 * e₄₂ y = 5 * p₂ y ^ 2 := by
    intro y hy
    have h := identity_L2_A (zH y hy)
    rw [← hz2_eq y hy, Pm, ← hz2_eq y hy, ← hE41_re y hy, ← hE42_re y hy, ← hE21_re y hy, ← hE22_re y hy] at h
    have h' : ((e₄₁ y + 4 * e₄₂ y : ℝ) : ℂ) = ((5 * p₂ y ^ 2 : ℝ) : ℂ) := by
      simp only [p₂]; push_cast; exact h
    exact_mod_cast h'
  have hL2B : ∀ y > 0, p₂ y ^ 2 * φ y ^ 8 = R₁ y ^ 24 - 64 * R₂ y ^ 24 := by
    intro y hy
    have h := identity_L2_B_cubed (zH y hy)
    rw [Pm, ← hz2_eq y hy, ← hE21_re y hy, ← hE22_re y hy] at h
    have hΔ1 : ModularForm.discriminant (zH y hy) = -((R₁ y : ℂ) ^ 24) := by
      simpa [zH, rayH, R₁] using Delta_rayHalf_eq (mul_pos hb hy)
    have hΔ2 : ModularForm.discriminant (z2H y hy) = (R₂ y : ℂ) ^ 24 := by
      simpa [z2H, rayH, R₂] using Delta_rayOne_eq (by simpa using hy)
    rw [hΔ1, hΔ2] at h
    have hcubeC : (((p₂ y ^ 2 * φ y ^ 8) ^ 3 : ℝ) : ℂ) = (((R₁ y ^ 24 - 64 * R₂ y ^ 24) ^ 3 : ℝ) : ℂ) := by
      simp only [p₂, φ]; push_cast; linear_combination -h
    have hcube : (p₂ y ^ 2 * φ y ^ 8) ^ 3 = (R₁ y ^ 24 - 64 * R₂ y ^ 24) ^ 3 := by exact_mod_cast hcubeC
    exact ((by decide : Odd 3).strictMono_pow).injective hcube
  -- Derivatives of `R₁, R₂, φ, e₂₁, e₂₂, p₂`:
  have hdR1 : ∀ y > 0, HasDerivAt R₁ (-(π / 24) * e₂₁ y * R₁ y) y := by
    intro y hy
    have h := hasDerivAt_R_half hb hy
    have he : (E2 (rayH (1 / 2) (1 / 2) hb y hy)).re = e₂₁ y := by simp [e₂₁, zH, dif_pos hy]
    rw [he] at h; exact h.congr_deriv (by ring)
  have hdR2 : ∀ y > 0, HasDerivAt R₂ (-(π / 12) * e₂₂ y * R₂ y) y := by
    intro y hy
    have h := hasDerivAt_R_one one_pos hy
    have he : (E2 (rayH 1 1 one_pos y hy)).re = e₂₂ y := by simp [e₂₂, z2H, dif_pos hy]
    rw [he] at h; exact h.congr_deriv (by ring)
  have hdφ : ∀ y > 0, HasDerivAt φ (-(π / 24) * (e₂₁ y + 2 * e₂₂ y) * φ y) y := by
    intro y hy
    exact ((hdR1 y hy).mul (hdR2 y hy)).congr_deriv (by simp only [φ]; ring)
  have hde₂₁ : ∀ y > 0, HasDerivAt e₂₁ (-(π / 12) * (e₂₁ y ^ 2 - e₄₁ y)) y := by
    intro y hy
    have hc := hasDerivAt_rayH (x₀ := 1 / 2) E2_mdifferentiable hb hy
    have hev : (fun t : ℝ => (e₂₁ t : ℂ)) =ᶠ[𝓝 y]
        fun t : ℝ => (E2 ∘ ofComplex) ((1 / 2 : ℝ) + (((1 / 2 : ℝ) * t : ℝ) : ℂ) * I) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [hE21_re t ht, Function.comp_apply]
      change E2 (zH t ht) = E2 (ofComplex (zH t ht : ℂ))
      rw [ofComplex_apply_of_im_pos (zH t ht).2]
    have hc' := hc.congr_of_eventuallyEq hev
    rw [ramanujan_D_E2, ← hE21_re y hy, ← hE41_re y hy] at hc'
    have hval : -(2 * π * (1 / 2 : ℝ) : ℂ) * (((e₂₁ y : ℂ) ^ 2 - (e₄₁ y : ℂ)) / 12) =
        ((-(π / 12) * (e₂₁ y ^ 2 - e₄₁ y) : ℝ) : ℂ) := by push_cast; ring
    rw [hval] at hc'; exact hasDerivAt_real_of_complex hc'
  have hde₂₂ : ∀ y > 0, HasDerivAt e₂₂ (-(π / 6) * (e₂₂ y ^ 2 - e₄₂ y)) y := by
    intro y hy
    have hc := hasDerivAt_rayH (x₀ := 1) E2_mdifferentiable one_pos hy
    have hev : (fun t : ℝ => (e₂₂ t : ℂ)) =ᶠ[𝓝 y]
        fun t : ℝ => (E2 ∘ ofComplex) ((1 : ℝ) + ((1 * t : ℝ) : ℂ) * I) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [hE22_re t ht, Function.comp_apply]
      change E2 (z2H t ht) = E2 (ofComplex (z2H t ht : ℂ))
      rw [ofComplex_apply_of_im_pos (z2H t ht).2]
    have hc' := hc.congr_of_eventuallyEq hev
    rw [ramanujan_D_E2, ← hE22_re y hy, ← hE42_re y hy] at hc'
    have hval : -(2 * π * (1 : ℝ) : ℂ) * (((e₂₂ y : ℂ) ^ 2 - (e₄₂ y : ℂ)) / 12) =
        ((-(π / 6) * (e₂₂ y ^ 2 - e₄₂ y) : ℝ) : ℂ) := by push_cast; ring
    rw [hval] at hc'; exact hasDerivAt_real_of_complex hc'
  have hdp₂ : ∀ y > 0, HasDerivAt p₂ (-(π / 12) * (p₂ y * (2 * e₂₂ y + e₂₁ y) + 5 * p₂ y ^ 2 - 8 * e₄₂ y)) y := by
    intro y hy
    refine (((hde₂₂ y hy).const_mul 2).sub (hde₂₁ y hy)).congr_deriv ?_
    have hA := hL2A y hy
    simp only [p₂] at hA ⊢
    linear_combination -(π / 12) * hA
  -- Boundary values at `y = 1`
  have hz1_eq : zH 1 one_pos = tau1H 1 one_pos := by
    ext; change (1 / 2 : ℝ) + (((1 / 2 : ℝ) * 1 : ℝ) : ℂ) * I = (1 + (1 : ℕ) * I) / 2
    push_cast; ring
  have he2_1_vals : e₂₁ 1 = 6 / π ∧ e₂₂ 1 = 3 / π := by
    have h := E2_tau1_one_and_two_tau1_one
    constructor
    · simp only [e₂₁, dif_pos one_pos, hz1_eq, h.1]
      rw [show (6 / (π : ℂ)) = ((6 / π : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    · simp only [e₂₂, dif_pos one_pos, hz2_eq 1 one_pos, hz1_eq, h.2]
      rw [show (3 / (π : ℂ)) = ((3 / π : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hp₂_1 : p₂ 1 = 0 := by simp only [p₂, he2_1_vals.1, he2_1_vals.2]; ring
  have he₄₂_pos : ∀ y > 0, 0 < e₄₂ y := fun y hy => by
    simp only [e₄₂, dif_pos hy]
    simpa [z2H, rayH] using E4_rayOne_pos hy
  have hp₂_pos : ∀ y > 1, 0 < p₂ y := by
    have hcont : ContinuousOn p₂ (Set.Ici 1) := fun y hy =>
      (hdp₂ y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
    have hd1 : HasDerivAt p₂ ((2 * π / 3) * e₄₂ 1) 1 := by
      have h := hdp₂ 1 one_pos; rw [hp₂_1] at h; exact h.congr_deriv (by ring)
    have hpos_near : ∃ δ > 0, ∀ t ∈ Set.Ioc 1 (1 + δ), 0 < p₂ t := by
      have hd1_pos : 0 < (2 * π / 3) * e₄₂ 1 :=
        mul_pos (div_pos (mul_pos two_pos Real.pi_pos) (by norm_num)) (he₄₂_pos 1 one_pos)
      have hev := hd1.tendsto_slope_zero_right.eventually
        (Ioi_mem_nhds (by linarith : (2 * π / 3) * e₄₂ 1 / 2 < (2 * π / 3) * e₄₂ 1))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, h⟩
      refine ⟨δ / 2, half_pos hδ, fun t ht => ?_⟩
      have hsub_pos : 0 < t - 1 := by linarith [ht.1]
      have h1 := h (by rw [Real.dist_eq, sub_zero, abs_of_pos hsub_pos]; linarith [ht.2]) hsub_pos
      rw [hp₂_1, sub_zero, smul_eq_mul, add_sub_cancel] at h1
      have h2 := mul_lt_mul_of_pos_left h1 hsub_pos
      rw [← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul] at h2
      nlinarith
    refine pos_of_pos_nhds_and_zero_deriv_pos hcont hpos_near ?_
    intro y hy hzero
    refine ⟨(2 * π / 3) * e₄₂ y,
      mul_pos (div_pos (mul_pos two_pos Real.pi_pos) (by norm_num)) (he₄₂_pos y (by linarith)), ?_⟩
    have h := hdp₂ y (by linarith); rw [hzero] at h; exact h.congr_deriv (by ring)
  -- `u(1) = 0`, `u(y) > 0` for `y > 1`, and `u(1+u) = p₂^4 / (1024 φ^8)`
  have hu_mul : ∀ y > 0, u y * (1 + u y) = p₂ y ^ 4 / (1024 * φ y ^ 8) := by
    intro y hy
    have hR1ne : R₁ y ≠ 0 := (hR1_pos y hy).ne'
    have hR2ne : R₂ y ≠ 0 := (hR2_pos y hy).ne'
    have hB := hL2B y hy
    simp only [u, φ] at hB ⊢
    have h1u : 1 + (R₁ y ^ 12 - 8 * R₂ y ^ 12) ^ 2 / (32 * R₁ y ^ 12 * R₂ y ^ 12) =
        (R₁ y ^ 12 + 8 * R₂ y ^ 12) ^ 2 / (32 * R₁ y ^ 12 * R₂ y ^ 12) := by
      field_simp [hR1ne, hR2ne]; ring
    rw [h1u]
    have hsq : (R₁ y ^ 12 - 8 * R₂ y ^ 12) ^ 2 * (R₁ y ^ 12 + 8 * R₂ y ^ 12) ^ 2 =
        (R₁ y ^ 24 - 64 * R₂ y ^ 24) ^ 2 := by ring
    calc (R₁ y ^ 12 - 8 * R₂ y ^ 12) ^ 2 / (32 * R₁ y ^ 12 * R₂ y ^ 12) *
          ((R₁ y ^ 12 + 8 * R₂ y ^ 12) ^ 2 / (32 * R₁ y ^ 12 * R₂ y ^ 12))
        = (R₁ y ^ 24 - 64 * R₂ y ^ 24) ^ 2 / (1024 * R₁ y ^ 24 * R₂ y ^ 24) := by
          rw [div_mul_div_comm, hsq]; ring
      _ = (p₂ y ^ 2 * (R₁ y * R₂ y) ^ 8) ^ 2 / (1024 * R₁ y ^ 24 * R₂ y ^ 24) := by rw [← hB]
      _ = p₂ y ^ 4 / (1024 * (R₁ y * R₂ y) ^ 8) := by field_simp [hR1ne, hR2ne]
  have hu1 : u 1 = 0 := by
    have hB := hL2B 1 one_pos
    rw [hp₂_1] at hB
    have h12 : R₁ 1 ^ 12 = 8 * R₂ 1 ^ 12 := by
      have hpos1 : 0 < R₁ 1 ^ 12 := pow_pos (hR1_pos 1 one_pos) 12
      have hpos2 : 0 < 8 * R₂ 1 ^ 12 := mul_pos (by norm_num) (pow_pos (hR2_pos 1 one_pos) 12)
      have hsq : (R₁ 1 ^ 12) ^ 2 = (8 * R₂ 1 ^ 12) ^ 2 := by
        calc (R₁ 1 ^ 12) ^ 2 = R₁ 1 ^ 24 := by ring
          _ = 64 * R₂ 1 ^ 24 := by linarith
          _ = (8 * R₂ 1 ^ 12) ^ 2 := by ring
      exact (sq_eq_sq₀ hpos1.le hpos2.le).mp hsq
    simp [u, h12]
  have hu_pos : ∀ y > 1, 0 < u y := by
    intro y hy
    have hB := hL2B y (by linarith)
    have hpos_B : 0 < R₁ y ^ 24 - 64 * R₂ y ^ 24 := by
      rw [← hB]; exact mul_pos (sq_pos_of_pos (hp₂_pos y hy)) (pow_pos (hφ_pos y (by linarith)) 8)
    have hne : R₁ y ^ 12 - 8 * R₂ y ^ 12 ≠ 0 := by
      intro h0
      have : R₁ y ^ 24 - 64 * R₂ y ^ 24 = (R₁ y ^ 12 - 8 * R₂ y ^ 12) * (R₁ y ^ 12 + 8 * R₂ y ^ 12) := by ring
      rw [h0, zero_mul] at this; linarith
    exact div_pos (sq_pos_of_ne_zero hne)
      (mul_pos (mul_pos (by norm_num) (pow_pos (hR1_pos y (by linarith)) 12)) (pow_pos (hR2_pos y (by linarith)) 12))
  -- Derivative of `u`: `u'(y) = (π / 64) * p₂(y)^3 / φ(y)^4`
  have hdu : ∀ y > 0, HasDerivAt u ((π / 64) * (p₂ y ^ 3 / φ y ^ 4)) y := by
    intro y hy
    have hR1ne : R₁ y ≠ 0 := (hR1_pos y hy).ne'
    have hR2ne : R₂ y ≠ 0 := (hR2_pos y hy).ne'
    have hd1 : HasDerivAt (fun t => R₁ t ^ 12) (-(π / 2) * e₂₁ y * R₁ y ^ 12) y :=
      ((hdR1 y hy).pow 12).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t => R₂ t ^ 12) (-π * e₂₂ y * R₂ y ^ 12) y :=
      ((hdR2 y hy).pow 12).congr_deriv (by ring)
    have hd_num := ((hd1.sub (hd2.const_mul 8)).pow 2)
    have hd_den := (hd1.const_mul 32).mul hd2
    have hdu' := hd_num.div hd_den (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 12 hR1ne)) (pow_ne_zero 12 hR2ne))
    refine hdu'.congr_deriv ?_
    have hB := hL2B y hy
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, p₂, φ] at hB ⊢
    have hstep : (((2 : ℕ) * (R₁ y ^ 12 - 8 * R₂ y ^ 12) ^ (2 - 1) *
          (-(π / 2) * e₂₁ y * R₁ y ^ 12 - 8 * (-π * e₂₂ y * R₂ y ^ 12)) * (32 * R₁ y ^ 12 * R₂ y ^ 12) -
          (R₁ y ^ 12 - 8 * R₂ y ^ 12) ^ 2 *
            (32 * (-(π / 2) * e₂₁ y * R₁ y ^ 12) * R₂ y ^ 12 + 32 * R₁ y ^ 12 * (-π * e₂₂ y * R₂ y ^ 12))) /
          (32 * R₁ y ^ 12 * R₂ y ^ 12) ^ 2) =
        (π / 64) * (2 * e₂₂ y - e₂₁ y) * (R₁ y ^ 24 - 64 * R₂ y ^ 24) / (R₁ y ^ 12 * R₂ y ^ 12) := by
      push_cast; field_simp [hR1ne, hR2ne]; ring
    rw [hstep, ← hB]
    field_simp [hR1ne, hR2ne]
  -- Verify ODE (E1) and (E2) with `K = 2 * √2 * π`
  set K : ℝ := 2 * Real.sqrt 2 * π
  have hK : 0 < K := mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr two_pos)) Real.pi_pos
  have hu_ode : ∀ y > 1, HasDerivAt u (K * φ y ^ 2 * (u y * (1 + u y)) ^ ((1 / 4 : ℝ) + 1 / 2)) y := by
    intro y hy
    refine (hdu y (by linarith)).congr_deriv ?_
    rw [hu_mul y (by linarith), show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]
    have hp_pos := hp₂_pos y hy
    have hφ_pos' := hφ_pos y (by linarith)
    rw [Real.div_rpow (pow_nonneg hp_pos.le 4) (by positivity)]
    have hnum : (p₂ y ^ 4) ^ (3 / 4 : ℝ) = p₂ y ^ 3 := by
      rw [← Real.rpow_natCast (p₂ y) 4, ← Real.rpow_mul hp_pos.le]; norm_num
    have hden : (1024 * φ y ^ 8) ^ (3 / 4 : ℝ) = 128 * Real.sqrt 2 * φ y ^ 6 := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have hφ8 : (φ y ^ 8) ^ (3 / 4 : ℝ) = φ y ^ 6 := by
        rw [← Real.rpow_natCast (φ y) 8, ← Real.rpow_mul hφ_pos'.le]; norm_num
      have h1024 : (1024 : ℝ) ^ (3 / 4 : ℝ) = 128 * Real.sqrt 2 := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, ← Real.rpow_natCast (2 : ℝ) 10,
          ← Real.rpow_mul two_pos.le]
        push_cast
        rw [show (10 : ℝ) * (3 / 4) = 7 + 1 / 2 by norm_num,
          Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
        norm_num
      rw [hφ8, h1024]
    rw [hnum, hden]
    simp only [K]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hφne : φ y ≠ 0 := hφ_pos'.ne'
    field_simp [hsq2, hφne]; ring
  have hφ_d1 : HasDerivWithinAt φ (-(φ 1) / 2) (Set.Ici 1) 1 := by
    refine ((hdφ 1 one_pos).congr_deriv ?_).hasDerivWithinAt
    rw [he2_1_vals.1, he2_1_vals.2]
    field_simp [Real.pi_ne_zero]; ring
  have hφ_ode : ∀ y > 1, HasDerivAt (fun t => deriv φ t / φ t ^ 2)
      (-((1 / 4 : ℝ) ^ 2 * K ^ 2 * φ y ^ 3 * (u y * (1 + u y)) ^ (2 * (1 / 4 : ℝ)))) y := by
    intro y hy
    have hev : (fun t => deriv φ t / φ t ^ 2) =ᶠ[𝓝 y]
        fun t => -(π / 24) * ((e₂₁ t + 2 * e₂₂ t) / φ t) := by
      filter_upwards [Ioi_mem_nhds (by linarith : 0 < y)] with t ht
      rw [(hdφ t ht).deriv]
      have hφne : φ t ≠ 0 := (hφ_pos t ht).ne'
      field_simp [hφne]
    have hdS := (hde₂₁ y (by linarith)).add ((hde₂₂ y (by linarith)).const_mul 2)
    have hd_div := hdS.div (hdφ y (by linarith)) (hφ_pos y (by linarith)).ne'
    have hd_all := (hd_div.const_mul (-(π / 24))).congr_of_eventuallyEq hev
    refine hd_all.congr_deriv ?_
    rw [hu_mul y (by linarith), show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num]
    have hp_pos := hp₂_pos y hy
    have hφ_pos' := hφ_pos y (by linarith)
    rw [Real.div_rpow (pow_nonneg hp_pos.le 4) (by positivity)]
    have hnum : (p₂ y ^ 4) ^ (1 / 2 : ℝ) = p₂ y ^ 2 := by
      rw [← Real.rpow_natCast (p₂ y) 4, ← Real.rpow_mul hp_pos.le]; norm_num
    have hden : (1024 * φ y ^ 8) ^ (1 / 2 : ℝ) = 32 * φ y ^ 4 := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have hφ8 : (φ y ^ 8) ^ (1 / 2 : ℝ) = φ y ^ 4 := by
        rw [← Real.rpow_natCast (φ y) 8, ← Real.rpow_mul hφ_pos'.le]; norm_num
      have h1024 : (1024 : ℝ) ^ (1 / 2 : ℝ) = 32 := by
        rw [← Real.sqrt_eq_rpow, show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hφ8, h1024]
    rw [hnum, hden]
    have hA := hL2A y (by linarith)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hKsq : K ^ 2 = 8 * π ^ 2 := by simp only [K]; rw [mul_pow, mul_pow, h2]; ring
    simp only [Pi.add_apply, p₂] at hA ⊢
    have hφne : φ y ≠ 0 := hφ_pos'.ne'
    have he41 : e₄₁ y = 5 * (2 * e₂₂ y - e₂₁ y) ^ 2 - 4 * e₄₂ y := by linarith
    rw [hKsq, he41]
    field_simp [hφne]; ring
  have hmain := hypergeom_eq_linear_phi (a := 1 / 4) (K := K) (u := u) (φ := φ)
    (by norm_num) hK
    (fun y hy => (hdu y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt)
    (fun y hy => (hdφ y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt)
    hu1 hu_pos (fun y hy => hφ_pos y (by linarith)) hφ_d1
    ((hdu 1 one_pos).congr_deriv (show _ = (0 : ℝ) by rw [hp₂_1]; ring)).hasDerivWithinAt
    hu_ode (fun y hy => (hdφ y (by linarith)).differentiableAt) hφ_ode
  -- Identify `OMA.S_mo_258206.αII N = (u N : ℂ)`!
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  have hτ1N : (1 / 2 + (((1 / 2 : ℝ) * (N : ℝ) : ℝ) : ℂ) * I) = OMA.S_mo_258206.τ₁ N := by
    change 1 / 2 + (((1 / 2 : ℝ) * (N : ℝ) : ℝ) : ℂ) * I = (1 + (N : ℂ) * I) / 2; push_cast; ring
  have h2τ1N : (1 + ((1 * (N : ℝ) : ℝ) : ℂ) * I) = 2 * OMA.S_mo_258206.τ₁ N := by
    change 1 + ((1 * (N : ℝ) : ℝ) : ℂ) * I = 2 * ((1 + (N : ℂ) * I) / 2); push_cast; ring
  have hτ11 : (1 / 2 + (((1 / 2 : ℝ) * 1 : ℝ) : ℂ) * I) = OMA.S_mo_258206.τ₁ 1 := by
    change 1 / 2 + (((1 / 2 : ℝ) * 1 : ℝ) : ℂ) * I = (1 + (1 : ℕ) * I) / 2; push_cast; ring
  have h2τ11 : (1 + ((1 * 1 : ℝ) : ℂ) * I) = 2 * OMA.S_mo_258206.τ₁ 1 := by
    change 1 + ((1 * 1 : ℝ) : ℂ) * I = 2 * ((1 + (1 : ℕ) * I) / 2); push_cast; ring
  have hα_eq : OMA.S_mo_258206.αII N = (u N : ℂ) := by
    unfold OMA.S_mo_258206.αII
    have hR1N := (eta_half_eq_R_half (mul_pos hb (by linarith : (0 : ℝ) < N))).1
    have hR2N := (eta_one_eq_R_one (by linarith : (0 : ℝ) < 1 * (N : ℝ))).1
    rw [hτ1N] at hR1N; rw [h2τ1N] at hR2N
    have hlam : (Real.sqrt 2 : ℂ) * ModularForm.eta (2 * OMA.S_mo_258206.τ₁ N) /
        (cexp (2 * π * I / 48) * ModularForm.eta (OMA.S_mo_258206.τ₁ N)) =
        ((Real.sqrt 2 * R₂ N / R₁ N : ℝ) : ℂ) := by
      have hphase : cexp (2 * π * I / 48) * cexp (-(π * I / 12)) = cexp (-(π * I / 24)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hη1_ne : ModularForm.eta (OMA.S_mo_258206.τ₁ N) ≠ 0 := ModularForm.eta_ne_zero (tau1_im_pos N hN_pos)
      have hR1_ne : (R₁ N : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hR1_pos N (by linarith)).ne'
      have hexp1 : cexp (-(π * I / 12)) ≠ 0 := Complex.exp_ne_zero _
      have hexp2 : cexp (2 * π * I / 48) ≠ 0 := Complex.exp_ne_zero _
      push_cast
      rw [← hR1N, ← hR2N, ← hphase]
      field_simp [hη1_ne, hexp1, hexp2]
    rw [hlam]
    have hsq64 : Real.sqrt 64 = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq2_6 : (Real.sqrt 2 : ℝ) ^ 6 = 8 := by
      calc (Real.sqrt 2 : ℝ) ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
        _ = 2 ^ 3 := by rw [Real.sq_sqrt two_pos.le]
        _ = 8 := by norm_num
    have hR1_ne : R₁ N ≠ 0 := (hR1_pos N (by linarith)).ne'
    have hR2_ne : R₂ N ≠ 0 := (hR2_pos N (by linarith)).ne'
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hreal : ((Real.sqrt 2 * R₂ N / R₁ N) ^ 6 - Real.sqrt 64 * (Real.sqrt 2 * R₂ N / R₁ N)⁻¹ ^ 6) ^ 2 /
        (4 * Real.sqrt 64) = u N := by
      rw [hsq64]; simp only [u]
      rw [div_pow, mul_pow, hsq2_6, inv_pow, div_pow, mul_pow, hsq2_6]
      field_simp [hR1_ne, hR2_ne]
      ring
    dsimp only; rw [← hreal]; push_cast; rfl
  -- Evaluate `F (1/4) (-αII N)` and conclude algebraicity!
  rw [hα_eq, hmain (N : ℝ) hN_gt1.le]
  have hφ_ratio : ((φ N / φ 1 : ℝ) : ℂ) =
      (ModularForm.eta (OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ 1)) *
      ((ModularForm.eta (2 * OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ 1)) /
       (ModularForm.eta (2 * OMA.S_mo_258206.τ₁ 1) / ModularForm.eta (OMA.S_mo_258206.τ₁ 1))) := by
    have hR1N := (eta_half_eq_R_half (mul_pos hb (by linarith : (0 : ℝ) < N))).1
    have hR11 := (eta_half_eq_R_half (mul_pos hb one_pos)).1
    have hR2N := (eta_one_eq_R_one (by linarith : (0 : ℝ) < 1 * (N : ℝ))).1
    have hR21 := (eta_one_eq_R_one (by norm_num : (0 : ℝ) < 1 * 1)).1
    rw [hτ1N] at hR1N; rw [hτ11] at hR11; rw [h2τ1N] at hR2N; rw [h2τ11] at hR21
    simp only [φ]; push_cast
    rw [← hR1N, ← hR11, ← hR2N, ← hR21]
    have h1 : cexp (-(π * I / 24)) ≠ 0 := Complex.exp_ne_zero _
    have h2 : cexp (-(π * I / 12)) ≠ 0 := Complex.exp_ne_zero _
    have h3 : ModularForm.eta (OMA.S_mo_258206.τ₁ 1) ≠ 0 := ModularForm.eta_ne_zero (tau1_im_pos 1 one_pos)
    have h4 : ModularForm.eta (2 * OMA.S_mo_258206.τ₁ 1) ≠ 0 := by
      rw [← h2τ11]; exact ModularForm.eta_ne_zero (by simp)
    field_simp [h1, h2, h3, h4]
  have heval : (((((N : ℝ) + 1) / 2) * (φ N / φ 1) : ℝ) : ℂ) =
      ((((N : ℚ) + 1) / 2 : ℚ) : ℂ) *
      ((ModularForm.eta (OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ 1)) *
      ((ModularForm.eta (2 * OMA.S_mo_258206.τ₁ N) / ModularForm.eta (OMA.S_mo_258206.τ₁ 1)) /
       (ModularForm.eta (2 * OMA.S_mo_258206.τ₁ 1) / ModularForm.eta (OMA.S_mo_258206.τ₁ 1)))) := by
    rw [Complex.ofReal_mul, hφ_ratio]; push_cast; rfl
  rw [heval]
  exact isAlgebraic_mul_complex (isAlgebraic_ratCast ℚ _)
    (isAlgebraic_mul_complex (isAlgebraic_eta_ratio_tau1 N hN_pos)
      (isAlgebraic_div_complex (isAlgebraic_eta_ratio_two_tau1 N hN_pos)
        (isAlgebraic_eta_ratio_two_tau1 1 one_pos)))

/-! ### Part 7: CASE I (`a = 1/3`) Exact Evaluation & Algebraicity -/

def cI_bw : ℝ := 1 / (2 * Real.sqrt 3)
def cI_bτ : ℝ := Real.sqrt 3 / 2

lemma cI_hbw : 0 < cI_bw :=
  div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num)))

lemma cI_hbτ : 0 < cI_bτ :=
  div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos

def cI_wH (y : ℝ) (hy : 0 < y) : ℍ := rayH (1 / 2) cI_bw cI_hbw y hy
def cI_τH (y : ℝ) (hy : 0 < y) : ℍ := rayH (1 / 2) cI_bτ cI_hbτ y hy

def cI_Rw (y : ℝ) : ℝ := R_half (cI_bw * y)
def cI_Rτ (y : ℝ) : ℝ := R_half (cI_bτ * y)
def cI_φ (y : ℝ) : ℝ := cI_Rw y * cI_Rτ y
def cI_e₂w (y : ℝ) : ℝ := if hy : 0 < y then (E2 (cI_wH y hy)).re else 0
def cI_e₂τ (y : ℝ) : ℝ := if hy : 0 < y then (E2 (cI_τH y hy)).re else 0
def cI_e₄w (y : ℝ) : ℝ := if hy : 0 < y then (ModularForm.E₄ (cI_wH y hy)).re else 0
def cI_e₄τ (y : ℝ) : ℝ := if hy : 0 < y then (ModularForm.E₄ (cI_τH y hy)).re else 0
def cI_e₆τ (y : ℝ) : ℝ := if hy : 0 < y then (ModularForm.E₆ (cI_τH y hy)).re else 0
def cI_p₃ (y : ℝ) : ℝ := (3 * cI_e₂τ y - cI_e₂w y) / 2
def cI_u (y : ℝ) : ℝ :=
  (cI_Rw y ^ 6 - 3 * Real.sqrt 3 * cI_Rτ y ^ 6) ^ 2 / (12 * Real.sqrt 3 * cI_Rw y ^ 6 * cI_Rτ y ^ 6)

lemma cI_Rw_pos {y : ℝ} (hy : 0 < y) : 0 < cI_Rw y :=
  (eta_half_eq_R_half (mul_pos cI_hbw hy)).2

lemma cI_Rτ_pos {y : ℝ} (hy : 0 < y) : 0 < cI_Rτ y :=
  (eta_half_eq_R_half (mul_pos cI_hbτ hy)).2

lemma cI_φ_pos {y : ℝ} (hy : 0 < y) : 0 < cI_φ y :=
  mul_pos (cI_Rw_pos hy) (cI_Rτ_pos hy)

lemma cI_identities_and_derivs :
    (∀ y > 0, cI_e₄w y + 9 * cI_e₄τ y = 10 * cI_p₃ y ^ 2) ∧
    (∀ y > 0, cI_p₃ y ^ 6 * cI_φ y ^ 12 = (cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12) ^ 4) ∧
    (∀ y > 0, HasDerivAt cI_Rw (-(π / (24 * Real.sqrt 3)) * cI_e₂w y * cI_Rw y) y) ∧
    (∀ y > 0, HasDerivAt cI_Rτ (-(π * Real.sqrt 3 / 24) * cI_e₂τ y * cI_Rτ y) y) ∧
    (∀ y > 0, HasDerivAt cI_φ (-(π / (24 * Real.sqrt 3)) * (cI_e₂w y + 3 * cI_e₂τ y) * cI_φ y) y) ∧
    (∀ y > 0, HasDerivAt cI_e₂w (-(π / (12 * Real.sqrt 3)) * (cI_e₂w y ^ 2 - cI_e₄w y)) y) ∧
    (∀ y > 0, HasDerivAt cI_e₂τ (-(π * Real.sqrt 3 / 12) * (cI_e₂τ y ^ 2 - cI_e₄τ y)) y) ∧
    (∀ y > 0, HasDerivAt cI_e₄τ (-(π * Real.sqrt 3 / 3) * (cI_e₂τ y * cI_e₄τ y - cI_e₆τ y)) y) ∧
    (∀ y > 0, HasDerivAt cI_p₃
      (-(π / (24 * Real.sqrt 3)) * (2 * cI_p₃ y * (3 * cI_e₂τ y + cI_e₂w y) + 10 * cI_p₃ y ^ 2 - 18 * cI_e₄τ y)) y) := by
  have h3pos : 0 < (3 : ℕ) := by norm_num
  have h3w_eq : ∀ y (hy : 0 < y), scaleH 3 h3pos (cI_wH y hy) = T • cI_τH y hy := fun y hy => by
    ext
    rw [UpperHalfPlane.modular_T_smul]
    simp only [scaleH, cI_wH, cI_τH, rayH_coe, cI_bw, cI_bτ, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_vadd]
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast; field_simp [hsq3]
    linear_combination (-(y : ℂ) * I) * h3
  have hE2_3w : ∀ y (hy : 0 < y), E2 (scaleH 3 h3pos (cI_wH y hy)) = E2 (cI_τH y hy) := fun y hy => by
    rw [h3w_eq y hy]
    have h := congrFun E2_T_invariant (cI_τH y hy)
    rw [SL_slash_apply, denom_T_eq_one] at h
    simpa using h
  have hE4_3w : ∀ y (hy : 0 < y), ModularForm.E₄ (scaleH 3 h3pos (cI_wH y hy)) = ModularForm.E₄ (cI_τH y hy) := fun y hy => by
    rw [h3w_eq y hy]
    have h := congrFun (sl2_slash_eq ModularForm.E₄ T) (cI_τH y hy)
    rw [SL_slash_apply, denom_T_eq_one] at h
    simpa using h
  have hΔ_3w : ∀ y (hy : 0 < y), ModularForm.discriminant (scaleH 3 h3pos (cI_wH y hy)) = ModularForm.discriminant (cI_τH y hy) := fun y hy => by
    rw [h3w_eq y hy]
    have h := congrFun (sl2_slash_eq CuspForm.discriminant T) (cI_τH y hy)
    rw [SL_slash_apply, denom_T_eq_one] at h
    simpa using h
  have hE2w_re : ∀ y (hy : 0 < y), (cI_e₂w y : ℂ) = E2 (cI_wH y hy) := fun y hy => by
    simp only [cI_e₂w, dif_pos hy]
    exact ofReal_re_of_im_zero (E2_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half cI_hbw hy))
  have hE2τ_re : ∀ y (hy : 0 < y), (cI_e₂τ y : ℂ) = E2 (cI_τH y hy) := fun y hy => by
    simp only [cI_e₂τ, dif_pos hy]
    exact ofReal_re_of_im_zero (E2_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half cI_hbτ hy))
  have hE4w_re : ∀ y (hy : 0 < y), (cI_e₄w y : ℂ) = ModularForm.E₄ (cI_wH y hy) := fun y hy => by
    simp only [cI_e₄w, dif_pos hy]
    exact ofReal_re_of_im_zero (E4_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half cI_hbw hy))
  have hE4τ_re : ∀ y (hy : 0 < y), (cI_e₄τ y : ℂ) = ModularForm.E₄ (cI_τH y hy) := fun y hy => by
    simp only [cI_e₄τ, dif_pos hy]
    exact ofReal_re_of_im_zero (E4_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half cI_hbτ hy))
  have hE6τ_re : ∀ y (hy : 0 < y), (cI_e₆τ y : ℂ) = ModularForm.E₆ (cI_τH y hy) := fun y hy => by
    simp only [cI_e₆τ, dif_pos hy]
    exact ofReal_re_of_im_zero (E6_im_zero_of_qParam_im_zero (qParam_im_zero_rayH_half cI_hbτ hy))
  have hL3A : ∀ y > 0, cI_e₄w y + 9 * cI_e₄τ y = 10 * cI_p₃ y ^ 2 := by
    intro y hy
    have h := identity_L3_A (cI_wH y hy)
    rw [Pm, hE4_3w y hy, hE2_3w y hy, ← hE4w_re y hy, ← hE4τ_re y hy, ← hE2w_re y hy, ← hE2τ_re y hy] at h
    have h' : ((cI_e₄w y + 9 * cI_e₄τ y : ℝ) : ℂ) = ((10 * cI_p₃ y ^ 2 : ℝ) : ℂ) := by
      simp only [cI_p₃]; push_cast; exact h
    exact_mod_cast h'
  have hL3B_pow6 : ∀ y > 0, cI_p₃ y ^ 6 * cI_φ y ^ 12 = (cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12) ^ 4 := by
    intro y hy
    have h := identity_L3_B_fourth (cI_wH y hy)
    rw [Pm, hE2_3w y hy, hΔ_3w y hy, ← hE2w_re y hy, ← hE2τ_re y hy] at h
    have hΔw : ModularForm.discriminant (cI_wH y hy) = -((cI_Rw y : ℂ) ^ 24) := by
      simpa [cI_wH, rayH, cI_Rw] using Delta_rayHalf_eq (mul_pos cI_hbw hy)
    have hΔτ : ModularForm.discriminant (cI_τH y hy) = -((cI_Rτ y : ℂ) ^ 24) := by
      simpa [cI_τH, rayH, cI_Rτ] using Delta_rayHalf_eq (mul_pos cI_hbτ hy)
    rw [hΔw, hΔτ] at h
    set X := cI_Rw y ^ 24
    set Y := cI_Rτ y ^ 24
    have hsqC : (((cI_p₃ y ^ 6 + 108 * (X + 729 * Y)) * (cI_Rw y ^ 12 * cI_Rτ y ^ 12)) ^ 2 : ℂ) =
        (((X + 729 * Y) ^ 2 + 2916 * X * Y : ℝ) : ℂ) ^ 2 := by
      simp only [cI_p₃, X, Y]; push_cast
      linear_combination h
    have hsq : ((cI_p₃ y ^ 6 + 108 * (X + 729 * Y)) * (cI_Rw y ^ 12 * cI_Rτ y ^ 12)) ^ 2 =
        ((X + 729 * Y) ^ 2 + 2916 * X * Y) ^ 2 := by exact_mod_cast hsqC
    have hposL : 0 ≤ (cI_p₃ y ^ 6 + 108 * (X + 729 * Y)) * (cI_Rw y ^ 12 * cI_Rτ y ^ 12) := by
      have hX : 0 < X := pow_pos (cI_Rw_pos hy) 24
      have hY : 0 < Y := pow_pos (cI_Rτ_pos hy) 24
      have hp6 : 0 ≤ cI_p₃ y ^ 6 := by positivity
      positivity
    have hposR : 0 ≤ (X + 729 * Y) ^ 2 + 2916 * X * Y := by
      have hX : 0 < X := pow_pos (cI_Rw_pos hy) 24
      have hY : 0 < Y := pow_pos (cI_Rτ_pos hy) 24
      positivity
    have heq : (cI_p₃ y ^ 6 + 108 * (X + 729 * Y)) * (cI_Rw y ^ 12 * cI_Rτ y ^ 12) =
        (X + 729 * Y) ^ 2 + 2916 * X * Y := (sq_eq_sq₀ hposL hposR).mp hsq
    simp only [cI_φ, X, Y] at heq ⊢
    linear_combination heq
  have hdRw : ∀ y > 0, HasDerivAt cI_Rw (-(π / (24 * Real.sqrt 3)) * cI_e₂w y * cI_Rw y) y := by
    intro y hy
    have h := hasDerivAt_R_half cI_hbw hy
    have he : (E2 (rayH (1 / 2) cI_bw cI_hbw y hy)).re = cI_e₂w y := by simp [cI_e₂w, cI_wH, dif_pos hy]
    rw [he] at h; exact h.congr_deriv (by simp only [cI_bw, cI_Rw]; ring)
  have hdRτ : ∀ y > 0, HasDerivAt cI_Rτ (-(π * Real.sqrt 3 / 24) * cI_e₂τ y * cI_Rτ y) y := by
    intro y hy
    have h := hasDerivAt_R_half cI_hbτ hy
    have he : (E2 (rayH (1 / 2) cI_bτ cI_hbτ y hy)).re = cI_e₂τ y := by simp [cI_e₂τ, cI_τH, dif_pos hy]
    rw [he] at h; exact h.congr_deriv (by simp only [cI_bτ, cI_Rτ]; ring)
  have hdφ : ∀ y > 0, HasDerivAt cI_φ (-(π / (24 * Real.sqrt 3)) * (cI_e₂w y + 3 * cI_e₂τ y) * cI_φ y) y := by
    intro y hy
    refine ((hdRw y hy).mul (hdRτ y hy)).congr_deriv ?_
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [cI_φ]; field_simp [hsq3]; ring_nf; rw [h3]; ring
  have hde₂w : ∀ y > 0, HasDerivAt cI_e₂w (-(π / (12 * Real.sqrt 3)) * (cI_e₂w y ^ 2 - cI_e₄w y)) y := by
    intro y hy
    have hc := hasDerivAt_rayH (x₀ := 1 / 2) E2_mdifferentiable cI_hbw hy
    have hev : (fun t : ℝ => (cI_e₂w t : ℂ)) =ᶠ[𝓝 y]
        fun t : ℝ => (E2 ∘ ofComplex) ((1 / 2 : ℝ) + ((cI_bw * t : ℝ) : ℂ) * I) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [hE2w_re t ht, Function.comp_apply]
      change E2 (cI_wH t ht) = E2 (ofComplex (cI_wH t ht : ℂ))
      rw [ofComplex_apply_of_im_pos (cI_wH t ht).2]
    have hc' := hc.congr_of_eventuallyEq hev
    rw [show rayH (1 / 2) cI_bw cI_hbw y hy = cI_wH y hy from rfl,
      ramanujan_D_E2, ← hE2w_re y hy, ← hE4w_re y hy] at hc'
    have hval : -(2 * π * cI_bw : ℂ) * (((cI_e₂w y : ℂ) ^ 2 - (cI_e₄w y : ℂ)) / 12) =
        ((-(π / (12 * Real.sqrt 3)) * (cI_e₂w y ^ 2 - cI_e₄w y) : ℝ) : ℂ) := by
      simp only [cI_bw]; push_cast; ring
    rw [hval] at hc'; exact hasDerivAt_real_of_complex hc'
  have hde₂τ : ∀ y > 0, HasDerivAt cI_e₂τ (-(π * Real.sqrt 3 / 12) * (cI_e₂τ y ^ 2 - cI_e₄τ y)) y := by
    intro y hy
    have hc := hasDerivAt_rayH (x₀ := 1 / 2) E2_mdifferentiable cI_hbτ hy
    have hev : (fun t : ℝ => (cI_e₂τ t : ℂ)) =ᶠ[𝓝 y]
        fun t : ℝ => (E2 ∘ ofComplex) ((1 / 2 : ℝ) + ((cI_bτ * t : ℝ) : ℂ) * I) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [hE2τ_re t ht, Function.comp_apply]
      change E2 (cI_τH t ht) = E2 (ofComplex (cI_τH t ht : ℂ))
      rw [ofComplex_apply_of_im_pos (cI_τH t ht).2]
    have hc' := hc.congr_of_eventuallyEq hev
    rw [show rayH (1 / 2) cI_bτ cI_hbτ y hy = cI_τH y hy from rfl,
      ramanujan_D_E2, ← hE2τ_re y hy, ← hE4τ_re y hy] at hc'
    have hval : -(2 * π * cI_bτ : ℂ) * (((cI_e₂τ y : ℂ) ^ 2 - (cI_e₄τ y : ℂ)) / 12) =
        ((-(π * Real.sqrt 3 / 12) * (cI_e₂τ y ^ 2 - cI_e₄τ y) : ℝ) : ℂ) := by
      simp only [cI_bτ]; push_cast; ring
    rw [hval] at hc'; exact hasDerivAt_real_of_complex hc'
  have hde₄τ : ∀ y > 0, HasDerivAt cI_e₄τ (-(π * Real.sqrt 3 / 3) * (cI_e₂τ y * cI_e₄τ y - cI_e₆τ y)) y := by
    intro y hy
    have hc := hasDerivAt_rayH (x₀ := 1 / 2) (ModularFormClass.holo ModularForm.E₄) cI_hbτ hy
    have hev : (fun t : ℝ => (cI_e₄τ t : ℂ)) =ᶠ[𝓝 y]
        fun t : ℝ => ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) ((1 / 2 : ℝ) + ((cI_bτ * t : ℝ) : ℂ) * I) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [hE4τ_re t ht, Function.comp_apply]
      change ModularForm.E₄ (cI_τH t ht) = ModularForm.E₄ (ofComplex (cI_τH t ht : ℂ))
      rw [ofComplex_apply_of_im_pos (cI_τH t ht).2]
    have hc' := hc.congr_of_eventuallyEq hev
    rw [show rayH (1 / 2) cI_bτ cI_hbτ y hy = cI_τH y hy from rfl,
      ramanujan_D_E4, ← hE2τ_re y hy, ← hE4τ_re y hy, ← hE6τ_re y hy] at hc'
    have hval : -(2 * π * cI_bτ : ℂ) * (((cI_e₂τ y : ℂ) * (cI_e₄τ y : ℂ) - (cI_e₆τ y : ℂ)) / 3) =
        ((-(π * Real.sqrt 3 / 3) * (cI_e₂τ y * cI_e₄τ y - cI_e₆τ y) : ℝ) : ℂ) := by
      simp only [cI_bτ]; push_cast; ring
    rw [hval] at hc'; exact hasDerivAt_real_of_complex hc'
  have hdp₃ : ∀ y > 0, HasDerivAt cI_p₃
      (-(π / (24 * Real.sqrt 3)) * (2 * cI_p₃ y * (3 * cI_e₂τ y + cI_e₂w y) + 10 * cI_p₃ y ^ 2 - 18 * cI_e₄τ y)) y := by
    intro y hy
    refine ((((hde₂τ y hy).const_mul 3).sub (hde₂w y hy)).div_const 2).congr_deriv ?_
    have hA := hL3A y hy
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [cI_p₃] at hA ⊢
    have he4w : cI_e₄w y = 10 * ((3 * cI_e₂τ y - cI_e₂w y) / 2) ^ 2 - 9 * cI_e₄τ y := by linarith
    rw [he4w]
    field_simp [hsq3]
    ring_nf; rw [h3]; ring
  exact ⟨hL3A, hL3B_pow6, hdRw, hdRτ, hdφ, hde₂w, hde₂τ, hde₄τ, hdp₃⟩

lemma cI_boundary_and_pos :
    cI_e₂τ 1 = 2 * Real.sqrt 3 / π ∧
    cI_e₂w 1 = 6 * Real.sqrt 3 / π ∧
    cI_p₃ 1 = 0 ∧
    (∀ y > 1, 0 < cI_p₃ y) ∧
    (∀ y > 1, 27 * cI_Rτ y ^ 12 < cI_Rw y ^ 12) ∧
    (∀ y ≥ 1, (cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12) ^ 2 = cI_p₃ y ^ 3 * cI_φ y ^ 6) := by
  obtain ⟨_, hL3B_pow6, hdRw, hdRτ, _, hde₂w, hde₂τ, hde₄τ, hdp₃⟩ := cI_identities_and_derivs
  have hτ1_eq : cI_τH 1 one_pos = tau3H 1 one_pos := by
    ext; change (1 / 2 : ℝ) + ((Real.sqrt 3 / 2 * 1 : ℝ) : ℂ) * I =
      (1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2
    push_cast; ring
  have he₂τ_1 : cI_e₂τ 1 = 2 * Real.sqrt 3 / π := by
    simp only [cI_e₂τ, dif_pos one_pos, hτ1_eq, E2_tau3_one]
    rw [show (2 * (Real.sqrt 3 : ℂ) / (π : ℂ)) = ((2 * Real.sqrt 3 / π : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have he₂w_1 : cI_e₂w 1 = 6 * Real.sqrt 3 / π := by
    simp only [cI_e₂w, dif_pos one_pos]
    have hw1 : cI_wH 1 one_pos = ⟨1 / 2 + (1 / (2 * Real.sqrt 3) : ℝ) * I, by simp⟩ := by
      ext; simp only [cI_wH, rayH_coe, cI_bw]; push_cast; ring
    rw [hw1, E2_w3_one]
    rw [show (6 * (Real.sqrt 3 : ℂ) / (π : ℂ)) = ((6 * Real.sqrt 3 / π : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have hp₃_1 : cI_p₃ 1 = 0 := by simp only [cI_p₃, he₂τ_1, he₂w_1]; ring
  have he₄τ_1 : cI_e₄τ 1 = 0 := by simp only [cI_e₄τ, dif_pos one_pos, hτ1_eq, E4_tau3_one, zero_re]
  have he₆τ_pos : ∀ y ≥ 1, 0 < cI_e₆τ y := fun y hy => by
    simp only [cI_e₆τ, dif_pos (by linarith : 0 < y), cI_τH, cI_bτ]
    exact E6_tau3_pos hy
  have he₄τ_pos : ∀ y > 1, 0 < cI_e₄τ y := by
    have hcont : ContinuousOn cI_e₄τ (Set.Ici 1) := fun y hy =>
      (hde₄τ y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
    have hd1 : HasDerivAt cI_e₄τ ((π * Real.sqrt 3 / 3) * cI_e₆τ 1) 1 := by
      have h := hde₄τ 1 one_pos; rw [he₄τ_1] at h; exact h.congr_deriv (by ring)
    have hpos_near : ∃ δ > 0, ∀ t ∈ Set.Ioc 1 (1 + δ), 0 < cI_e₄τ t := by
      have hd1_pos : 0 < (π * Real.sqrt 3 / 3) * cI_e₆τ 1 :=
        mul_pos (div_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)) (he₆τ_pos 1 le_rfl)
      have hev := hd1.tendsto_slope_zero_right.eventually
        (Ioi_mem_nhds (by linarith : (π * Real.sqrt 3 / 3) * cI_e₆τ 1 / 2 < (π * Real.sqrt 3 / 3) * cI_e₆τ 1))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, h⟩
      refine ⟨δ / 2, half_pos hδ, fun t ht => ?_⟩
      have hsub_pos : 0 < t - 1 := by linarith [ht.1]
      have h1 := h (by rw [Real.dist_eq, sub_zero, abs_of_pos hsub_pos]; linarith [ht.2]) hsub_pos
      rw [he₄τ_1, sub_zero, smul_eq_mul, add_sub_cancel] at h1
      have h2 := mul_lt_mul_of_pos_left h1 hsub_pos
      rw [← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul] at h2
      nlinarith
    refine pos_of_pos_nhds_and_zero_deriv_pos hcont hpos_near ?_
    intro y hy hzero
    refine ⟨(π * Real.sqrt 3 / 3) * cI_e₆τ y,
      mul_pos (div_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)) (he₆τ_pos y hy.le), ?_⟩
    have h := hde₄τ y (by linarith); rw [hzero] at h; exact h.congr_deriv (by ring)
  have hp₃_pos : ∀ y > 1, 0 < cI_p₃ y := by
    have hcont : ContinuousOn cI_p₃ (Set.Ici 1) := fun y hy =>
      (hdp₃ y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt
    let dp3 : ℝ → ℝ := fun t => -(π / (24 * Real.sqrt 3)) * (2 * cI_p₃ t * (3 * cI_e₂τ t + cI_e₂w t) + 10 * cI_p₃ t ^ 2 - 18 * cI_e₄τ t)
    have hdp3_1 : dp3 1 = 0 := by simp [dp3, hp₃_1, he₄τ_1]
    have hddp3_1 : HasDerivAt dp3 ((π ^ 2 / 4) * cI_e₆τ 1) 1 := by
      have hp1_d : HasDerivAt cI_p₃ 0 1 := by
        have h := hdp₃ 1 one_pos; rw [hp₃_1, he₄τ_1] at h; exact h.congr_deriv (by ring)
      have he4_d : HasDerivAt cI_e₄τ ((π * Real.sqrt 3 / 3) * cI_e₆τ 1) 1 := by
        have h := hde₄τ 1 one_pos; rw [he₄τ_1] at h; exact h.congr_deriv (by ring)
      have hterm1 : HasDerivAt (fun t => 2 * cI_p₃ t * (3 * cI_e₂τ t + cI_e₂w t)) 0 1 :=
        ((hp1_d.const_mul 2).mul (((hde₂τ 1 one_pos).const_mul 3).add (hde₂w 1 one_pos))).congr_deriv
          (by rw [hp₃_1]; ring)
      have hterm2 : HasDerivAt (fun t => 10 * cI_p₃ t ^ 2) 0 1 :=
        ((hp1_d.pow 2).const_mul 10).congr_deriv (by rw [hp₃_1]; ring)
      have hcomb := ((hterm1.add hterm2).sub (he4_d.const_mul 18)).const_mul (-(π / (24 * Real.sqrt 3)))
      refine hcomb.congr_deriv ?_
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq3]; ring
    have hpos_near : ∃ δ > 0, ∀ t ∈ Set.Ioc 1 (1 + δ), 0 < cI_p₃ t := by
      have hdd_pos : 0 < (π ^ 2 / 4) * cI_e₆τ 1 :=
        mul_pos (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)) (he₆τ_pos 1 le_rfl)
      have hev := hddp3_1.tendsto_slope_zero_right.eventually
        (Ioi_mem_nhds (by linarith : (π ^ 2 / 4) * cI_e₆τ 1 / 2 < (π ^ 2 / 4) * cI_e₆τ 1))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, h⟩
      refine ⟨δ / 2, half_pos hδ, fun t ht => ?_⟩
      have hdp_pos : ∀ s ∈ Set.Ioo 1 t, 0 < dp3 s := fun s hs => by
        have hsub_pos : 0 < s - 1 := by linarith [hs.1]
        have h1 := h (by rw [Real.dist_eq, sub_zero, abs_of_pos hsub_pos]; linarith [hs.2, ht.2]) hsub_pos
        rw [hdp3_1, sub_zero, smul_eq_mul, add_sub_cancel] at h1
        have h2 := mul_lt_mul_of_pos_left h1 hsub_pos
        rw [← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul] at h2
        nlinarith
      obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope cI_p₃ dp3 ht.1
        (hcont.mono (fun s hs => hs.1)) (fun s hs => hdp₃ s (by linarith [hs.1]))
      rw [hp₃_1, sub_zero] at hmvt
      have hc_pos := hdp_pos c hc
      have ht1 : 0 < t - 1 := by linarith [ht.1]
      rw [eq_div_iff ht1.ne'] at hmvt
      nlinarith
    refine pos_of_pos_nhds_and_zero_deriv_pos hcont hpos_near ?_
    intro y hy hzero
    refine ⟨(3 * π / (4 * Real.sqrt 3)) * cI_e₄τ y,
      mul_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))))
        (he₄τ_pos y hy), ?_⟩
    have h := hdp₃ y (by linarith); rw [hzero] at h; exact h.congr_deriv (by ring)
  have hRw_ge : ∀ y > 1, 27 * cI_Rτ y ^ 12 < cI_Rw y ^ 12 := by
    let q : ℝ → ℝ := fun y => cI_Rw y / cI_Rτ y
    have hdq : ∀ y > 0, HasDerivAt q ((π / (12 * Real.sqrt 3)) * cI_p₃ y * q y) y := by
      intro y hy
      refine ((hdRw y hy).div (hdRτ y hy) (cI_Rτ_pos hy).ne').congr_deriv ?_
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hRτne : cI_Rτ y ≠ 0 := (cI_Rτ_pos hy).ne'
      simp only [q, cI_p₃]
      field_simp [hsq3, hRτne]; ring_nf; rw [h3]; ring
    have hq1 : cI_Rw 1 ^ 12 = 27 * cI_Rτ 1 ^ 12 := by
      have h6 := hL3B_pow6 1 one_pos
      rw [hp₃_1] at h6
      have h0 : (cI_Rw 1 ^ 12 - 27 * cI_Rτ 1 ^ 12) ^ 4 = 0 := by linarith
      have : cI_Rw 1 ^ 12 - 27 * cI_Rτ 1 ^ 12 = 0 := (pow_eq_zero_iff (by norm_num)).mp h0
      linarith
    intro y hy
    obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope q (fun t => (π / (12 * Real.sqrt 3)) * cI_p₃ t * q t) hy
      (fun t ht => (hdq t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hdq t (by linarith [ht.1]))
    have hslope_pos : 0 < (π / (12 * Real.sqrt 3)) * cI_p₃ c * q c := by
      have hqc : 0 < q c := div_pos (cI_Rw_pos (by linarith [hc.1])) (cI_Rτ_pos (by linarith [hc.1]))
      exact mul_pos (mul_pos (div_pos Real.pi_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))))
        (hp₃_pos c hc.1)) hqc
    have hqy_gt : q 1 < q y := by
      have hy1 : 0 < y - 1 := by linarith
      rw [eq_div_iff hy1.ne'] at hmvt; nlinarith
    have hpow : q 1 ^ 12 < q y ^ 12 :=
      pow_lt_pow_left₀ hqy_gt (div_pos (cI_Rw_pos one_pos) (cI_Rτ_pos one_pos)).le (by norm_num)
    simp only [q, div_pow] at hpow
    rw [hq1, mul_div_cancel_right₀ 27 (pow_ne_zero 12 (cI_Rτ_pos one_pos).ne')] at hpow
    exact (lt_div_iff₀ (pow_pos (cI_Rτ_pos (by linarith)) 12)).mp hpow
  have hL3B_sq : ∀ y ≥ 1, (cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12) ^ 2 = cI_p₃ y ^ 3 * cI_φ y ^ 6 := by
    intro y hy
    have h6 := hL3B_pow6 y (by linarith)
    have hp3_nn : 0 ≤ cI_p₃ y := by
      rcases eq_or_lt_of_le hy with rfl | hgt
      · rw [hp₃_1]
      · exact (hp₃_pos y hgt).le
    have hL : 0 ≤ (cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12) ^ 2 := sq_nonneg _
    have hR : 0 ≤ cI_p₃ y ^ 3 * cI_φ y ^ 6 :=
      mul_nonneg (pow_nonneg hp3_nn 3) (pow_nonneg (cI_φ_pos (by linarith)).le 6)
    have hsq : ((cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12) ^ 2) ^ 2 = (cI_p₃ y ^ 3 * cI_φ y ^ 6) ^ 2 := by
      linear_combination -h6
    exact (sq_eq_sq₀ hL hR).mp hsq
  exact ⟨he₂τ_1, he₂w_1, hp₃_1, hp₃_pos, hRw_ge, hL3B_sq⟩

lemma cI_hypergeom_eval :
    ∀ y ≥ 1, OMA.S_mo_258206.F (1 / 3) (-(cI_u y : ℂ)) =
      ((((y + 1) / 2) * (cI_φ y / cI_φ 1) : ℝ) : ℂ) := by
  obtain ⟨hL3A, _, hdRw, hdRτ, hdφ, hde₂w, hde₂τ, _, _⟩ := cI_identities_and_derivs
  obtain ⟨he₂τ_1, he₂w_1, hp₃_1, hp₃_pos, hRw_ge, hL3B_sq⟩ := cI_boundary_and_pos
  have hu1 : cI_u 1 = 0 := by
    have h1 := hL3B_sq 1 le_rfl
    rw [hp₃_1] at h1
    have hdiff : cI_Rw 1 ^ 12 = 27 * cI_Rτ 1 ^ 12 := by
      have : (cI_Rw 1 ^ 12 - 27 * cI_Rτ 1 ^ 12) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    have h6 : cI_Rw 1 ^ 6 = 3 * Real.sqrt 3 * cI_Rτ 1 ^ 6 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : (cI_Rw 1 ^ 6) ^ 2 = (3 * Real.sqrt 3 * cI_Rτ 1 ^ 6) ^ 2 := by
        calc (cI_Rw 1 ^ 6) ^ 2 = cI_Rw 1 ^ 12 := by ring
          _ = 27 * cI_Rτ 1 ^ 12 := hdiff
          _ = 9 * Real.sqrt 3 ^ 2 * cI_Rτ 1 ^ 12 := by rw [h3]; ring
          _ = (3 * Real.sqrt 3 * cI_Rτ 1 ^ 6) ^ 2 := by ring
      exact (sq_eq_sq₀ (pow_nonneg (cI_Rw_pos one_pos).le 6)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)) (pow_nonneg (cI_Rτ_pos one_pos).le 6))).mp hsq
    simp [cI_u, h6]
  have hu_pos : ∀ y > 1, 0 < cI_u y := by
    intro y hy
    have hgt := hRw_ge y hy
    have hne : cI_Rw y ^ 6 - 3 * Real.sqrt 3 * cI_Rτ y ^ 6 ≠ 0 := by
      intro h0
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hfac : cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12 = (cI_Rw y ^ 6 - 3 * Real.sqrt 3 * cI_Rτ y ^ 6) *
          (cI_Rw y ^ 6 + 3 * Real.sqrt 3 * cI_Rτ y ^ 6) := by
        calc cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12 = cI_Rw y ^ 12 - 9 * Real.sqrt 3 ^ 2 * cI_Rτ y ^ 12 := by rw [h3]; ring
          _ = _ := by ring
      rw [h0, zero_mul] at hfac; linarith
    exact div_pos (sq_pos_of_ne_zero hne)
      (mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
        (pow_pos (cI_Rw_pos (by linarith)) 6)) (pow_pos (cI_Rτ_pos (by linarith)) 6))
  have hu_mul : ∀ y ≥ 1, cI_u y * (1 + cI_u y) = cI_p₃ y ^ 3 / (432 * cI_φ y ^ 6) := by
    intro y hy
    have hRwne : cI_Rw y ≠ 0 := (cI_Rw_pos (by linarith)).ne'
    have hRτne : cI_Rτ y ≠ 0 := (cI_Rτ_pos (by linarith)).ne'
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq := hL3B_sq y hy
    simp only [cI_u, cI_φ] at hsq ⊢
    have h1u : 1 + (cI_Rw y ^ 6 - 3 * Real.sqrt 3 * cI_Rτ y ^ 6) ^ 2 / (12 * Real.sqrt 3 * cI_Rw y ^ 6 * cI_Rτ y ^ 6) =
        (cI_Rw y ^ 6 + 3 * Real.sqrt 3 * cI_Rτ y ^ 6) ^ 2 / (12 * Real.sqrt 3 * cI_Rw y ^ 6 * cI_Rτ y ^ 6) := by
      field_simp [hsq3, hRwne, hRτne]; ring
    rw [h1u, div_mul_div_comm]
    have hnum : (cI_Rw y ^ 6 - 3 * Real.sqrt 3 * cI_Rτ y ^ 6) ^ 2 * (cI_Rw y ^ 6 + 3 * Real.sqrt 3 * cI_Rτ y ^ 6) ^ 2 =
        (cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12) ^ 2 := by
      have h1 : (cI_Rw y ^ 6 - 3 * Real.sqrt 3 * cI_Rτ y ^ 6) * (cI_Rw y ^ 6 + 3 * Real.sqrt 3 * cI_Rτ y ^ 6) =
          cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12 := by
        calc (cI_Rw y ^ 6 - 3 * Real.sqrt 3 * cI_Rτ y ^ 6) * (cI_Rw y ^ 6 + 3 * Real.sqrt 3 * cI_Rτ y ^ 6)
            = cI_Rw y ^ 12 - 9 * Real.sqrt 3 ^ 2 * cI_Rτ y ^ 12 := by ring
          _ = cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12 := by rw [h3]; ring
      calc (cI_Rw y ^ 6 - 3 * Real.sqrt 3 * cI_Rτ y ^ 6) ^ 2 * (cI_Rw y ^ 6 + 3 * Real.sqrt 3 * cI_Rτ y ^ 6) ^ 2
          = ((cI_Rw y ^ 6 - 3 * Real.sqrt 3 * cI_Rτ y ^ 6) * (cI_Rw y ^ 6 + 3 * Real.sqrt 3 * cI_Rτ y ^ 6)) ^ 2 := by ring
        _ = (cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12) ^ 2 := by rw [h1]
    rw [hnum, hsq]
    have hden : 12 * Real.sqrt 3 * cI_Rw y ^ 6 * cI_Rτ y ^ 6 * (12 * Real.sqrt 3 * cI_Rw y ^ 6 * cI_Rτ y ^ 6) =
        432 * (cI_Rw y * cI_Rτ y) ^ 12 := by
      calc 12 * Real.sqrt 3 * cI_Rw y ^ 6 * cI_Rτ y ^ 6 * (12 * Real.sqrt 3 * cI_Rw y ^ 6 * cI_Rτ y ^ 6)
          = 144 * Real.sqrt 3 ^ 2 * (cI_Rw y * cI_Rτ y) ^ 12 := by ring
        _ = 432 * (cI_Rw y * cI_Rτ y) ^ 12 := by rw [h3]; ring
    rw [hden]
    field_simp [hRwne, hRτne]
  have hdu_raw : ∀ y > 0, HasDerivAt cI_u
      ((π / 72) * cI_p₃ y * (cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12) / cI_φ y ^ 6) y := by
    intro y hy
    have hRwne : cI_Rw y ≠ 0 := (cI_Rw_pos hy).ne'
    have hRτne : cI_Rτ y ≠ 0 := (cI_Rτ_pos hy).ne'
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hd1 : HasDerivAt (fun t => cI_Rw t ^ 6) (-(π / (4 * Real.sqrt 3)) * cI_e₂w y * cI_Rw y ^ 6) y :=
      ((hdRw y hy).pow 6).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t => cI_Rτ t ^ 6) (-(π * Real.sqrt 3 / 4) * cI_e₂τ y * cI_Rτ y ^ 6) y :=
      ((hdRτ y hy).pow 6).congr_deriv (by ring)
    have hd_num := (hd1.sub (hd2.const_mul (3 * Real.sqrt 3))).pow 2
    have hd_den := (hd1.const_mul (12 * Real.sqrt 3)).mul hd2
    have hdu' := hd_num.div hd_den
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsq3) (pow_ne_zero 6 hRwne)) (pow_ne_zero 6 hRτne))
    refine hdu'.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, cI_p₃, cI_φ]
    have h3_4 : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [h3]; norm_num
    field_simp [hsq3, hRwne, hRτne]
    ring_nf; simp only [h3_4, h3]; ring
  set K : ℝ := Real.sqrt 3 * (2 : ℝ) ^ (1 / 3 : ℝ) * π
  have hK : 0 < K := mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.rpow_pos_of_pos two_pos _)) Real.pi_pos
  have hu_ode : ∀ y > 1, HasDerivAt cI_u (K * cI_φ y ^ 2 * (cI_u y * (1 + cI_u y)) ^ ((1 / 3 : ℝ) + 1 / 2)) y := by
    intro y hy
    refine (hdu_raw y (by linarith)).congr_deriv ?_
    rw [hu_mul y hy.le, show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num]
    have hp_pos := hp₃_pos y hy
    have hφ_pos' := cI_φ_pos (by linarith : 0 < y)
    have hdiff_pos : 0 < cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12 := sub_pos.mpr (hRw_ge y hy)
    have hdiff_eq : cI_Rw y ^ 12 - 27 * cI_Rτ y ^ 12 = cI_p₃ y ^ (3 / 2 : ℝ) * cI_φ y ^ 3 := by
      have hsq := hL3B_sq y hy.le
      refine (sq_eq_sq₀ hdiff_pos.le
        (mul_nonneg (Real.rpow_nonneg hp_pos.le _) (pow_nonneg hφ_pos'.le 3))).mp ?_
      rw [hsq]
      rw [mul_pow (cI_p₃ y ^ (3 / 2 : ℝ)), ← Real.rpow_natCast (cI_p₃ y ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul hp_pos.le, show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
      ring
    rw [hdiff_eq, Real.div_rpow (pow_nonneg hp_pos.le 3)
      (mul_nonneg (by norm_num) (pow_nonneg hφ_pos'.le 6))]
    have hnum : (cI_p₃ y ^ 3) ^ (5 / 6 : ℝ) = cI_p₃ y ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (cI_p₃ y) 3, ← Real.rpow_mul hp_pos.le]; norm_num
    have hden : (432 * cI_φ y ^ 6) ^ (5 / 6 : ℝ) = 72 * Real.sqrt 3 * (2 : ℝ) ^ (1 / 3 : ℝ) * cI_φ y ^ 5 := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hφ_pos'.le 6)]
      have hφ6 : (cI_φ y ^ 6) ^ (5 / 6 : ℝ) = cI_φ y ^ 5 := by
        rw [← Real.rpow_natCast (cI_φ y) 6, ← Real.rpow_mul hφ_pos'.le]; norm_num
      have h432 : (432 : ℝ) ^ (5 / 6 : ℝ) = 72 * Real.sqrt 3 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (432 : ℝ) = 2 ^ 4 * 3 ^ 3 by norm_num,
          Real.mul_rpow (by norm_num) (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast (3 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
        push_cast
        rw [show (4 : ℝ) * (5 / 6) = 3 + 1 / 3 by norm_num,
          show (3 : ℝ) * (5 / 6) = 2 + 1 / 2 by norm_num,
          Real.rpow_add two_pos, Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.sqrt_eq_rpow]
        norm_num; ring
      rw [hφ6, h432]
    rw [hnum, hden]
    have hp_add : cI_p₃ y * cI_p₃ y ^ (3 / 2 : ℝ) = cI_p₃ y ^ (5 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (cI_p₃ y)]
      rw [← Real.rpow_add hp_pos]; norm_num
    simp only [K]
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2ne : (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hφne : cI_φ y ≠ 0 := hφ_pos'.ne'
    rw [← hp_add]
    field_simp [hsq3, h2ne, hφne]
  have hφ_d1 : HasDerivWithinAt cI_φ (-(cI_φ 1) / 2) (Set.Ici 1) 1 := by
    refine ((hdφ 1 one_pos).congr_deriv ?_).hasDerivWithinAt
    rw [he₂w_1, he₂τ_1]
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [Real.pi_ne_zero, hsq3]; ring
  have hφ_ode : ∀ y > 1, HasDerivAt (fun t => deriv cI_φ t / cI_φ t ^ 2)
      (-((1 / 3 : ℝ) ^ 2 * K ^ 2 * cI_φ y ^ 3 * (cI_u y * (1 + cI_u y)) ^ (2 * (1 / 3 : ℝ)))) y := by
    intro y hy
    have hev : (fun t => deriv cI_φ t / cI_φ t ^ 2) =ᶠ[𝓝 y]
        fun t => -(π / (24 * Real.sqrt 3)) * ((cI_e₂w t + 3 * cI_e₂τ t) / cI_φ t) := by
      filter_upwards [Ioi_mem_nhds (by linarith : 0 < y)] with t ht
      rw [(hdφ t ht).deriv]
      have hφne : cI_φ t ≠ 0 := (cI_φ_pos ht).ne'
      field_simp [hφne]
    have hdS := (hde₂w y (by linarith)).add ((hde₂τ y (by linarith)).const_mul 3)
    have hd_div := hdS.div (hdφ y (by linarith)) (cI_φ_pos (by linarith)).ne'
    have hd_all := (hd_div.const_mul (-(π / (24 * Real.sqrt 3)))).congr_of_eventuallyEq hev
    refine hd_all.congr_deriv ?_
    rw [hu_mul y hy.le, show 2 * (1 / 3 : ℝ) = 2 / 3 by norm_num]
    have hp_pos := hp₃_pos y hy
    have hφ_pos' := cI_φ_pos (by linarith : 0 < y)
    rw [Real.div_rpow (pow_nonneg hp_pos.le 3) (mul_nonneg (by norm_num) (pow_nonneg hφ_pos'.le 6))]
    have hnum : (cI_p₃ y ^ 3) ^ (2 / 3 : ℝ) = cI_p₃ y ^ 2 := by
      rw [← Real.rpow_natCast (cI_p₃ y) 3, ← Real.rpow_mul hp_pos.le]; norm_num
    have hden : (432 * cI_φ y ^ 6) ^ (2 / 3 : ℝ) = 36 * (2 : ℝ) ^ (2 / 3 : ℝ) * cI_φ y ^ 4 := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hφ_pos'.le 6)]
      have hφ6 : (cI_φ y ^ 6) ^ (2 / 3 : ℝ) = cI_φ y ^ 4 := by
        rw [← Real.rpow_natCast (cI_φ y) 6, ← Real.rpow_mul hφ_pos'.le]; norm_num
      have h432 : (432 : ℝ) ^ (2 / 3 : ℝ) = 36 * (2 : ℝ) ^ (2 / 3 : ℝ) := by
        rw [show (432 : ℝ) = 6 ^ 3 * 2 by norm_num, Real.mul_rpow (by norm_num) two_pos.le,
          ← Real.rpow_natCast (6 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hφ6, h432]
    rw [hnum, hden]
    have hA := hL3A y (by linarith)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2sq : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]; norm_num
    have h2ne : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hφne : cI_φ y ≠ 0 := hφ_pos'.ne'
    have hKsq : K ^ 2 = 3 * (2 : ℝ) ^ (2 / 3 : ℝ) * π ^ 2 := by
      simp only [K]; rw [mul_pow, mul_pow, h3, h2sq]
    simp only [Pi.add_apply, cI_p₃] at hA ⊢
    have he4w : cI_e₄w y = 10 * ((3 * cI_e₂τ y - cI_e₂w y) / 2) ^ 2 - 9 * cI_e₄τ y := by linarith
    rw [hKsq, he4w]
    field_simp [hsq3, h2ne, hφne]
    ring_nf; rw [h3]; ring
  exact hypergeom_eq_linear_phi (a := 1 / 3) (K := K) (u := cI_u) (φ := cI_φ)
    (by norm_num) hK
    (fun y hy => (hdu_raw y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt)
    (fun y hy => (hdφ y (by linarith [Set.mem_Ici.mp hy])).continuousAt.continuousWithinAt)
    hu1 hu_pos (fun y hy => cI_φ_pos (by linarith)) hφ_d1
    ((hdu_raw 1 one_pos).congr_deriv (show _ = (0 : ℝ) by rw [hp₃_1]; ring)).hasDerivWithinAt
    hu_ode (fun y hy => (hdφ y (by linarith)).differentiableAt) hφ_ode

theorem caseI_eval_and_alg (N : ℕ) (hN : 1 < N) :
    IsAlgebraic ℚ (OMA.S_mo_258206.αI N) ∧ IsAlgebraic ℚ (OMA.S_mo_258206.F (1 / 3) (-OMA.S_mo_258206.αI N)) := by
  have hN_pos : 0 < N := by omega
  refine ⟨isAlgebraic_αI N hN_pos, ?_⟩
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
  have hτ3N : (1 / 2 + ((cI_bτ * (N : ℝ) : ℝ) : ℂ) * I) = OMA.S_mo_258206.τ₃ N := by
    change 1 / 2 + ((Real.sqrt 3 / 2 * (N : ℝ) : ℝ) : ℂ) * I = (1 + (N : ℂ) * (Real.sqrt 3 : ℂ) * I) / 2
    push_cast; ring
  have hw3N : (1 / 2 + ((cI_bw * (N : ℝ) : ℝ) : ℂ) * I) = (OMA.S_mo_258206.τ₃ N + 1) / 3 := by
    change 1 / 2 + ((1 / (2 * Real.sqrt 3) * (N : ℝ) : ℝ) : ℂ) * I =
      ((1 + (N : ℂ) * (Real.sqrt 3 : ℂ) * I) / 2 + 1) / 3
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast; field_simp [hsq3]; linear_combination -((N : ℂ) * I) * h3
  have hτ31 : (1 / 2 + ((cI_bτ * 1 : ℝ) : ℂ) * I) = OMA.S_mo_258206.τ₃ 1 := by
    change 1 / 2 + ((Real.sqrt 3 / 2 * 1 : ℝ) : ℂ) * I = (1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2
    push_cast; ring
  have hw31 : (1 / 2 + ((cI_bw * 1 : ℝ) : ℂ) * I) = (OMA.S_mo_258206.τ₃ 1 + 1) / 3 := by
    change 1 / 2 + ((1 / (2 * Real.sqrt 3) * 1 : ℝ) : ℂ) * I =
      ((1 + (1 : ℕ) * (Real.sqrt 3 : ℂ) * I) / 2 + 1) / 3
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast; field_simp [hsq3]; linear_combination -I * h3
  have hα_eq : OMA.S_mo_258206.αI N = (cI_u N : ℂ) := by
    unfold OMA.S_mo_258206.αI
    have hRwN := (eta_half_eq_R_half (mul_pos cI_hbw (by linarith : (0 : ℝ) < N))).1
    have hRτN := (eta_half_eq_R_half (mul_pos cI_hbτ (by linarith : (0 : ℝ) < N))).1
    rw [hw3N] at hRwN; rw [hτ3N] at hRτN
    have hlam : ModularForm.eta ((OMA.S_mo_258206.τ₃ N + 1) / 3) / ModularForm.eta (OMA.S_mo_258206.τ₃ N) =
        ((cI_Rw N / cI_Rτ N : ℝ) : ℂ) := by
      have hexp : cexp (-(π * I / 24)) ≠ 0 := Complex.exp_ne_zero _
      have hητ : ModularForm.eta (OMA.S_mo_258206.τ₃ N) ≠ 0 := ModularForm.eta_ne_zero (tau3_im_pos N hN_pos)
      simp only [cI_Rw, cI_Rτ]
      push_cast; rw [← hRwN, ← hRτN]; field_simp [hexp, hητ]
    rw [hlam]
    have hsq27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
      rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hRwne : cI_Rw N ≠ 0 := (cI_Rw_pos (by linarith)).ne'
    have hRτne : cI_Rτ N ≠ 0 := (cI_Rτ_pos (by linarith)).ne'
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hreal : ((cI_Rw N / cI_Rτ N) ^ 3 - Real.sqrt 27 * (cI_Rw N / cI_Rτ N)⁻¹ ^ 3) ^ 2 / (4 * Real.sqrt 27) = cI_u N := by
      rw [hsq27]; simp only [cI_u]
      rw [div_pow, inv_pow, div_pow]
      field_simp [hRwne, hRτne, hsq3]; ring
    dsimp only; rw [← hreal]; push_cast; rfl
  rw [hα_eq, cI_hypergeom_eval (N : ℝ) hN_gt1.le]
  have hφ_ratio : ((cI_φ N / cI_φ 1 : ℝ) : ℂ) =
      (ModularForm.eta (OMA.S_mo_258206.τ₃ N) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)) *
      ((ModularForm.eta ((OMA.S_mo_258206.τ₃ N + 1) / 3) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)) /
       (ModularForm.eta ((OMA.S_mo_258206.τ₃ 1 + 1) / 3) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1))) := by
    have hRwN := (eta_half_eq_R_half (mul_pos cI_hbw (by linarith : (0 : ℝ) < N))).1
    have hRw1 := (eta_half_eq_R_half (mul_pos cI_hbw one_pos)).1
    have hRτN := (eta_half_eq_R_half (mul_pos cI_hbτ (by linarith : (0 : ℝ) < N))).1
    have hRτ1 := (eta_half_eq_R_half (mul_pos cI_hbτ one_pos)).1
    rw [hw3N] at hRwN; rw [hw31] at hRw1; rw [hτ3N] at hRτN; rw [hτ31] at hRτ1
    simp only [cI_φ, cI_Rw, cI_Rτ]; push_cast
    rw [← hRwN, ← hRw1, ← hRτN, ← hRτ1]
    have h1 : cexp (-(π * I / 24)) ≠ 0 := Complex.exp_ne_zero _
    have h2 : ModularForm.eta (OMA.S_mo_258206.τ₃ 1) ≠ 0 := ModularForm.eta_ne_zero (tau3_im_pos 1 one_pos)
    have h3 : ModularForm.eta ((OMA.S_mo_258206.τ₃ 1 + 1) / 3) ≠ 0 := by
      rw [← hw31]; exact ModularForm.eta_ne_zero (by simp [cI_hbw])
    field_simp [h1, h2, h3]
  have heval : (((((N : ℝ) + 1) / 2) * (cI_φ N / cI_φ 1) : ℝ) : ℂ) =
      ((((N : ℚ) + 1) / 2 : ℚ) : ℂ) *
      ((ModularForm.eta (OMA.S_mo_258206.τ₃ N) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)) *
      ((ModularForm.eta ((OMA.S_mo_258206.τ₃ N + 1) / 3) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)) /
       (ModularForm.eta ((OMA.S_mo_258206.τ₃ 1 + 1) / 3) / ModularForm.eta (OMA.S_mo_258206.τ₃ 1)))) := by
    rw [Complex.ofReal_mul, hφ_ratio]; push_cast; rfl
  rw [heval]
  exact isAlgebraic_mul_complex (isAlgebraic_ratCast ℚ _)
    (isAlgebraic_mul_complex (isAlgebraic_eta_ratio_tau3 N hN_pos)
      (isAlgebraic_div_complex (isAlgebraic_eta_ratio_w3 N hN_pos)
        (isAlgebraic_eta_ratio_w3 1 one_pos)))

/-! ### Part 8: Main Theorem Matching `OMA.S_mo_258206.main` Verbatim -/

theorem main_proof :
    (∀ N : ℕ, 1 < N →
      IsAlgebraic ℚ (OMA.S_mo_258206.αI N) ∧
        IsAlgebraic ℚ (OMA.S_mo_258206.F (1 / 3) (-OMA.S_mo_258206.αI N))) ∧
    (∀ N : ℕ, 1 < N →
      IsAlgebraic ℚ (OMA.S_mo_258206.αII N) ∧
        IsAlgebraic ℚ (OMA.S_mo_258206.F (1 / 4) (-OMA.S_mo_258206.αII N))) ∧
    (∀ N : ℕ, 1 < N → ∀ α : ℂ, 16 * 432 * α * (1 + α) = -OMA.S_mo_258206.jInv (OMA.S_mo_258206.τ₃ N) →
      0 < α.re → IsAlgebraic ℚ α ∧ IsAlgebraic ℚ (OMA.S_mo_258206.F (1 / 6) (-α))) :=
  ⟨caseI_eval_and_alg, caseII_eval_and_alg, caseIII_eval_and_alg⟩

end

end OMA258206


/-! === Top-level OMA Entry Point === -/

theorem OMA.solution : type_of% @OMA.S_mo_258206.main := OMA258206.main_proof
