import OMAStatements.S_mo_186183
open Complex Real Filter Topology UpperHalfPlane ModularForm CuspForm
  SlashInvariantForm SlashInvariantFormClass ModularFormClass MatrixGroups
  EisensteinSeries Function

open scoped Real Topology UpperHalfPlane MatrixGroups Manifold ArithmeticFunction.sigma

namespace Mo186183Proof

/-! ## Section: Sec1_ThetaToJ -/

/-! ### Helper constructors for level-1 modular and cusp forms -/

noncomputable def mkSL2ZModularForm {k : ℤ} (f : ℍ → ℂ)
    (hS : f ∣[k] ModularGroup.S = f) (hT : f ∣[k] ModularGroup.T = f)
    (hHolo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hBdd : IsBoundedAtImInfty f) :
    ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z hS hT A
  holo' := hHolo
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z hS hT]
    exact hBdd

noncomputable def mkSL2ZCuspForm {k : ℤ} (f : ℍ → ℂ)
    (hS : f ∣[k] ModularGroup.S = f) (hT : f ∣[k] ModularGroup.T = f)
    (hHolo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hZero : IsZeroAtImInfty f) :
    CuspForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z hS hT A
  holo' := hHolo
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z hS hT]
    exact hZero

lemma isBigO_one_of_tendsto_atImInfty {f : ℍ → ℂ} {c : ℂ}
    (h : Tendsto f atImInfty (𝓝 c)) :
    f =O[atImInfty] (fun _ : ℍ => (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖c‖ + 1, ?_⟩
  filter_upwards [h.eventually (Metric.ball_mem_nhds c one_pos)] with τ hτ
  rw [norm_one, mul_one]
  have h1 : ‖f τ - c‖ < 1 := by simpa [Complex.dist_eq] using hτ
  have h2 : ‖f τ‖ - ‖c‖ ≤ ‖f τ - c‖ := norm_sub_norm_le (f τ) c
  linarith

lemma isBoundedAtImInfty_of_tendsto {f : ℍ → ℂ} {c : ℂ}
    (h : Tendsto f atImInfty (𝓝 c)) : IsBoundedAtImInfty f :=
  isBigO_one_of_tendsto_atImInfty h

lemma slash_T_eq_iff {k : ℤ} (f : ℍ → ℂ) :
    (f ∣[k] ModularGroup.T = f) ↔ ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ := by
  have hden : ∀ τ : ℍ, UpperHalfPlane.denom (ModularGroup.T : SL(2, ℤ)) τ = 1 := fun τ =>
    (ModularGroup.denom_apply (g := ModularGroup.T) (z := τ)).trans (by simp [ModularGroup.T])
  constructor
  · intro h τ
    have hτ := congrFun h τ
    rw [SL_slash_apply, hden τ] at hτ
    simpa using hτ
  · intro h
    ext τ
    rw [SL_slash_apply, hden τ]
    simpa using h τ

lemma slash_S_eq_iff {k : ℤ} (f : ℍ → ℂ) :
    (f ∣[k] ModularGroup.S = f) ↔ ∀ τ : ℍ, f (ModularGroup.S • τ) = (τ : ℂ) ^ k * f τ := by
  constructor
  · intro h τ
    have hτ := congrFun h τ
    rw [SL_slash_apply, ModularGroup.denom_S] at hτ
    have hne : (τ : ℂ) ^ k ≠ 0 := zpow_ne_zero k τ.ne_zero
    calc f (ModularGroup.S • τ)
        = (τ : ℂ) ^ k * (f (ModularGroup.S • τ) * ((τ : ℂ) ^ k)⁻¹) := by field_simp [hne]
      _ = (τ : ℂ) ^ k * f τ := by rw [← zpow_neg, hτ]
  · intro h
    ext τ
    rw [SL_slash_apply, ModularGroup.denom_S, h τ, zpow_neg]
    have hne : (τ : ℂ) ^ k ≠ 0 := zpow_ne_zero k τ.ne_zero
    field_simp [hne]

/-! ### Classical Jacobi theta functions on the upper half plane -/

noncomputable def th3 (τ : ℍ) : ℂ := jacobiTheta₂ 0 (τ : ℂ)

noncomputable def th4 (τ : ℍ) : ℂ := jacobiTheta₂ (1 / 2 : ℂ) (τ : ℂ)

noncomputable def th2 (τ : ℍ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) * jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ)

noncomputable def qHalf (τ : ℍ) : ℂ := Complex.exp (Real.pi * Complex.I * (τ : ℂ))

lemma norm_qHalf (τ : ℍ) : ‖qHalf τ‖ = Real.exp (-Real.pi * τ.im) := by
  rw [qHalf, Complex.norm_exp]
  congr 1
  have : (Real.pi * Complex.I * (τ : ℂ)).re = -Real.pi * τ.im := by
    simp [Complex.mul_re, Complex.mul_im]
  exact this

lemma norm_qHalf_lt_one (τ : ℍ) : ‖qHalf τ‖ < 1 := by
  rw [norm_qHalf]
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) τ.im_pos)

lemma qHalf_sq (τ : ℍ) : qHalf τ ^ 2 = Periodic.qParam (1 : ℝ) (τ : ℂ) := by
  rw [qHalf, Periodic.qParam, sq, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_one, div_one]
  ring

lemma qHalf_T (τ : ℍ) : qHalf (ModularGroup.T • τ) = -qHalf τ := by
  rw [qHalf, qHalf, UpperHalfPlane.modular_T_smul]
  simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  rw [show (Real.pi : ℂ) * Complex.I * (1 + (τ : ℂ)) =
      Real.pi * Complex.I + Real.pi * Complex.I * (τ : ℂ) by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

lemma th3_eq_theta3 (τ : ℍ) : th3 τ = OMA.S_mo_186183.theta3 (qHalf τ) := by
  rw [th3, ← jacobiTheta_eq_jacobiTheta₂, jacobiTheta_eq_tsum_nat τ.im_pos,
    OMA.S_mo_186183.theta3]
  have hts : (∑' n : ℕ, Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * (τ : ℂ))) =
      ∑' j : ℕ, qHalf τ ^ ((j + 1) ^ 2) := by
    apply tsum_congr
    intro j
    rw [qHalf, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hts]

private def intEquivNatSumNat : ℤ ≃ ℕ ⊕ ℕ where
  toFun n := if 0 ≤ n then Sum.inl n.toNat else Sum.inr ((-n - 1).toNat)
  invFun s := match s with
    | Sum.inl j => (j : ℤ)
    | Sum.inr j => -((j : ℤ) + 1)
  left_inv n := by
    by_cases h : 0 ≤ n
    · simp [h, Int.toNat_of_nonneg h]
    · simp only [h, ↓reduceIte]
      have h' : 0 ≤ -n - 1 := by omega
      rw [Int.toNat_of_nonneg h']
      omega
  right_inv s := by
    cases s with
    | inl j => simp
    | inr j =>
      have h : ¬ (0 ≤ -((j : ℤ) + 1)) := by omega
      simp only [h, ↓reduceIte]
      have h1 : -(-((j : ℤ) + 1)) - 1 = (j : ℤ) := by omega
      rw [h1, Int.toNat_natCast]

lemma th2_eq_two_mul_tsum (τ : ℍ) :
    th2 τ = 2 * Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
      ∑' j : ℕ, qHalf τ ^ (j * (j + 1)) := by
  rw [th2, jacobiTheta₂]
  have hsum : Summable (fun n : ℤ => jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr τ.im_pos
  have hsum_sum : Summable (fun s : ℕ ⊕ ℕ =>
      jacobiTheta₂_term (intEquivNatSumNat.symm s) ((τ : ℂ) / 2) (τ : ℂ)) :=
    (intEquivNatSumNat.symm.summable_iff).mpr hsum
  have h1 : ∑' n : ℤ, jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ) =
      ∑' s : ℕ ⊕ ℕ, jacobiTheta₂_term (intEquivNatSumNat.symm s) ((τ : ℂ) / 2) (τ : ℂ) :=
    (intEquivNatSumNat.symm.tsum_eq _).symm
  rw [h1, Summable.tsum_sum (hsum_sum.comp_injective Sum.inl_injective)
    (hsum_sum.comp_injective Sum.inr_injective)]
  have hL : ∀ j : ℕ, jacobiTheta₂_term (intEquivNatSumNat.symm (Sum.inl j)) ((τ : ℂ) / 2) (τ : ℂ) =
      qHalf τ ^ (j * (j + 1)) := by
    intro j
    simp only [intEquivNatSumNat, Equiv.coe_fn_symm_mk, jacobiTheta₂_term, qHalf,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hR : ∀ j : ℕ, jacobiTheta₂_term (intEquivNatSumNat.symm (Sum.inr j)) ((τ : ℂ) / 2) (τ : ℂ) =
      qHalf τ ^ (j * (j + 1)) := by
    intro j
    simp only [intEquivNatSumNat, Equiv.coe_fn_symm_mk, jacobiTheta₂_term, qHalf,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hL, hR]
  ring

lemma cpow_quarter_pow_four {q : ℂ} (hq : q ≠ 0) : (q ^ ((1 : ℂ) / 4)) ^ 4 = q := by
  rw [Complex.cpow_def_of_ne_zero hq, ← Complex.exp_nat_mul]
  have harg : (4 : ℕ) * (Complex.log q * ((1 : ℂ) / 4)) = Complex.log q := by
    push_cast
    ring
  rw [harg, Complex.exp_log hq]

lemma cpow_half_pow_four {z : ℂ} (hz : z ≠ 0) : (z ^ ((1 : ℂ) / 2)) ^ 4 = z ^ 2 := by
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
  have harg : (4 : ℕ) * (Complex.log z * ((1 : ℂ) / 2)) = (2 : ℕ) * Complex.log z := by
    push_cast
    ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_log hz]

lemma th2_pow_four (τ : ℍ) :
    th2 τ ^ 4 = 16 * qHalf τ * (∑' j : ℕ, qHalf τ ^ (j * (j + 1))) ^ 4 := by
  rw [th2_eq_two_mul_tsum τ]
  have hexp : Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) ^ 4 = qHalf τ := by
    rw [← Complex.exp_nat_mul, qHalf]
    congr 1
    push_cast
    ring
  calc (2 * Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
          ∑' j : ℕ, qHalf τ ^ (j * (j + 1))) ^ 4
      = 16 * Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) ^ 4 *
          (∑' j : ℕ, qHalf τ ^ (j * (j + 1))) ^ 4 := by ring
    _ = 16 * qHalf τ * (∑' j : ℕ, qHalf τ ^ (j * (j + 1))) ^ 4 := by rw [hexp]

lemma th2_pow_four_eq_theta2_pow_four (τ : ℍ) :
    th2 τ ^ 4 = OMA.S_mo_186183.theta2 (qHalf τ) ^ 4 := by
  rw [th2_pow_four, OMA.S_mo_186183.theta2]
  have hq : qHalf τ ≠ 0 := Complex.exp_ne_zero _
  calc 16 * qHalf τ * (∑' j : ℕ, qHalf τ ^ (j * (j + 1))) ^ 4
      = 16 * (qHalf τ ^ ((1 : ℂ) / 4)) ^ 4 * (∑' j : ℕ, qHalf τ ^ (j * (j + 1))) ^ 4 := by
        rw [cpow_quarter_pow_four hq]
    _ = (2 * qHalf τ ^ ((1 : ℂ) / 4) * ∑' j : ℕ, qHalf τ ^ (j * (j + 1))) ^ 4 := by ring

/-! ### T and S transformations of th2, th3, th4 -/

private lemma cexp_pi_I_int_sq_eq (n : ℤ) :
    Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2) = Complex.exp (Real.pi * Complex.I * (n : ℂ)) := by
  have heven : ∃ k : ℤ, n ^ 2 - n = 2 * k := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 - k, by ring⟩
    · exact ⟨2 * k ^ 2 + k, by ring⟩
  rcases heven with ⟨k, hk⟩
  have harg : (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 =
      Real.pi * Complex.I * (n : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hkc : (n : ℂ) ^ 2 - (n : ℂ) = 2 * (k : ℂ) := by exact_mod_cast hk
    linear_combination (Real.pi : ℂ) * Complex.I * hkc
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cexp_pi_I_int_sq_add_eq_one (n : ℤ) :
    Complex.exp (Real.pi * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ))) = 1 := by
  have heven : ∃ k : ℤ, n ^ 2 + n = 2 * k := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 + k, by ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
  rcases heven with ⟨k, hk⟩
  have harg : (Real.pi : ℂ) * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hkc : (n : ℂ) ^ 2 + (n : ℂ) = 2 * (k : ℂ) := by exact_mod_cast hk
    linear_combination (Real.pi : ℂ) * Complex.I * hkc
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

lemma th3_T (τ : ℍ) : th3 (ModularGroup.T • τ) = th4 τ := by
  rw [th3, th4, jacobiTheta₂, jacobiTheta₂]
  apply tsum_congr
  intro n
  simp only [jacobiTheta₂_term, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
    Complex.ofReal_one, mul_zero, zero_add]
  rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (1 + (τ : ℂ)) =
      Real.pi * Complex.I * (n : ℂ) ^ 2 + Real.pi * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) by ring,
    Complex.exp_add, cexp_pi_I_int_sq_eq n, ← Complex.exp_add]
  congr 1
  ring

lemma th4_T (τ : ℍ) : th4 (ModularGroup.T • τ) = th3 τ := by
  rw [th4, th3, jacobiTheta₂, jacobiTheta₂]
  apply tsum_congr
  intro n
  simp only [jacobiTheta₂_term, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
    Complex.ofReal_one, mul_zero, zero_add]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2) +
      Real.pi * Complex.I * (n : ℂ) ^ 2 * (1 + (τ : ℂ)) =
      Real.pi * Complex.I * ((n : ℂ) ^ 2 + (n : ℂ)) +
      Real.pi * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) by ring,
    Complex.exp_add, cexp_pi_I_int_sq_add_eq_one n, one_mul]

lemma th2_T_pow_four (τ : ℍ) : th2 (ModularGroup.T • τ) ^ 4 = -(th2 τ ^ 4) := by
  rw [th2_pow_four, th2_pow_four, qHalf_T]
  have htsum : ∑' j : ℕ, (-qHalf τ) ^ (j * (j + 1)) = ∑' j : ℕ, qHalf τ ^ (j * (j + 1)) := by
    apply tsum_congr
    intro j
    exact (Nat.even_mul_succ_self j).neg_pow (qHalf τ)
  rw [htsum]
  ring

lemma th2_T_pow_eight (τ : ℍ) : th2 (ModularGroup.T • τ) ^ 8 = th2 τ ^ 8 := by
  calc th2 (ModularGroup.T • τ) ^ 8 = (th2 (ModularGroup.T • τ) ^ 4) ^ 2 := by ring
    _ = (-(th2 τ ^ 4)) ^ 2 := by rw [th2_T_pow_four]
    _ = th2 τ ^ 8 := by ring

lemma th3_S_pow_four (τ : ℍ) : th3 (ModularGroup.S • τ) ^ 4 = -(τ : ℂ) ^ 2 * th3 τ ^ 4 := by
  have h1 : th3 (ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ ((1 : ℂ) / 2) * th3 τ := by
    simpa [th3, jacobiTheta_eq_jacobiTheta₂] using jacobiTheta_S_smul τ
  rw [h1, mul_pow]
  have hne : -Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero
  rw [cpow_half_pow_four hne]
  ring_nf
  simp [Complex.I_sq]

lemma th2_S_pow_four (τ : ℍ) : th2 (ModularGroup.S • τ) ^ 4 = -(τ : ℂ) ^ 2 * th4 τ ^ 4 := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2 : ℂ) (τ : ℂ)
  have hS_coe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    ring
  have hth2_S : th2 (ModularGroup.S • τ) =
      Complex.exp (-Real.pi * Complex.I * (1 / 2 : ℂ) ^ 2 / (τ : ℂ)) *
        jacobiTheta₂ ((1 / 2 : ℂ) / (τ : ℂ)) (-1 / (τ : ℂ)) := by
    rw [th2, hS_coe]
    have hneg : jacobiTheta₂ (-1 / (τ : ℂ) / 2) (-1 / (τ : ℂ)) =
        jacobiTheta₂ ((1 / 2 : ℂ) / (τ : ℂ)) (-1 / (τ : ℂ)) := by
      rw [← jacobiTheta₂_neg_left]
      congr 1
      ring
    rw [hneg]
    congr 2
    ring
  have hrel : th4 τ = 1 / (-Complex.I * (τ : ℂ)) ^ ((1 : ℂ) / 2) * th2 (ModularGroup.S • τ) := by
    rw [th4, hfe, hth2_S, mul_assoc]
  have hne : -Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero
  have hsqrt_ne : (-Complex.I * (τ : ℂ)) ^ ((1 : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro hc
    exact hne hc.1
  have hmul : th2 (ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ ((1 : ℂ) / 2) * th4 τ := by
    rw [hrel, ← mul_assoc, mul_one_div_cancel hsqrt_ne, one_mul]
  rw [hmul, mul_pow, cpow_half_pow_four hne]
  ring_nf
  simp [Complex.I_sq]

lemma modular_S_smul_S_smul (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_S_smul]
  ext
  simp

lemma th4_S_pow_four (τ : ℍ) : th4 (ModularGroup.S • τ) ^ 4 = -(τ : ℂ) ^ 2 * th2 τ ^ 4 := by
  have h1 := th2_S_pow_four (ModularGroup.S • τ)
  rw [modular_S_smul_S_smul] at h1
  have hS_coe : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    simp
  rw [hS_coe] at h1
  have hne : (τ : ℂ) ≠ 0 := τ.ne_zero
  calc th4 (ModularGroup.S • τ) ^ 4
      = -(τ : ℂ) ^ 2 * (-(-(τ : ℂ)⁻¹) ^ 2 * th4 (ModularGroup.S • τ) ^ 4) := by
        field_simp [hne]
    _ = -(τ : ℂ) ^ 2 * th2 τ ^ 4 := by rw [← h1]

/-! ### Holomorphicity and limits at infinity -/

lemma mdifferentiable_th3 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) th3 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := jacobiTheta₂ 0) ?_ ?_
  · intro z hz
    exact (differentiableAt_jacobiTheta₂_snd 0 hz).differentiableWithinAt
  · intro z hz
    simp [th3, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma mdifferentiable_th4 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) th4 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := jacobiTheta₂ (1 / 2 : ℂ)) ?_ ?_
  · intro z hz
    exact (differentiableAt_jacobiTheta₂_snd (1 / 2 : ℂ) hz).differentiableWithinAt
  · intro z hz
    simp [th4, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma mdifferentiable_th2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) th2 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr
    (f := fun z : ℂ => Complex.exp (Real.pi * Complex.I * z / 4) * jacobiTheta₂ (z / 2) z) ?_ ?_
  · intro z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Real.pi * Complex.I * w / 4)) z := by
      fun_prop
    have h2 : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta₂ (w / 2) w) z := by
      have hp : HasFDerivAt (fun w : ℂ => (w / 2, w))
          ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ |>.prod (ContinuousLinearMap.id ℂ ℂ)) z := by
        have ha : HasFDerivAt (fun w : ℂ => w / 2) ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) z := by
          simpa [div_eq_mul_inv, mul_comm] using
            (hasFDerivAt_id z).const_mul ((1 / 2 : ℂ))
        exact ha.prodMk (hasFDerivAt_id z)
      exact (HasFDerivAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
        (f := fun w : ℂ => (w / 2, w)) z (hasFDerivAt_jacobiTheta₂ (z / 2) hz) hp).differentiableAt
    exact (h1.mul h2).differentiableWithinAt
  · intro z hz
    simp [th2, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma tendsto_qHalf_atImInfty : Tendsto qHalf atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_qHalf]
  have h1 : Tendsto (fun y : ℝ => Real.exp (-Real.pi * y)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) tendsto_id
  exact h1.comp Filter.tendsto_comap

lemma tendsto_th3_atImInfty : Tendsto th3 atImInfty (𝓝 1) := by
  have hsub : Tendsto (fun τ : ℍ => th3 τ - 1) atImInfty (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbig : (fun τ : ℍ => th3 τ - 1) =O[atImInfty] (fun τ : ℍ => Real.exp (-Real.pi * τ.im)) := by
      have h0 := isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto
        (show Tendsto (fun τ : ℍ => (τ : ℂ)) atImInfty (comap Complex.im atTop) from
          Filter.tendsto_comap_iff.mpr Filter.tendsto_comap)
      simpa only [Function.comp_def, th3, ← jacobiTheta_eq_jacobiTheta₂, UpperHalfPlane.coe_im] using h0
    have hlim : Tendsto (fun τ : ℍ => Real.exp (-Real.pi * τ.im)) atImInfty (𝓝 0) := by
      simpa only [← norm_qHalf] using tendsto_zero_iff_norm_tendsto_zero.mp tendsto_qHalf_atImInfty
    exact tendsto_zero_iff_norm_tendsto_zero.mp (hbig.trans_tendsto hlim)
  simpa using hsub.add_const (1 : ℂ)

lemma tendsto_th4_atImInfty : Tendsto th4 atImInfty (𝓝 1) := by
  have hT : Tendsto (fun τ : ℍ => ModularGroup.T • τ) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    have him : (fun τ : ℍ => (ModularGroup.T • τ).im) = UpperHalfPlane.im := by
      ext τ
      rw [UpperHalfPlane.modular_T_smul]
      simp
    rw [Function.comp_def, him]
    exact Filter.tendsto_comap
  exact (tendsto_th3_atImInfty.comp hT).congr (fun τ => th3_T τ)

private lemma norm_tsum_qHalf_tri_sub_one_le {τ : ℍ} (hr : ‖qHalf τ‖ < 1 / 2) :
    ‖(∑' j : ℕ, qHalf τ ^ (j * (j + 1))) - 1‖ ≤ 2 * ‖qHalf τ‖ := by
  set r := ‖qHalf τ‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := lt_trans hr (by norm_num)
  have hsum : Summable (fun j : ℕ => qHalf τ ^ (j * (j + 1))) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ => r ^ j) (summable_geometric_of_lt_one hr0 hr1) ?_
    intro j
    rw [norm_pow]
    exact pow_le_pow_of_le_one hr0 hr1.le (Nat.le_mul_of_pos_right j (Nat.succ_pos j))
  have hsplit : (∑' j : ℕ, qHalf τ ^ (j * (j + 1))) - 1 =
      ∑' j : ℕ, qHalf τ ^ ((j + 1) * (j + 2)) := by
    rw [hsum.tsum_eq_zero_add]
    simp
  rw [hsplit]
  have hsum' : Summable (fun j : ℕ => ‖qHalf τ ^ ((j + 1) * (j + 2))‖) :=
    ((summable_nat_add_iff 1).mpr hsum).norm
  have hgeo : HasSum (fun j : ℕ => r * r ^ j) (r / (1 - r)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have hle : ∀ j : ℕ, ‖qHalf τ ^ ((j + 1) * (j + 2))‖ ≤ r * r ^ j := by
    intro j
    rw [norm_pow, ← pow_succ']
    refine pow_le_pow_of_le_one hr0 hr1.le ?_
    nlinarith
  have h1 : ‖∑' j : ℕ, qHalf τ ^ ((j + 1) * (j + 2))‖ ≤ r / (1 - r) :=
    (norm_tsum_le_tsum_norm hsum').trans ((hsum'.tsum_mono hgeo.summable hle).trans_eq hgeo.tsum_eq)
  have h2 : r / (1 - r) ≤ 2 * r := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact h1.trans h2

lemma tendsto_tsum_qHalf_tri_atImInfty :
    Tendsto (fun τ : ℍ => ∑' j : ℕ, qHalf τ ^ (j * (j + 1))) atImInfty (𝓝 1) := by
  have hsub : Tendsto (fun τ : ℍ => (∑' j : ℕ, qHalf τ ^ (j * (j + 1))) - 1) atImInfty (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp tendsto_qHalf_atImInfty).const_mul 2)
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp tendsto_qHalf_atImInfty).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with τ hτ
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_tsum_qHalf_tri_sub_one_le hτ
  simpa using hsub.add_const (1 : ℂ)

lemma tendsto_th2_pow_four_atImInfty : Tendsto (fun τ : ℍ => th2 τ ^ 4) atImInfty (𝓝 0) := by
  have h : Tendsto (fun τ : ℍ => 16 * qHalf τ * (∑' j : ℕ, qHalf τ ^ (j * (j + 1))) ^ 4)
      atImInfty (𝓝 (16 * 0 * 1 ^ 4)) :=
    ((tendsto_qHalf_atImInfty.const_mul 16).mul (tendsto_tsum_qHalf_tri_atImInfty.pow 4))
  simpa [th2_pow_four] using h

/-! ### The three classical theta-modular identities -/

private lemma F_jacobi_slash_T :
    ((fun τ : ℍ => (th3 τ ^ 4 - th4 τ ^ 4 - th2 τ ^ 4) ^ 2) ∣[(4 : ℤ)] ModularGroup.T) =
      (fun τ : ℍ => (th3 τ ^ 4 - th4 τ ^ 4 - th2 τ ^ 4) ^ 2) := by
  rw [slash_T_eq_iff]
  intro τ
  rw [th3_T, th4_T, th2_T_pow_four]
  ring

private lemma F_jacobi_slash_S :
    ((fun τ : ℍ => (th3 τ ^ 4 - th4 τ ^ 4 - th2 τ ^ 4) ^ 2) ∣[(4 : ℤ)] ModularGroup.S) =
      (fun τ : ℍ => (th3 τ ^ 4 - th4 τ ^ 4 - th2 τ ^ 4) ^ 2) := by
  rw [slash_S_eq_iff]
  intro τ
  rw [th3_S_pow_four, th4_S_pow_four, th2_S_pow_four]
  simp only [zpow_ofNat]
  ring

theorem jacobi_quartic_identity (τ : ℍ) : th3 τ ^ 4 = th4 τ ^ 4 + th2 τ ^ 4 := by
  let F : CuspForm 𝒮ℒ 4 := mkSL2ZCuspForm
    (fun z => (th3 z ^ 4 - th4 z ^ 4 - th2 z ^ 4) ^ 2)
    F_jacobi_slash_S F_jacobi_slash_T
    (((mdifferentiable_th3.pow 4).sub (mdifferentiable_th4.pow 4)).sub
      (mdifferentiable_th2.pow 4) |>.pow 2)
    (by
      rw [IsZeroAtImInfty, Filter.ZeroAtFilter]
      have hlim : Tendsto (fun z : ℍ => (th3 z ^ 4 - th4 z ^ 4 - th2 z ^ 4) ^ 2)
          atImInfty (𝓝 ((1 ^ 4 - 1 ^ 4 - 0) ^ 2)) :=
        (((tendsto_th3_atImInfty.pow 4).sub (tendsto_th4_atImInfty.pow 4)).sub
          tendsto_th2_pow_four_atImInfty).pow 2
      simpa using hlim)
  have hzero : F = 0 := by
    have hr := CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num : (4 : ℤ) < 12)
    exact (rank_zero_iff_forall_zero.mp hr) F
  have hτ : F τ = 0 := by simp [hzero]
  change (th3 τ ^ 4 - th4 τ ^ 4 - th2 τ ^ 4) ^ 2 = 0 at hτ
  have hsub : th3 τ ^ 4 - th4 τ ^ 4 - th2 τ ^ 4 = 0 :=
    (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hτ
  linear_combination hsub

private lemma F_E4_slash_T :
    ((fun τ : ℍ => (1 / 2 : ℂ) * (th2 τ ^ 8 + th3 τ ^ 8 + th4 τ ^ 8)) ∣[(4 : ℤ)] ModularGroup.T) =
      (fun τ : ℍ => (1 / 2 : ℂ) * (th2 τ ^ 8 + th3 τ ^ 8 + th4 τ ^ 8)) := by
  rw [slash_T_eq_iff]
  intro τ
  rw [th2_T_pow_eight, th3_T, th4_T]
  ring

private lemma F_E4_slash_S :
    ((fun τ : ℍ => (1 / 2 : ℂ) * (th2 τ ^ 8 + th3 τ ^ 8 + th4 τ ^ 8)) ∣[(4 : ℤ)] ModularGroup.S) =
      (fun τ : ℍ => (1 / 2 : ℂ) * (th2 τ ^ 8 + th3 τ ^ 8 + th4 τ ^ 8)) := by
  rw [slash_S_eq_iff]
  intro τ
  have h2 : th2 (ModularGroup.S • τ) ^ 8 = (τ : ℂ) ^ 4 * th4 τ ^ 8 := by
    calc th2 (ModularGroup.S • τ) ^ 8 = (th2 (ModularGroup.S • τ) ^ 4) ^ 2 := by ring
      _ = (-(τ : ℂ) ^ 2 * th4 τ ^ 4) ^ 2 := by rw [th2_S_pow_four]
      _ = (τ : ℂ) ^ 4 * th4 τ ^ 8 := by ring
  have h3 : th3 (ModularGroup.S • τ) ^ 8 = (τ : ℂ) ^ 4 * th3 τ ^ 8 := by
    calc th3 (ModularGroup.S • τ) ^ 8 = (th3 (ModularGroup.S • τ) ^ 4) ^ 2 := by ring
      _ = (-(τ : ℂ) ^ 2 * th3 τ ^ 4) ^ 2 := by rw [th3_S_pow_four]
      _ = (τ : ℂ) ^ 4 * th3 τ ^ 8 := by ring
  have h4 : th4 (ModularGroup.S • τ) ^ 8 = (τ : ℂ) ^ 4 * th2 τ ^ 8 := by
    calc th4 (ModularGroup.S • τ) ^ 8 = (th4 (ModularGroup.S • τ) ^ 4) ^ 2 := by ring
      _ = (-(τ : ℂ) ^ 2 * th2 τ ^ 4) ^ 2 := by rw [th4_S_pow_four]
      _ = (τ : ℂ) ^ 4 * th2 τ ^ 8 := by ring
  rw [h2, h3, h4]
  simp only [zpow_ofNat]
  ring

lemma tendsto_E4_atImInfty : Tendsto (fun τ : ℍ => E₄ τ) atImInfty (𝓝 1) := by
  have hper : Function.Periodic ((E₄ : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  have hana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hval0 : UpperHalfPlane.cuspFunction 1 (E₄ : ℍ → ℂ) 0 = 1 := by
    have hq0 := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos hana hper] at hq0
    rw [UpperHalfPlane.cuspFunction_apply_zero one_pos hana hper]
    exact hq0
  have hlim : Tendsto (fun τ : ℍ => UpperHalfPlane.cuspFunction 1 (E₄ : ℍ → ℂ) (Periodic.qParam 1 τ))
      atImInfty (𝓝 1) := by
    rw [← hval0]
    exact hana.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  exact hlim.congr (fun τ => SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero)

theorem E4_eq_theta8 (τ : ℍ) :
    E₄ τ = (1 / 2 : ℂ) * (th2 τ ^ 8 + th3 τ ^ 8 + th4 τ ^ 8) := by
  have hlimF : Tendsto (fun z : ℍ => (1 / 2 : ℂ) * (th2 z ^ 8 + th3 z ^ 8 + th4 z ^ 8))
      atImInfty (𝓝 1) := by
    have h2 : Tendsto (fun z : ℍ => th2 z ^ 8) atImInfty (𝓝 0) := by
      simpa [show ∀ w : ℂ, w ^ 8 = (w ^ 4) ^ 2 from fun w => by ring] using
        tendsto_th2_pow_four_atImInfty.pow 2
    have hsum := ((h2.add (tendsto_th3_atImInfty.pow 8)).add (tendsto_th4_atImInfty.pow 8)).const_mul (1 / 2 : ℂ)
    have hval : (1 / 2 : ℂ) * (0 + 1 ^ 8 + 1 ^ 8) = 1 := by norm_num
    rwa [hval] at hsum
  let F : ModularForm 𝒮ℒ 4 := mkSL2ZModularForm
    (fun z => (1 / 2 : ℂ) * (th2 z ^ 8 + th3 z ^ 8 + th4 z ^ 8))
    F_E4_slash_S F_E4_slash_T
    (mdifferentiable_const.mul
      (((mdifferentiable_th2.pow 8).add (mdifferentiable_th3.pow 8)).add
        (mdifferentiable_th4.pow 8)))
    (isBoundedAtImInfty_of_tendsto hlimF)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • E₄ = F :=
    (finrank_eq_one_iff_of_nonzero' E₄ (E_ne_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_four_rank_one) F
  have hc1 : c = 1 := by
    have hlim_c : Tendsto (fun z : ℍ => c * E₄ z) atImInfty (𝓝 (c * 1)) :=
      tendsto_E4_atImInfty.const_mul c
    have hlim_eq : (fun z : ℍ => c * E₄ z) = (fun z : ℍ => F z) := by
      ext z
      exact congrFun (congrArg DFunLike.coe hc) z
    rw [hlim_eq] at hlim_c
    simpa using tendsto_nhds_unique hlim_c hlimF
  have hτ := congrFun (congrArg DFunLike.coe hc) τ
  change c * E₄ τ = (1 / 2 : ℂ) * (th2 τ ^ 8 + th3 τ ^ 8 + th4 τ ^ 8) at hτ
  simpa [hc1] using hτ

private lemma F_Delta_slash_T :
    ((fun τ : ℍ => (1 / 256 : ℂ) * th2 τ ^ 8 * th3 τ ^ 8 * th4 τ ^ 8) ∣[(12 : ℤ)] ModularGroup.T) =
      (fun τ : ℍ => (1 / 256 : ℂ) * th2 τ ^ 8 * th3 τ ^ 8 * th4 τ ^ 8) := by
  rw [slash_T_eq_iff]
  intro τ
  rw [th2_T_pow_eight, th3_T, th4_T]
  ring

private lemma F_Delta_slash_S :
    ((fun τ : ℍ => (1 / 256 : ℂ) * th2 τ ^ 8 * th3 τ ^ 8 * th4 τ ^ 8) ∣[(12 : ℤ)] ModularGroup.S) =
      (fun τ : ℍ => (1 / 256 : ℂ) * th2 τ ^ 8 * th3 τ ^ 8 * th4 τ ^ 8) := by
  rw [slash_S_eq_iff]
  intro τ
  have h2 : th2 (ModularGroup.S • τ) ^ 8 = (τ : ℂ) ^ 4 * th4 τ ^ 8 := by
    calc th2 (ModularGroup.S • τ) ^ 8 = (th2 (ModularGroup.S • τ) ^ 4) ^ 2 := by ring
      _ = (-(τ : ℂ) ^ 2 * th4 τ ^ 4) ^ 2 := by rw [th2_S_pow_four]
      _ = (τ : ℂ) ^ 4 * th4 τ ^ 8 := by ring
  have h3 : th3 (ModularGroup.S • τ) ^ 8 = (τ : ℂ) ^ 4 * th3 τ ^ 8 := by
    calc th3 (ModularGroup.S • τ) ^ 8 = (th3 (ModularGroup.S • τ) ^ 4) ^ 2 := by ring
      _ = (-(τ : ℂ) ^ 2 * th3 τ ^ 4) ^ 2 := by rw [th3_S_pow_four]
      _ = (τ : ℂ) ^ 4 * th3 τ ^ 8 := by ring
  have h4 : th4 (ModularGroup.S • τ) ^ 8 = (τ : ℂ) ^ 4 * th2 τ ^ 8 := by
    calc th4 (ModularGroup.S • τ) ^ 8 = (th4 (ModularGroup.S • τ) ^ 4) ^ 2 := by ring
      _ = (-(τ : ℂ) ^ 2 * th2 τ ^ 4) ^ 2 := by rw [th4_S_pow_four]
      _ = (τ : ℂ) ^ 4 * th2 τ ^ 8 := by ring
  rw [h2, h3, h4]
  simp only [zpow_ofNat]
  ring

theorem discriminant_eq_theta24 (τ : ℍ) :
    ModularForm.discriminant τ = (1 / 256 : ℂ) * th2 τ ^ 8 * th3 τ ^ 8 * th4 τ ^ 8 := by
  let F : CuspForm 𝒮ℒ 12 := mkSL2ZCuspForm
    (fun z => (1 / 256 : ℂ) * th2 z ^ 8 * th3 z ^ 8 * th4 z ^ 8)
    F_Delta_slash_S F_Delta_slash_T
    (((mdifferentiable_const.mul (mdifferentiable_th2.pow 8)).mul (mdifferentiable_th3.pow 8)).mul
      (mdifferentiable_th4.pow 8))
    (by
      rw [IsZeroAtImInfty, Filter.ZeroAtFilter]
      have h2 : Tendsto (fun z : ℍ => th2 z ^ 8) atImInfty (𝓝 0) := by
        simpa [show ∀ w : ℂ, w ^ 8 = (w ^ 4) ^ 2 from fun w => by ring] using
          tendsto_th2_pow_four_atImInfty.pow 2
      have hlim := (((h2.const_mul (1 / 256 : ℂ)).mul (tendsto_th3_atImInfty.pow 8)).mul
        (tendsto_th4_atImInfty.pow 8))
      simpa using hlim)
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve F
  have hratio_F : Tendsto (fun z : ℍ => F z / Periodic.qParam (1 : ℝ) (z : ℂ)) atImInfty (𝓝 1) := by
    have hEq : ∀ z : ℍ, F z / Periodic.qParam (1 : ℝ) (z : ℂ) =
        (∑' j : ℕ, qHalf z ^ (j * (j + 1))) ^ 8 * th3 z ^ 8 * th4 z ^ 8 := by
      intro z
      have hq : Periodic.qParam (1 : ℝ) (z : ℂ) ≠ 0 := Complex.exp_ne_zero _
      have h2 : th2 z ^ 8 = 256 * Periodic.qParam (1 : ℝ) (z : ℂ) *
          (∑' j : ℕ, qHalf z ^ (j * (j + 1))) ^ 8 := by
        calc th2 z ^ 8 = (th2 z ^ 4) ^ 2 := by ring
          _ = (16 * qHalf z * (∑' j : ℕ, qHalf z ^ (j * (j + 1))) ^ 4) ^ 2 := by rw [th2_pow_four]
          _ = 256 * qHalf z ^ 2 * (∑' j : ℕ, qHalf z ^ (j * (j + 1))) ^ 8 := by ring
          _ = 256 * Periodic.qParam (1 : ℝ) (z : ℂ) * (∑' j : ℕ, qHalf z ^ (j * (j + 1))) ^ 8 := by
            rw [qHalf_sq]
      change ((1 / 256 : ℂ) * th2 z ^ 8 * th3 z ^ 8 * th4 z ^ 8) / Periodic.qParam (1 : ℝ) (z : ℂ) = _
      rw [h2]
      field_simp [hq]
    simp_rw [hEq]
    simpa using ((tendsto_tsum_qHalf_tri_atImInfty.pow 8).mul (tendsto_th3_atImInfty.pow 8)).mul
      (tendsto_th4_atImInfty.pow 8)
  have hratio_D : Tendsto (fun z : ℍ => (c • CuspForm.discriminant) z / Periodic.qParam (1 : ℝ) (z : ℂ))
      atImInfty (𝓝 c) := by
    have hEq : ∀ z : ℍ, (c • CuspForm.discriminant) z / Periodic.qParam (1 : ℝ) (z : ℂ) =
        c * ∏' n : ℕ, (1 - ModularForm.eta_q n z) ^ 24 := by
      intro z
      have hq : Periodic.qParam (1 : ℝ) (z : ℂ) ≠ 0 := Complex.exp_ne_zero _
      change (c * ModularForm.discriminant z) / Periodic.qParam (1 : ℝ) (z : ℂ) = _
      rw [ModularForm.discriminant_eq_q_prod z]
      field_simp [hq]
    simp_rw [hEq]
    simpa using ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.const_mul c
  have hc1 : c = 1 := by
    have hcongr : (fun z : ℍ => (c • CuspForm.discriminant) z / Periodic.qParam (1 : ℝ) (z : ℂ)) =
        (fun z : ℍ => F z / Periodic.qParam (1 : ℝ) (z : ℂ)) := by
      ext z
      rw [hc]
    rw [hcongr] at hratio_D
    exact tendsto_nhds_unique hratio_D hratio_F
  have hτ := congrFun (congrArg DFunLike.coe hc) τ
  change c * ModularForm.discriminant τ = (1 / 256 : ℂ) * th2 τ ^ 8 * th3 τ ^ 8 * th4 τ ^ 8 at hτ
  simpa [hc1] using hτ

/-! ### Non-vanishing of th3 and exact algebraic equation linking lam and jInv -/

lemma th3_ne_zero (τ : ℍ) : th3 τ ≠ 0 := by
  intro h0
  have hD := discriminant_eq_theta24 τ
  rw [h0, zero_pow (by norm_num), mul_zero, zero_mul] at hD
  exact ModularForm.discriminant_ne_zero τ hD

noncomputable def jInv (τ : ℍ) : ℂ := E₄ τ ^ 3 / ModularForm.discriminant τ

noncomputable def lam (τ : ℍ) : ℂ := (th2 τ / th3 τ) ^ 4

lemma jInv_SL2Z_invariant (γ : SL(2, ℤ)) (τ : ℍ) : jInv (γ • τ) = jInv τ := by
  have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have hE : E₄ (γ • τ) = (UpperHalfPlane.denom γ τ) ^ (4 : ℤ) * E₄ τ := by
    have h := congrFun (SlashInvariantForm.slash_action_eqn E₄ γ hγ) τ
    rw [← ModularForm.SL_slash, SL_slash_apply, zpow_neg] at h
    have hne : (UpperHalfPlane.denom γ τ) ^ (4 : ℤ) ≠ 0 :=
      zpow_ne_zero 4 (UpperHalfPlane.denom_ne_zero γ τ)
    calc E₄ (γ • τ)
        = (UpperHalfPlane.denom γ τ) ^ (4 : ℤ) * (E₄ (γ • τ) * ((UpperHalfPlane.denom γ τ) ^ (4 : ℤ))⁻¹) := by
          field_simp [hne]
      _ = (UpperHalfPlane.denom γ τ) ^ (4 : ℤ) * E₄ τ := by rw [h]
  have hD : ModularForm.discriminant (γ • τ) =
      (UpperHalfPlane.denom γ τ) ^ (12 : ℤ) * ModularForm.discriminant τ := by
    have h := congrFun (SlashInvariantForm.slash_action_eqn CuspForm.discriminant γ hγ) τ
    rw [← ModularForm.SL_slash, SL_slash_apply, zpow_neg] at h
    have hne : (UpperHalfPlane.denom γ τ) ^ (12 : ℤ) ≠ 0 :=
      zpow_ne_zero 12 (UpperHalfPlane.denom_ne_zero γ τ)
    calc ModularForm.discriminant (γ • τ)
        = (UpperHalfPlane.denom γ τ) ^ (12 : ℤ) *
            (ModularForm.discriminant (γ • τ) * ((UpperHalfPlane.denom γ τ) ^ (12 : ℤ))⁻¹) := by
          field_simp [hne]
      _ = (UpperHalfPlane.denom γ τ) ^ (12 : ℤ) * ModularForm.discriminant τ := by
          simpa using congrArg ((UpperHalfPlane.denom γ τ) ^ (12 : ℤ) * ·) h
  have hne : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hDne : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  rw [jInv, jInv, hE, hD]
  simp only [zpow_ofNat]
  field_simp [hne, hDne]

theorem lam_jInv_poly_eq_zero (τ : ℍ) :
    256 * (1 - lam τ + lam τ ^ 2) ^ 3 - jInv τ * lam τ ^ 2 * (1 - lam τ) ^ 2 = 0 := by
  have h3 : th3 τ ≠ 0 := th3_ne_zero τ
  have hDne : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hjac := jacobi_quartic_identity τ
  have h1mlam : 1 - lam τ = (th4 τ / th3 τ) ^ 4 := by
    rw [lam]
    field_simp [h3]
    linear_combination hjac
  have hE4 : E₄ τ = th3 τ ^ 8 * (1 - lam τ + lam τ ^ 2) := by
    rw [E4_eq_theta8 τ, lam]
    have h4 : th4 τ ^ 4 = th3 τ ^ 4 - th2 τ ^ 4 := by linear_combination -hjac
    have h48 : th4 τ ^ 8 = (th3 τ ^ 4 - th2 τ ^ 4) ^ 2 := by
      calc th4 τ ^ 8 = (th4 τ ^ 4) ^ 2 := by ring
        _ = (th3 τ ^ 4 - th2 τ ^ 4) ^ 2 := by rw [h4]
    rw [h48]
    field_simp [h3]
    ring
  have hDel : ModularForm.discriminant τ =
      (1 / 256 : ℂ) * th3 τ ^ 24 * lam τ ^ 2 * (1 - lam τ) ^ 2 := by
    rw [discriminant_eq_theta24 τ, h1mlam, lam]
    field_simp [h3]
  have hlam_ne : lam τ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, zero_mul] at hDel
    exact hDne hDel
  have h1mlam_ne : 1 - lam τ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hDel
    exact hDne hDel
  rw [jInv, hE4, hDel]
  field_simp [h3, hlam_ne, h1mlam_ne]
  ring

theorem isAlgebraic_lam_of_isAlgebraic_jInv {τ : ℍ} (hj : IsAlgebraic ℚ (jInv τ)) :
    IsAlgebraic ℚ (lam τ) := by
  let S : Subalgebra ℚ ℂ := Algebra.adjoin ℚ ({jInv τ} : Set ℂ)
  have hjS : jInv τ ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  let jS : S := ⟨jInv τ, hjS⟩
  let P : Polynomial S :=
    Polynomial.C (256 : S) * (1 - Polynomial.X + Polynomial.X ^ 2) ^ 3 -
      Polynomial.C jS * Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc6 := congrArg (fun p : Polynomial S => p.coeff 6) h0
    have hexp : P =
        Polynomial.C (256 : S) * Polynomial.X ^ 6 +
        Polynomial.C (-768 : S) * Polynomial.X ^ 5 +
        Polynomial.C (1536 - jS) * Polynomial.X ^ 4 +
        Polynomial.C (-1792 + 2 * jS) * Polynomial.X ^ 3 +
        Polynomial.C (1536 - jS) * Polynomial.X ^ 2 +
        Polynomial.C (-768 : S) * Polynomial.X +
        Polynomial.C (256 : S) := by
      dsimp only [P]
      simp only [map_sub, map_add, map_mul, map_neg, map_ofNat]
      ring
    have hcoeff : P.coeff 6 = 256 := by
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]
      norm_num
    rw [hcoeff, Polynomial.coeff_zero] at hc6
    have hval := congrArg Subtype.val hc6
    norm_num at hval
  have heval : Polynomial.aeval (lam τ) P = 0 := by
    have h : Polynomial.aeval (lam τ) P =
        256 * (1 - lam τ + lam τ ^ 2) ^ 3 - jInv τ * lam τ ^ 2 * (1 - lam τ) ^ 2 := by
      simp only [P, map_sub, map_add, map_mul, map_pow, map_one,
        Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    rw [h]
    exact lam_jInv_poly_eq_zero τ
  have hlamS : IsAlgebraic S (lam τ) := ⟨P, hP_ne, heval⟩
  have hFin : Module.Finite ℚ S := Algebra.finite_adjoin_simple_of_isIntegral hj.isIntegral
  have hInt : Algebra.IsIntegral ℚ S := Algebra.IsIntegral.of_finite ℚ S
  exact hlamS.restrictScalars_of_isIntegral ℚ

/-! ## Section: Sec2_HeckeOrbit -/

/-! ### Rational q-expansions of E4, E6, Delta, Delta/q, and q*j -/

noncomputable def E4_Q : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 1 else 240 * (σ 3 m : ℚ)

noncomputable def E6_Q : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 1 else -504 * (σ 5 m : ℚ)

lemma bernoulli4_factor_eq : -(2 * (4 : ℂ) / bernoulli 4) = 240 := by
  have h1 := ModularForm.E₄_qExpansion_coeff_one
  have h2 := EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ 1
  simp only [one_ne_zero, ↓reduceIte, show (4 : ℕ) - 1 = 3 by rfl] at h2
  rw [h2] at h1
  simpa using h1

lemma bernoulli6_factor_eq : -(2 * (6 : ℂ) / bernoulli 6) = -504 := by
  have h1 := ModularForm.E₆_qExpansion_coeff_one
  have h2 := EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ 1
  simp only [one_ne_zero, ↓reduceIte, show (6 : ℕ) - 1 = 5 by rfl] at h2
  rw [h2] at h1
  simpa using h1

lemma E4_Q_map : E4_Q.map (algebraMap ℚ ℂ) = UpperHalfPlane.qExpansion 1 (E₄ : ℍ → ℂ) := by
  ext m
  rw [PowerSeries.coeff_map, E4_Q, PowerSeries.coeff_mk]
  have hE := EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ m
  rw [hE]
  split_ifs with hm
  · simp
  · rw [show (4 : ℕ) - 1 = 3 by rfl]
    have hf := bernoulli4_factor_eq
    push_cast at hf ⊢
    rw [hf]
    norm_num

lemma E6_Q_map : E6_Q.map (algebraMap ℚ ℂ) = UpperHalfPlane.qExpansion 1 (E₆ : ℍ → ℂ) := by
  ext m
  rw [PowerSeries.coeff_map, E6_Q, PowerSeries.coeff_mk]
  have hE := EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ m
  rw [hE]
  split_ifs with hm
  · simp
  · rw [show (6 : ℕ) - 1 = 5 by rfl]
    have hf := bernoulli6_factor_eq
    push_cast at hf ⊢
    rw [hf]
    norm_num

noncomputable def Delta_Q : PowerSeries ℚ :=
  PowerSeries.C (1 / 1728 : ℚ) * (E4_Q ^ 3 - E6_Q ^ 2)

lemma Delta_Q_map :
    Delta_Q.map (algebraMap ℚ ℂ) = UpperHalfPlane.qExpansion 1 ModularForm.discriminant := by
  have hfun : (ModularForm.discriminant : ℍ → ℂ) =
      ((1 / 1728 : ℂ) • (ModularForm.mcast (by decide) (E₄.pow 3) -
        ModularForm.mcast (by decide) (E₆.pow 2) : ModularForm 𝒮ℒ 12) : ℍ → ℂ) := by
    ext z
    change ModularForm.discriminant z = (1 / 1728 : ℂ) * (E₄ z ^ 3 - E₆ z ^ 2)
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]
    ring
  rw [hfun,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rw [Delta_Q, map_mul, PowerSeries.map_C, map_sub, map_pow, map_pow, E4_Q_map, E6_Q_map]
  ext m
  simp [PowerSeries.coeff_C_mul]

lemma ps_coeff_X_mul {R : Type*} [Semiring R] (F : PowerSeries R) (m : ℕ) :
    (PowerSeries.X * F).coeff (m + 1) = F.coeff m := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro k _ hk1
    simp [PowerSeries.coeff_X, hk1]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma Delta_Q_coeff_zero : Delta_Q.coeff 0 = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [← PowerSeries.coeff_map, Delta_Q_map, map_zero]
  exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

lemma Delta_Q_coeff_one : Delta_Q.coeff 1 = 1 := by
  apply (algebraMap ℚ ℂ).injective
  rw [← PowerSeries.coeff_map, Delta_Q_map, map_one]
  exact ModularForm.discriminant_qExpansion_coeff_one

noncomputable def Delta_shift_Q : PowerSeries ℚ :=
  PowerSeries.mk fun m => Delta_Q.coeff (m + 1)

lemma Delta_shift_Q_coeff_zero : Delta_shift_Q.coeff 0 = 1 := by
  simp [Delta_shift_Q, Delta_Q_coeff_one]

lemma Delta_Q_eq_X_mul_shift : Delta_Q = PowerSeries.X * Delta_shift_Q := by
  ext m
  cases m with
  | zero => simp [Delta_Q_coeff_zero]
  | succ m => rw [ps_coeff_X_mul]; simp [Delta_shift_Q]

lemma isUnit_Delta_shift_Q : IsUnit Delta_shift_Q := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff Delta_shift_Q = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact Delta_shift_Q_coeff_zero
  rw [h]
  exact isUnit_one

noncomputable def Delta_shift_Q_inv : PowerSeries ℚ :=
  ↑(isUnit_Delta_shift_Q.unit⁻¹)

lemma Delta_shift_Q_mul_inv : Delta_shift_Q * Delta_shift_Q_inv = 1 :=
  isUnit_Delta_shift_Q.unit.mul_inv

lemma Delta_shift_Q_inv_mul : Delta_shift_Q_inv * Delta_shift_Q = 1 := by
  rw [mul_comm]
  exact Delta_shift_Q_mul_inv

noncomputable def qJ_Q : PowerSeries ℚ := E4_Q ^ 3 * Delta_shift_Q_inv

/-! ### Analytic q-expansions of deltaDivQ and qJ_fn -/

noncomputable def deltaDivQ (τ : ℍ) : ℂ :=
  ModularForm.discriminant τ / Periodic.qParam (1 : ℝ) (τ : ℂ)

noncomputable def qJ_fn (τ : ℍ) : ℂ :=
  Periodic.qParam (1 : ℝ) (τ : ℂ) * jInv τ

lemma deltaDivQ_eq_tprod (τ : ℍ) :
    deltaDivQ τ = ∏' n : ℕ, (1 - ModularForm.eta_q n τ) ^ 24 := by
  rw [deltaDivQ, ModularForm.discriminant_eq_q_prod τ]
  have hq : Periodic.qParam (1 : ℝ) (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hq]

lemma deltaDivQ_ne_zero (τ : ℍ) : deltaDivQ τ ≠ 0 :=
  div_ne_zero (ModularForm.discriminant_ne_zero τ) (Complex.exp_ne_zero _)

lemma qJ_fn_eq_div (τ : ℍ) : qJ_fn τ = E₄ τ ^ 3 / deltaDivQ τ := by
  rw [qJ_fn, jInv, deltaDivQ]
  have hq : Periodic.qParam (1 : ℝ) (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hD : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  field_simp [hq, hD]

lemma tendsto_deltaDivQ_atImInfty : Tendsto deltaDivQ atImInfty (𝓝 1) :=
  ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr (fun τ => (deltaDivQ_eq_tprod τ).symm)

lemma tendsto_qJ_fn_atImInfty : Tendsto qJ_fn atImInfty (𝓝 1) := by
  have h := (tendsto_E4_atImInfty.pow 3).div tendsto_deltaDivQ_atImInfty one_ne_zero
  rw [one_pow, div_one] at h
  exact h.congr (fun τ => (qJ_fn_eq_div τ).symm)

lemma qParam_one_periodic_add_one (z : ℂ) :
    Periodic.qParam (1 : ℝ) (z + 1) = Periodic.qParam (1 : ℝ) z := by
  rw [Periodic.qParam, Periodic.qParam]
  simp only [Complex.ofReal_one, div_one]
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma periodic_deltaDivQ : Function.Periodic (deltaDivQ ∘ UpperHalfPlane.ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simp [hw]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw1,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw, deltaDivQ]
    have hD := SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL w
    simp only [Function.comp_apply, Complex.ofReal_one, UpperHalfPlane.ofComplex_apply_of_im_pos hw1,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw, CuspForm.coe_discriminant] at hD
    rw [hD, qParam_one_periodic_add_one]
  · have hw1 : (w + 1).im ≤ 0 := by simpa using not_lt.mp hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hw1]

lemma periodic_qJ_fn : Function.Periodic (qJ_fn ∘ UpperHalfPlane.ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simp [hw]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw1,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw, qJ_fn_eq_div]
    have hE := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL w
    simp only [Function.comp_apply, Complex.ofReal_one, UpperHalfPlane.ofComplex_apply_of_im_pos hw1,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw] at hE
    have hD := periodic_deltaDivQ w
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw1,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw] at hD
    rw [hE, hD]
  · have hw1 : (w + 1).im ≤ 0 := by simpa using not_lt.mp hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hw1]

lemma mdifferentiable_qParam_one :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * z)) ?_ ?_
  · intro z _
    have h : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I * w)) z := by
      fun_prop
    exact h.differentiableWithinAt
  · intro z hz
    simp [Periodic.qParam, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma mdifferentiable_deltaDivQ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) deltaDivQ :=
  CuspForm.discriminant.holo'.div mdifferentiable_qParam_one (fun _ => Complex.exp_ne_zero _)

lemma mdifferentiable_qJ_fn : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) qJ_fn := by
  have h : qJ_fn = fun τ => E₄ τ ^ 3 / deltaDivQ τ := funext qJ_fn_eq_div
  rw [h]
  exact (E₄.holo'.pow 3).div mdifferentiable_deltaDivQ deltaDivQ_ne_zero

lemma isBoundedAtImInfty_deltaDivQ : IsBoundedAtImInfty deltaDivQ :=
  isBoundedAtImInfty_of_tendsto tendsto_deltaDivQ_atImInfty

lemma isBoundedAtImInfty_qJ_fn : IsBoundedAtImInfty qJ_fn :=
  isBoundedAtImInfty_of_tendsto tendsto_qJ_fn_atImInfty

lemma isBoundedAtImInfty_mul {f g : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (fun τ : ℍ => f τ * g τ) := by
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff] at hf hg ⊢
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  refine ⟨max Cf 0 * max Cg 0, ?_⟩
  filter_upwards [hCf, hCg] with τ hτf hτg
  simp only [Pi.one_apply, norm_one, mul_one, norm_mul] at hτf hτg ⊢
  exact mul_le_mul (hτf.trans (le_max_left _ _)) (hτg.trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)

lemma qExpansion_coeff_unique_fn {h : ℝ} {f : ℍ → ℂ} {c : ℕ → ℂ} (hh : 0 < h)
    (hfanalytic : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam h (τ : ℂ) ^ m) (f τ)) (m : ℕ) :
    c m = (UpperHalfPlane.qExpansion h f).coeff m := by
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction hh hfanalytic hf).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (UpperHalfPlane.cuspFunction h f)
      (.ofScalars ℂ fun k => (UpperHalfPlane.qExpansion h f).coeff k) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using
      hfanalytic.hasFPowerSeriesAt
  have heq := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff m)
    (h1.eq_formalMultilinearSeries h2)
  simpa [FormalMultilinearSeries.coeff_ofScalars] using heq

lemma qExpansion_one_qParam_one :
    UpperHalfPlane.qExpansion 1 (fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ)) = PowerSeries.X := by
  have hper : Function.Periodic ((fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ)) ∘
      UpperHalfPlane.ofComplex) 1 := by
    intro w
    by_cases hw : 0 < w.im
    · have hw1 : 0 < (w + 1).im := by simp [hw]
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw1,
        UpperHalfPlane.ofComplex_apply_of_im_pos hw]
      exact qParam_one_periodic_add_one w
    · have hw1 : (w + 1).im ≤ 0 := by simpa using not_lt.mp hw
      simp [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos hw1]
  have hbdd : IsBoundedAtImInfty (fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ)) :=
    isBoundedAtImInfty_of_tendsto (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  have hana : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ))) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper mdifferentiable_qParam_one hbdd
  ext m
  symm
  refine qExpansion_coeff_unique_fn (c := fun k => (PowerSeries.X : PowerSeries ℂ).coeff k)
    one_pos hana (fun τ => ?_) m
  have hsingle : HasSum (fun k : ℕ => if k = 1 then Periodic.qParam (1 : ℝ) (τ : ℂ) else 0)
      (Periodic.qParam (1 : ℝ) (τ : ℂ)) := hasSum_ite_eq 1 _
  refine hsingle.congr_fun fun k => ?_
  by_cases hk : k = 1
  · subst hk; simp [PowerSeries.coeff_X]
  · simp [PowerSeries.coeff_X, hk]

lemma qExpansion_one_qParam_mul {g : ℍ → ℂ}
    (hper : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) 1)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hbdd : IsBoundedAtImInfty g) :
    UpperHalfPlane.qExpansion 1 (fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ) * g τ) =
      PowerSeries.X * UpperHalfPlane.qExpansion 1 g := by
  have hper_q : Function.Periodic ((fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ)) ∘
      UpperHalfPlane.ofComplex) 1 := by
    intro w
    by_cases hw : 0 < w.im
    · have hw1 : 0 < (w + 1).im := by simp [hw]
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw1,
        UpperHalfPlane.ofComplex_apply_of_im_pos hw]
      exact qParam_one_periodic_add_one w
    · have hw1 : (w + 1).im ≤ 0 := by simpa using not_lt.mp hw
      simp [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos hw1]
  have hana_q : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ))) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper_q mdifferentiable_qParam_one
      (isBoundedAtImInfty_of_tendsto (UpperHalfPlane.qParam_tendsto_atImInfty one_pos))
  have hana_g : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 g) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hhol hbdd
  have hmul : UpperHalfPlane.qExpansion 1
      ((fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ)) * g) =
      UpperHalfPlane.qExpansion 1 (fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ)) *
        UpperHalfPlane.qExpansion 1 g :=
    UpperHalfPlane.qExpansion_mul hana_q hana_g
  rw [qExpansion_one_qParam_one] at hmul
  exact hmul

lemma qExpansion_deltaDivQ :
    UpperHalfPlane.qExpansion 1 deltaDivQ = Delta_shift_Q.map (algebraMap ℚ ℂ) := by
  have hmul : (fun τ : ℍ => Periodic.qParam (1 : ℝ) (τ : ℂ) * deltaDivQ τ) =
      ModularForm.discriminant := by
    ext τ
    have hq : Periodic.qParam (1 : ℝ) (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    rw [deltaDivQ, mul_div_cancel₀ _ hq]
  have h1 : PowerSeries.X * UpperHalfPlane.qExpansion 1 deltaDivQ =
      UpperHalfPlane.qExpansion 1 ModularForm.discriminant := by
    rw [← qExpansion_one_qParam_mul periodic_deltaDivQ mdifferentiable_deltaDivQ
      isBoundedAtImInfty_deltaDivQ, hmul]
  rw [← Delta_Q_map, Delta_Q_eq_X_mul_shift, map_mul, PowerSeries.map_X] at h1
  ext m
  have hm := congrArg (fun p : PowerSeries ℂ => p.coeff (m + 1)) h1
  simpa [ps_coeff_X_mul] using hm

lemma qExpansion_qJ_fn :
    UpperHalfPlane.qExpansion 1 qJ_fn = qJ_Q.map (algebraMap ℚ ℂ) := by
  have hprod : (qJ_fn * deltaDivQ : ℍ → ℂ) = (fun τ : ℍ => E₄ τ ^ 3) := by
    ext τ
    change qJ_fn τ * deltaDivQ τ = E₄ τ ^ 3
    rw [qJ_fn_eq_div, div_mul_cancel₀ _ (deltaDivQ_ne_zero τ)]
  have hana_qJ : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 qJ_fn) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos periodic_qJ_fn mdifferentiable_qJ_fn
      isBoundedAtImInfty_qJ_fn
  have hana_d : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 deltaDivQ) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos periodic_deltaDivQ mdifferentiable_deltaDivQ
      isBoundedAtImInfty_deltaDivQ
  have hmul : UpperHalfPlane.qExpansion 1 (qJ_fn * deltaDivQ) =
      UpperHalfPlane.qExpansion 1 qJ_fn * UpperHalfPlane.qExpansion 1 deltaDivQ :=
    UpperHalfPlane.qExpansion_mul hana_qJ hana_d
  rw [hprod, qExpansion_deltaDivQ] at hmul
  have hE4_3 : UpperHalfPlane.qExpansion 1 (fun τ : ℍ => E₄ τ ^ 3) =
      (E4_Q ^ 3).map (algebraMap ℚ ℂ) := by
    have hpow := ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 3
    have hcoe : (⇑(E₄.pow 3) : ℍ → ℂ) = fun τ => E₄ τ ^ 3 := rfl
    rw [← hcoe, hpow, map_pow, E4_Q_map]
  rw [hE4_3] at hmul
  calc UpperHalfPlane.qExpansion 1 qJ_fn
      = UpperHalfPlane.qExpansion 1 qJ_fn * (1 : PowerSeries ℂ) := (mul_one _).symm
    _ = UpperHalfPlane.qExpansion 1 qJ_fn *
          (Delta_shift_Q.map (algebraMap ℚ ℂ) * Delta_shift_Q_inv.map (algebraMap ℚ ℂ)) := by
        rw [← map_mul, Delta_shift_Q_mul_inv, map_one]
    _ = (UpperHalfPlane.qExpansion 1 qJ_fn * Delta_shift_Q.map (algebraMap ℚ ℂ)) *
          Delta_shift_Q_inv.map (algebraMap ℚ ℂ) := (mul_assoc _ _ _).symm
    _ = (E4_Q ^ 3).map (algebraMap ℚ ℂ) * Delta_shift_Q_inv.map (algebraMap ℚ ℂ) := by
        rw [← hmul]
    _ = qJ_Q.map (algebraMap ℚ ℂ) := by rw [qJ_Q, map_mul]

lemma hasSum_qJ_fn (τ : ℍ) :
    HasSum (fun m : ℕ => ((qJ_Q.coeff m : ℚ) : ℂ) * Periodic.qParam (1 : ℝ) (τ : ℂ) ^ m)
      (qJ_fn τ) := by
  have h := UpperHalfPlane.hasSum_qExpansion one_pos periodic_qJ_fn mdifferentiable_qJ_fn
    isBoundedAtImInfty_qJ_fn τ
  rw [qExpansion_qJ_fn] at h
  refine h.congr_fun fun m => ?_
  simp [PowerSeries.coeff_map, smul_eq_mul]

/-! ### Upper-triangular determinant-n matrices and Hermite Normal Form -/

structure HnfMat (n : ℕ) where
  a : ℕ
  b : ℕ
  d : ℕ
  ha : 0 < a
  hd : 0 < d
  had : a * d = n
  hb : b < d
deriving DecidableEq

lemma HnfMat.ext_iff {n : ℕ} {m₁ m₂ : HnfMat n} :
    m₁ = m₂ ↔ m₁.a = m₂.a ∧ m₁.b = m₂.b ∧ m₁.d = m₂.d := by
  cases m₁; cases m₂; simp

noncomputable instance instFintypeHnfMat (n : ℕ) : Fintype (HnfMat n) := by
  let f : HnfMat n → Fin (n + 1) × Fin (n + 1) × Fin (n + 1) := fun m =>
    have ha_le : m.a ≤ n := (Nat.le_mul_of_pos_right m.a m.hd).trans_eq m.had
    have hd_le : m.d ≤ n := (Nat.le_mul_of_pos_left m.d m.ha).trans_eq m.had
    (⟨m.a, Nat.lt_succ_of_le ha_le⟩,
     ⟨m.b, Nat.lt_succ_of_le (le_trans m.hb.le hd_le)⟩,
     ⟨m.d, Nat.lt_succ_of_le hd_le⟩)
  have hf : Function.Injective f := by
    intro m₁ m₂ h
    have h1 : m₁.a = m₂.a := congrArg (fun x => x.1.val) h
    have h2 : m₁.b = m₂.b := congrArg (fun x => x.2.1.val) h
    have h3 : m₁.d = m₂.d := congrArg (fun x => x.2.2.val) h
    exact HnfMat.ext_iff.mpr ⟨h1, h2, h3⟩
  exact Fintype.ofInjective f hf

def HnfMat.toMat {n : ℕ} (m : HnfMat n) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(m.a : ℤ), (m.b : ℤ); 0, (m.d : ℤ)]

lemma HnfMat.det_toMat {n : ℕ} (m : HnfMat n) : m.toMat.det = (n : ℤ) := by
  simp [HnfMat.toMat, Matrix.det_fin_two]
  exact_mod_cast m.had

private lemma hnf_act_im_aux (a b d : ℕ) (τ : ℍ) :
    (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ)).im = (a : ℝ) * τ.im / (d : ℝ) := by
  have h : ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ) =
      ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / ((d : ℝ) : ℂ) := by
    simp
  rw [h, Complex.div_ofReal_im]
  simp [Complex.add_im, Complex.mul_im]

noncomputable def HnfMat.act {n : ℕ} (m : HnfMat n) (τ : ℍ) : ℍ :=
  ⟨((m.a : ℂ) * (τ : ℂ) + (m.b : ℂ)) / (m.d : ℂ), by
    rw [hnf_act_im_aux]
    exact div_pos (mul_pos (Nat.cast_pos.mpr m.ha) τ.im_pos) (Nat.cast_pos.mpr m.hd)⟩

lemma HnfMat.act_im {n : ℕ} (m : HnfMat n) (τ : ℍ) :
    (m.act τ).im = (m.a : ℝ) * τ.im / (m.d : ℝ) :=
  hnf_act_im_aux m.a m.b m.d τ

lemma mdifferentiable_hnfAct {n : ℕ} (m : HnfMat n) (f : ℍ → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => f (m.act τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  let φ : ℂ → ℂ := fun z => ((m.a : ℂ) * z + (m.b : ℂ)) / (m.d : ℂ)
  refine DifferentiableOn.congr (f := (f ∘ UpperHalfPlane.ofComplex) ∘ φ) ?_ ?_
  · refine DifferentiableOn.comp hf (by fun_prop) ?_
    intro z hz
    have hτ : 0 < (m.act ⟨z, hz⟩).im := (m.act ⟨z, hz⟩).im_pos
    simpa [φ, HnfMat.act] using hτ
  · intro z hz
    have hφ : 0 < (φ z).im := by
      have hτ : 0 < (m.act ⟨z, hz⟩).im := (m.act ⟨z, hz⟩).im_pos
      simpa [φ, HnfMat.act] using hτ
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hφ]
    rfl

/-! ### Positive-determinant GL(2, Z) action on the upper half plane -/

lemma gl2_denom_ne_zero (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < M.det) (τ : ℍ) :
    (M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ) ≠ 0 := by
  intro h0
  have him : ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)).im = 0 := by rw [h0]; simp
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero] at him
  have hc0 : (M 1 0 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right τ.im_pos.ne'
  have hc0z : M 1 0 = 0 := by exact_mod_cast hc0
  rw [hc0z, Int.cast_zero, zero_mul, zero_add] at h0
  have hd0z : M 1 1 = 0 := by exact_mod_cast h0
  rw [Matrix.det_fin_two, hc0z, hd0z] at hdet
  simp at hdet

lemma gl2Act_im_pos (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < M.det) (τ : ℍ) :
    0 < (((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)) /
      ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ))).im := by
  have hden := gl2_denom_ne_zero M hdet τ
  rw [Complex.div_im]
  have hnum : ((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)).im *
        ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)).re -
      ((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)).re *
        ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)).im = (M.det : ℝ) * τ.im := by
    simp [Matrix.det_fin_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [div_sub_div_same, hnum]
  exact div_pos (mul_pos (Int.cast_pos.mpr hdet) τ.im_pos) (Complex.normSq_pos.mpr hden)

noncomputable def gl2Act (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < M.det) (τ : ℍ) : ℍ :=
  ⟨((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)),
    gl2Act_im_pos M hdet τ⟩

lemma gl2Act_hnf {n : ℕ} (hn : 0 < n) (m : HnfMat n) (τ : ℍ) :
    gl2Act m.toMat (by rw [m.det_toMat]; exact Int.natCast_pos.mpr hn) τ = m.act τ := by
  ext
  simp [gl2Act, HnfMat.act, HnfMat.toMat]

lemma gl2Act_SL2Z (u : SL(2, ℤ)) (τ : ℍ) :
    gl2Act (u : Matrix (Fin 2) (Fin 2) ℤ) (by simp [u.prop]) τ = u • τ := by
  ext
  simp [gl2Act, UpperHalfPlane.specialLinearGroup_apply]

lemma gl2Act_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) (hB : 0 < B.det) (τ : ℍ) :
    gl2Act (A * B) (by rw [Matrix.det_mul]; exact mul_pos hA hB) τ =
      gl2Act A hA (gl2Act B hB τ) := by
  ext
  simp only [gl2Act, UpperHalfPlane.coe_mk]
  have hBden : (B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ) ≠ 0 := gl2_denom_ne_zero B hB τ
  have hABden : ((A * B) 1 0 : ℂ) * (τ : ℂ) + ((A * B) 1 1 : ℂ) ≠ 0 :=
    gl2_denom_ne_zero (A * B) (by rw [Matrix.det_mul]; exact mul_pos hA hB) τ
  have hAd : (A 1 0 : ℂ) * (((B 0 0 : ℂ) * (τ : ℂ) + (B 0 1 : ℂ)) /
      ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) + (A 1 1 : ℂ) ≠ 0 :=
    gl2_denom_ne_zero A hA (gl2Act B hB τ)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul] at hABden ⊢
  field_simp [hBden, hABden, hAd]
  ring

/-! ### Hermite Normal Form existence, uniqueness, and SL(2, Z) bijection -/

lemma exists_hnf (n : ℕ) (hn : 0 < n) (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = (n : ℤ)) :
    ∃ (m : HnfMat n) (u : SL(2, ℤ)), (u : Matrix (Fin 2) (Fin 2) ℤ) * m.toMat = M := by
  set p := M 0 0
  set q := M 0 1
  set r := M 1 0
  set s := M 1 1
  have hdet : p * s - q * r = (n : ℤ) := by
    simpa [Matrix.det_fin_two, p, q, r, s] using hM
  set g : ℕ := Int.gcd p r
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hp0 : p = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
    have hr0 : r = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
    rw [hp0, hr0] at hdet
    omega
  have hgp : (g : ℤ) ∣ p := Int.gcd_dvd_left p r
  have hgr : (g : ℤ) ∣ r := Int.gcd_dvd_right p r
  obtain ⟨p', hp'⟩ := hgp
  obtain ⟨r', hr'⟩ := hgr
  set x := Int.gcdA p r
  set y := Int.gcdB p r
  have hbez : (g : ℤ) = p * x + r * y := Int.gcd_eq_gcd_ab p r
  have hbez' : x * p' + y * r' = 1 := by
    have hmul : (g : ℤ) * (x * p' + y * r') = (g : ℤ) * 1 := by
      calc (g : ℤ) * (x * p' + y * r')
          = ((g : ℤ) * p') * x + ((g : ℤ) * r') * y := by ring
        _ = p * x + r * y := by rw [← hp', ← hr']
        _ = (g : ℤ) * 1 := by rw [← hbez, mul_one]
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') hmul
  have hg_dvd_n : (g : ℤ) ∣ (n : ℤ) := by
    rw [← hdet, hp', hr']
    exact ⟨p' * s - q * r', by ring⟩
  have hg_dvd_n_nat : g ∣ n := Int.ofNat_dvd.mp hg_dvd_n
  set d : ℕ := n / g
  have hgd : g * d = n := Nat.mul_div_cancel' hg_dvd_n_nat
  have hd_pos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hd0
    have h1 : g * d = 0 := by rw [hd0, mul_zero]
    rw [hgd] at h1
    exact hn.ne' h1
  have hdp : p' * s - q * r' = (d : ℤ) := by
    have hmul : (g : ℤ) * (p' * s - q * r') = (g : ℤ) * (d : ℤ) := by
      calc (g : ℤ) * (p' * s - q * r')
          = ((g : ℤ) * p') * s - q * ((g : ℤ) * r') := by ring
        _ = p * s - q * r := by rw [← hp', ← hr']
        _ = (n : ℤ) := hdet
        _ = (g : ℤ) * (d : ℤ) := by exact_mod_cast hgd.symm
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') hmul
  let V : SL(2, ℤ) := ⟨!![x, y; -r', p'], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination hbez'⟩
  set b' : ℤ := x * q + y * s
  set k : ℤ := b' / (d : ℤ)
  set rem : ℤ := b' % (d : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg b' (Int.natCast_ne_zero.mpr hd_pos.ne')
  have hrem_lt : rem < (d : ℤ) := Int.emod_lt_of_pos b' (Int.natCast_pos.mpr hd_pos)
  set b : ℕ := rem.toNat
  have hb_eq : (b : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
  have hb_lt : b < d := by omega
  have hdiv : b' = (d : ℤ) * k + (b : ℤ) := by
    rw [hb_eq]
    exact (Int.mul_ediv_add_emod b' (d : ℤ)).symm
  let W : SL(2, ℤ) := ⟨!![1, -k; 0, 1], by simp [Matrix.det_fin_two]⟩
  let m : HnfMat n := ⟨g, b, d, hg_pos, hd_pos, hgd, hb_lt⟩
  have hWVM : ((W * V : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M = m.toMat := by
    change ((W : Matrix (Fin 2) (Fin 2) ℤ) * (V : Matrix (Fin 2) (Fin 2) ℤ)) * M = m.toMat
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, HnfMat.toMat, m, W, V,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    · calc (1 * x + -k * -r') * M 0 0 + (1 * y + -k * p') * M 1 0
          = (p * x + r * y) + k * (r' * ((g : ℤ) * p') - p' * ((g : ℤ) * r')) := by
            rw [← hp', ← hr']; ring
        _ = (g : ℤ) := by rw [← hbez]; ring
    · calc (1 * x + -k * -r') * M 0 1 + (1 * y + -k * p') * M 1 1
          = (x * q + y * s) - k * (p' * s - q * r') := by ring
        _ = b' - k * (d : ℤ) := by rw [hdp]
        _ = (b : ℤ) := by linarith [hdiv]
    · calc (0 * x + 1 * -r') * M 0 0 + (0 * y + 1 * p') * M 1 0
          = -r' * ((g : ℤ) * p') + p' * ((g : ℤ) * r') := by rw [← hp', ← hr']; ring
        _ = 0 := by ring
    · calc (0 * x + 1 * -r') * M 0 1 + (0 * y + 1 * p') * M 1 1
          = p' * s - q * r' := by ring
        _ = (d : ℤ) := hdp
  refine ⟨m, (W * V)⁻¹, ?_⟩
  rw [← hWVM, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

lemma unique_hnf {n : ℕ} {m₁ m₂ : HnfMat n} {u₁ u₂ : SL(2, ℤ)}
    (h : (u₁ : Matrix (Fin 2) (Fin 2) ℤ) * m₁.toMat = (u₂ : Matrix (Fin 2) (Fin 2) ℤ) * m₂.toMat) :
    m₁ = m₂ := by
  let U : SL(2, ℤ) := u₂⁻¹ * u₁
  have hU : (U : Matrix (Fin 2) (Fin 2) ℤ) * m₁.toMat = m₂.toMat := by
    calc (U : Matrix (Fin 2) (Fin 2) ℤ) * m₁.toMat
        = ((u₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((u₁ : Matrix (Fin 2) (Fin 2) ℤ) * m₁.toMat) := by
          simp [U, Matrix.mul_assoc]
      _ = ((u₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((u₂ : Matrix (Fin 2) (Fin 2) ℤ) * m₂.toMat) := by rw [h]
      _ = m₂.toMat := by
          rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have h10 : (U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (m₁.a : ℤ) = 0 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hU
    simpa [Matrix.mul_apply, Fin.sum_univ_two, HnfMat.toMat] using this
  have hU10 : (U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 :=
    (mul_eq_zero.mp h10).resolve_right (Int.natCast_ne_zero.mpr m₁.ha.ne')
  have h00 : (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (m₁.a : ℤ) = (m₂.a : ℤ) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hU
    simpa [Matrix.mul_apply, Fin.sum_univ_two, HnfMat.toMat] using this
  have h11 : (U : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (m₁.d : ℤ) = (m₂.d : ℤ) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hU
    simpa [Matrix.mul_apply, Fin.sum_univ_two, HnfMat.toMat, hU10] using this
  have h01 : (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (m₁.b : ℤ) +
      (U : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (m₁.d : ℤ) = (m₂.b : ℤ) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hU
    simpa [Matrix.mul_apply, Fin.sum_univ_two, HnfMat.toMat] using this
  have hdetU : (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (U : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    have hd := U.prop
    rw [Matrix.det_fin_two, hU10] at hd
    simpa using hd
  have hU00_pos : 0 < (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    have ha1 : (0 : ℤ) < (m₁.a : ℤ) := Int.natCast_pos.mpr m₁.ha
    have ha2 : (0 : ℤ) < (m₂.a : ℤ) := Int.natCast_pos.mpr m₂.ha
    nlinarith
  have hU00_eq : (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    have h1 : (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∨ (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -1 :=
      Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdetU |>.imp And.left And.left
    omega
  have hU11_eq : (U : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    rw [hU00_eq, one_mul] at hdetU
    exact hdetU
  rw [hU00_eq, one_mul] at h00 h01
  rw [hU11_eq, one_mul] at h11
  have ha_eq : m₁.a = m₂.a := by omega
  have hd_eq : m₁.d = m₂.d := by omega
  have hb_eq : m₁.b = m₂.b := by
    have h1 : (m₁.b : ℤ) < (m₁.d : ℤ) := Int.ofNat_lt.mpr m₁.hb
    have h2 : (m₂.b : ℤ) < (m₁.d : ℤ) := by rw [hd_eq]; exact Int.ofNat_lt.mpr m₂.hb
    have hU01 : (U : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (U : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ (U : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := by omega
        nlinarith
    rw [hU01, zero_mul, add_zero] at h01
    omega
  exact HnfMat.ext_iff.mpr ⟨ha_eq, hb_eq, hd_eq⟩

noncomputable def hnfOf (n : ℕ) (hn : 0 < n) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M.det = (n : ℤ)) : HnfMat n :=
  (exists_hnf n hn M hM).choose

lemma hnfOf_spec (n : ℕ) (hn : 0 < n) (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = (n : ℤ)) :
    ∃ u : SL(2, ℤ), (u : Matrix (Fin 2) (Fin 2) ℤ) * (hnfOf n hn M hM).toMat = M :=
  (exists_hnf n hn M hM).choose_spec

lemma hnfOf_eq_of_eq {n : ℕ} (hn : 0 < n) {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = (n : ℤ))
    {m : HnfMat n} {u : SL(2, ℤ)} (hu : (u : Matrix (Fin 2) (Fin 2) ℤ) * m.toMat = M) :
    hnfOf n hn M hM = m := by
  obtain ⟨u', hu'⟩ := hnfOf_spec n hn M hM
  exact unique_hnf (hu'.trans hu.symm)

noncomputable def hnfRightAct (n : ℕ) (hn : 0 < n) (g : SL(2, ℤ)) (m : HnfMat n) : HnfMat n :=
  hnfOf n hn (m.toMat * (g : Matrix (Fin 2) (Fin 2) ℤ)) (by
    rw [Matrix.det_mul, m.det_toMat, g.prop, mul_one])

lemma hnfRightAct_mul (n : ℕ) (hn : 0 < n) (g₁ g₂ : SL(2, ℤ)) (m : HnfMat n) :
    hnfRightAct n hn g₂ (hnfRightAct n hn g₁ m) = hnfRightAct n hn (g₁ * g₂) m := by
  obtain ⟨u₁, hu₁⟩ := hnfOf_spec n hn (m.toMat * (g₁ : Matrix (Fin 2) (Fin 2) ℤ)) (by
    rw [Matrix.det_mul, m.det_toMat, g₁.prop, mul_one])
  obtain ⟨u₂, hu₂⟩ := hnfOf_spec n hn ((hnfRightAct n hn g₁ m).toMat * (g₂ : Matrix (Fin 2) (Fin 2) ℤ)) (by
    rw [Matrix.det_mul, (hnfRightAct n hn g₁ m).det_toMat, g₂.prop, mul_one])
  change (u₁ : Matrix (Fin 2) (Fin 2) ℤ) * (hnfRightAct n hn g₁ m).toMat =
    m.toMat * (g₁ : Matrix (Fin 2) (Fin 2) ℤ) at hu₁
  change (u₂ : Matrix (Fin 2) (Fin 2) ℤ) * (hnfRightAct n hn g₂ (hnfRightAct n hn g₁ m)).toMat =
    (hnfRightAct n hn g₁ m).toMat * (g₂ : Matrix (Fin 2) (Fin 2) ℤ) at hu₂
  symm
  refine hnfOf_eq_of_eq hn _ (u := u₁ * u₂) ?_
  calc ((u₁ * u₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (hnfRightAct n hn g₂ (hnfRightAct n hn g₁ m)).toMat
      = (u₁ : Matrix (Fin 2) (Fin 2) ℤ) *
          ((u₂ : Matrix (Fin 2) (Fin 2) ℤ) * (hnfRightAct n hn g₂ (hnfRightAct n hn g₁ m)).toMat) := by
        simp [Matrix.mul_assoc]
    _ = (u₁ : Matrix (Fin 2) (Fin 2) ℤ) *
          ((hnfRightAct n hn g₁ m).toMat * (g₂ : Matrix (Fin 2) (Fin 2) ℤ)) := by rw [hu₂]
    _ = ((u₁ : Matrix (Fin 2) (Fin 2) ℤ) * (hnfRightAct n hn g₁ m).toMat) *
          (g₂ : Matrix (Fin 2) (Fin 2) ℤ) := by rw [Matrix.mul_assoc]
    _ = (m.toMat * (g₁ : Matrix (Fin 2) (Fin 2) ℤ)) * (g₂ : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [hu₁]
    _ = m.toMat * ((g₁ * g₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
        simp [Matrix.mul_assoc]

lemma hnfRightAct_one (n : ℕ) (hn : 0 < n) (m : HnfMat n) :
    hnfRightAct n hn 1 m = m := by
  refine hnfOf_eq_of_eq hn _ (u := 1) ?_
  simp

noncomputable def hnfRightActEquiv (n : ℕ) (hn : 0 < n) (g : SL(2, ℤ)) :
    HnfMat n ≃ HnfMat n where
  toFun := hnfRightAct n hn g
  invFun := hnfRightAct n hn g⁻¹
  left_inv m := by rw [hnfRightAct_mul, mul_inv_cancel, hnfRightAct_one]
  right_inv m := by rw [hnfRightAct_mul, inv_mul_cancel, hnfRightAct_one]

lemma jInv_hnfRightAct (n : ℕ) (hn : 0 < n) (g : SL(2, ℤ)) (m : HnfMat n) (τ : ℍ) :
    jInv ((hnfRightActEquiv n hn g m).act τ) = jInv (m.act (g • τ)) := by
  obtain ⟨u, hu⟩ := hnfOf_spec n hn (m.toMat * (g : Matrix (Fin 2) (Fin 2) ℤ)) (by
    rw [Matrix.det_mul, m.det_toMat, g.prop, mul_one])
  have hdet_m : 0 < m.toMat.det := by rw [m.det_toMat]; exact Int.natCast_pos.mpr hn
  have hdet_g : 0 < (g : Matrix (Fin 2) (Fin 2) ℤ).det := by simp [g.prop]
  have hdet_u : 0 < (u : Matrix (Fin 2) (Fin 2) ℤ).det := by simp [u.prop]
  have hdet_m' : 0 < (hnfRightActEquiv n hn g m).toMat.det := by
    rw [(hnfRightActEquiv n hn g m).det_toMat]; exact Int.natCast_pos.mpr hn
  have hact : u • ((hnfRightActEquiv n hn g m).act τ) = m.act (g • τ) := by
    rw [← gl2Act_SL2Z u, ← gl2Act_hnf hn (hnfRightActEquiv n hn g m),
      ← gl2Act_mul (u : Matrix (Fin 2) (Fin 2) ℤ) (hnfRightActEquiv n hn g m).toMat hdet_u hdet_m']
    rw [← gl2Act_SL2Z g, ← gl2Act_hnf hn m,
      ← gl2Act_mul m.toMat (g : Matrix (Fin 2) (Fin 2) ℤ) hdet_m hdet_g]
    congr 1
  rw [← hact, jInv_SL2Z_invariant]

/-! ## Section: Sec3_ModularPoly -/

/-! ### Monomial substitution on formal power series -/

noncomputable def substMonomial {R : Type*} [CommRing R] (F : PowerSeries R) (α : R) (s : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun k => if s ∣ k then α ^ (k / s) * F.coeff (k / s) else 0

lemma substMonomial_coeff {R : Type*} [CommRing R] (F : PowerSeries R) (α : R) (s k : ℕ) :
    (substMonomial F α s).coeff k = if s ∣ k then α ^ (k / s) * F.coeff (k / s) else 0 := by
  simp [substMonomial]

lemma ps_map_map {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (f : R →+* S) (g : S →+* T) (F : PowerSeries R) :
    (F.map f).map g = F.map (g.comp f) := by
  ext m
  simp [PowerSeries.coeff_map]

lemma substMonomial_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : PowerSeries R) (α : R) (s : ℕ) :
    (substMonomial F α s).map φ = substMonomial (F.map φ) (φ α) s := by
  ext k
  rw [PowerSeries.coeff_map, substMonomial_coeff, substMonomial_coeff]
  split_ifs with h
  · simp [PowerSeries.coeff_map]
  · simp

lemma hasSum_substMonomial {F : PowerSeries ℂ} {α w v : ℂ} {s : ℕ} (hs : 0 < s)
    (hsum : HasSum (fun r : ℕ => F.coeff r * (α * w ^ s) ^ r) v) :
    HasSum (fun k : ℕ => (substMonomial F α s).coeff k * w ^ k) v := by
  let g : ℕ → ℕ := fun r => s * r
  have hg : Function.Injective g := fun r₁ r₂ h => Nat.eq_of_mul_eq_mul_left hs h
  rw [← hg.hasSum_iff]
  · refine hsum.congr_fun fun r => ?_
    have hdvd : s ∣ s * r := dvd_mul_right s r
    have hdiv : (s * r) / s = r := Nat.mul_div_right r hs
    simp only [Function.comp_apply, g, substMonomial_coeff, hdvd, ↓reduceIte, hdiv, mul_pow, pow_mul]
    ring
  · intro k hk
    have hndvd : ¬ s ∣ k := by
      intro ⟨r, hr⟩
      exact hk ⟨r, hr.symm⟩
    simp [substMonomial_coeff, hndvd]

/-! ### Subring of nice h-periodic holomorphic bounded functions and qExpansion ring hom -/

def IsNicePer (h : ℝ) (f : ℍ → ℂ) : Prop :=
  Function.Periodic (f ∘ UpperHalfPlane.ofComplex) h ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
    IsBoundedAtImInfty f

lemma isNicePer_zero (h : ℝ) : IsNicePer h (0 : ℍ → ℂ) := by
  refine ⟨fun _ => rfl, mdifferentiable_const, ?_⟩
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
  exact Asymptotics.isBigO_zero _ _

lemma isNicePer_one (h : ℝ) : IsNicePer h (1 : ℍ → ℂ) :=
  ⟨fun _ => rfl, mdifferentiable_const, isBoundedAtImInfty_of_tendsto tendsto_const_nhds⟩

lemma isNicePer_add {h : ℝ} {f g : ℍ → ℂ} (hf : IsNicePer h f) (hg : IsNicePer h g) :
    IsNicePer h (f + g) := by
  refine ⟨fun w => congrArg₂ (· + ·) (hf.1 w) (hg.1 w), hf.2.1.add hg.2.1, ?_⟩
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
  exact hf.2.2.add hg.2.2

lemma isNicePer_neg {h : ℝ} {f : ℍ → ℂ} (hf : IsNicePer h f) : IsNicePer h (-f) := by
  refine ⟨fun w => congrArg (- ·) (hf.1 w), hf.2.1.neg, ?_⟩
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
  exact hf.2.2.neg_left

lemma isNicePer_mul {h : ℝ} {f g : ℍ → ℂ} (hf : IsNicePer h f) (hg : IsNicePer h g) :
    IsNicePer h (f * g) :=
  ⟨fun w => congrArg₂ (· * ·) (hf.1 w) (hg.1 w), hf.2.1.mul hg.2.1,
   isBoundedAtImInfty_mul hf.2.2 hg.2.2⟩

def NicePer (h : ℝ) : Subring (ℍ → ℂ) where
  carrier := {f | IsNicePer h f}
  mul_mem' := isNicePer_mul
  one_mem' := isNicePer_one h
  add_mem' := isNicePer_add
  zero_mem' := isNicePer_zero h
  neg_mem' := isNicePer_neg

noncomputable def qExpRingHom {h : ℝ} (hh : 0 < h) : NicePer h →+* PowerSeries ℂ where
  toFun f := UpperHalfPlane.qExpansion h f.1
  map_one' := UpperHalfPlane.qExpansion_one h
  map_mul' f g := UpperHalfPlane.qExpansion_mul
    (UpperHalfPlane.analyticAt_cuspFunction_zero hh f.2.1 f.2.2.1 f.2.2.2)
    (UpperHalfPlane.analyticAt_cuspFunction_zero hh g.2.1 g.2.2.1 g.2.2.2)
  map_zero' := UpperHalfPlane.qExpansion_zero h
  map_add' f g := UpperHalfPlane.qExpansion_add
    (UpperHalfPlane.analyticAt_cuspFunction_zero hh f.2.1 f.2.2.1 f.2.2.2)
    (UpperHalfPlane.analyticAt_cuspFunction_zero hh g.2.1 g.2.2.1 g.2.2.2)

lemma periodic_nat_mul {f : ℂ → ℂ} {h : ℝ} (hf : Function.Periodic f h) (n : ℕ) :
    Function.Periodic f (n * h) := by
  have h1 := Function.Periodic.nat_mul hf n
  simpa [mul_comm] using h1

lemma qParam_n_periodic (n : ℕ) (hn : 0 < n) :
    Function.Periodic ((fun τ : ℍ => Periodic.qParam (n : ℝ) (τ : ℂ)) ∘ UpperHalfPlane.ofComplex)
      (n : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hwn : 0 < (w + ((n : ℝ) : ℂ)).im := by simp [hw]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hwn,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw, Periodic.qParam]
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (w + (n : ℂ)) / (n : ℂ) =
        2 * Real.pi * Complex.I * w / (n : ℂ) + 2 * Real.pi * Complex.I := by
      field_simp [hne]
    simp only [Complex.ofReal_natCast]
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · have hwn : (w + ((n : ℝ) : ℂ)).im ≤ 0 := by simpa using not_lt.mp hw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hwn]

lemma mdifferentiable_qParam_n (n : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam (n : ℝ) (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr
    (f := fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * z / (n : ℂ))) ?_ ?_
  · intro z _
    have h : DifferentiableAt ℂ
        (fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I * w / (n : ℂ))) z := by fun_prop
    exact h.differentiableWithinAt
  · intro z hz
    simp [Periodic.qParam, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma isNicePer_qParam_n (n : ℕ) (hn : 0 < n) :
    IsNicePer (n : ℝ) (fun τ : ℍ => Periodic.qParam (n : ℝ) (τ : ℂ)) :=
  ⟨qParam_n_periodic n hn, mdifferentiable_qParam_n n,
   isBoundedAtImInfty_of_tendsto (UpperHalfPlane.qParam_tendsto_atImInfty (Nat.cast_pos.mpr hn))⟩

lemma qExpansion_n_qParam_n (n : ℕ) (hn : 0 < n) :
    UpperHalfPlane.qExpansion (n : ℝ) (fun τ : ℍ => Periodic.qParam (n : ℝ) (τ : ℂ)) =
      PowerSeries.X := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnice := isNicePer_qParam_n n hn
  have hana := UpperHalfPlane.analyticAt_cuspFunction_zero hn_pos hnice.1 hnice.2.1 hnice.2.2
  ext m
  symm
  refine qExpansion_coeff_unique_fn (c := fun k => (PowerSeries.X : PowerSeries ℂ).coeff k)
    hn_pos hana (fun τ => ?_) m
  have hsingle : HasSum (fun k : ℕ => if k = 1 then Periodic.qParam (n : ℝ) (τ : ℂ) else 0)
      (Periodic.qParam (n : ℝ) (τ : ℂ)) := hasSum_ite_eq 1 _
  refine hsingle.congr_fun fun k => ?_
  by_cases hk : k = 1
  · subst hk; simp [PowerSeries.coeff_X]
  · simp [PowerSeries.coeff_X, hk]

lemma qParam_n_pow_eq_qParam_one (n : ℕ) (hn : 0 < n) (τ : ℍ) :
    Periodic.qParam (n : ℝ) (τ : ℂ) ^ n = Periodic.qParam (1 : ℝ) (τ : ℂ) := by
  rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Complex.ofReal_natCast, Complex.ofReal_one, div_one]
  field_simp [hne]

lemma qExpansion_n_of_one {n : ℕ} (hn : 0 < n) {g : ℍ → ℂ} (hg : IsNicePer (1 : ℝ) g) :
    UpperHalfPlane.qExpansion (n : ℝ) g =
      substMonomial (UpperHalfPlane.qExpansion 1 g) 1 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hper_n : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) (n : ℝ) := by
    simpa using periodic_nat_mul hg.1 n
  have hana_n := UpperHalfPlane.analyticAt_cuspFunction_zero hn_pos hper_n hg.2.1 hg.2.2
  ext m
  symm
  refine qExpansion_coeff_unique_fn
    (c := fun k => (substMonomial (UpperHalfPlane.qExpansion 1 g) 1 n).coeff k)
    hn_pos hana_n (fun τ => ?_) m
  have h1 := UpperHalfPlane.hasSum_qExpansion one_pos hg.1 hg.2.1 hg.2.2 τ
  have h1' : HasSum (fun r : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff r *
      (1 * Periodic.qParam (n : ℝ) (τ : ℂ) ^ n) ^ r) (g τ) := by
    refine h1.congr_fun fun r => ?_
    rw [one_mul, qParam_n_pow_eq_qParam_one n hn τ, smul_eq_mul]
  simpa [smul_eq_mul] using hasSum_substMonomial hn h1'

/-! ### Cyclotomic field K = Q(zeta_n) inside C and power series J_m -/

noncomputable def zetaC (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

lemma isPrimitiveRoot_zetaC (n : ℕ) (hn : 0 < n) : IsPrimitiveRoot (zetaC n) n := by
  simpa [zetaC] using Complex.isPrimitiveRoot_exp n hn.ne'

lemma qParam_one_hnfAct {n : ℕ} (hn : 0 < n) (m : HnfMat n) (τ : ℍ) :
    Periodic.qParam (1 : ℝ) ((m.act τ : ℍ) : ℂ) =
      zetaC n ^ (m.a * m.b) * Periodic.qParam (n : ℝ) (τ : ℂ) ^ (m.a ^ 2) := by
  rw [Periodic.qParam, Periodic.qParam, zetaC, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  change 2 * (Real.pi : ℂ) * Complex.I * (((m.a : ℂ) * (τ : ℂ) + (m.b : ℂ)) / (m.d : ℂ)) /
      ((1 : ℝ) : ℂ) = _
  have hd : (m.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.hd.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have had : (m.a : ℂ) * (m.d : ℂ) = (n : ℂ) := by exact_mod_cast m.had
  simp only [Complex.ofReal_one, Complex.ofReal_natCast, div_one, Nat.cast_mul, Nat.cast_pow]
  field_simp [hd, hn']
  rw [← had]
  ring

lemma qParam_n_pow_sq_mul_jInv {n : ℕ} (hn : 0 < n) (m : HnfMat n) (τ : ℍ) :
    Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2) * jInv (m.act τ) =
      (zetaC n ^ (m.a * m.b))⁻¹ *
        Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 - m.a ^ 2) *
        qJ_fn (m.act τ) := by
  have ha_le : m.a ≤ n := (Nat.le_mul_of_pos_right m.a m.hd).trans_eq m.had
  have ha2_le : m.a ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left ha_le 2
  have hpow : Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2) =
      Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 - m.a ^ 2) *
        Periodic.qParam (n : ℝ) (τ : ℂ) ^ (m.a ^ 2) := by
    rw [← pow_add, Nat.sub_add_cancel ha2_le]
  have hzeta_ne : zetaC n ^ (m.a * m.b) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  rw [qJ_fn, qParam_one_hnfAct hn m τ, hpow]
  field_simp [hzeta_ne]

private lemma hnf_act_add_n {n : ℕ} (m : HnfMat n) {w : ℂ} (hw : 0 < w.im)
    (hwn : 0 < (w + ((n : ℝ) : ℂ)).im) :
    m.act ⟨w + ((n : ℝ) : ℂ), hwn⟩ = (ModularGroup.T ^ (m.a ^ 2 : ℤ)) • (m.act ⟨w, hw⟩) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
  change ((m.a : ℂ) * (w + ((n : ℝ) : ℂ)) + (m.b : ℂ)) / (m.d : ℂ) =
    (((m.a ^ 2 : ℤ) : ℝ) : ℂ) + ((m.a : ℂ) * w + (m.b : ℂ)) / (m.d : ℂ)
  have hd : (m.d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.hd.ne'
  have had : (m.a : ℂ) * (m.d : ℂ) = (n : ℂ) := by exact_mod_cast m.had
  simp only [Complex.ofReal_natCast, Int.cast_pow, Int.cast_natCast]
  field_simp [hd]
  rw [← had]
  push_cast
  ring

private lemma periodic_scaledJ {n : ℕ} (hn : 0 < n) (m : HnfMat n) :
    Function.Periodic
      ((fun τ : ℍ => Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2) * jInv (m.act τ)) ∘
        UpperHalfPlane.ofComplex) (n : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hwn : 0 < (w + ((n : ℝ) : ℂ)).im := by simp [hw]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hwn,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have hqp := qParam_n_periodic n hn w
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hwn,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw] at hqp
    rw [hqp, hnf_act_add_n m hw hwn, jInv_SL2Z_invariant]
  · have hwn : (w + ((n : ℝ) : ℂ)).im ≤ 0 := by simpa using not_lt.mp hw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hwn]

lemma isNicePer_scaledJ {n : ℕ} (hn : 0 < n) (m : HnfMat n) :
    IsNicePer (n : ℝ) (fun τ : ℍ => Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2) * jInv (m.act τ)) := by
  refine ⟨periodic_scaledJ hn m, ?_, ?_⟩
  · have hj_hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jInv :=
      (E₄.holo'.pow 3).div CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero
    exact ((mdifferentiable_qParam_n n).pow (n ^ 2)).mul (mdifferentiable_hnfAct m jInv hj_hol)
  · simp_rw [qParam_n_pow_sq_mul_jInv hn m]
    have hact_inf : Tendsto m.act atImInfty atImInfty := by
      rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
      have him : (UpperHalfPlane.im ∘ m.act) = fun τ : ℍ => ((m.a : ℝ) / (m.d : ℝ)) * τ.im := by
        ext τ
        simp [Function.comp_apply, HnfMat.act_im, div_mul_eq_mul_div]
      rw [him]
      exact Filter.Tendsto.const_mul_atTop
        (div_pos (Nat.cast_pos.mpr m.ha) (Nat.cast_pos.mpr m.hd)) Filter.tendsto_comap
    have hqJ_bdd : IsBoundedAtImInfty (fun τ : ℍ => qJ_fn (m.act τ)) :=
      isBoundedAtImInfty_of_tendsto (tendsto_qJ_fn_atImInfty.comp hact_inf)
    have hqp_bdd : IsBoundedAtImInfty (fun τ : ℍ => Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 - m.a ^ 2)) :=
      isBoundedAtImInfty_of_tendsto
        ((UpperHalfPlane.qParam_tendsto_atImInfty (Nat.cast_pos.mpr hn)).pow (n ^ 2 - m.a ^ 2))
    have hc_bdd : IsBoundedAtImInfty (fun _ : ℍ => (zetaC n ^ (m.a * m.b))⁻¹) :=
      isBoundedAtImInfty_of_tendsto tendsto_const_nhds
    exact isBoundedAtImInfty_mul (isBoundedAtImInfty_mul hc_bdd hqp_bdd) hqJ_bdd

lemma qExpansion_n_scaledJ {n : ℕ} (hn : 0 < n) (m : HnfMat n) :
    UpperHalfPlane.qExpansion (n : ℝ)
      (fun τ : ℍ => Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2) * jInv (m.act τ)) =
      PowerSeries.C ((zetaC n ^ (m.a * m.b))⁻¹) *
        PowerSeries.X ^ (n ^ 2 - m.a ^ 2) *
        substMonomial (qJ_Q.map (algebraMap ℚ ℂ)) (zetaC n ^ (m.a * m.b)) (m.a ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnice := isNicePer_scaledJ hn m
  have hana := UpperHalfPlane.analyticAt_cuspFunction_zero hn_pos hnice.1 hnice.2.1 hnice.2.2
  set α : ℂ := zetaC n ^ (m.a * m.b)
  set r : ℕ := n ^ 2 - m.a ^ 2
  set S : PowerSeries ℂ := substMonomial (qJ_Q.map (algebraMap ℚ ℂ)) α (m.a ^ 2)
  ext k
  symm
  refine qExpansion_coeff_unique_fn
    (c := fun j => (PowerSeries.C α⁻¹ * PowerSeries.X ^ r * S).coeff j)
    hn_pos hana (fun τ => ?_) k
  have hqJ : HasSum (fun j : ℕ => (qJ_Q.map (algebraMap ℚ ℂ)).coeff j *
      (α * Periodic.qParam (n : ℝ) (τ : ℂ) ^ (m.a ^ 2)) ^ j) (qJ_fn (m.act τ)) := by
    refine (hasSum_qJ_fn (m.act τ)).congr_fun fun j => ?_
    rw [PowerSeries.coeff_map, qParam_one_hnfAct hn m τ]
    rfl
  have hS : HasSum (fun j : ℕ => S.coeff j * Periodic.qParam (n : ℝ) (τ : ℂ) ^ j)
      (qJ_fn (m.act τ)) := hasSum_substMonomial (pow_pos m.ha 2) hqJ
  have hmul : HasSum (fun j : ℕ => α⁻¹ * Periodic.qParam (n : ℝ) (τ : ℂ) ^ r *
      (S.coeff j * Periodic.qParam (n : ℝ) (τ : ℂ) ^ j))
      (Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2) * jInv (m.act τ)) := by
    rw [qParam_n_pow_sq_mul_jInv hn m τ]
    exact hS.mul_left (α⁻¹ * Periodic.qParam (n : ℝ) (τ : ℂ) ^ r)
  have hshift : HasSum (fun j : ℕ =>
      (PowerSeries.C α⁻¹ * PowerSeries.X ^ r * S).coeff (j + r) *
        Periodic.qParam (n : ℝ) (τ : ℂ) ^ (j + r))
      (Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2) * jInv (m.act τ)) := by
    refine hmul.congr_fun fun j => ?_
    have hc : (PowerSeries.C α⁻¹ * PowerSeries.X ^ r * S).coeff (j + r) = α⁻¹ * S.coeff j := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      simp
    rw [hc, pow_add]
    ring
  rw [← hasSum_nat_add_iff' r]
  have hzero : ∑ i ∈ Finset.range r,
      (PowerSeries.C α⁻¹ * PowerSeries.X ^ r * S).coeff i •
        Periodic.qParam (n : ℝ) (τ : ℂ) ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hilt : i < r := Finset.mem_range.mp hi
    have hc : (PowerSeries.C α⁻¹ * PowerSeries.X ^ r * S).coeff i = 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      simp [not_le.mpr hilt]
    simp [hc]
  rw [hzero, sub_zero]
  simpa [smul_eq_mul] using hshift

/-! ### Cyclotomic Galois invariance of the Hecke symmetric power series -/

private lemma galois_fixed_hecke_coeffs (n : ℕ) (hn : 0 < n) :
    let K := IntermediateField.adjoin ℚ ({zetaC n} : Set ℂ)
    let ζK : K := ⟨zetaC n, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    let J_K : HnfMat n → PowerSeries K := fun m =>
      PowerSeries.C ((ζK ^ (m.a * m.b))⁻¹) *
        PowerSeries.X ^ (n ^ 2 - m.a ^ 2) *
        substMonomial (qJ_Q.map (algebraMap ℚ K)) (ζK ^ (m.a * m.b)) (m.a ^ 2)
    let P_K : Polynomial (PowerSeries K) :=
      ∏ m : HnfMat n, (Polynomial.X - Polynomial.C (J_K m))
    ∀ k r : ℕ, ∃ q : ℚ, ((P_K.coeff k).coeff r : ℂ) = (q : ℂ) := by
  intro K ζK J_K P_K k r
  have : NeZero n := ⟨hn.ne'⟩
  have hprimC : IsPrimitiveRoot (zetaC n) n := isPrimitiveRoot_zetaC n hn
  have hprimK : IsPrimitiveRoot ζK n := by
    rw [← IsPrimitiveRoot.map_iff_of_injective K.val.injective]
    exact hprimC
  have hζ_alg : IsAlgebraic ℚ (zetaC n) :=
    ⟨Polynomial.X ^ n - 1, (Polynomial.monic_X_pow_sub_C (1 : ℚ) hn.ne').ne_zero, by
      simp [hprimC.pow_eq_one]⟩
  have hcyc : IsCyclotomicExtension {n} ℚ K := by
    have h1 : IsCyclotomicExtension {n} ℚ (Algebra.adjoin ℚ ({zetaC n} : Set ℂ)) :=
      hprimC.adjoin_isCyclotomicExtension ℚ
    have h2 : K.toSubalgebra = Algebra.adjoin ℚ ({zetaC n} : Set ℂ) :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_alg
    have h3 : IsCyclotomicExtension {n} ℚ K.toSubalgebra := by
      rw [h2]
      exact h1
    convert h3
    · exact Iff.rfl
    · rfl
    · exact Subsingleton.elim _ _
  have hfin : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have hgal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hfixed : ∀ g : K ≃ₐ[ℚ] K, g ((P_K.coeff k).coeff r) = (P_K.coeff k).coeff r := by
    intro g
    have hgprim : IsPrimitiveRoot (g ζK) n := hprimK.map_of_injective g.injective
    have hpow1 : (g ζK) ^ n = 1 := hgprim.pow_eq_one
    obtain ⟨u, hu_lt, hu_eq⟩ := hprimK.eq_pow_of_pow_eq_one hpow1
    have hcop : Nat.Coprime u n := (hprimK.pow_iff_coprime hn u).mp (hu_eq ▸ hgprim)
    -- Define permutation of HnfMat n sending b ↦ (u * b) % d
    let perm : HnfMat n → HnfMat n := fun m =>
      ⟨m.a, (u * m.b) % m.d, m.d, m.ha, m.hd, m.had, Nat.mod_lt _ m.hd⟩
    have hperm_inj : Function.Injective perm := by
      intro m₁ m₂ h
      have ha : (perm m₁).a = (perm m₂).a := congrArg HnfMat.a h
      have hd : (perm m₁).d = (perm m₂).d := congrArg HnfMat.d h
      have hb_mod : (perm m₁).b = (perm m₂).b := congrArg HnfMat.b h
      dsimp only [perm] at ha hd hb_mod
      rw [← hd] at hb_mod
      have hcop_d : Nat.Coprime u m₁.d :=
        hcop.coprime_dvd_right ⟨m₁.a, by linarith [m₁.had]⟩
      have hmod_eq : m₁.b % m₁.d = m₂.b % m₁.d := by
        have h1 : (u * m₁.b : ZMod m₁.d) = (u * m₂.b : ZMod m₁.d) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
          exact hb_mod
        have hu_unit : IsUnit (u : ZMod m₁.d) := (ZMod.isUnit_iff_coprime u m₁.d).mpr hcop_d
        have h2 : (m₁.b : ZMod m₁.d) = (m₂.b : ZMod m₁.d) := hu_unit.mul_left_cancel h1
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
      have hb : m₁.b = m₂.b := by
        rw [Nat.mod_eq_of_lt m₁.hb, Nat.mod_eq_of_lt (hd ▸ m₂.hb)] at hmod_eq
        exact hmod_eq
      exact HnfMat.ext_iff.mpr ⟨ha, hb, hd⟩
    let permEquiv : HnfMat n ≃ HnfMat n := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp hperm_inj)
    have hg_J : ∀ m : HnfMat n, (J_K m).map g.toRingHom = J_K (permEquiv m) := by
      intro m
      have hζpow : g (ζK ^ (m.a * m.b)) = ζK ^ (m.a * ((u * m.b) % m.d)) := by
        rw [map_pow, ← hu_eq, ← pow_mul]
        have hmod : u * (m.a * m.b) = m.a * ((u * m.b) % m.d) + (u * m.b / m.d) * n := by
          have hdiv := Nat.div_add_mod (u * m.b) m.d
          have had := m.had
          calc u * (m.a * m.b) = m.a * (u * m.b) := by ring
            _ = m.a * (m.d * (u * m.b / m.d) + (u * m.b) % m.d) := by rw [hdiv]
            _ = m.a * ((u * m.b) % m.d) + (u * m.b / m.d) * (m.a * m.d) := by ring
            _ = m.a * ((u * m.b) % m.d) + (u * m.b / m.d) * n := by rw [had]
        have hkill : ζK ^ ((u * m.b / m.d) * n) = 1 := by
          rw [mul_comm, pow_mul, hprimK.pow_eq_one, one_pow]
        rw [hmod, pow_add, hkill, mul_one]
      dsimp only [J_K, permEquiv, Equiv.ofBijective_apply, perm]
      rw [map_mul, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X, substMonomial_map,
        ps_map_map]
      have hcomp : g.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ K := by
        ext q
        simp
      rw [hcomp]
      change PowerSeries.C (g ((ζK ^ (m.a * m.b))⁻¹)) * PowerSeries.X ^ (n ^ 2 - m.a ^ 2) *
          substMonomial (qJ_Q.map (algebraMap ℚ K)) (g (ζK ^ (m.a * m.b))) (m.a ^ 2) = _
      rw [map_inv₀, hζpow]
      rfl
    have hP_map : P_K.map (PowerSeries.map g.toRingHom) = P_K := by
      dsimp only [P_K]
      rw [Polynomial.map_prod]
      refine (Fintype.prod_equiv permEquiv _ _ (fun m => ?_)).trans rfl
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hg_J m]
    have hcoeff_k := congrArg (fun p : Polynomial (PowerSeries K) => (p.coeff k).coeff r) hP_map
    simpa [Polynomial.coeff_map, PowerSeries.coeff_map] using hcoeff_k
  have hmem : (P_K.coeff k).coeff r ∈ Set.range (algebraMap ℚ K) :=
    (IsGalois.mem_range_algebraMap_iff_fixed ((P_K.coeff k).coeff r)).mpr hfixed
  obtain ⟨q, hq⟩ := hmem
  refine ⟨q, ?_⟩
  have hval := congrArg K.val hq
  simpa using hval.symm

/-! ### Construction of modular forms Delta^(n*D) * c_k and pole-order reduction to Q[j] -/

noncomputable def heckePoly (n : ℕ) (τ : ℍ) : Polynomial ℂ :=
  ∏ m : HnfMat n, (Polynomial.X - Polynomial.C (jInv (m.act τ)))

lemma heckePoly_SL2Z_invariant (n : ℕ) (hn : 0 < n) (g : SL(2, ℤ)) (τ : ℍ) :
    heckePoly n (g • τ) = heckePoly n τ := by
  dsimp only [heckePoly]
  refine (Fintype.prod_equiv (hnfRightActEquiv n hn g) _ _ (fun m => ?_)).trans rfl
  rw [jInv_hnfRightAct n hn g m τ]

lemma heckePoly_eval (n : ℕ) (τ : ℍ) (x : ℂ) :
    (heckePoly n τ).eval x = ∏ m : HnfMat n, (x - jInv (m.act τ)) := by
  simp [heckePoly, Polynomial.eval_prod]

lemma heckePoly_monic (n : ℕ) (τ : ℍ) : (heckePoly n τ).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

lemma heckePoly_natDegree (n : ℕ) (τ : ℍ) : (heckePoly n τ).natDegree = Fintype.card (HnfMat n) := by
  dsimp only [heckePoly]
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp

private lemma hecke_scaled_coeff_eq (n : ℕ) (_hn : 0 < n) (k : ℕ) (hk : k ≤ Fintype.card (HnfMat n))
    (τ : ℍ) :
    let w := Periodic.qParam (n : ℝ) (τ : ℂ)
    let D := Fintype.card (HnfMat n)
    (∏ m : HnfMat n, (Polynomial.X - Polynomial.C (w ^ (n ^ 2) * jInv (m.act τ)))).coeff k =
      w ^ (n ^ 2 * (D - k)) * (heckePoly n τ).coeff k := by
  intro w D
  have hpoly : ∀ (s : Finset (HnfMat n)) (j : ℕ), j ≤ s.card →
      (∏ m ∈ s, (Polynomial.X - Polynomial.C (w ^ (n ^ 2) * jInv (m.act τ)))).coeff j =
        w ^ (n ^ 2 * (s.card - j)) *
          (∏ m ∈ s, (Polynomial.X - Polynomial.C (jInv (m.act τ)))).coeff j := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro j hj
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      simp
    | @insert m s hms ih =>
      intro j hj
      rw [Finset.prod_insert hms, Finset.prod_insert hms, Finset.card_insert_of_notMem hms]
      cases j with
      | zero =>
        simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_zero, zero_sub, neg_mul, Nat.sub_zero]
        have ih0 := ih 0 (Nat.zero_le _)
        simp only [Nat.sub_zero] at ih0
        rw [ih0, mul_add, mul_one, pow_add]
        ring
      | succ j =>
        have hj_le : j ≤ s.card := by
          rw [Finset.card_insert_of_notMem hms] at hj
          omega
        simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
          Nat.succ_sub_succ_eq_sub]
        by_cases hj1 : j + 1 ≤ s.card
        · rw [ih j hj_le, ih (j + 1) hj1]
          have hsub : s.card - j = (s.card - (j + 1)) + 1 := by omega
          rw [hsub, mul_add, mul_one, pow_add]
          ring
        · have hdeg1 : (∏ a ∈ s, (Polynomial.X - Polynomial.C (w ^ (n ^ 2) * jInv (a.act τ)))).natDegree < j + 1 := by
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
            simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
            omega
          have hdeg2 : (∏ a ∈ s, (Polynomial.X - Polynomial.C (jInv (a.act τ)))).natDegree < j + 1 := by
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
            simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg1,
            Polynomial.coeff_eq_zero_of_natDegree_lt hdeg2, mul_zero, mul_zero, sub_zero, sub_zero]
          exact ih j hj_le
  simpa [D, heckePoly] using hpoly Finset.univ k (by simpa [D] using hk)

/-! ### Every Delta^(n*D) * c_k is a level-1 modular form with rational q-expansion -/

lemma hecke_mul_delta_modular_and_rat (n : ℕ) (hn : 0 < n) (k : ℕ)
    (hk : k ≤ Fintype.card (HnfMat n)) :
    let D := Fintype.card (HnfMat n)
    let M := n * D
    let f : ℍ → ℂ := fun τ => ModularForm.discriminant τ ^ M * (heckePoly n τ).coeff k
    ∃ (G : ModularForm 𝒮ℒ (12 * (M : ℤ))),
      (∀ τ : ℍ, G τ = f τ) ∧
      (∀ r : ℕ, ∃ q : ℚ, (UpperHalfPlane.qExpansion 1 (G : ℍ → ℂ)).coeff r = (q : ℂ)) := by
  intro D M f
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- NicePer n elements
  let w_nice : NicePer (n : ℝ) := ⟨fun τ => Periodic.qParam (n : ℝ) (τ : ℂ), isNicePer_qParam_n n hn⟩
  let d_nice : NicePer (n : ℝ) := ⟨deltaDivQ,
    ⟨by simpa using periodic_nat_mul periodic_deltaDivQ n,
     mdifferentiable_deltaDivQ, isBoundedAtImInfty_deltaDivQ⟩⟩
  let f_nice : HnfMat n → NicePer (n : ℝ) := fun m =>
    ⟨fun τ => Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2) * jInv (m.act τ), isNicePer_scaledJ hn m⟩
  let P_nice : Polynomial (NicePer (n : ℝ)) :=
    ∏ m : HnfMat n, (Polynomial.X - Polynomial.C (f_nice m))
  let Ck_nice : NicePer (n : ℝ) := P_nice.coeff k
  let Gk_nice : NicePer (n : ℝ) := w_nice ^ (n ^ 2 * k) * d_nice ^ M * Ck_nice
  have hCk_val : ∀ τ : ℍ, Ck_nice.1 τ =
      Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 * (D - k)) * (heckePoly n τ).coeff k := by
    intro τ
    let ev : NicePer (n : ℝ) →+* ℂ :=
      { toFun := fun g => g.1 τ
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hmap : P_nice.map ev =
        ∏ m : HnfMat n, (Polynomial.X - Polynomial.C
          (Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2) * jInv (m.act τ))) := by
      dsimp only [P_nice]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) hmap
    rw [Polynomial.coeff_map] at hc
    exact hc.trans (hecke_scaled_coeff_eq n hn k hk τ)
  have hGk_val : ∀ τ : ℍ, Gk_nice.1 τ = f τ := by
    intro τ
    have hDel : ModularForm.discriminant τ =
        Periodic.qParam (n : ℝ) (τ : ℂ) ^ n * deltaDivQ τ := by
      have hq : Periodic.qParam (1 : ℝ) (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
      rw [qParam_n_pow_eq_qParam_one n hn τ, deltaDivQ, mul_div_cancel₀ _ hq]
    have h1 : Gk_nice.1 τ =
        Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 * k) * deltaDivQ τ ^ M * Ck_nice.1 τ := rfl
    rw [h1, hCk_val τ]
    change Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 * k) * deltaDivQ τ ^ M *
        (Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 * (D - k)) * (heckePoly n τ).coeff k) =
      ModularForm.discriminant τ ^ M * (heckePoly n τ).coeff k
    rw [hDel, mul_pow, ← pow_mul]
    have hexp : n ^ 2 * k + n ^ 2 * (D - k) = n * M := by
      have hkd : k + (D - k) = D := Nat.add_sub_of_le hk
      calc n ^ 2 * k + n ^ 2 * (D - k) = n ^ 2 * (k + (D - k)) := by ring
        _ = n ^ 2 * D := by rw [hkd]
        _ = n * (n * D) := by ring
    calc Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 * k) * deltaDivQ τ ^ M *
          (Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 * (D - k)) * (heckePoly n τ).coeff k)
        = (Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 * k) *
            Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2 * (D - k))) *
            deltaDivQ τ ^ M * (heckePoly n τ).coeff k := by ring
      _ = Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n * M) * deltaDivQ τ ^ M * (heckePoly n τ).coeff k := by
            rw [← pow_add, hexp]
  have hf_eq : f = Gk_nice.1 := (funext hGk_val).symm
  -- Build ModularForm 𝒮ℒ (12 * M)
  have hf_T : (f ∣[(12 * (M : ℤ))] ModularGroup.T) = f := by
    rw [slash_T_eq_iff]
    intro τ
    dsimp only [f]
    have hDT : ModularForm.discriminant (ModularGroup.T • τ) = ModularForm.discriminant τ := by
      have h := (slash_T_eq_iff ModularForm.discriminant).mp ModularForm.discriminant_T_invariant τ
      exact h
    rw [hDT, heckePoly_SL2Z_invariant n hn ModularGroup.T τ]
  have hf_S : (f ∣[(12 * (M : ℤ))] ModularGroup.S) = f := by
    rw [slash_S_eq_iff]
    intro τ
    dsimp only [f]
    have hDS : ModularForm.discriminant (ModularGroup.S • τ) =
        (τ : ℂ) ^ 12 * ModularForm.discriminant τ := by
      have h := (slash_S_eq_iff ModularForm.discriminant).mp ModularForm.discriminant_S_invariant τ
      simpa [zpow_ofNat] using h
    rw [hDS, heckePoly_SL2Z_invariant n hn ModularGroup.S τ, mul_pow, ← pow_mul]
    rw [show (12 * (M : ℤ)) = ((12 * M : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    ring
  let G : ModularForm 𝒮ℒ (12 * (M : ℤ)) :=
    mkSL2ZModularForm f hf_S hf_T (hf_eq ▸ Gk_nice.2.2.1) (hf_eq ▸ Gk_nice.2.2.2)
  refine ⟨G, fun _ => rfl, fun r => ?_⟩
  -- Compute qExpansion n G via qExpRingHom
  let K := IntermediateField.adjoin ℚ ({zetaC n} : Set ℂ)
  let ζK : K := ⟨zetaC n, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  let J_K : HnfMat n → PowerSeries K := fun m =>
    PowerSeries.C ((ζK ^ (m.a * m.b))⁻¹) *
      PowerSeries.X ^ (n ^ 2 - m.a ^ 2) *
      substMonomial (qJ_Q.map (algebraMap ℚ K)) (ζK ^ (m.a * m.b)) (m.a ^ 2)
  let P_K : Polynomial (PowerSeries K) :=
    ∏ m : HnfMat n, (Polynomial.X - Polynomial.C (J_K m))
  have hP_qexp : P_nice.map (qExpRingHom hn_pos) =
      P_K.map (PowerSeries.map K.val.toRingHom) := by
    dsimp only [P_nice, P_K]
    rw [Polynomial.map_prod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    change UpperHalfPlane.qExpansion (n : ℝ)
        (fun τ : ℍ => Periodic.qParam (n : ℝ) (τ : ℂ) ^ (n ^ 2) * jInv (m.act τ)) =
      (J_K m).map K.val.toRingHom
    rw [qExpansion_n_scaledJ hn m]
    dsimp only [J_K]
    rw [map_mul, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X, substMonomial_map,
      ps_map_map]
    have hcomp : K.val.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := K.val.comp_algebraMap
    rw [hcomp]
    simp [ζK]
  have hCk_qexp : qExpRingHom hn_pos Ck_nice = (P_K.coeff k).map K.val.toRingHom := by
    have h := congrArg (fun p : Polynomial (PowerSeries ℂ) => p.coeff k) hP_qexp
    simpa [Polynomial.coeff_map, Ck_nice] using h
  have hd_qexp : qExpRingHom hn_pos d_nice =
      (substMonomial Delta_shift_Q 1 n).map (algebraMap ℚ ℂ) := by
    change UpperHalfPlane.qExpansion (n : ℝ) deltaDivQ = _
    rw [qExpansion_n_of_one hn ⟨periodic_deltaDivQ, mdifferentiable_deltaDivQ, isBoundedAtImInfty_deltaDivQ⟩,
      qExpansion_deltaDivQ, substMonomial_map]
    simp
  have hw_qexp : qExpRingHom hn_pos w_nice = PowerSeries.X := qExpansion_n_qParam_n n hn
  have hGk_qexp : UpperHalfPlane.qExpansion (n : ℝ) (G : ℍ → ℂ) =
      (PowerSeries.X ^ (n ^ 2 * k) *
        (substMonomial Delta_shift_Q 1 n).map (algebraMap ℚ K) ^ M *
        P_K.coeff k).map K.val.toRingHom := by
    have h1 : UpperHalfPlane.qExpansion (n : ℝ) (G : ℍ → ℂ) = qExpRingHom hn_pos Gk_nice := by
      change UpperHalfPlane.qExpansion (n : ℝ) f = UpperHalfPlane.qExpansion (n : ℝ) Gk_nice.1
      rw [hf_eq]
    rw [h1]
    dsimp only [Gk_nice]
    rw [map_mul, map_mul, map_pow, map_pow, hw_qexp, hd_qexp, hCk_qexp]
    rw [map_mul, map_mul, map_pow, map_pow, PowerSeries.map_X, ps_map_map]
    have hcomp : K.val.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := K.val.comp_algebraMap
    rw [hcomp]
  -- Extract coefficient n * r from qExpansion 1 G
  have hG_nice1 : IsNicePer (1 : ℝ) (G : ℍ → ℂ) :=
    ⟨SlashInvariantFormClass.periodic_comp_ofComplex G one_mem_strictPeriods_SL,
     G.holo', ModularFormClass.bdd_at_infty G⟩
  have hq1_eq_qn : (UpperHalfPlane.qExpansion 1 (G : ℍ → ℂ)).coeff r =
      (UpperHalfPlane.qExpansion (n : ℝ) (G : ℍ → ℂ)).coeff (n * r) := by
    rw [qExpansion_n_of_one hn hG_nice1, substMonomial_coeff]
    have hdvd : n ∣ n * r := dvd_mul_right n r
    have hdiv : (n * r) / n = r := Nat.mul_div_right r hn
    simp [hdvd, hdiv]
  rw [hq1_eq_qn, hGk_qexp, PowerSeries.coeff_map]
  -- Show every coefficient of X^(n^2*k) * (substMonomial Delta_shift_Q 1 n)^M * P_K.coeff k is rational!
  have hP_rat : ∀ j : ℕ, ∃ q : ℚ, ((P_K.coeff k).coeff j : ℂ) = (q : ℂ) :=
    galois_fixed_hecke_coeffs n hn k
  let Q_shift : PowerSeries ℚ := PowerSeries.X ^ (n ^ 2 * k) * (substMonomial Delta_shift_Q 1 n) ^ M
  have hfactor : PowerSeries.X ^ (n ^ 2 * k) *
      (substMonomial Delta_shift_Q 1 n).map (algebraMap ℚ K) ^ M =
      Q_shift.map (algebraMap ℚ K) := by
    dsimp only [Q_shift]
    rw [map_mul, map_pow, map_pow, PowerSeries.map_X]
  rw [hfactor, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum_rat : ∀ i : ℕ,
      ∃ q : ℚ, K.val.toRingHom ((Q_shift.map (algebraMap ℚ K)).coeff i *
        (P_K.coeff k).coeff (n * r - i)) = (q : ℂ) := by
    intro i
    obtain ⟨q2, hq2⟩ := hP_rat (n * r - i)
    refine ⟨Q_shift.coeff i * q2, ?_⟩
    rw [map_mul, PowerSeries.coeff_map]
    have h1 : K.val.toRingHom (algebraMap ℚ K (Q_shift.coeff i)) = (Q_shift.coeff i : ℂ) := by
      simp
    rw [h1]
    change (Q_shift.coeff i : ℂ) * ((P_K.coeff k).coeff (n * r - i) : ℂ) =
      ((Q_shift.coeff i * q2 : ℚ) : ℂ)
    rw [hq2, Rat.cast_mul]
  choose qf hqf using hsum_rat
  refine ⟨∑ i ∈ Finset.range (n * r + 1), qf i, ?_⟩
  rw [map_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => hqf i

/-! ### Induction on pole order r: ModularForm 12*r with Q-qExpansion implies f in Q[j] -/

private lemma qExpansion_div_Delta_rat (r : ℕ) (h : CuspForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)))
    (hrat : ∀ m : ℕ, ∃ q : ℚ, (UpperHalfPlane.qExpansion 1 (h : ℍ → ℂ)).coeff m = (q : ℂ)) :
    ∀ m : ℕ, ∃ q : ℚ,
      (UpperHalfPlane.qExpansion 1 ((CuspForm.discriminantEquiv h : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ) - 12)) : ℍ → ℂ)).coeff m =
        (q : ℂ) := by
  choose hQ hhQ using hrat
  let H_Q : PowerSeries ℚ := PowerSeries.mk hQ
  have hH_map : H_Q.map (algebraMap ℚ ℂ) = UpperHalfPlane.qExpansion 1 (h : ℍ → ℂ) := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact (hhQ m).symm
  have hH0 : H_Q.coeff 0 = 0 := by
    apply (algebraMap ℚ ℂ).injective
    rw [← PowerSeries.coeff_map, hH_map, map_zero]
    exact CuspFormClass.qExpansion_coeff_zero h one_pos one_mem_strictPeriods_SL
  let H_shift : PowerSeries ℚ := PowerSeries.mk fun m => H_Q.coeff (m + 1)
  have hH_eq : H_Q = PowerSeries.X * H_shift := by
    ext m
    cases m with
    | zero => simp [hH0]
    | succ m => rw [ps_coeff_X_mul]; simp [H_shift]
  have hmul : UpperHalfPlane.qExpansion 1 (h : ℍ → ℂ) =
      UpperHalfPlane.qExpansion 1 ModularForm.discriminant *
        UpperHalfPlane.qExpansion 1
          ((CuspForm.discriminantEquiv h : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ) - 12)) : ℍ → ℂ) := by
    have hcoe : (h : ℍ → ℂ) = ModularForm.discriminant *
        ((CuspForm.discriminantEquiv h : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ) - 12)) : ℍ → ℂ) :=
      (ModularForm.discriminant_mul_discriminantEquiv h).symm
    rw [hcoe, ← CuspForm.coe_discriminant]
    exact ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL
      CuspForm.discriminant (CuspForm.discriminantEquiv h)
  rw [← hH_map, hH_eq, ← Delta_Q_map, Delta_Q_eq_X_mul_shift, map_mul, map_mul,
    PowerSeries.map_X, mul_assoc] at hmul
  have hcancel : H_shift.map (algebraMap ℚ ℂ) =
      Delta_shift_Q.map (algebraMap ℚ ℂ) *
        UpperHalfPlane.qExpansion 1
          ((CuspForm.discriminantEquiv h : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ) - 12)) : ℍ → ℂ) := by
    ext m
    have hm := congrArg (fun p : PowerSeries ℂ => p.coeff (m + 1)) hmul
    simpa [ps_coeff_X_mul] using hm
  have hG1 : UpperHalfPlane.qExpansion 1
      ((CuspForm.discriminantEquiv h : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ) - 12)) : ℍ → ℂ) =
      (Delta_shift_Q_inv * H_shift).map (algebraMap ℚ ℂ) := by
    calc UpperHalfPlane.qExpansion 1 _
        = (1 : PowerSeries ℂ) * UpperHalfPlane.qExpansion 1 _ := (one_mul _).symm
      _ = (Delta_shift_Q_inv.map (algebraMap ℚ ℂ) * Delta_shift_Q.map (algebraMap ℚ ℂ)) *
            UpperHalfPlane.qExpansion 1 _ := by
          rw [← map_mul, Delta_shift_Q_inv_mul, map_one]
      _ = Delta_shift_Q_inv.map (algebraMap ℚ ℂ) *
            (Delta_shift_Q.map (algebraMap ℚ ℂ) * UpperHalfPlane.qExpansion 1 _) := mul_assoc _ _ _
      _ = Delta_shift_Q_inv.map (algebraMap ℚ ℂ) * H_shift.map (algebraMap ℚ ℂ) := by
          rw [← hcancel]
      _ = (Delta_shift_Q_inv * H_shift).map (algebraMap ℚ ℂ) := (map_mul _ _ _).symm
  intro m
  refine ⟨(Delta_shift_Q_inv * H_shift).coeff m, ?_⟩
  rw [hG1, PowerSeries.coeff_map]
  rfl

theorem exists_rat_poly_of_mul_delta_pow :
    ∀ (r : ℕ) (f : ℍ → ℂ) (G : ModularForm 𝒮ℒ (12 * (r : ℤ))),
      (∀ τ : ℍ, G τ = ModularForm.discriminant τ ^ r * f τ) →
      (∀ m : ℕ, ∃ q : ℚ, (UpperHalfPlane.qExpansion 1 (G : ℍ → ℂ)).coeff m = (q : ℂ)) →
      ∃ P : Polynomial ℚ, ∀ τ : ℍ, f τ = P.eval₂ (algebraMap ℚ ℂ) (jInv τ) := by
  intro r
  induction r with
  | zero =>
    intro f G hG hrat
    let hG0 : ModularForm 𝒮ℒ 0 := ModularForm.mcast (by ring) G
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const hG0
    obtain ⟨q₀, hq₀⟩ := hrat 0
    have hG_const : ∀ τ : ℍ, G τ = c := fun τ => congrFun hc τ
    have hc_eq : c = (q₀ : ℂ) := by
      have hper := SlashInvariantFormClass.periodic_comp_ofComplex G one_mem_strictPeriods_SL
      have hana := ModularFormClass.analyticAt_cuspFunction_zero G one_pos one_mem_strictPeriods_SL
      have hq0 : (UpperHalfPlane.qExpansion 1 (G : ℍ → ℂ)).coeff 0 = c := by
        rw [UpperHalfPlane.qExpansion_coeff_zero one_pos hana hper, UpperHalfPlane.valueAtInfty]
        have hlim : Tendsto (fun τ : ℍ => G τ) atImInfty (𝓝 c) := by
          simp_rw [hG_const]
          exact tendsto_const_nhds
        exact hlim.limUnder_eq
      rw [hq0] at hq₀
      exact hq₀
    refine ⟨Polynomial.C q₀, fun τ => ?_⟩
    have h1 := hG τ
    simp only [pow_zero, one_mul] at h1
    rw [← h1, hG_const τ, hc_eq, Polynomial.eval₂_C]
    rfl
  | succ r ih =>
    intro f G hG hrat
    obtain ⟨q₀, hq₀⟩ := hrat 0
    let E4pow : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (r + 1)))
    let H : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) := G - (q₀ : ℂ) • E4pow
    have hH_qexp : UpperHalfPlane.qExpansion 1 (H : ℍ → ℂ) =
        UpperHalfPlane.qExpansion 1 (G : ℍ → ℂ) -
          (q₀ : ℂ) • (E4_Q ^ (3 * (r + 1))).map (algebraMap ℚ ℂ) := by
      change UpperHalfPlane.qExpansion 1 ((G - (q₀ : ℂ) • E4pow : ModularForm 𝒮ℒ _) : ℍ → ℂ) = _
      rw [FunLike.coe_sub,
        ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        show UpperHalfPlane.qExpansion 1 (E4pow : ℍ → ℂ) = (E4_Q ^ (3 * (r + 1))).map (algebraMap ℚ ℂ) from by
          rw [show E4pow = ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (r + 1))) from rfl,
            ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
            map_pow, E4_Q_map]]
    have hH0 : (UpperHalfPlane.qExpansion 1 (H : ℍ → ℂ)).coeff 0 = 0 := by
      rw [hH_qexp, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_map, hq₀]
      have hE0 : (E4_Q ^ (3 * (r + 1))).coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [E4_Q]
      rw [hE0, map_one, smul_eq_mul, mul_one, sub_self]
    let Hcusp : CuspForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) := ModularForm.toCuspForm H hH0
    have hHcusp_rat : ∀ m : ℕ, ∃ q : ℚ, (UpperHalfPlane.qExpansion 1 (Hcusp : ℍ → ℂ)).coeff m = (q : ℂ) := by
      intro m
      obtain ⟨qm, hqm⟩ := hrat m
      refine ⟨qm - q₀ * (E4_Q ^ (3 * (r + 1))).coeff m, ?_⟩
      change (UpperHalfPlane.qExpansion 1 (H : ℍ → ℂ)).coeff m = _
      rw [hH_qexp, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_map, hqm, smul_eq_mul]
      push_cast
      rfl
    let G1_raw : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ) - 12) := CuspForm.discriminantEquiv Hcusp
    let G1 : ModularForm 𝒮ℒ (12 * (r : ℤ)) := ModularForm.mcast (by push_cast; ring) G1_raw
    have hG1_val : ∀ τ : ℍ, G1 τ =
        ModularForm.discriminant τ ^ r * (f τ - (q₀ : ℂ) * jInv τ ^ (r + 1)) := by
      intro τ
      have hDne : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
      change (H τ) / ModularForm.discriminant τ = _
      have hHval : H τ = ModularForm.discriminant τ ^ (r + 1) * f τ -
          (q₀ : ℂ) * E₄ τ ^ (3 * (r + 1)) := by
        simp only [H, sub_apply, smul_apply, smul_eq_mul, E4pow,
          ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply, hG τ]
      rw [hHval, jInv, div_pow, ← pow_mul]
      field_simp [hDne]
      ring
    have hG1_rat : ∀ m : ℕ, ∃ q : ℚ, (UpperHalfPlane.qExpansion 1 (G1 : ℍ → ℂ)).coeff m = (q : ℂ) :=
      qExpansion_div_Delta_rat r Hcusp hHcusp_rat
    obtain ⟨P₁, hP₁⟩ := ih (fun τ => f τ - (q₀ : ℂ) * jInv τ ^ (r + 1)) G1 hG1_val hG1_rat
    refine ⟨P₁ + Polynomial.C q₀ * Polynomial.X ^ (r + 1), fun τ => ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    have h1 := hP₁ τ
    change f τ = P₁.eval₂ (algebraMap ℚ ℂ) (jInv τ) + (q₀ : ℂ) * jInv τ ^ (r + 1)
    linear_combination h1

theorem exists_modular_poly (n : ℕ) (hn : 0 < n) :
    ∃ P : ℕ → Polynomial ℚ,
      P (Fintype.card (HnfMat n)) = 1 ∧
      ∀ τ : ℍ, ∀ x : ℂ,
        (∏ m : HnfMat n, (x - jInv (m.act τ))) =
          ∑ k ∈ Finset.range (Fintype.card (HnfMat n) + 1),
            (P k).eval₂ (algebraMap ℚ ℂ) (jInv τ) * x ^ k := by
  set D := Fintype.card (HnfMat n)
  have hex : ∀ k : ℕ, k ≤ D →
      ∃ P : Polynomial ℚ, ∀ τ : ℍ, (heckePoly n τ).coeff k = P.eval₂ (algebraMap ℚ ℂ) (jInv τ) := by
    intro k hk
    obtain ⟨G, hG, hrat⟩ := hecke_mul_delta_modular_and_rat n hn k hk
    exact exists_rat_poly_of_mul_delta_pow (n * D) (fun τ => (heckePoly n τ).coeff k) G hG hrat
  let P : ℕ → Polynomial ℚ := fun k =>
    if hk : k = D then 1
    else if hk' : k ≤ D then (hex k hk').choose
    else 0
  refine ⟨P, by simp [P], fun τ x => ?_⟩
  rw [← heckePoly_eval n τ x, Polynomial.eval_eq_sum_range' (n := D + 1)
    (by rw [heckePoly_natDegree]; omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1
  by_cases hD : k = D
  · subst hD
    simp only [P, ↓reduceDIte, Polynomial.eval₂_one]
    have hmon := heckePoly_monic n τ
    have hdeg : D = (heckePoly n τ).natDegree := (heckePoly_natDegree n τ).symm
    rw [hdeg]
    exact hmon.leadingCoeff
  · simp only [P, hD, ↓reduceDIte, hk_le]
    exact (hex k hk_le).choose_spec τ

/-! ## Section: Sec4_Main -/

/-! ### Value of j(I) = 1728 -/

lemma modular_S_smul_I : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
  ext
  rw [UpperHalfPlane.modular_S_smul]
  simp

lemma E6_at_I : E₆ UpperHalfPlane.I = 0 := by
  have hS : (E₆ : ℍ → ℂ) ∣[(6 : ℤ)] ModularGroup.S = (E₆ : ℍ → ℂ) := by
    have h := SlashInvariantForm.slash_action_eqn E₆ ModularGroup.S ⟨ModularGroup.S, rfl⟩
    simpa [← ModularForm.SL_slash] using h
  have hI := (slash_S_eq_iff (E₆ : ℍ → ℂ)).mp hS UpperHalfPlane.I
  rw [modular_S_smul_I] at hI
  have hpow : ((UpperHalfPlane.I : ℍ) : ℂ) ^ (6 : ℤ) = -1 := by
    simp only [UpperHalfPlane.coe_I, zpow_ofNat]
    have h1 : Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
    rw [h1, Complex.I_sq]
    norm_num
  rw [hpow] at hI
  linear_combination hI / 2

lemma jInv_at_I : jInv UpperHalfPlane.I = 1728 := by
  have hD := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq UpperHalfPlane.I
  rw [E6_at_I] at hD
  have hDne : ModularForm.discriminant UpperHalfPlane.I ≠ 0 :=
    ModularForm.discriminant_ne_zero UpperHalfPlane.I
  have hEne : E₄ UpperHalfPlane.I ^ 3 ≠ 0 := by
    intro h0
    rw [h0] at hD
    norm_num at hD
    exact hDne hD
  rw [jInv, hD]
  field_simp [hEne]
  ring

/-! ### Algebraicity of j(i * sqrt(n)) for all n > 0 -/

noncomputable def imagPt (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨Complex.I * (y : ℂ), by simp [hy]⟩

lemma jInv_imagPt_isAlgebraic_of_sq {m : ℕ} (hm : 0 < m) :
    IsAlgebraic ℚ (jInv (imagPt (m : ℝ) (Nat.cast_pos.mpr hm))) := by
  obtain ⟨P, hP_top, hP_eval⟩ := exists_modular_poly m hm
  set D := Fintype.card (HnfMat m)
  let m0 : HnfMat m := ⟨m, 0, 1, hm, one_pos, mul_one m, one_pos⟩
  have hm0_act : m0.act UpperHalfPlane.I = imagPt (m : ℝ) (Nat.cast_pos.mpr hm) := by
    ext
    simp [m0, HnfMat.act, imagPt]
    ring
  let Q : Polynomial ℚ :=
    ∑ k ∈ Finset.range (D + 1), Polynomial.C ((P k).eval 1728) * Polynomial.X ^ k
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff D) h0
    have hcoeff : Q.coeff D = 1 := by
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single D]
      · simp [hP_top]
      · intro k _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hnot
    rw [hcoeff, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hQ_eval : Polynomial.aeval (jInv (imagPt (m : ℝ) (Nat.cast_pos.mpr hm))) Q = 0 := by
    have h1 : Polynomial.aeval (jInv (imagPt (m : ℝ) (Nat.cast_pos.mpr hm))) Q =
        ∑ k ∈ Finset.range (D + 1),
          (P k).eval₂ (algebraMap ℚ ℂ) (jInv UpperHalfPlane.I) *
            jInv (imagPt (m : ℝ) (Nat.cast_pos.mpr hm)) ^ k := by
      simp only [Q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [jInv_at_I]
      have hrat : (algebraMap ℚ ℂ) ((P k).eval (1728 : ℚ)) =
          (P k).eval₂ (algebraMap ℚ ℂ) ((algebraMap ℚ ℂ) (1728 : ℚ)) :=
        Polynomial.hom_eval₂ (P k) (RingHom.id ℚ) (algebraMap ℚ ℂ) 1728
      rw [hrat]
      simp only [map_ofNat]
    rw [h1, ← hP_eval UpperHalfPlane.I (jInv (imagPt (m : ℝ) (Nat.cast_pos.mpr hm)))]
    refine Finset.prod_eq_zero (Finset.mem_univ m0) ?_
    rw [hm0_act, sub_self]
  exact ⟨Q, hQ_ne, hQ_eval⟩

private lemma norm_jInv_bounds_atImInfty :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ τ : ℍ, T₀ ≤ τ.im →
      (1 / 2 : ℝ) * Real.exp (2 * Real.pi * τ.im) ≤ ‖jInv τ‖ ∧
      ‖jInv τ‖ ≤ (3 / 2 : ℝ) * Real.exp (2 * Real.pi * τ.im) := by
  have hev : ∀ᶠ τ : ℍ in atImInfty, dist (qJ_fn τ) 1 < 1 / 2 :=
    tendsto_qJ_fn_atImInfty.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨T, hT⟩ := hev
  refine ⟨max T 1, le_max_right _ _, fun τ hτ => ?_⟩
  have h1 : ‖qJ_fn τ - 1‖ < 1 / 2 := by
    simpa [Complex.dist_eq] using hT τ.im (le_trans (le_max_left _ _) hτ) τ rfl
  have hlo : 1 / 2 ≤ ‖qJ_fn τ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (qJ_fn τ)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hhi : ‖qJ_fn τ‖ ≤ 3 / 2 := by
    have := norm_sub_norm_le (qJ_fn τ) (1 : ℂ)
    rw [norm_one] at this
    linarith
  have hqnorm : ‖Periodic.qParam (1 : ℝ) (τ : ℂ)‖ = Real.exp (-2 * Real.pi * τ.im) := by
    rw [Periodic.qParam, Complex.norm_exp]
    congr 1
    simp only [Complex.ofReal_one, div_one]
    have : (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by
      simp [Complex.mul_re, Complex.mul_im]
    exact this
  have hqJ_norm : ‖qJ_fn τ‖ = Real.exp (-2 * Real.pi * τ.im) * ‖jInv τ‖ := by
    rw [qJ_fn, norm_mul, hqnorm]
  have hexp_mul : Real.exp (2 * Real.pi * τ.im) * Real.exp (-2 * Real.pi * τ.im) = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp_pos : 0 < Real.exp (2 * Real.pi * τ.im) := Real.exp_pos _
  rw [hqJ_norm] at hlo hhi
  constructor
  · calc (1 / 2 : ℝ) * Real.exp (2 * Real.pi * τ.im)
        ≤ (Real.exp (-2 * Real.pi * τ.im) * ‖jInv τ‖) * Real.exp (2 * Real.pi * τ.im) :=
          mul_le_mul_of_nonneg_right hlo hexp_pos.le
      _ = (Real.exp (2 * Real.pi * τ.im) * Real.exp (-2 * Real.pi * τ.im)) * ‖jInv τ‖ := by ring
      _ = ‖jInv τ‖ := by rw [hexp_mul, one_mul]
  · calc ‖jInv τ‖
        = (Real.exp (2 * Real.pi * τ.im) * Real.exp (-2 * Real.pi * τ.im)) * ‖jInv τ‖ := by
          rw [hexp_mul, one_mul]
      _ = (Real.exp (-2 * Real.pi * τ.im) * ‖jInv τ‖) * Real.exp (2 * Real.pi * τ.im) := by ring
      _ ≤ (3 / 2 : ℝ) * Real.exp (2 * Real.pi * τ.im) :=
          mul_le_mul_of_nonneg_right hhi hexp_pos.le

lemma jInv_imagPt_isAlgebraic_of_not_sq {n : ℕ} (hn : 0 < n) (hnsq : ∀ m : ℕ, m * m ≠ n) :
    IsAlgebraic ℚ (jInv (imagPt (Real.sqrt n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))) := by
  obtain ⟨P, _, hP_eval⟩ := exists_modular_poly n hn
  set D := Fintype.card (HnfMat n)
  let τ₀ : ℍ := imagPt (Real.sqrt n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  let Q : Polynomial ℚ := ∑ k ∈ Finset.range (D + 1), P k * Polynomial.X ^ k
  have hQ_eval_any : ∀ τ : ℍ, Polynomial.aeval (jInv τ) Q =
      ∏ m : HnfMat n, (jInv τ - jInv (m.act τ)) := by
    intro τ
    rw [hP_eval τ (jInv τ)]
    simp only [Q, map_sum, map_mul, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rfl
  -- Show jInv τ₀ is a root of Q using M_inv = [[0, -n], [1, 0]]
  have hQ_root : Polynomial.aeval (jInv τ₀) Q = 0 := by
    rw [hQ_eval_any τ₀]
    let Minv : Matrix (Fin 2) (Fin 2) ℤ := !![0, -(n : ℤ); 1, 0]
    have hdet : Minv.det = (n : ℤ) := by
      simp [Minv, Matrix.det_fin_two]
    obtain ⟨m₀, u, hu⟩ := exists_hnf n hn Minv hdet
    have hdet_pos : 0 < Minv.det := by rw [hdet]; exact Int.natCast_pos.mpr hn
    have hdet_u : 0 < (u : Matrix (Fin 2) (Fin 2) ℤ).det := by simp [u.prop]
    have hdet_m0 : 0 < m₀.toMat.det := by rw [m₀.det_toMat]; exact Int.natCast_pos.mpr hn
    have hfix : gl2Act Minv hdet_pos τ₀ = τ₀ := by
      ext
      simp only [gl2Act, UpperHalfPlane.coe_mk, Minv, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
        zero_mul, zero_add, Int.cast_neg, Int.cast_natCast, Int.cast_one, one_mul, add_zero,
        τ₀, imagPt]
      have hsq : ((Real.sqrt n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
      have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      field_simp [Complex.I_ne_zero, hsqrt_ne]
      rw [Complex.I_sq]
      linear_combination hsq
    have hu_act : u • (m₀.act τ₀) = τ₀ := by
      rw [← gl2Act_SL2Z u, ← gl2Act_hnf hn m₀, ← gl2Act_mul _ _ hdet_u hdet_m0]
      have hgl : gl2Act ((u : Matrix (Fin 2) (Fin 2) ℤ) * m₀.toMat)
          (by rw [Matrix.det_mul]; exact mul_pos hdet_u hdet_m0) τ₀ = gl2Act Minv hdet_pos τ₀ := by
        simp only [hu]
      exact hgl.trans hfix
    have hj_eq : jInv (m₀.act τ₀) = jInv τ₀ := by
      calc jInv (m₀.act τ₀) = jInv (u • (m₀.act τ₀)) := (jInv_SL2Z_invariant u _).symm
        _ = jInv τ₀ := by rw [hu_act]
    refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
    rw [hj_eq, sub_self]
  -- Show Q ≠ 0 using asymptotic growth of |j(i*t)| as t → ∞
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    obtain ⟨T₀, hT₀_ge1, hbounds⟩ := norm_jInv_bounds_atImInfty
    set t : ℝ := (n : ℝ) * T₀
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have ht_pos : 0 < t := mul_pos hn_pos_r (lt_of_lt_of_le zero_lt_one hT₀_ge1)
    let zt : ℍ := imagPt t ht_pos
    have hprod_zero : ∏ m : HnfMat n, (jInv zt - jInv (m.act zt)) = 0 := by
      rw [← hQ_eval_any zt, hQ0, map_zero]
    have hprod_ne : ∏ m : HnfMat n, (jInv zt - jInv (m.act zt)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
      intro hdiff
      have hjeq : jInv zt = jInv (m.act zt) := sub_eq_zero.mp hdiff
      have hnorm_eq : ‖jInv zt‖ = ‖jInv (m.act zt)‖ := congrArg norm hjeq
      have hzt_im : zt.im = t := by simp [zt, imagPt]
      have hact_im : (m.act zt).im = (m.a : ℝ) * t / (m.d : ℝ) := by
        rw [HnfMat.act_im, hzt_im]
      have hzt_ge : T₀ ≤ zt.im := by
        rw [hzt_im]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have hact_ge : T₀ ≤ (m.act zt).im := by
        rw [hact_im]
        have ha1 : (1 : ℝ) ≤ (m.a : ℝ) := by exact_mod_cast m.ha
        have hd_le : (m.d : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast ((Nat.le_mul_of_pos_left m.d m.ha).trans_eq m.had)
        have hd_pos : (0 : ℝ) < (m.d : ℝ) := Nat.cast_pos.mpr m.hd
        rw [le_div_iff₀ hd_pos]
        nlinarith
      obtain ⟨hzt_lo, hzt_hi⟩ := hbounds zt hzt_ge
      obtain ⟨hact_lo, hact_hi⟩ := hbounds (m.act zt) hact_ge
      have hne_ad : m.a ≠ m.d := by
        intro heq
        have hsq : m.a * m.a = n := by
          calc m.a * m.a = m.a * m.d := by rw [heq]
            _ = n := m.had
        exact hnsq m.a hsq
      have hexp3 : (3 : ℝ) < Real.exp (2 * Real.pi) := by
        have h1 : 2 * Real.pi + 1 ≤ Real.exp (2 * Real.pi) := Real.add_one_le_exp (2 * Real.pi)
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        linarith
      rcases lt_or_gt_of_ne hne_ad with hlt | hgt
      · -- a < d: zt.im - (m.act zt).im >= 1
        have hgap : (1 : ℝ) ≤ zt.im - (m.act zt).im := by
          rw [hzt_im, hact_im]
          have hd_pos : (0 : ℝ) < (m.d : ℝ) := Nat.cast_pos.mpr m.hd
          have hsub : (1 : ℝ) ≤ (m.d : ℝ) - (m.a : ℝ) := by
            have : m.a + 1 ≤ m.d := hlt
            have : (m.a : ℝ) + 1 ≤ (m.d : ℝ) := by exact_mod_cast this
            linarith
          have hd_le : (m.d : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast ((Nat.le_mul_of_pos_left m.d m.ha).trans_eq m.had)
          rw [show t - (m.a : ℝ) * t / (m.d : ℝ) = ((m.d : ℝ) - (m.a : ℝ)) * t / (m.d : ℝ) by
            field_simp [hd_pos.ne']]
          rw [le_div_iff₀ hd_pos]
          nlinarith
        have hratio : 3 * Real.exp (2 * Real.pi * (m.act zt).im) <
            Real.exp (2 * Real.pi * zt.im) := by
          have hmul : Real.exp (2 * Real.pi * zt.im) =
              Real.exp (2 * Real.pi * (zt.im - (m.act zt).im)) *
                Real.exp (2 * Real.pi * (m.act zt).im) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hmul]
          have hle_exp : Real.exp (2 * Real.pi) ≤ Real.exp (2 * Real.pi * (zt.im - (m.act zt).im)) :=
            Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
          exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hexp3 hle_exp) (Real.exp_pos _)
        linarith
      · -- d < a: (m.act zt).im - zt.im >= 1
        have hgap : (1 : ℝ) ≤ (m.act zt).im - zt.im := by
          rw [hzt_im, hact_im]
          have hd_pos : (0 : ℝ) < (m.d : ℝ) := Nat.cast_pos.mpr m.hd
          have hsub : (1 : ℝ) ≤ (m.a : ℝ) - (m.d : ℝ) := by
            have : m.d + 1 ≤ m.a := hgt
            have : (m.d : ℝ) + 1 ≤ (m.a : ℝ) := by exact_mod_cast this
            linarith
          have hd_le : (m.d : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast ((Nat.le_mul_of_pos_left m.d m.ha).trans_eq m.had)
          rw [show (m.a : ℝ) * t / (m.d : ℝ) - t = ((m.a : ℝ) - (m.d : ℝ)) * t / (m.d : ℝ) by
            field_simp [hd_pos.ne']]
          rw [le_div_iff₀ hd_pos]
          nlinarith
        have hratio : 3 * Real.exp (2 * Real.pi * zt.im) <
            Real.exp (2 * Real.pi * (m.act zt).im) := by
          have hmul : Real.exp (2 * Real.pi * (m.act zt).im) =
              Real.exp (2 * Real.pi * ((m.act zt).im - zt.im)) *
                Real.exp (2 * Real.pi * zt.im) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hmul]
          have hle_exp : Real.exp (2 * Real.pi) ≤ Real.exp (2 * Real.pi * ((m.act zt).im - zt.im)) :=
            Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
          exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hexp3 hle_exp) (Real.exp_pos _)
        linarith
    exact hprod_ne hprod_zero
  exact ⟨Q, hQ_ne, hQ_root⟩

theorem jInv_imagPt_sqrt_isAlgebraic (n : ℕ) (hn : 0 < n) :
    IsAlgebraic ℚ (jInv (imagPt (Real.sqrt n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))) := by
  by_cases hsq : ∃ m : ℕ, m * m = n
  · obtain ⟨m, hm⟩ := hsq
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, zero_mul] at hm
      omega
    have hsqrt : Real.sqrt (n : ℝ) = (m : ℝ) := by
      rw [← hm, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)]
    have hpt : imagPt (Real.sqrt n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) =
        imagPt (m : ℝ) (Nat.cast_pos.mpr hm_pos) := by
      ext
      simp [imagPt, hsqrt]
    rw [hpt]
    exact jInv_imagPt_isAlgebraic_of_sq hm_pos
  · push Not at hsq
    exact jInv_imagPt_isAlgebraic_of_not_sq hn hsq

/-! ### Final theorem matching OMA.S_mo_186183.main verbatim -/

theorem main_proof :
    ∀ n : ℕ, 0 < n →
      let q : ℂ := (-Real.exp (-Real.pi * Real.sqrt (n : ℝ)) : ℝ)
      OMA.S_mo_186183.theta3 q ≠ 0 ∧
        IsAlgebraic ℚ (OMA.S_mo_186183.theta2 q / OMA.S_mo_186183.theta3 q) := by
  intro n hn
  dsimp only
  let τ₀ : ℍ := imagPt (Real.sqrt n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  let τ₁ : ℍ := ModularGroup.T • τ₀
  have hq : qHalf τ₁ = ((-Real.exp (-Real.pi * Real.sqrt (n : ℝ)) : ℝ) : ℂ) := by
    rw [qHalf_T, qHalf]
    simp only [τ₀, imagPt, UpperHalfPlane.coe_mk, Complex.ofReal_neg, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg]
    congr 1
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← hq]
  have hth3_ne : OMA.S_mo_186183.theta3 (qHalf τ₁) ≠ 0 := by
    rw [← th3_eq_theta3 τ₁]
    exact th3_ne_zero τ₁
  refine ⟨hth3_ne, ?_⟩
  have hj : IsAlgebraic ℚ (jInv τ₁) := by
    change IsAlgebraic ℚ (jInv (ModularGroup.T • τ₀))
    rw [jInv_SL2Z_invariant]
    exact jInv_imagPt_sqrt_isAlgebraic n hn
  have hlam : IsAlgebraic ℚ (lam τ₁) := isAlgebraic_lam_of_isAlgebraic_jInv hj
  have hpow : (OMA.S_mo_186183.theta2 (qHalf τ₁) / OMA.S_mo_186183.theta3 (qHalf τ₁)) ^ 4 = lam τ₁ := by
    rw [div_pow, ← th2_pow_four_eq_theta2_pow_four τ₁, ← th3_eq_theta3 τ₁, lam, div_pow]
  refine IsAlgebraic.of_pow (by norm_num : 0 < 4) ?_
  rwa [hpow]

end Mo186183Proof

theorem OMA.solution : type_of% @OMA.S_mo_186183.main := Mo186183Proof.main_proof
