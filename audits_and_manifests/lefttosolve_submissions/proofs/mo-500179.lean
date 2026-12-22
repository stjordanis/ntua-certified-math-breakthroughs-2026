import OMAStatements.S_mo_500179

/-!
# Real Analyticity of Weakly `s`-Harmonic Functions (`mo-500179`)

Author: Stylianos Iordanis, National Technical University of Athens (NTUA),
ORCID 0000-0002-1217-5591, stjordanis@mail.ntua.gr.

We prove that every weakly `s`-harmonic function `u` on the open unit ball `B_1(0) ⊂ ℝⁿ`
(`n ≥ 1`, `0 < s < 1`) with weighted integrability `u / (1 + ‖x‖^(n + 2s)) ∈ L¹(ℝⁿ)`
agrees almost everywhere on `B_1(0)` with a real-analytic function `v` on `B_1(0)`:
1. Vieta quadratic change of variables and polar-coordinate evaluation of the fractional
   Poisson kernel normalization and the fractional Laplacian of the torsion function.
2. Sphere inversion (Kelvin transform) pullback and exact computation of the fractional
   Laplacian of the extended Poisson kernel `P_r(·, y)` on `B_r(0)`.
3. Boundary continuity, Fubini-justified pointwise `s`-harmonicity of the Poisson extension,
   maximum principle, and exact Poisson representation for continuous `s`-harmonic functions.
4. Smooth bump mollification, weighted `L¹_{2s}` convergence, pointwise `s`-harmonicity of
   mollifications, radius-averaged singularity-free Poisson kernel, and uniform passage to
   the limit yielding `u =ᵐ avgPoissonRep n s r₁ r₂ u` on `B_{r₀}(0)`.
5. Explicit multilinear power-series expansion of `avgPoissonRep` via binomial series and
   `MultilinearMap.mkContinuous`, followed by exhaustion gluing on `B_1(0)`.
-/

namespace OMA.Mo500179
open OMA.S_mo_500179 (testKernel testFractionalLaplacian)

section Mod1
open Set Filter MeasureTheory Metric Topology
open scoped Topology Pointwise
abbrev Space (n : ℕ) := OMA.S_mo_500179.Space n
noncomputable def Cs (s : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), w ^ (s - 1) / (1 + w)
lemma integrableOn_Cs_integrand {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun w : ℝ => w ^ (s - 1) / (1 + w)) (Ioi 0) := by
  have hm : Measurable (fun w : ℝ => w ^ (s - 1) / (1 + w)) := by fun_prop
  have h1 : IntegrableOn (fun w : ℝ => w ^ (s - 1) / (1 + w)) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun w : ℝ => w ^ (s - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)).1
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have hw0 : 0 < w := hw.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (Real.rpow_nonneg hw0.le _) (by linarith)
  have h2 : IntegrableOn (fun w : ℝ => w ^ (s - 1) / (1 + w)) (Ioi 1) := by
    have hdom : IntegrableOn (fun w : ℝ => w ^ (s - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : s - 2 < -1) zero_lt_one
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := lt_trans zero_lt_one hw
    rw [Real.norm_of_nonneg (by positivity)]
    calc w ^ (s - 1) / (1 + w) ≤ w ^ (s - 1) / w := by gcongr; linarith
      _ = w ^ (s - 1) / w ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = w ^ (s - 2) := by rw [← Real.rpow_sub hw0]; ring_nf
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h1.union h2
lemma Cs_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < Cs s := by
  unfold Cs
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun w : ℝ => w ^ (s - 1) / (1 + w)) ∩ Ioi 0 := by
      intro w hw
      refine ⟨?_, hw⟩
      exact ne_of_gt (div_pos (Real.rpow_pos_of_pos hw _) (by linarith [mem_Ioi.mp hw]))
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact div_nonneg (Real.rpow_nonneg (le_of_lt hw) _) (by linarith [mem_Ioi.mp hw])
  · exact integrableOn_Cs_integrand hs0 hs1
lemma integrableOn_Cs_inv_integrand {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun z : ℝ => z ^ (-s) / (1 + z)) (Ioi 0) := by
  have h := integrableOn_Cs_integrand (s := 1 - s) (by linarith) (by linarith)
  refine h.congr_fun (fun z _ => ?_) measurableSet_Ioi
  ring_nf
lemma Cs_eq_inv {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Cs s = ∫ z in Ioi (0 : ℝ), z ^ (-s) / (1 + z) := by
  unfold Cs
  have himg : (fun z : ℝ => z⁻¹) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext x
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact inv_pos.mpr hz
    · intro hx; exact ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩
  have hderiv : ∀ z ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ => t⁻¹) (-(z ^ 2)⁻¹) (Ioi (0 : ℝ)) z :=
    fun z hz => (hasDerivAt_inv (ne_of_gt hz)).hasDerivWithinAt
  have hinj : InjOn (fun z : ℝ => z⁻¹) (Ioi (0 : ℝ)) := fun _ _ _ _ h => inv_injective h
  have hsub := integral_image_eq_integral_abs_deriv_smul
    (f := fun z : ℝ => z⁻¹) (f' := fun z : ℝ => -(z ^ 2)⁻¹)
    (g := fun t : ℝ => t ^ (s - 1) / (1 + t))
    (measurableSet_Ioi (a := (0 : ℝ))) hderiv hinj
  rw [himg] at hsub
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have hz0 : 0 < z := hz
  simp only [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hz0))]
  rw [Real.inv_rpow hz0.le, ← Real.rpow_neg hz0.le, show -(s - 1) = 1 - s by ring]
  have h1 : 1 + z⁻¹ = (z + 1) / z := by field_simp [hz0.ne']
  rw [h1]
  have h2 : z ^ (1 - s) = z * z ^ (-s) := by
    rw [show (1 : ℝ) - s = 1 + (-s) by ring, Real.rpow_add hz0, Real.rpow_one]
  rw [h2]
  field_simp [hz0.ne', (by linarith : z + 1 ≠ 0)]
  ring
noncomputable def vietaDisc (α β w : ℝ) : ℝ :=
  w ^ 2 * (α + β) ^ 2 + 4 * w * α * β
noncomputable def uPlus (α β w : ℝ) : ℝ :=
  (w * (α - β) + Real.sqrt (vietaDisc α β w)) / (2 * (1 + w))
noncomputable def vMinus (α β w : ℝ) : ℝ := uPlus β α w
noncomputable def wMap (α β u : ℝ) : ℝ :=
  u ^ 2 / ((α - u) * (β + u))
lemma measurable_uPlus (α β : ℝ) : Measurable (uPlus α β) := by
  unfold uPlus vietaDisc; fun_prop
lemma vietaDisc_pos {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    0 < vietaDisc α β w := by
  unfold vietaDisc; positivity
lemma vietaDisc_eq_alt (α β w : ℝ) :
    vietaDisc α β w = w ^ 2 * (α - β) ^ 2 + 4 * w * (1 + w) * α * β := by
  unfold vietaDisc; ring
lemma vietaDisc_symm (α β w : ℝ) : vietaDisc β α w = vietaDisc α β w := by
  unfold vietaDisc; ring
lemma uPlus_pos {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    0 < uPlus α β w := by
  unfold uPlus
  apply div_pos _ (by linarith)
  have hsq : (w * (α - β)) ^ 2 < vietaDisc α β w := by
    rw [vietaDisc_eq_alt]; nlinarith [mul_pos hα hβ]
  have habs : |w * (α - β)| < Real.sqrt (vietaDisc α β w) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith [neg_abs_le (w * (α - β))]
lemma uPlus_lt {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    uPlus α β w < α := by
  unfold uPlus
  rw [div_lt_iff₀ (by linarith : 0 < 2 * (1 + w))]
  have hrhs : 0 < α * (2 * (1 + w)) - w * (α - β) := by
    have : α * (2 * (1 + w)) - w * (α - β) = w * (α + β) + 2 * α := by ring
    linarith [mul_pos hw (add_pos hα hβ)]
  have hsq : vietaDisc α β w < (α * (2 * (1 + w)) - w * (α - β)) ^ 2 := by
    unfold vietaDisc
    have hdiff : (α * (2 * (1 + w)) - w * (α - β)) ^ 2 -
        (w ^ 2 * (α + β) ^ 2 + 4 * w * α * β) = 4 * α ^ 2 * (1 + w) := by ring
    have h4 : 0 < 4 * α ^ 2 * (1 + w) := by positivity
    linarith
  have hlt : Real.sqrt (vietaDisc α β w) < α * (2 * (1 + w)) - w * (α - β) := by
    rw [Real.sqrt_lt' hrhs]; exact hsq
  linarith
lemma uPlus_mul_vMinus {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    uPlus α β w * vMinus α β w = w * α * β / (1 + w) := by
  unfold vMinus uPlus
  rw [vietaDisc_symm α β w]
  have h1w : (1 : ℝ) + w ≠ 0 := by linarith
  have hsq : Real.sqrt (vietaDisc α β w) ^ 2 = vietaDisc α β w :=
    Real.sq_sqrt (vietaDisc_pos hα hβ hw).le
  calc (w * (α - β) + Real.sqrt (vietaDisc α β w)) / (2 * (1 + w)) *
        ((w * (β - α) + Real.sqrt (vietaDisc α β w)) / (2 * (1 + w)))
      = (Real.sqrt (vietaDisc α β w) ^ 2 - (w * (α - β)) ^ 2) / (4 * (1 + w) ^ 2) := by
        field_simp [h1w]; ring
    _ = (4 * w * (1 + w) * α * β) / (4 * (1 + w) ^ 2) := by
        rw [hsq, vietaDisc_eq_alt]; ring
    _ = w * α * β / (1 + w) := by field_simp [h1w]
lemma uPlus_quad {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    (1 + w) * uPlus α β w ^ 2 - w * (α - β) * uPlus α β w - w * α * β = 0 := by
  unfold uPlus
  have h1w : (1 : ℝ) + w ≠ 0 := by linarith
  have hsq : Real.sqrt (vietaDisc α β w) ^ 2 = vietaDisc α β w :=
    Real.sq_sqrt (vietaDisc_pos hα hβ hw).le
  field_simp [h1w]
  nlinarith [hsq, vietaDisc_eq_alt α β w]
lemma wMap_uPlus {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    wMap α β (uPlus α β w) = w := by
  unfold wMap
  have hua : uPlus α β w < α := uPlus_lt hα hβ hw
  have hu0 : 0 < uPlus α β w := uPlus_pos hα hβ hw
  have hden : (α - uPlus α β w) * (β + uPlus α β w) ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  rw [div_eq_iff hden]
  linarith [uPlus_quad hα hβ hw]
lemma uPlus_wMap {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu0 : 0 < u) (hua : u < α) :
    uPlus α β (wMap α β u) = u := by
  set w := wMap α β u
  have hden : 0 < (α - u) * (β + u) := mul_pos (by linarith) (by linarith)
  have hw : 0 < w := div_pos (sq_pos_of_pos hu0) hden
  have hq1 : (1 + w) * u ^ 2 - w * (α - β) * u - w * α * β = 0 := by
    have : w * ((α - u) * (β + u)) = u ^ 2 := div_mul_cancel₀ _ hden.ne'
    linarith
  have hq2 := uPlus_quad hα hβ hw
  set v := uPlus α β w
  have hv0 : 0 < v := uPlus_pos hα hβ hw
  have hfac : (v - u) * ((1 + w) * (v + u) - w * (α - β)) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · exfalso
    have hsum : (1 + w) * (v + u) = w * (α - β) := by linarith
    have hv_def : 2 * (1 + w) * v = w * (α - β) + Real.sqrt (vietaDisc α β w) := by
      unfold v uPlus; field_simp [(by linarith : (1 : ℝ) + w ≠ 0)]
    have hsq : (w * (α - β)) ^ 2 < vietaDisc α β w := by
      rw [vietaDisc_eq_alt]; nlinarith [mul_pos hα hβ]
    have hrt : w * (α - β) < Real.sqrt (vietaDisc α β w) := by
      calc w * (α - β) ≤ |w * (α - β)| := le_abs_self _
        _ = Real.sqrt ((w * (α - β)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ < Real.sqrt (vietaDisc α β w) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    have : (1 + w) * v > (1 + w) * (v + u) := by linarith
    nlinarith
lemma hasDerivAt_wMap {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu0 : 0 < u) (hua : u < α) :
    HasDerivAt (wMap α β) (u * (2 * α * β + (α - β) * u) / ((α - u) * (β + u)) ^ 2) u := by
  unfold wMap
  have hden : (α - u) * (β + u) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have ha : HasDerivAt (fun t : ℝ => α - t) (-1) u := (hasDerivAt_id u).const_sub α
  have hb : HasDerivAt (fun t : ℝ => β + t) 1 u := (hasDerivAt_id u).const_add β
  have h2 : HasDerivAt (fun t : ℝ => (α - t) * (β + t)) ((-1) * (β + u) + (α - u) * 1) u :=
    ha.mul hb
  exact (h1.div h2 hden).congr_deriv (by ring)
lemma wMap_deriv_pos {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu0 : 0 < u) (hua : u < α) :
    0 < u * (2 * α * β + (α - β) * u) / ((α - u) * (β + u)) ^ 2 := by
  apply div_pos
  · apply mul_pos hu0
    have : 2 * α * β + (α - β) * u = α * β + β * (α - u) + α * u := by ring
    nlinarith
  · positivity
lemma differentiableAt_uPlus {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    DifferentiableAt ℝ (uPlus α β) w := by
  unfold uPlus vietaDisc
  have hd : (w ^ 2 * (α + β) ^ 2 + 4 * w * α * β) ≠ 0 := (vietaDisc_pos hα hβ hw).ne'
  have h1w : 2 * (1 + w) ≠ 0 := by linarith
  have hnum : DifferentiableAt ℝ
      (fun t => t * (α - β) + Real.sqrt (t ^ 2 * (α + β) ^ 2 + 4 * t * α * β)) w := by
    apply DifferentiableAt.add
    · fun_prop
    · exact (Real.hasDerivAt_sqrt hd).differentiableAt.comp w (by fun_prop)
  exact hnum.div (by fun_prop) h1w
lemma deriv_uPlus_pos {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    0 < deriv (uPlus α β) w := by
  have hu0 := uPlus_pos hα hβ hw
  have hua := uPlus_lt hα hβ hw
  have hcomp : HasDerivAt (wMap α β ∘ uPlus α β)
      ((uPlus α β w * (2 * α * β + (α - β) * uPlus α β w) /
        ((α - uPlus α β w) * (β + uPlus α β w)) ^ 2) * deriv (uPlus α β) w) w :=
    (hasDerivAt_wMap hα hβ hu0 hua).comp w (differentiableAt_uPlus hα hβ hw).hasDerivAt
  have hev : wMap α β ∘ uPlus α β =ᶠ[𝓝 w] id := by
    filter_upwards [Ioi_mem_nhds hw] with t ht
    exact wMap_uPlus hα hβ ht
  have hid : HasDerivAt (wMap α β ∘ uPlus α β) 1 w :=
    (hasDerivAt_id w).congr_of_eventuallyEq hev
  have heq := hcomp.unique hid
  have hwp := wMap_deriv_pos hα hβ hu0 hua
  nlinarith
lemma uPlus_strictMono {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (uPlus α β) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun w hw => (differentiableAt_uPlus hα hβ hw).continuousAt.continuousWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    exact deriv_uPlus_pos hα hβ hw
lemma uPlus_image_Ioi {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) :
    uPlus α β '' Ioi δ = Ioo (uPlus α β δ) α := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨uPlus_strictMono hα hβ hδ (lt_trans hδ hw) hw, uPlus_lt hα hβ (lt_trans hδ hw)⟩
  · rintro ⟨h1, h2⟩
    have hu0 : 0 < u := lt_trans (uPlus_pos hα hβ hδ) h1
    refine ⟨wMap α β u, ?_, uPlus_wMap hα hβ hu0 h2⟩
    have hw0 : 0 < wMap α β u := div_pos (sq_pos_of_pos hu0) (mul_pos (by linarith) (by linarith))
    by_contra hle
    have hle0 : wMap α β u ≤ δ := not_lt.mp hle
    have hle' : uPlus α β (wMap α β u) ≤ uPlus α β δ := by
      rcases eq_or_lt_of_le hle0 with heq | hlt
      · rw [heq]
      · exact (uPlus_strictMono hα hβ hw0 hδ hlt).le
    rw [uPlus_wMap hα hβ hu0 h2] at hle'
    linarith
lemma uPlus_image_Ioi_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    uPlus α β '' Ioi 0 = Ioo 0 α := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨uPlus_pos hα hβ hw, uPlus_lt hα hβ hw⟩
  · rintro ⟨hu0, hua⟩
    exact ⟨wMap α β u, div_pos (sq_pos_of_pos hu0) (mul_pos (by linarith) (by linarith)),
      uPlus_wMap hα hβ hu0 hua⟩
lemma vieta_log_deriv_sum {α β w : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    deriv (uPlus α β) w / uPlus α β w + deriv (vMinus α β) w / vMinus α β w =
      1 / (w * (1 + w)) := by
  have hu := differentiableAt_uPlus hα hβ hw
  have hv : DifferentiableAt ℝ (vMinus α β) w := differentiableAt_uPlus hβ hα hw
  have hu0 := uPlus_pos hα hβ hw
  have hv0 : 0 < vMinus α β w := uPlus_pos hβ hα hw
  have h1 : HasDerivAt (fun t => Real.log (uPlus α β t) + Real.log (vMinus α β t))
      (deriv (uPlus α β) w / uPlus α β w + deriv (vMinus α β) w / vMinus α β w) w :=
    (hu.hasDerivAt.log hu0.ne').add (hv.hasDerivAt.log hv0.ne')
  have hev : (fun t => Real.log (uPlus α β t) + Real.log (vMinus α β t)) =ᶠ[𝓝 w]
      (fun t => Real.log (α * β) + Real.log t - Real.log (1 + t)) := by
    filter_upwards [Ioi_mem_nhds hw] with t ht
    have ht0 : 0 < t := ht
    have htu := uPlus_pos hα hβ ht0
    have htv : 0 < vMinus α β t := uPlus_pos hβ hα ht0
    rw [← Real.log_mul htu.ne' htv.ne', uPlus_mul_vMinus hα hβ ht0,
      Real.log_div (by positivity) (by linarith),
      show t * α * β = α * β * t by ring, Real.log_mul (by positivity) ht0.ne']
  have h1w : (1 : ℝ) + w ≠ 0 := by linarith
  have h2 : HasDerivAt (fun t => Real.log (α * β) + Real.log t - Real.log (1 + t))
      (1 / (w * (1 + w))) w := by
    have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + w)) w :=
      ((hasDerivAt_id w).const_add (1 : ℝ)).log h1w
    have hlogt : HasDerivAt (fun t : ℝ => Real.log (α * β) + Real.log t) (w⁻¹) w :=
      (Real.hasDerivAt_log hw.ne').const_add (Real.log (α * β))
    exact (hlogt.sub hlog1).congr_deriv (by field_simp [hw.ne', h1w]; ring)
  exact h1.unique (h2.congr_of_eventuallyEq hev)
lemma poisson_1d_branch_eq {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi b, ((a * b) / ((t - b) * (t + a))) ^ s / t =
      ∫ w in Ioi (0 : ℝ), w ^ s * (deriv (uPlus b⁻¹ a⁻¹) w / uPlus b⁻¹ a⁻¹ w) := by
  set α := b⁻¹
  set β := a⁻¹
  have hα : 0 < α := inv_pos.mpr hb
  have hβ : 0 < β := inv_pos.mpr ha
  have himg1 : (fun u : ℝ => u⁻¹) '' Ioo 0 α = Ioi b := by
    ext t
    simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hu0, hua⟩, rfl⟩
      exact (lt_inv_comm₀ hb hu0).mpr hua
    · intro ht
      have ht0 : 0 < t := lt_trans hb ht
      exact ⟨t⁻¹, ⟨inv_pos.mpr ht0, (inv_lt_inv₀ ht0 hb).mpr ht⟩, inv_inv t⟩
  have hder1 : ∀ u ∈ Ioo 0 α, HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) (Ioo 0 α) u :=
    fun u hu => (hasDerivAt_inv hu.1.ne').hasDerivWithinAt
  have hinj1 : InjOn (fun u : ℝ => u⁻¹) (Ioo 0 α) := fun _ _ _ _ h => inv_injective h
  rw [← himg1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder1 hinj1]
  have hcongr1 : ∫ u in Ioo 0 α, |-(u ^ 2)⁻¹| • (((a * b) / ((u⁻¹ - b) * (u⁻¹ + a))) ^ s / u⁻¹) =
      ∫ u in Ioo 0 α, (wMap α β u) ^ s / u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := hu.1
    have hua : u < α := hu.2
    simp only [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0))]
    have hfrac : (a * b) / ((u⁻¹ - b) * (u⁻¹ + a)) = wMap α β u := by
      unfold wMap
      have h1 : α - u = (1 - b * u) / b := by simp only [α]; field_simp [hb.ne']
      have h2 : β + u = (1 + a * u) / a := by simp only [β]; field_simp [ha.ne']
      have h3 : u⁻¹ - b = (1 - b * u) / u := by field_simp [hu0.ne']
      have h4 : u⁻¹ + a = (1 + a * u) / u := by field_simp [hu0.ne']
      rw [h1, h2, h3, h4]
      have h1ne : 1 - b * u ≠ 0 := by
        have : b * u < 1 := by
          calc b * u < b * b⁻¹ := mul_lt_mul_of_pos_left hua hb
            _ = 1 := mul_inv_cancel₀ hb.ne'
        linarith
      have h2ne : 1 + a * u ≠ 0 := by positivity
      field_simp [hu0.ne', ha.ne', hb.ne', h1ne, h2ne]
    rw [hfrac]
    field_simp [hu0.ne']
  rw [hcongr1]
  rw [← uPlus_image_Ioi_zero hα hβ,
    integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
      (fun w hw => (differentiableAt_uPlus hα hβ hw).hasDerivAt.hasDerivWithinAt)
      (uPlus_strictMono hα hβ).injOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
  rw [smul_eq_mul, abs_of_pos (deriv_uPlus_pos hα hβ hw), wMap_uPlus hα hβ hw]
  ring
lemma poisson_1d_branch_integrable {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun w : ℝ => w ^ s * (deriv (uPlus b⁻¹ a⁻¹) w / uPlus b⁻¹ a⁻¹ w)) (Ioi 0) := by
  set α := b⁻¹
  set β := a⁻¹
  have hα : 0 < α := inv_pos.mpr hb
  have hβ : 0 < β := inv_pos.mpr ha
  have hm : Measurable (fun w : ℝ => w ^ s * (deriv (uPlus α β) w / uPlus α β w)) :=
    (measurable_id.pow_const s).mul ((measurable_deriv (uPlus α β)).div (measurable_uPlus α β))
  refine (integrableOn_Cs_integrand hs0 hs1).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hw0 : 0 < w := hw
  have hd1 := deriv_uPlus_pos hα hβ hw0
  have hu1 := uPlus_pos hα hβ hw0
  have hd2 : 0 < deriv (vMinus α β) w := deriv_uPlus_pos hβ hα hw0
  have hu2 : 0 < vMinus α β w := uPlus_pos hβ hα hw0
  have hnonneg : 0 ≤ w ^ s * (deriv (uPlus α β) w / uPlus α β w) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hsum := vieta_log_deriv_sum hα hβ hw0
  have hle : deriv (uPlus α β) w / uPlus α β w ≤ 1 / (w * (1 + w)) := by
    have : 0 ≤ deriv (vMinus α β) w / vMinus α β w := by positivity
    linarith
  calc w ^ s * (deriv (uPlus α β) w / uPlus α β w)
      ≤ w ^ s * (1 / (w * (1 + w))) := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hw0.le _)
    _ = w ^ (s - 1) / (1 + w) := by
        rw [show w ^ (s - 1) = w ^ s / w by rw [Real.rpow_sub hw0, Real.rpow_one]]
        field_simp [hw0.ne', (by linarith : (1 : ℝ) + w ≠ 0)]
theorem poisson_1d_sum_eq_Cs {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ t in Ioi b, ((a * b) / ((t - b) * (t + a))) ^ s / t) +
      (∫ t in Ioi a, ((a * b) / ((t - a) * (t + b))) ^ s / t) = Cs s := by
  rw [poisson_1d_branch_eq ha hb,
    show (∫ t in Ioi a, ((a * b) / ((t - a) * (t + b))) ^ s / t) =
      ∫ t in Ioi a, ((b * a) / ((t - a) * (t + b))) ^ s / t by simp only [mul_comm b a],
    poisson_1d_branch_eq hb ha]
  have h1 := poisson_1d_branch_integrable ha hb hs0 hs1
  have h2 := poisson_1d_branch_integrable hb ha hs0 hs1
  rw [← integral_add h1 h2]
  unfold Cs
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
  have hw0 : 0 < w := hw
  have hsum := vieta_log_deriv_sum (inv_pos.mpr hb) (inv_pos.mpr ha) hw0
  change w ^ s * (deriv (uPlus b⁻¹ a⁻¹) w / uPlus b⁻¹ a⁻¹ w) +
    w ^ s * (deriv (vMinus b⁻¹ a⁻¹) w / vMinus b⁻¹ a⁻¹ w) = w ^ (s - 1) / (1 + w)
  rw [← mul_add, hsum, show w ^ (s - 1) = w ^ s / w by rw [Real.rpow_sub hw0, Real.rpow_one]]
  field_simp [hw0.ne', (by linarith : (1 : ℝ) + w ≠ 0)]
private lemma integral_Ioi_rpow_neg_sub_one {c s : ℝ} (hc : 0 < c) (hs0 : 0 < s) :
    ∫ t in Ioi c, t ^ (-(1 + 2 * s)) = c ^ (-(2 * s)) / (2 * s) := by
  have h := integral_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (c := c) (by linarith) hc
  rw [h, show -(1 + 2 * s) + 1 = -(2 * s) by ring]
  field_simp [(by linarith : (2 : ℝ) * s ≠ 0)]
private lemma integral_Ioi_z_neg_s_sub_one {δ s : ℝ} (hδ : 0 < δ) (hs0 : 0 < s) :
    ∫ z in Ioi δ, z ^ (-s - 1) = δ ^ (-s) / s := by
  have h := integral_Ioi_rpow_of_lt (a := -s - 1) (c := δ) (by linarith) hδ
  rw [h, show -s - 1 + 1 = -s by ring]
  field_simp [hs0.ne']
private lemma torsion_1d_vieta_tail {a b δ s : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ t in Ioo (uPlus b a δ) b, ((b - t) * (a + t)) ^ s / t ^ (1 + 2 * s)) +
      (∫ v in Ioo (vMinus b a δ) a, ((b + v) * (a - v)) ^ s / v ^ (1 + 2 * s)) =
      ∫ z in Ioi δ, z ^ (-s - 1) / (1 + z) := by
  have branch : ∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q),
      (∫ t in Ioo (uPlus p q δ) p, ((p - t) * (q + t)) ^ s / t ^ (1 + 2 * s)) =
        ∫ z in Ioi δ, z ^ (-s) * (deriv (uPlus p q) z / uPlus p q z) := by
    intro p q hp hq
    rw [← uPlus_image_Ioi hp hq hδ,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun z hz => (differentiableAt_uPlus hp hq (lt_trans hδ hz)).hasDerivAt.hasDerivWithinAt)
        ((uPlus_strictMono hp hq).injOn.mono (Ioi_subset_Ioi hδ.le))]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz0 : 0 < z := lt_trans hδ hz
    have hu0 := uPlus_pos hp hq hz0
    have hup := uPlus_lt hp hq hz0
    rw [smul_eq_mul, abs_of_pos (deriv_uPlus_pos hp hq hz0)]
    have hwz : wMap p q (uPlus p q z) = z := wMap_uPlus hp hq hz0
    have hprod : (p - uPlus p q z) * (q + uPlus p q z) = uPlus p q z ^ 2 / z := by
      unfold wMap at hwz
      have hden : (p - uPlus p q z) * (q + uPlus p q z) ≠ 0 :=
        mul_ne_zero (by linarith) (by linarith)
      have := (div_eq_iff hden).mp hwz
      field_simp [hz0.ne']; linarith
    rw [hprod, Real.div_rpow (sq_nonneg _) hz0.le,
      show (uPlus p q z ^ 2) ^ s = uPlus p q z ^ (2 * s) by
        rw [← Real.rpow_natCast (uPlus p q z) 2, ← Real.rpow_mul hu0.le]; norm_cast,
      Real.rpow_add hu0, Real.rpow_one, Real.rpow_neg hz0.le]
    field_simp [hu0.ne', (Real.rpow_pos_of_pos hz0 s).ne', (Real.rpow_pos_of_pos hu0 (2 * s)).ne']
  have hb1 := branch b a hb ha
  have hb2 : (∫ v in Ioo (vMinus b a δ) a, ((b + v) * (a - v)) ^ s / v ^ (1 + 2 * s)) =
      ∫ z in Ioi δ, z ^ (-s) * (deriv (uPlus a b) z / uPlus a b z) := by
    have h := branch a b ha hb
    refine (setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_).trans h
    ring_nf
  rw [hb1, hb2]
  have hint_dom : IntegrableOn (fun z : ℝ => z ^ (-s - 1) / (1 + z)) (Ioi δ) := by
    have hdom : IntegrableOn (fun z : ℝ => z ^ (-s - 1)) (Ioi δ) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) hδ
    have hm : Measurable (fun z : ℝ => z ^ (-s - 1) / (1 + z)) := by fun_prop
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := lt_trans hδ hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (Real.rpow_nonneg hz0.le _) (by linarith)
  have hint_br : ∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q),
      IntegrableOn (fun z : ℝ => z ^ (-s) * (deriv (uPlus p q) z / uPlus p q z)) (Ioi δ) := by
    intro p q hp hq
    have hm : Measurable (fun z : ℝ => z ^ (-s) * (deriv (uPlus p q) z / uPlus p q z)) :=
      (measurable_id.pow_const (-s)).mul ((measurable_deriv (uPlus p q)).div (measurable_uPlus p q))
    refine hint_dom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := lt_trans hδ hz
    have hd1 := deriv_uPlus_pos hp hq hz0
    have hu1 := uPlus_pos hp hq hz0
    have hd2 : 0 < deriv (vMinus p q) z := deriv_uPlus_pos hq hp hz0
    have hu2 : 0 < vMinus p q z := uPlus_pos hq hp hz0
    rw [Real.norm_of_nonneg (by positivity)]
    have hsum := vieta_log_deriv_sum hp hq hz0
    have hle : deriv (uPlus p q) z / uPlus p q z ≤ 1 / (z * (1 + z)) := by
      have : 0 ≤ deriv (vMinus p q) z / vMinus p q z := by positivity
      linarith
    calc z ^ (-s) * (deriv (uPlus p q) z / uPlus p q z)
        ≤ z ^ (-s) * (1 / (z * (1 + z))) := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hz0.le _)
      _ = z ^ (-s - 1) / (1 + z) := by
          rw [show z ^ (-s - 1) = z ^ (-s) / z by rw [Real.rpow_sub hz0, Real.rpow_one]]
          field_simp [hz0.ne', (by linarith : (1 : ℝ) + z ≠ 0)]
  rw [← integral_add (hint_br b a hb ha) (hint_br a b ha hb)]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have hz0 : 0 < z := lt_trans hδ hz
  change z ^ (-s) * (deriv (uPlus b a) z / uPlus b a z) +
    z ^ (-s) * (deriv (vMinus b a) z / vMinus b a z) = z ^ (-s - 1) / (1 + z)
  rw [← mul_add, vieta_log_deriv_sum hb ha hz0,
    show z ^ (-s - 1) = z ^ (-s) / z by rw [Real.rpow_sub hz0, Real.rpow_one]]
  field_simp [hz0.ne', (by linarith : (1 : ℝ) + z ≠ 0)]
private lemma uPlus_sub_sqrt_le {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) :
    |uPlus α β δ - Real.sqrt (δ * α * β)| ≤
      (|α - β| + (α + β) + 2 * Real.sqrt (α * β)) * δ := by
  have hab : 0 < α * β := mul_pos hα hβ
  have hsq : 0 < Real.sqrt (δ * α * β) := Real.sqrt_pos.mpr (by positivity)
  have hdiff_sqrt : 0 ≤ Real.sqrt (vietaDisc α β δ) - 2 * Real.sqrt (δ * α * β) ∧
      Real.sqrt (vietaDisc α β δ) - 2 * Real.sqrt (δ * α * β) ≤ δ * (α + β) := by
    constructor
    · rw [sub_nonneg]
      have : (2 * Real.sqrt (δ * α * β)) ^ 2 = 4 * δ * α * β := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (δ * α * β)), this]
      exact Real.sqrt_le_sqrt (by unfold vietaDisc; nlinarith [sq_nonneg (δ * (α + β))])
    · rw [sub_le_iff_le_add]
      have hr : 0 ≤ δ * (α + β) + 2 * Real.sqrt (δ * α * β) := by positivity
      rw [Real.sqrt_le_left hr]
      unfold vietaDisc
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ δ * α * β),
        mul_nonneg (by positivity : 0 ≤ δ * (α + β)) hsq.le]
  have hrewrite : uPlus α β δ - Real.sqrt (δ * α * β) =
      (δ * (α - β) + (Real.sqrt (vietaDisc α β δ) - 2 * Real.sqrt (δ * α * β)) -
        2 * δ * Real.sqrt (δ * α * β)) / (2 * (1 + δ)) := by
    unfold uPlus; field_simp [(by linarith : (1 : ℝ) + δ ≠ 0)]; ring
  rw [hrewrite, abs_div, abs_of_pos (by linarith : 0 < 2 * (1 + δ))]
  have hsqrt_le : Real.sqrt (δ * α * β) ≤ (1 + δ) * Real.sqrt (α * β) := by
    rw [show δ * α * β = δ * (α * β) by ring, Real.sqrt_mul hδ.le]
    have hsqd : Real.sqrt δ ≤ 1 + δ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    exact mul_le_mul_of_nonneg_right hsqd (Real.sqrt_nonneg _)
  have ht1 : |δ * (α - β)| = δ * |α - β| := by rw [abs_mul, abs_of_pos hδ]
  have ht2 : |Real.sqrt (vietaDisc α β δ) - 2 * Real.sqrt (δ * α * β)| ≤ δ * (α + β) := by
    rw [abs_of_nonneg hdiff_sqrt.1]; exact hdiff_sqrt.2
  have ht3 : |2 * δ * Real.sqrt (δ * α * β)| ≤ 2 * δ * ((1 + δ) * Real.sqrt (α * β)) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have htri : |δ * (α - β) + (Real.sqrt (vietaDisc α β δ) - 2 * Real.sqrt (δ * α * β)) -
      2 * δ * Real.sqrt (δ * α * β)| ≤
      δ * |α - β| + δ * (α + β) + 2 * δ * ((1 + δ) * Real.sqrt (α * β)) := by
    calc |δ * (α - β) + (Real.sqrt (vietaDisc α β δ) - 2 * Real.sqrt (δ * α * β)) -
            2 * δ * Real.sqrt (δ * α * β)|
        ≤ |δ * (α - β) + (Real.sqrt (vietaDisc α β δ) - 2 * Real.sqrt (δ * α * β))| +
            |2 * δ * Real.sqrt (δ * α * β)| := abs_sub _ _
      _ ≤ (|δ * (α - β)| + |Real.sqrt (vietaDisc α β δ) - 2 * Real.sqrt (δ * α * β)|) +
            |2 * δ * Real.sqrt (δ * α * β)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (δ * |α - β| + δ * (α + β)) + 2 * δ * ((1 + δ) * Real.sqrt (α * β)) := by
            rw [ht1]; linarith [ht2, ht3]
      _ = δ * |α - β| + δ * (α + β) + 2 * δ * ((1 + δ) * Real.sqrt (α * β)) := by ring
  rw [div_le_iff₀ (by linarith : 0 < 2 * (1 + δ))]
  have h1 : 0 ≤ δ * |α - β| := mul_nonneg hδ.le (abs_nonneg _)
  have h2 : 0 ≤ δ * (α + β) := mul_nonneg hδ.le (add_pos hα hβ).le
  have h3 : 0 ≤ δ * (1 + δ) * Real.sqrt (α * β) := by positivity
  have hcomp : δ * |α - β| + δ * (α + β) + 2 * δ * ((1 + δ) * Real.sqrt (α * β)) ≤
      (|α - β| + (α + β) + 2 * Real.sqrt (α * β)) * δ * (2 * (1 + δ)) := by
    have : (|α - β| + (α + β) + 2 * Real.sqrt (α * β)) * δ * (2 * (1 + δ)) -
        (δ * |α - β| + δ * (α + β) + 2 * δ * ((1 + δ) * Real.sqrt (α * β))) =
        (1 + 2 * δ) * (δ * |α - β| + δ * (α + β)) + 2 * (δ * (1 + δ) * Real.sqrt (α * β)) := by ring
    nlinarith
  exact htri.trans hcomp
private lemma torsion_1d_bracket_tendsto {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun δ : ℝ => (a * b) ^ s / (2 * s) *
      (uPlus b a δ ^ (-(2 * s)) + vMinus b a δ ^ (-(2 * s))) - δ ^ (-s) / s)
      (𝓝[>] 0) (𝓝 0) := by
  set C := |b - a| + (b + a) + 2 * Real.sqrt (b * a)
  have hC : 0 < C := by have : 0 < b + a := add_pos hb ha; positivity
  set M := C / Real.sqrt (a * b)
  have hab : 0 < a * b := mul_pos ha hb
  have hM : 0 < M := div_pos hC (Real.sqrt_pos.mpr hab)
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |(a * b) ^ s / (2 * s) * (uPlus b a δ ^ (-(2 * s)) + vMinus b a δ ^ (-(2 * s))) -
        δ ^ (-s) / s| ≤ (1 / s + 16 * M ^ 2 / s) * δ ^ (1 - s) := by
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (min 1 (1 / (4 * M ^ 2))) :=
      Ioo_mem_nhdsGT (lt_min one_pos (by positivity))
    filter_upwards [hev] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < 1 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδM : M * Real.sqrt δ < 1 / 2 := by
      have hlt : δ < 1 / (4 * M ^ 2) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
      have hsq : (M * Real.sqrt δ) ^ 2 < (1 / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hδ0.le]
        have := (lt_div_iff₀ (by positivity : 0 < 4 * M ^ 2)).mp hlt
        linarith
      nlinarith [mul_pos hM (Real.sqrt_pos.mpr hδ0)]
    set u := uPlus b a δ
    set v := vMinus b a δ
    have hu0 : 0 < u := uPlus_pos hb ha hδ0
    have hv0 : 0 < v := uPlus_pos ha hb hδ0
    set e := Real.sqrt (δ * a * b)
    have he0 : 0 < e := Real.sqrt_pos.mpr (by positivity)
    have he_eq : e = Real.sqrt δ * Real.sqrt (a * b) := by
      simp only [e]; rw [show δ * a * b = δ * (a * b) by ring, Real.sqrt_mul hδ0.le]
    have hCu : |u - e| ≤ C * δ := by
      simpa only [e, show δ * b * a = δ * a * b by ring] using uPlus_sub_sqrt_le hb ha hδ0
    have hCv : |v - e| ≤ C * δ := by
      have hCeq : |a - b| + (a + b) + 2 * Real.sqrt (a * b) = C := by
        simp only [C, abs_sub_comm a b, add_comm a b, mul_comm a b]
      simpa only [v, vMinus, e, hCeq] using uPlus_sub_sqrt_le ha hb hδ0
    have hCe : C * δ / e = M * Real.sqrt δ := by
      rw [he_eq]
      simp only [M]
      field_simp [(Real.sqrt_pos.mpr hδ0).ne', (Real.sqrt_pos.mpr hab).ne']
      rw [Real.sq_sqrt hδ0.le]
    have hu_lo : e / 2 < u := by
      have : |u - e| < e / 2 := by
        calc |u - e| ≤ C * δ := hCu
          _ = M * Real.sqrt δ * e := by rw [← hCe]; field_simp [he0.ne']
          _ < (1 / 2) * e := mul_lt_mul_of_pos_right hδM he0
          _ = e / 2 := by ring
      linarith [(abs_sub_lt_iff.mp this).2]
    have hv_lo : e / 2 < v := by
      have : |v - e| < e / 2 := by
        calc |v - e| ≤ C * δ := hCv
          _ = M * Real.sqrt δ * e := by rw [← hCe]; field_simp [he0.ne']
          _ < (1 / 2) * e := mul_lt_mul_of_pos_right hδM he0
          _ = e / 2 := by ring
      linarith [(abs_sub_lt_iff.mp this).2]
    have hprod : u * v = δ * a * b / (1 + δ) := by
      simpa only [u, v, show δ * b * a = δ * a * b by ring] using uPlus_mul_vMinus hb ha hδ0
    have hident : (a * b) ^ s * (u ^ (-(2 * s)) + v ^ (-(2 * s))) =
        ((1 + δ) / δ) ^ s * ((v / u) ^ s + (u / v) ^ s) := by
      have h1 : (a * b) ^ s * u ^ (-(2 * s)) = ((1 + δ) / δ) ^ s * (v / u) ^ s := by
        have hab_eq : a * b = ((1 + δ) / δ) * (u * v) := by
          rw [hprod]; field_simp [hδ0.ne', (by linarith : (1 : ℝ) + δ ≠ 0)]
        rw [hab_eq, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hu0.le hv0.le, Real.div_rpow hv0.le hu0.le]
        rw [mul_assoc, show u ^ s * v ^ s * u ^ (-(2 * s)) = v ^ s * (u ^ s * u ^ (-(2 * s))) by ring,
          ← Real.rpow_add hu0, show s + -(2 * s) = -s by ring, Real.rpow_neg hu0.le, ← div_eq_mul_inv]
      have h2 : (a * b) ^ s * v ^ (-(2 * s)) = ((1 + δ) / δ) ^ s * (u / v) ^ s := by
        have hab_eq : a * b = ((1 + δ) / δ) * (v * u) := by
          rw [mul_comm v u, hprod]; field_simp [hδ0.ne', (by linarith : (1 : ℝ) + δ ≠ 0)]
        rw [hab_eq, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hv0.le hu0.le, Real.div_rpow hu0.le hv0.le]
        rw [mul_assoc, show v ^ s * u ^ s * v ^ (-(2 * s)) = u ^ s * (v ^ s * v ^ (-(2 * s))) by ring,
          ← Real.rpow_add hv0, show s + -(2 * s) = -s by ring, Real.rpow_neg hv0.le, ← div_eq_mul_inv]
      rw [mul_add, h1, h2, ← mul_add]
    set r := max (v / u) (u / v)
    have hr1 : 1 ≤ r := by
      rcases le_total u v with h | h
      · exact le_trans ((one_le_div hu0).mpr h) (le_max_left _ _)
      · exact le_trans ((one_le_div hv0).mpr h) (le_max_right _ _)
    have hr_pair : (v / u) ^ s + (u / v) ^ s = r ^ s + r ^ (-s) := by
      rcases le_total (u / v) (v / u) with h | h
      · have hr : r = v / u := max_eq_left h
        rw [hr, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      · have hr : r = u / v := max_eq_right h
        rw [hr, add_comm, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have hsq_r : r ^ s + r ^ (-s) - 2 = (r ^ (s / 2) - r ^ (-(s / 2))) ^ 2 := by
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have h1 : (r ^ (s / 2)) ^ 2 = r ^ s := by
        rw [← Real.rpow_natCast (r ^ (s / 2)) 2, ← Real.rpow_mul hr0.le]; ring_nf
      have h2 : (r ^ (-(s / 2))) ^ 2 = r ^ (-s) := by
        rw [← Real.rpow_natCast (r ^ (-(s / 2))) 2, ← Real.rpow_mul hr0.le]; ring_nf
      have h3 : r ^ (s / 2) * r ^ (-(s / 2)) = 1 := by
        rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
      linarith [h1, h2, h3, show (r ^ (s / 2) - r ^ (-(s / 2))) ^ 2 =
        (r ^ (s / 2)) ^ 2 - 2 * (r ^ (s / 2) * r ^ (-(s / 2))) + (r ^ (-(s / 2))) ^ 2 by ring]
    have hr_sub : r - 1 ≤ 4 * M * Real.sqrt δ := by
      have hdiff_uv : |v - u| ≤ 2 * C * δ := by
        calc |v - u| = |(v - e) - (u - e)| := by ring_nf
          _ ≤ |v - e| + |u - e| := abs_sub _ _
          _ ≤ C * δ + C * δ := add_le_add hCv hCu
          _ = 2 * C * δ := by ring
      have h1 : v / u - 1 ≤ 4 * M * Real.sqrt δ := by
        rw [div_sub_one hu0.ne']
        calc (v - u) / u ≤ |v - u| / (e / 2) :=
              div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity) hu_lo.le
          _ ≤ (2 * C * δ) / (e / 2) := div_le_div_of_nonneg_right hdiff_uv (by positivity)
          _ = 4 * (C * δ / e) := by ring
          _ = 4 * M * Real.sqrt δ := by rw [hCe]; ring
      have h2 : u / v - 1 ≤ 4 * M * Real.sqrt δ := by
        rw [div_sub_one hv0.ne']
        calc (u - v) / v ≤ |v - u| / (e / 2) :=
              div_le_div₀ (abs_nonneg _) (by rw [abs_sub_comm]; exact le_abs_self _) (by positivity) hv_lo.le
          _ ≤ (2 * C * δ) / (e / 2) := div_le_div_of_nonneg_right hdiff_uv (by positivity)
          _ = 4 * (C * δ / e) := by ring
          _ = 4 * M * Real.sqrt δ := by rw [hCe]; ring
      rcases le_total (u / v) (v / u) with h | h
      · rw [show r = v / u from max_eq_left h]; exact h1
      · rw [show r = u / v from max_eq_right h]; exact h2
    have hdiff_rs : 0 ≤ r ^ (s / 2) - r ^ (-(s / 2)) ∧ r ^ (s / 2) - r ^ (-(s / 2)) ≤ r - 1 := by
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have ha2 : 1 ≤ r ^ (s / 2) := Real.one_le_rpow hr1 (by linarith)
      have ha3 : r ^ (-(s / 2)) ≤ 1 := by
        rw [Real.rpow_neg hr0.le]; exact inv_le_one_of_one_le₀ ha2
      have hhalf1 : r ^ (s / 2) ≤ Real.sqrt r := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      have hhalf2 : (Real.sqrt r)⁻¹ ≤ r ^ (-(s / 2)) := by
        rw [Real.rpow_neg hr0.le]; exact inv_anti₀ (by positivity) hhalf1
      have hkey : Real.sqrt r - (Real.sqrt r)⁻¹ ≤ r - 1 := by
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
        have hsr1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr1
        have : Real.sqrt r - (Real.sqrt r)⁻¹ = (r - 1) / Real.sqrt r := by
          field_simp [(Real.sqrt_pos.mpr hr0).ne']; linarith
        rw [this]
        exact div_le_self (by linarith) hsr1
      exact ⟨by linarith, by linarith⟩
    have hq_err : 0 ≤ (v / u) ^ s + (u / v) ^ s - 2 ∧
        (v / u) ^ s + (u / v) ^ s - 2 ≤ 16 * M ^ 2 * δ := by
      rw [hr_pair, hsq_r]
      refine ⟨sq_nonneg _, ?_⟩
      calc (r ^ (s / 2) - r ^ (-(s / 2))) ^ 2 ≤ (r - 1) ^ 2 :=
            pow_le_pow_left₀ hdiff_rs.1 hdiff_rs.2 2
        _ ≤ (4 * M * Real.sqrt δ) ^ 2 := pow_le_pow_left₀ (by linarith) hr_sub 2
        _ = 16 * M ^ 2 * δ := by rw [mul_pow, mul_pow, Real.sq_sqrt hδ0.le]; ring
    have h1ds : 1 ≤ (1 + δ) ^ s ∧ (1 + δ) ^ s ≤ 1 + δ := by
      refine ⟨Real.one_le_rpow (by linarith) hs0.le, ?_⟩
      calc (1 + δ) ^ s ≤ (1 + δ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs1.le
        _ = 1 + δ := Real.rpow_one _
    have h1ds2 : (1 + δ) ^ s ≤ 2 := by linarith
    have hrewrite2 : (a * b) ^ s / (2 * s) * (u ^ (-(2 * s)) + v ^ (-(2 * s))) - δ ^ (-s) / s =
        δ ^ (-s) / (2 * s) * (2 * ((1 + δ) ^ s - 1) +
          (1 + δ) ^ s * ((v / u) ^ s + (u / v) ^ s - 2)) := by
      have hmul : (a * b) ^ s / (2 * s) * (u ^ (-(2 * s)) + v ^ (-(2 * s))) =
          ((1 + δ) / δ) ^ s * ((v / u) ^ s + (u / v) ^ s) / (2 * s) := by
        rw [div_mul_eq_mul_div, hident]
      rw [hmul, Real.div_rpow (by linarith) hδ0.le, Real.rpow_neg hδ0.le]
      field_simp [hs0.ne', (Real.rpow_pos_of_pos hδ0 s).ne']
      ring
    rw [hrewrite2, abs_of_nonneg (by
      apply mul_nonneg (by positivity)
      exact add_nonneg (by linarith) (mul_nonneg (by positivity) hq_err.1))]
    have hpow_eq : δ ^ (-s) * δ = δ ^ (1 - s) := by
      rw [show (1 : ℝ) - s = -s + 1 by ring, Real.rpow_add hδ0, Real.rpow_one]
    have hterm_le : 2 * ((1 + δ) ^ s - 1) + (1 + δ) ^ s * ((v / u) ^ s + (u / v) ^ s - 2) ≤
        2 * δ + 2 * (16 * M ^ 2 * δ) := by
      have h1 : 2 * ((1 + δ) ^ s - 1) ≤ 2 * δ := by linarith
      have h2 : (1 + δ) ^ s * ((v / u) ^ s + (u / v) ^ s - 2) ≤ 2 * (16 * M ^ 2 * δ) :=
        mul_le_mul h1ds2 hq_err.2 hq_err.1 zero_le_two
      linarith
    calc δ ^ (-s) / (2 * s) * (2 * ((1 + δ) ^ s - 1) +
            (1 + δ) ^ s * ((v / u) ^ s + (u / v) ^ s - 2))
        ≤ δ ^ (-s) / (2 * s) * (2 * δ + 2 * (16 * M ^ 2 * δ)) :=
          mul_le_mul_of_nonneg_left hterm_le (by positivity)
      _ = (1 / s + 16 * M ^ 2 / s) * (δ ^ (-s) * δ) := by field_simp [hs0.ne']
      _ = (1 / s + 16 * M ^ 2 / s) * δ ^ (1 - s) := by rw [hpow_eq]
  refine squeeze_zero_norm' hbound ?_
  have hpow0 : Tendsto (fun δ : ℝ => δ ^ (1 - s)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (1 - s) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  simpa using hpow0.const_mul (1 / s + 16 * M ^ 2 / s)
private lemma torsion_1d_integrable {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ =>
      (2 * (a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s -
        (max ((b + t) * (a - t)) 0) ^ s) / t ^ (1 + 2 * s)) (Ioi 0) := by
  have hm_all : Measurable (fun t : ℝ =>
      (2 * (a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s -
        (max ((b + t) * (a - t)) 0) ^ s) / t ^ (1 + 2 * s)) := by fun_prop
  set m := min a b / 2
  have hm0 : 0 < m := by positivity
  have hsmall : IntegrableOn (fun t : ℝ =>
      (2 * (a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s -
        (max ((b + t) * (a - t)) 0) ^ s) / t ^ (1 + 2 * s)) (Ioc 0 m) := by
    let Q : ℝ → ℝ := fun t => (b - t) * (a + t)
    let Q' : ℝ → ℝ := fun t => b - a - 2 * t
    let g : ℝ → ℝ := fun t => (Q t) ^ s
    let g' : ℝ → ℝ := fun t => s * (Q t) ^ (s - 1) * Q' t
    let g'' : ℝ → ℝ := fun t => s * (s - 1) * (Q t) ^ (s - 2) * (Q' t) ^ 2 + s * (Q t) ^ (s - 1) * (-2)
    have hQ_pos : ∀ t ∈ Icc (-m) m, 0 < Q t := fun t ht =>
      mul_pos (by simp only [m] at ht; linarith [ht.2, min_le_right a b])
        (by simp only [m] at ht; linarith [ht.1, min_le_left a b])
    have hQ_d : ∀ t, HasDerivAt Q (Q' t) t := fun t => by
      have h1 := ((hasDerivAt_id t).const_sub b).mul ((hasDerivAt_id t).const_add a)
      exact h1.congr_deriv (by simp only [Q', id_eq]; ring)
    have hQ'_d : ∀ t, HasDerivAt Q' (-2) t := fun t => by
      have h1 := ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (b - a)
      exact h1.congr_deriv (by ring)
    have hg_d : ∀ t ∈ Icc (-m) m, HasDerivAt g (g' t) t := fun t ht =>
      (Real.hasDerivAt_rpow_const (Or.inl (hQ_pos t ht).ne') (p := s)).comp t (hQ_d t)
    have hg'_d : ∀ t ∈ Icc (-m) m, HasDerivAt g' (g'' t) t := fun t ht => by
      have h1 := ((Real.hasDerivAt_rpow_const (Or.inl (hQ_pos t ht).ne') (p := s - 1)).comp t (hQ_d t)).const_mul s
      exact (h1.mul (hQ'_d t)).congr_deriv (by simp only [g'', Function.comp_apply]; ring)
    have hg''_cont : ContinuousOn g'' (Icc (-m) m) := by
      unfold g'' Q Q'
      refine ContinuousOn.add ?_ ?_
      · exact ((continuousOn_const.mul
          (((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.add continuousOn_id)).rpow_const
            fun t ht => Or.inl (hQ_pos t ht).ne')).mul
          ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2))
      · exact (continuousOn_const.mul
          (((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.add continuousOn_id)).rpow_const
            fun t ht => Or.inl (hQ_pos t ht).ne')).mul continuousOn_const
    obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg''_cont
    set B := max B0 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hdom : IntegrableOn (fun t : ℝ => B * t ^ (1 - 2 * s)) (Ioc 0 m) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * s)).1).const_mul B
    refine hdom.mono' hm_all.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have htm : t ≤ m := ht.2
    have hp1 : 0 < (b - t) * (a + t) := hQ_pos t ⟨by linarith, htm⟩
    have hp2 : 0 < (b + t) * (a - t) := by
      have := hQ_pos (-t) ⟨by linarith, by linarith⟩
      simpa only [Q, sub_neg_eq_add, ← sub_eq_add_neg] using this
    let φ : ℝ → ℝ := fun τ => g τ + g (-τ) - 2 * g 0
    let ψ : ℝ → ℝ := fun τ => g' τ - g' (-τ)
    have hψ_bd : ∀ τ ∈ Icc 0 t, ‖ψ τ‖ ≤ 2 * B * τ := fun τ hτ => by
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (s := Icc 0 τ) (C := 2 * B)
        (fun x hx => by
          have hx1 : x ∈ Icc (-m) m := ⟨by linarith [hx.1], by linarith [hx.2, hτ.2]⟩
          have hx2 : -x ∈ Icc (-m) m := ⟨by linarith [hx.2, hτ.2], by linarith [hx.1]⟩
          have hd2 : HasDerivAt (fun y => g' (-y)) (-g'' (-x)) x :=
            ((hg'_d (-x) hx2).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
          exact ((hg'_d x hx1).sub hd2).hasDerivWithinAt)
        (fun x hx => by
          have hx1 : x ∈ Icc (-m) m := ⟨by linarith [hx.1], by linarith [hx.2, hτ.2]⟩
          have hx2 : -x ∈ Icc (-m) m := ⟨by linarith [hx.2, hτ.2], by linarith [hx.1]⟩
          rw [sub_neg_eq_add]
          calc ‖g'' x + g'' (-x)‖ ≤ ‖g'' x‖ + ‖g'' (-x)‖ := norm_add_le _ _
            _ ≤ B + B := add_le_add (le_trans (hB0 x hx1) (le_max_left _ _))
                (le_trans (hB0 (-x) hx2) (le_max_left _ _))
            _ = 2 * B := by ring)
        (convex_Icc 0 τ) (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
      simpa [hψ0, Real.norm_of_nonneg hτ.1] using hmvt
    have hφ_bd : |φ t| ≤ B * t ^ 2 := by
      have hψ_cont : ContinuousOn ψ (Icc 0 t) := fun τ hτ => by
        have h1 := (hg'_d τ ⟨by linarith [hτ.1], le_trans hτ.2 htm⟩).continuousAt
        have h2 := (hg'_d (-τ) ⟨by linarith [hτ.2, htm], by linarith [hτ.1]⟩).continuousAt.comp continuousAt_neg
        exact (h1.sub h2).continuousWithinAt
      have hftc : φ t - φ 0 = ∫ τ in (0 : ℝ)..t, ψ τ := by
        symm
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => ?_) ?_
        · rw [Set.uIcc_of_le ht0.le] at hτ
          have h1 := hg_d τ ⟨by linarith [hτ.1], le_trans hτ.2 htm⟩
          have h2 : HasDerivAt (fun y => g (-y)) (-g' (-τ)) τ :=
            ((hg_d (-τ) ⟨by linarith [hτ.2, htm], by linarith [hτ.1]⟩).comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)
          exact ((h1.add h2).sub_const (2 * g 0)).congr_deriv (by simp only [ψ]; ring)
        · exact hψ_cont.intervalIntegrable_of_Icc ht0.le
      have hφ0 : φ 0 = 0 := by simp [φ]; ring
      have hlin_int : IntervalIntegrable (fun τ : ℝ => 2 * B * τ) volume 0 t :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 t
      rw [← Real.norm_eq_abs]
      calc ‖φ t‖ = ‖φ t - φ 0‖ := by rw [hφ0, sub_zero]
        _ = ‖∫ τ in (0 : ℝ)..t, ψ τ‖ := by rw [hftc]
        _ ≤ ∫ τ in (0 : ℝ)..t, ‖ψ τ‖ := intervalIntegral.norm_integral_le_integral_norm ht0.le
        _ ≤ ∫ τ in (0 : ℝ)..t, (2 * B * τ) :=
            intervalIntegral.integral_mono_on ht0.le (hψ_cont.norm.intervalIntegrable_of_Icc ht0.le)
              hlin_int (fun τ hτ => hψ_bd τ hτ)
        _ = B * t ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have heq_val : 2 * (a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s -
        (max ((b + t) * (a - t)) 0) ^ s = -φ t := by
      have hg0 : g 0 = (a * b) ^ s := by simp [g, Q, mul_comm b a]
      have hgt1 : (max ((b - t) * (a + t)) 0) ^ s = g t := by simp [g, Q, max_eq_left hp1.le]
      have hgt2 : (max ((b + t) * (a - t)) 0) ^ s = g (-t) := by
        simp only [g, Q, max_eq_left hp2.le, sub_neg_eq_add, ← sub_eq_add_neg]
      rw [hgt1, hgt2]; simp only [φ, hg0]; ring
    rw [heq_val, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    calc |φ t| / t ^ (1 + 2 * s) ≤ (B * t ^ 2) / t ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right hφ_bd (Real.rpow_nonneg ht0.le _)
      _ = B * t ^ (1 - 2 * s) := by
          rw [mul_div_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
          congr 2; norm_cast; ring
  have hlarge : IntegrableOn (fun t : ℝ =>
      (2 * (a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s -
        (max ((b + t) * (a - t)) 0) ^ s) / t ^ (1 + 2 * s)) (Ioi m) := by
    set K : ℝ := 2 * (a * b) ^ s + 2 * ((a + b) ^ 2) ^ s
    have hdom : IntegrableOn (fun t : ℝ => K * t ^ (-(1 + 2 * s))) (Ioi m) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) hm0).const_mul K
    refine hdom.mono' hm_all.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hm0 ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      Real.rpow_neg ht0.le, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
    have hbnd : ∀ x y : ℝ, x > 0 → y > 0 → x + y = a + b →
        (max ((x - t) * (y + t)) 0) ^ s ≤ ((a + b) ^ 2) ^ s := fun x y hx hy hxy => by
      refine Real.rpow_le_rpow (le_max_right _ _) (max_le ?_ (sq_nonneg _)) hs0.le
      by_cases hxt : x - t ≤ 0
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hxt (by linarith)) (sq_nonneg _)
      · push Not at hxt; nlinarith [sq_nonneg ((x - t) - (y + t))]
    have h1 := hbnd b a hb ha (add_comm b a)
    have h2 : (max ((b + t) * (a - t)) 0) ^ s ≤ ((a + b) ^ 2) ^ s := by
      rw [mul_comm (b + t) (a - t)]; exact hbnd a b ha hb rfl
    have h01 : 0 ≤ (max ((b - t) * (a + t)) 0) ^ s := Real.rpow_nonneg (le_max_right _ _) _
    have h02 : 0 ≤ (max ((b + t) * (a - t)) 0) ^ s := Real.rpow_nonneg (le_max_right _ _) _
    have h00 : 0 ≤ (a * b) ^ s := Real.rpow_nonneg (mul_pos ha hb).le _
    rw [abs_le]; constructor <;> linarith
  rw [← Ioc_union_Ioi_eq_Ioi hm0.le]
  exact hsmall.union hlarge
private lemma torsion_1d_G_eq {a b δ s : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ t in Ioi (uPlus b a δ), ((a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s) / t ^ (1 + 2 * s)) +
      (∫ v in Ioi (vMinus b a δ), ((a * b) ^ s - (max ((b + v) * (a - v)) 0) ^ s) / v ^ (1 + 2 * s)) =
      (∫ z in Ioi δ, z ^ (-s) / (1 + z)) +
        ((a * b) ^ s / (2 * s) * (uPlus b a δ ^ (-(2 * s)) + vMinus b a δ ^ (-(2 * s))) -
          δ ^ (-s) / s) := by
  have hu0 := uPlus_pos hb ha hδ
  have hub := uPlus_lt hb ha hδ
  have hv0 : 0 < vMinus b a δ := uPlus_pos ha hb hδ
  have hva : vMinus b a δ < a := uPlus_lt ha hb hδ
  have hint_c : ∀ c > 0, IntegrableOn (fun t : ℝ => (a * b) ^ s / t ^ (1 + 2 * s)) (Ioi c) := fun c hc => by
    have h : IntegrableOn (fun t : ℝ => (a * b) ^ s * t ^ (-(1 + 2 * s))) (Ioi c) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) hc).const_mul ((a * b) ^ s)
    exact IntegrableOn.congr_fun h (fun t ht => by
      rw [Real.rpow_neg (lt_trans hc ht).le, div_eq_mul_inv]) measurableSet_Ioi
  have hint_tail : ∀ (p q c : ℝ), 0 < p → 0 < q → 0 < c →
      IntegrableOn (fun t : ℝ => (max ((p - t) * (q + t)) 0) ^ s / t ^ (1 + 2 * s)) (Ioi c) := by
    intro p q c hp hq hc
    have hm : Measurable (fun t : ℝ => (max ((p - t) * (q + t)) 0) ^ s / t ^ (1 + 2 * s)) := by fun_prop
    have hdom : IntegrableOn (fun t : ℝ => ((p + q) ^ 2) ^ s * t ^ (-(1 + 2 * s))) (Ioi c) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) hc).const_mul _
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hc ht
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg ht0.le, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right (Real.rpow_le_rpow (le_max_right _ _) (max_le ?_ (sq_nonneg _)) hs0.le)
      (Real.rpow_nonneg ht0.le _)
    by_cases hpt : p - t ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hpt (by linarith)) (sq_nonneg _)
    · push Not at hpt; nlinarith [sq_nonneg ((p - t) - (q + t))]
  have hsplit_gen : ∀ (p q c : ℝ) (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hcp : c < p),
      ∫ t in Ioi c, ((a * b) ^ s - (max ((p - t) * (q + t)) 0) ^ s) / t ^ (1 + 2 * s) =
        (a * b) ^ s * (c ^ (-(2 * s)) / (2 * s)) -
          ∫ t in Ioo c p, ((p - t) * (q + t)) ^ s / t ^ (1 + 2 * s) := by
    intro p q c hp hq hc hcp
    simp_rw [sub_div]
    have hht := hint_tail p q c hp hq hc
    rw [integral_sub (hint_c c hc) hht]
    have hconst_int : ∫ t in Ioi c, (a * b) ^ s / t ^ (1 + 2 * s) = (a * b) ^ s * (c ^ (-(2 * s)) / (2 * s)) := by
      rw [show (∫ t in Ioi c, (a * b) ^ s / t ^ (1 + 2 * s)) =
          (a * b) ^ s * ∫ t in Ioi c, t ^ (-(1 + 2 * s)) by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
          rw [Real.rpow_neg (lt_trans hc ht).le, div_eq_mul_inv],
        integral_Ioi_rpow_neg_sub_one hc hs0]
    have hcut : ∫ t in Ioi c, (max ((p - t) * (q + t)) 0) ^ s / t ^ (1 + 2 * s) =
        ∫ t in Ioo c p, ((p - t) * (q + t)) ^ s / t ^ (1 + 2 * s) := by
      rw [← Ioo_union_Ici_eq_Ioi hcp,
        setIntegral_union (show Disjoint (Ioo c p) (Ici p) from
          Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1.2 h2) measurableSet_Ici
          (hht.mono_set Ioo_subset_Ioi_self) (hht.mono_set (Ici_subset_Ioi.mpr hcp))]
      have hzero : ∫ t in Ici p, (max ((p - t) * (q + t)) 0) ^ s / t ^ (1 + 2 * s) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        have hnp : (p - t) * (q + t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [mem_Ici.mp ht])
          (by linarith [mem_Ici.mp ht])
        rw [max_eq_right hnp, Real.zero_rpow hs0.ne', zero_div]
      rw [hzero, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [max_eq_left (mul_nonneg (by linarith [ht.2]) (by linarith [ht.1]))]
    rw [hconst_int, hcut]
  have hs1' := hsplit_gen b a (uPlus b a δ) hb ha hu0 hub
  have hs2' : ∫ v in Ioi (vMinus b a δ), ((a * b) ^ s - (max ((b + v) * (a - v)) 0) ^ s) / v ^ (1 + 2 * s) =
      (a * b) ^ s * (vMinus b a δ ^ (-(2 * s)) / (2 * s)) -
        ∫ v in Ioo (vMinus b a δ) a, ((b + v) * (a - v)) ^ s / v ^ (1 + 2 * s) := by
    have h := hsplit_gen a b (vMinus b a δ) ha hb hv0 hva
    have hl : ∫ v in Ioi (vMinus b a δ), ((a * b) ^ s - (max ((b + v) * (a - v)) 0) ^ s) / v ^ (1 + 2 * s) =
        ∫ v in Ioi (vMinus b a δ), ((a * b) ^ s - (max ((a - v) * (b + v)) 0) ^ s) / v ^ (1 + 2 * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun v _ => by rw [mul_comm (b + v) (a - v)]
    have hr : ∫ v in Ioo (vMinus b a δ) a, ((b + v) * (a - v)) ^ s / v ^ (1 + 2 * s) =
        ∫ v in Ioo (vMinus b a δ) a, ((a - v) * (b + v)) ^ s / v ^ (1 + 2 * s) :=
      setIntegral_congr_fun measurableSet_Ioo fun v _ => by rw [mul_comm (b + v) (a - v)]
    rw [hl, hr]; exact h
  have htail := torsion_1d_vieta_tail ha hb hδ hs0 hs1
  have hsub_z : δ ^ (-s) / s - ∫ z in Ioi δ, z ^ (-s - 1) / (1 + z) =
      ∫ z in Ioi δ, z ^ (-s) / (1 + z) := by
    rw [← integral_Ioi_z_neg_s_sub_one hδ hs0]
    have hi1 : IntegrableOn (fun z : ℝ => z ^ (-s - 1)) (Ioi δ) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) hδ
    have hi2 : IntegrableOn (fun z : ℝ => z ^ (-s - 1) / (1 + z)) (Ioi δ) := by
      have hm : Measurable (fun z : ℝ => z ^ (-s - 1) / (1 + z)) := by fun_prop
      refine hi1.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz0 : 0 < z := lt_trans hδ hz
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self (Real.rpow_nonneg hz0.le _) (by linarith)
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz0 : 0 < z := lt_trans hδ hz
    have h1z : (1 : ℝ) + z ≠ 0 := by linarith
    rw [show z ^ (-s - 1) = z ^ (-s) / z by rw [Real.rpow_sub hz0, Real.rpow_one]]
    field_simp [hz0.ne', h1z]; ring
  rw [hs1', hs2']
  have hring : (a * b) ^ s * (uPlus b a δ ^ (-(2 * s)) / (2 * s)) +
      (a * b) ^ s * (vMinus b a δ ^ (-(2 * s)) / (2 * s)) =
      (a * b) ^ s / (2 * s) * (uPlus b a δ ^ (-(2 * s)) + vMinus b a δ ^ (-(2 * s))) := by ring
  linarith [htail, hsub_z, hring]
private lemma torsion_1d_shell_diff_tendsto {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun δ : ℝ =>
      ((∫ t in Ioi (uPlus b a δ), ((a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s) / t ^ (1 + 2 * s)) +
        (∫ v in Ioi (vMinus b a δ), ((a * b) ^ s - (max ((b + v) * (a - v)) 0) ^ s) / v ^ (1 + 2 * s))) -
      (∫ t in Ioi (Real.sqrt (δ * a * b)),
        (2 * (a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s -
          (max ((b + t) * (a - t)) 0) ^ s) / t ^ (1 + 2 * s)))
      (𝓝[>] 0) (𝓝 0) := by
  let f1 : ℝ → ℝ := fun t => ((a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s) / t ^ (1 + 2 * s)
  let f2 : ℝ → ℝ := fun v => ((a * b) ^ s - (max ((b + v) * (a - v)) 0) ^ s) / v ^ (1 + 2 * s)
  let eps : ℝ → ℝ := fun δ => Real.sqrt (δ * a * b)
  set C := |b - a| + (b + a) + 2 * Real.sqrt (b * a)
  have hC : 0 < C := by have : 0 < b + a := add_pos hb ha; positivity
  set m := min a b / 2
  have hm0 : 0 < m := by positivity
  let g : ℝ → ℝ := fun t => ((b - t) * (a + t)) ^ s
  let g' : ℝ → ℝ := fun t => s * ((b - t) * (a + t)) ^ (s - 1) * (b - a - 2 * t)
  have hQ_pos : ∀ t ∈ Icc (-m) m, 0 < (b - t) * (a + t) := fun t ht =>
    mul_pos (by simp only [m] at ht; linarith [ht.2, min_le_right a b])
      (by simp only [m] at ht; linarith [ht.1, min_le_left a b])
  have hg'_cont : ContinuousOn g' (Icc (-m) m) := by
    unfold g'
    exact (continuousOn_const.mul
      (((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.add continuousOn_id)).rpow_const
        fun t ht => Or.inl (hQ_pos t ht).ne')).mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
  obtain ⟨L0, hL0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  set L := max L0 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlip : ∀ t ∈ Icc (-m) m, |g t - (a * b) ^ s| ≤ L * |t| := fun t ht => by
    have h0 : g 0 = (a * b) ^ s := by simp [g, mul_comm b a]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Icc (-m) m) (C := L)
      (fun x hx => by
        have hQ : HasDerivAt (fun y : ℝ => (b - y) * (a + y)) (b - a - 2 * x) x :=
          (((hasDerivAt_id x).const_sub b).mul ((hasDerivAt_id x).const_add a)).congr_deriv
            (by simp only [id_eq]; ring)
        exact ((Real.hasDerivAt_rpow_const (Or.inl (hQ_pos x hx).ne') (p := s)).comp x hQ).hasDerivWithinAt)
      (fun x hx => le_trans (hL0 x hx) (le_max_left _ _))
      (convex_Icc (-m) m) ⟨by linarith, hm0.le⟩ ht
    simpa [h0, Real.norm_eq_abs] using hmvt
  have hfi_int : ∀ (p q c : ℝ), 0 < p → 0 < q → 0 < c →
      IntegrableOn (fun t : ℝ => ((a * b) ^ s - (max ((p - t) * (q + t)) 0) ^ s) / t ^ (1 + 2 * s)) (Ioi c) := by
    intro p q c hp hq hc
    have hm : Measurable (fun t : ℝ => ((a * b) ^ s - (max ((p - t) * (q + t)) 0) ^ s) / t ^ (1 + 2 * s)) := by
      fun_prop
    have hdom : IntegrableOn (fun t : ℝ => ((a * b) ^ s + ((p + q) ^ 2) ^ s) * t ^ (-(1 + 2 * s))) (Ioi c) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) hc).const_mul _
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hc ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      Real.rpow_neg ht0.le, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
    have hm2 : (max ((p - t) * (q + t)) 0) ^ s ≤ ((p + q) ^ 2) ^ s := by
      refine Real.rpow_le_rpow (le_max_right _ _) (max_le ?_ (sq_nonneg _)) hs0.le
      by_cases hpt : p - t ≤ 0
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hpt (by linarith)) (sq_nonneg _)
      · push Not at hpt; nlinarith [sq_nonneg ((p - t) - (q + t))]
    calc |(a * b) ^ s - (max ((p - t) * (q + t)) 0) ^ s|
        ≤ |(a * b) ^ s| + |(max ((p - t) * (q + t)) 0) ^ s| := abs_sub _ _
      _ ≤ (a * b) ^ s + ((p + q) ^ 2) ^ s := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
          linarith
  set K := 2 * L * C * (a * b) ^ (-s) * 2 ^ (2 * s)
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      |((∫ t in Ioi (uPlus b a δ), f1 t) + (∫ v in Ioi (vMinus b a δ), f2 v)) -
        (∫ t in Ioi (eps δ), (2 * (a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s -
          (max ((b + t) * (a - t)) 0) ^ s) / t ^ (1 + 2 * s))| ≤ K * δ ^ (1 - s) := by
    have hsmall_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ eps δ < m / 2 ∧ C * δ < eps δ / 2 := by
      have heps0 : Tendsto eps (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt eps 0 := by unfold eps; fun_prop
        simpa [eps] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), eps δ < m / 2 := heps0.eventually (Iio_mem_nhds (by positivity))
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ < eps δ / 2 := by
        have hlim : Tendsto (fun δ : ℝ => C * Real.sqrt δ) (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
            simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          simpa using h0.const_mul C
        filter_upwards [self_mem_nhdsWithin,
          hlim.eventually (Iio_mem_nhds (by positivity : 0 < Real.sqrt (a * b) / 2))] with δ hδ hlt
        have hδ0 : 0 < δ := hδ
        have hsq : eps δ = Real.sqrt δ * Real.sqrt (a * b) := by
          simp only [eps]; rw [show δ * a * b = δ * (a * b) by ring, Real.sqrt_mul hδ0.le]
        rw [hsq]
        have hd : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
        calc C * δ = C * (Real.sqrt δ * Real.sqrt δ) := by rw [hd]
          _ = (C * Real.sqrt δ) * Real.sqrt δ := by ring
          _ < (Real.sqrt (a * b) / 2) * Real.sqrt δ := mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.mpr hδ0)
          _ = Real.sqrt δ * Real.sqrt (a * b) / 2 := by ring
      filter_upwards [self_mem_nhdsWithin, h1, h2] with δ hδ h1' h2'
      exact ⟨hδ, h1', h2'⟩
    filter_upwards [hsmall_δ] with δ ⟨hδ, he_m, hCe⟩
    have he0 : 0 < eps δ := Real.sqrt_pos.mpr (by positivity)
    have hu0 := uPlus_pos hb ha hδ
    have hv0 : 0 < vMinus b a δ := uPlus_pos ha hb hδ
    have hCu : |uPlus b a δ - eps δ| ≤ C * δ := by
      simpa only [eps, show δ * b * a = δ * a * b by ring] using uPlus_sub_sqrt_le hb ha hδ
    have hCv : |vMinus b a δ - eps δ| ≤ C * δ := by
      have hCeq : |a - b| + (a + b) + 2 * Real.sqrt (a * b) = C := by
        simp only [C, abs_sub_comm a b, add_comm a b, mul_comm a b]
      simpa only [vMinus, eps, hCeq] using uPlus_sub_sqrt_le ha hb hδ
    have shell : ∀ (fi : ℝ → ℝ) (c : ℝ),
        IntegrableOn fi (Ioi (min c (eps δ))) →
        |c - eps δ| ≤ C * δ →
        (∀ t ∈ Icc (eps δ / 2) m, |fi t| ≤ L * t ^ (-(2 * s))) →
        |(∫ t in Ioi c, fi t) - (∫ t in Ioi (eps δ), fi t)| ≤
          L * C * (a * b) ^ (-s) * 2 ^ (2 * s) * δ ^ (1 - s) := by
      intro fi c hfi hce hbd
      have hc_lo : eps δ / 2 ≤ c := by linarith [(abs_sub_le_iff.mp hce).2]
      have hc_hi : c ≤ m := by linarith [(abs_sub_le_iff.mp hce).1]
      have hdiff_int : |(∫ t in Ioi c, fi t) - (∫ t in Ioi (eps δ), fi t)| ≤
          ∫ t in Ioo (min c (eps δ)) (max c (eps δ)), |fi t| := by
        rcases le_total c (eps δ) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          rw [← Ioc_union_Ioi_eq_Ioi hle,
            setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hfi.mono_set (by rw [min_eq_left hle]; exact Ioc_subset_Ioi_self))
              (hfi.mono_set (by rw [min_eq_left hle]; exact Ioi_subset_Ioi hle)),
            add_sub_cancel_right, integral_Ioc_eq_integral_Ioo]
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fi
        · rw [min_eq_right hle, max_eq_left hle]
          rw [← Ioc_union_Ioi_eq_Ioi hle,
            setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hfi.mono_set (by rw [min_eq_right hle]; exact Ioc_subset_Ioi_self))
              (hfi.mono_set (by rw [min_eq_right hle]; exact Ioi_subset_Ioi hle)),
            sub_add_cancel_right, abs_neg, integral_Ioc_eq_integral_Ioo]
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fi
      have hlen : max c (eps δ) - min c (eps δ) = |c - eps δ| := by
        rcases le_total c (eps δ) with h | h
        · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      have hstep : ∫ t in Ioo (min c (eps δ)) (max c (eps δ)), |fi t| ≤
          (max c (eps δ) - min c (eps δ)) * (L * (eps δ / 2) ^ (-(2 * s))) := by
        have hhi_le : max c (eps δ) ≤ m := max_le hc_hi (by linarith)
        have hlo_ge : eps δ / 2 ≤ min c (eps δ) := le_min hc_lo (by linarith)
        have hmono := setIntegral_mono_on (hfi.mono_set Ioo_subset_Ioi_self).abs
          (integrableOn_const (C := L * (eps δ / 2) ^ (-(2 * s))) (hs := measure_Ioo_lt_top.ne))
          measurableSet_Ioo fun t ht => by
          have ht_lo : eps δ / 2 ≤ t := le_trans hlo_ge ht.1.le
          have ht_hi : t ≤ m := le_trans ht.2.le hhi_le
          calc |fi t| ≤ L * t ^ (-(2 * s)) := hbd t ⟨ht_lo, ht_hi⟩
            _ ≤ L * (eps δ / 2) ^ (-(2 * s)) := by
                refine mul_le_mul_of_nonneg_left ?_ hL.le
                rw [Real.rpow_neg (by linarith), Real.rpow_neg (by positivity)]
                exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) ht_lo (by linarith))
        refine hmono.trans ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max)]
      refine hdiff_int.trans (hstep.trans ?_)
      rw [hlen]
      have he_pow : (eps δ / 2) ^ (-(2 * s)) = 2 ^ (2 * s) * (a * b) ^ (-s) * δ ^ (-s) := by
        rw [Real.div_rpow he0.le (by norm_num : (0 : ℝ) ≤ 2),
          show (eps δ) ^ (-(2 * s)) = (δ * a * b) ^ (-s) by
            simp only [eps, Real.sqrt_eq_rpow]
            rw [← Real.rpow_mul (by positivity)]; ring_nf,
          show δ * a * b = δ * (a * b) by ring,
          Real.mul_rpow hδ.le (mul_pos ha hb).le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
        ring
      rw [he_pow]
      have hpow_eq : δ * δ ^ (-s) = δ ^ (1 - s) := by
        rw [show (1 : ℝ) - s = 1 + (-s) by ring, Real.rpow_add hδ, Real.rpow_one]
      calc |c - eps δ| * (L * (2 ^ (2 * s) * (a * b) ^ (-s) * δ ^ (-s)))
          ≤ (C * δ) * (L * (2 ^ (2 * s) * (a * b) ^ (-s) * δ ^ (-s))) :=
            mul_le_mul_of_nonneg_right hce (by positivity)
        _ = L * C * (a * b) ^ (-s) * 2 ^ (2 * s) * (δ * δ ^ (-s)) := by ring
        _ = L * C * (a * b) ^ (-s) * 2 ^ (2 * s) * δ ^ (1 - s) := by rw [hpow_eq]
    have hf2_int : ∀ c > 0, IntegrableOn f2 (Ioi c) := fun c hc =>
      IntegrableOn.congr_fun (hfi_int a b c ha hb hc)
        (fun v _ => by simp only [f2, mul_comm (a - v) (b + v)]) measurableSet_Ioi
    have hF_split : ∫ t in Ioi (eps δ),
        (2 * (a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s -
          (max ((b + t) * (a - t)) 0) ^ s) / t ^ (1 + 2 * s) =
        (∫ t in Ioi (eps δ), f1 t) + (∫ t in Ioi (eps δ), f2 t) := by
      rw [← integral_add (hfi_int b a _ hb ha he0) (hf2_int _ he0)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [f1, f2]; ring
    rw [hF_split]
    have hsh1 := shell f1 (uPlus b a δ) (hfi_int b a _ hb ha (lt_min hu0 he0)) hCu fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      have hp : 0 ≤ (b - t) * (a + t) := mul_nonneg
        (by simp only [m] at ht; linarith [ht.2, min_le_right a b]) (by linarith)
      simp only [f1, max_eq_left hp]
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_sub_comm]
      calc |g t - (a * b) ^ s| / t ^ (1 + 2 * s)
          ≤ (L * |t|) / t ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right (hlip t ⟨by linarith, ht.2⟩) (Real.rpow_nonneg ht0.le _)
        _ = L * t ^ (-(2 * s)) := by
            rw [abs_of_pos ht0, Real.rpow_add ht0, Real.rpow_one, Real.rpow_neg ht0.le]
            field_simp [ht0.ne', (Real.rpow_pos_of_pos ht0 (2 * s)).ne']
    have hsh2 := shell f2 (vMinus b a δ) (hf2_int _ (lt_min hv0 he0)) hCv fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      have hp : 0 ≤ (b + t) * (a - t) := mul_nonneg (by linarith)
        (by simp only [m] at ht; linarith [ht.2, min_le_left a b])
      simp only [f2, max_eq_left hp]
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_sub_comm]
      have hgt : ((b + t) * (a - t)) ^ s = g (-t) := by
        simp only [g, sub_neg_eq_add, ← sub_eq_add_neg]
      rw [hgt]
      calc |g (-t) - (a * b) ^ s| / t ^ (1 + 2 * s)
          ≤ (L * |-t|) / t ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right (hlip (-t) ⟨by linarith [ht.2], by linarith⟩)
              (Real.rpow_nonneg ht0.le _)
        _ = L * t ^ (-(2 * s)) := by
            rw [abs_neg, abs_of_pos ht0, Real.rpow_add ht0, Real.rpow_one, Real.rpow_neg ht0.le]
            field_simp [ht0.ne', (Real.rpow_pos_of_pos ht0 (2 * s)).ne']
    have htri : |((∫ t in Ioi (uPlus b a δ), f1 t) + (∫ v in Ioi (vMinus b a δ), f2 v)) -
        ((∫ t in Ioi (eps δ), f1 t) + (∫ t in Ioi (eps δ), f2 t))| ≤
        |(∫ t in Ioi (uPlus b a δ), f1 t) - (∫ t in Ioi (eps δ), f1 t)| +
          |(∫ v in Ioi (vMinus b a δ), f2 v) - (∫ v in Ioi (eps δ), f2 v)| := by
      simpa only [add_sub_add_comm] using abs_add_le
        ((∫ t in Ioi (uPlus b a δ), f1 t) - (∫ t in Ioi (eps δ), f1 t))
        ((∫ v in Ioi (vMinus b a δ), f2 v) - (∫ v in Ioi (eps δ), f2 v))
    linarith [htri, hsh1, hsh2]
  refine squeeze_zero_norm' hbound ?_
  have hpow0 : Tendsto (fun δ : ℝ => δ ^ (1 - s)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (1 - s) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  simpa using hpow0.const_mul K
theorem torsion_1d_eq_Cs {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ t in Ioi (0 : ℝ),
      (2 * (a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s -
        (max ((b + t) * (a - t)) 0) ^ s) / t ^ (1 + 2 * s) = Cs s := by
  let F : ℝ → ℝ := fun t =>
    (2 * (a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s -
      (max ((b + t) * (a - t)) 0) ^ s) / t ^ (1 + 2 * s)
  have hF_int : IntegrableOn F (Ioi 0) := torsion_1d_integrable ha hb hs0 hs1
  let eps : ℝ → ℝ := fun δ => Real.sqrt (δ * a * b)
  have heps_tendsto : Tendsto eps (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt eps 0 := by unfold eps; fun_prop
      simpa [eps] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ0 : 0 < δ := hδ
      exact Real.sqrt_pos.mpr (by positivity)
  have hlim_L : Tendsto (fun δ => ∫ t in Ioi (eps δ), F t) (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, F t)) := by
    have h1 : Tendsto (fun ε : ℝ => ∫ t in Ioi ε, F t) (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, F t)) := by
      have h_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∫ t in Ioi ε, F t = ∫ t in Ioi (0 : ℝ), (Ioi ε).indicator F t := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt hε))]
      refine Tendsto.congr' (h_eq.mono fun _ h => h.symm) ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖F t‖) ?_ ?_ hF_int.norm ?_
      · exact Eventually.of_forall fun ε => hF_int.aestronglyMeasurable.indicator measurableSet_Ioi
      · exact Eventually.of_forall fun ε => Eventually.of_forall fun t => norm_indicator_le_norm_self _ _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
        rw [indicator_of_mem (mem_Ioi.mpr hε.2)]
    exact h1.comp heps_tendsto
  let G : ℝ → ℝ := fun δ =>
    (∫ t in Ioi (uPlus b a δ), ((a * b) ^ s - (max ((b - t) * (a + t)) 0) ^ s) / t ^ (1 + 2 * s)) +
      (∫ v in Ioi (vMinus b a δ), ((a * b) ^ s - (max ((b + v) * (a - v)) 0) ^ s) / v ^ (1 + 2 * s))
  have hlim_G : Tendsto G (𝓝[>] 0) (𝓝 (Cs s)) := by
    have h1 : Tendsto (fun δ => ∫ z in Ioi δ, z ^ (-s) / (1 + z)) (𝓝[>] 0) (𝓝 (Cs s)) := by
      rw [Cs_eq_inv hs0 hs1]
      have h_int := integrableOn_Cs_inv_integrand hs0 hs1
      have h_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          ∫ z in Ioi δ, z ^ (-s) / (1 + z) =
            ∫ z in Ioi (0 : ℝ), (Ioi δ).indicator (fun z => z ^ (-s) / (1 + z)) z := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt hδ))]
      refine Tendsto.congr' (h_eq.mono fun _ h => h.symm) ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖z ^ (-s) / (1 + z)‖)
        ?_ ?_ h_int.norm ?_
      · exact Eventually.of_forall fun δ => h_int.aestronglyMeasurable.indicator measurableSet_Ioi
      · exact Eventually.of_forall fun δ => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hz] with δ hδ
        rw [indicator_of_mem (mem_Ioi.mpr hδ.2)]
    have h2 := torsion_1d_bracket_tendsto ha hb hs0 hs1
    refine Tendsto.congr' ?_ (by simpa using h1.add h2)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (torsion_1d_G_eq ha hb hδ hs0 hs1).symm
  have hdiff := torsion_1d_shell_diff_tendsto ha hb hs0 hs1
  have hG_lim2 : Tendsto G (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, F t)) := by
    have h := hlim_L.add hdiff
    simp only [add_zero] at h
    exact h.congr fun δ => by simp only [G, F, eps]; ring
  exact tendsto_nhds_unique hG_lim2 hlim_G
lemma toSphere_neg_measurePreserving {n : ℕ} :
    MeasurePreserving (fun θ : sphere (0 : Space n) 1 => (⟨-θ.1, by simp⟩ : sphere (0 : Space n) 1))
      (volume : Measure (Space n)).toSphere (volume : Measure (Space n)).toSphere := by
  let negS : sphere (0 : Space n) 1 ≃ₜ sphere (0 : Space n) 1 :=
    { toFun := fun θ => ⟨-θ.1, by simp⟩
      invFun := fun θ => ⟨-θ.1, by simp⟩
      left_inv := fun θ => Subtype.ext (neg_neg θ.1)
      right_inv := fun θ => Subtype.ext (neg_neg θ.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨negS.measurable, ?_⟩
  ext s hs
  change (Measure.map negS (volume : Measure (Space n)).toSphere) s = _
  rw [Measure.map_apply negS.measurable hs,
    Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ (negS.measurable hs)]
  congr 1
  have hneg_eq : Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : Space n) 1 → Space n) '' (negS ⁻¹' s)) =
      Neg.neg ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : Space n) 1 → Space n) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, y, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨r, hr, -θ.1, ⟨⟨-θ.1, by simp⟩, hθ, rfl⟩, ?_⟩
      simp [smul_neg]
    · rintro ⟨r, hr, y, ⟨θ, hθ, rfl⟩, hEq⟩
      refine ⟨r, hr, -θ.1, ⟨⟨-θ.1, by simp⟩, by simpa [negS] using hθ, rfl⟩, ?_⟩
      have h1 : -(r • θ.1) = -(-x) := congrArg Neg.neg hEq
      simpa [smul_neg] using h1
  rw [hneg_eq]
  exact (Measure.measurePreserving_neg (volume : Measure (Space n))).measure_preimage_emb
    (Homeomorph.neg (Space n)).measurableEmbedding _
lemma toSphere_neg_invariant {n : ℕ} (g : sphere (0 : Space n) 1 → ℝ) :
    ∫ θ, g ⟨-θ.1, by simp⟩ ∂(volume : Measure (Space n)).toSphere =
      ∫ θ, g θ ∂(volume : Measure (Space n)).toSphere := by
  let negS : sphere (0 : Space n) 1 ≃ₜ sphere (0 : Space n) 1 :=
    { toFun := fun θ => ⟨-θ.1, by simp⟩
      invFun := fun θ => ⟨-θ.1, by simp⟩
      left_inv := fun θ => Subtype.ext (neg_neg θ.1)
      right_inv := fun θ => Subtype.ext (neg_neg θ.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact toSphere_neg_measurePreserving.integral_comp negS.measurableEmbedding g
lemma integral_eq_integral_toSphere_Ioi {n : ℕ} (hn : 0 < n)
    {f : Space n → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = ∫ θ : sphere (0 : Space n) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f (r • θ.1)) ∂(volume : Measure (Space n)).toSphere := by
  have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hmp := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  let μp : Measure (sphere (0 : Space n) 1 × Ioi (0 : ℝ)) :=
    (volume : Measure (Space n)).toSphere.prod (Measure.volumeIoiPow (n - 1))
  let F : sphere (0 : Space n) 1 × Ioi (0 : ℝ) → ℝ := fun p => f (p.2.1 • p.1.1)
  have hF_comp : (f ∘ (Subtype.val : ({(0 : Space n)}ᶜ : Set (Space n)) → Space n)) =
      F ∘ homeomorphUnitSphereProd (Space n) := by
    ext ⟨x, hx⟩
    simp only [Function.comp_apply, F, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hf_comap : Integrable (f ∘ (Subtype.val : ({(0 : Space n)}ᶜ : Set (Space n)) → Space n))
      ((volume : Measure (Space n)).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hF_int : Integrable F μp := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    rwa [← hF_comp]
  calc ∫ x, f x
      = ∫ x : ({(0 : Space n)}ᶜ : Set (Space n)), f x.1 ∂((volume : Measure (Space n)).comap Subtype.val) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ p, F p ∂μp := by
          change ∫ x : ({(0 : Space n)}ᶜ : Set (Space n)), (f ∘ Subtype.val) x ∂((volume : Measure (Space n)).comap Subtype.val) = _
          rw [hF_comp]
          exact hmp.integral_comp (Homeomorph.measurableEmbedding _) F
    _ = ∫ θ : sphere (0 : Space n) 1, (∫ r : Ioi (0 : ℝ), F (θ, r) ∂Measure.volumeIoiPow (n - 1))
          ∂(volume : Measure (Space n)).toSphere := integral_prod F hF_int
    _ = ∫ θ : sphere (0 : Space n) 1, (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f (r • θ.1))
          ∂(volume : Measure (Space n)).toSphere := by
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          simp only [F, Measure.volumeIoiPow, ENNReal.ofReal]
          rw [integral_withDensity_eq_integral_smul (by fun_prop),
            integral_subtype_comap measurableSet_Ioi
              (fun r : ℝ => Real.toNNReal (r ^ (n - 1)) • f (r • θ.1))]
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), smul_eq_mul]
lemma integrable_of_polar_bound {n : ℕ} (hn : 0 < n) {f : Space n → ℝ}
    (hmeas : Measurable f)
    (hinner : ∀ θ : sphere (0 : Space n) 1,
      IntegrableOn (fun r : ℝ => r ^ (n - 1) * ‖f (r • θ.1)‖) (Ioi 0))
    {C : ℝ} (hbd : ∀ θ : sphere (0 : Space n) 1,
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * ‖f (r • θ.1)‖ ≤ C) :
    Integrable f volume := by
  have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hmp := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  let μp := (volume : Measure (Space n)).toSphere.prod (Measure.volumeIoiPow (n - 1))
  let F : sphere (0 : Space n) 1 × Ioi (0 : ℝ) → ℝ := fun p => f (p.2.1 • p.1.1)
  have hF_comp : (fun x : ({(0 : Space n)}ᶜ : Set (Space n)) => ‖f x.1‖ₑ) =
      fun x => ‖F (homeomorphUnitSphereProd (Space n) x)‖ₑ := by
    ext ⟨x, hx⟩
    simp only [F, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hF_meas : Measurable F := hmeas.comp (measurable_snd.subtype_val.smul measurable_fst.subtype_val)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hlint : ∫⁻ x, ‖f x‖ₑ ∂(volume : Measure (Space n)) = ∫⁻ p, ‖F p‖ₑ ∂μp := by
    calc ∫⁻ x, ‖f x‖ₑ ∂(volume : Measure (Space n))
        = ∫⁻ x in ({(0 : Space n)}ᶜ : Set (Space n)), ‖f x‖ₑ ∂volume := by
            rw [restrict_compl_singleton]
      _ = ∫⁻ x : ({(0 : Space n)}ᶜ : Set (Space n)), ‖f x.1‖ₑ ∂((volume : Measure (Space n)).comap Subtype.val) := by
            exact (lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => ‖f x‖ₑ)).symm
      _ = ∫⁻ x : ({(0 : Space n)}ᶜ : Set (Space n)), ‖F (homeomorphUnitSphereProd (Space n) x)‖ₑ
            ∂((volume : Measure (Space n)).comap Subtype.val) := by rw [hF_comp]
      _ = ∫⁻ p, ‖F p‖ₑ ∂μp :=
            hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) (fun p => ‖F p‖ₑ)
  rw [hlint, lintegral_prod _ hF_meas.enorm.aemeasurable]
  have hslice : ∀ θ : sphere (0 : Space n) 1,
      ∫⁻ r : Ioi (0 : ℝ), ‖F (θ, r)‖ₑ ∂Measure.volumeIoiPow (n - 1) ≤ ENNReal.ofReal (max C 0) := by
    intro θ
    simp only [F, Measure.volumeIoiPow]
    have hslice_m : Measurable (fun r : Ioi (0 : ℝ) => ‖f (r.1 • θ.1)‖ₑ) :=
      (hmeas.comp (measurable_subtype_coe.smul_const θ.1)).enorm
    rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hslice_m.aemeasurable]
    simp only [Pi.mul_apply]
    have hcomap_eq : ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 ^ (n - 1)) * ‖f (r.1 • θ.1)‖ₑ
        ∂((volume : Measure ℝ).comap Subtype.val) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * ‖f (r • θ.1)‖) := by
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * ‖f (r • θ.1)‖ₑ)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    rw [hcomap_eq, ← ofReal_integral_eq_lintegral_ofReal (hinner θ)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact mul_nonneg (pow_nonneg hr.le _) (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (le_trans (hbd θ) (le_max_left _ _))
  calc ∫⁻ θ, (∫⁻ r : Ioi (0 : ℝ), ‖F (θ, r)‖ₑ ∂Measure.volumeIoiPow (n - 1))
        ∂(volume : Measure (Space n)).toSphere
      ≤ ∫⁻ _, ENNReal.ofReal (max C 0) ∂(volume : Measure (Space n)).toSphere :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (max C 0) * (volume : Measure (Space n)).toSphere univ := by rw [lintegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
noncomputable def cns (n : ℕ) (s : ℝ) : ℝ :=
  (((volume : Measure (Space n)).toSphere.real univ / 2) * Cs s)⁻¹
lemma toSphere_real_univ_pos {n : ℕ} (hn : 0 < n) :
    0 < (volume : Measure (Space n)).toSphere.real univ := by
  have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  rw [Measure.toSphere_real_apply_univ]
  have hdim : (0 : ℝ) < Module.finrank ℝ (Space n) := by simp [Space, hn]
  have hball : 0 < (volume : Measure (Space n)).real (ball 0 1) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one))
      measure_ball_lt_top.ne
  exact mul_pos hdim hball
lemma cns_pos {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < cns n s := by
  unfold cns
  exact inv_pos.mpr (mul_pos (half_pos (toSphere_real_univ_pos hn)) (Cs_pos hs0 hs1))
noncomputable def pK (n : ℕ) (s r : ℝ) (x y : Space n) : ℝ :=
  cns n s * ((r ^ 2 - ‖x‖ ^ 2) / (‖y‖ ^ 2 - r ^ 2)) ^ s / ‖x - y‖ ^ n
noncomputable def torsion (n : ℕ) (s : ℝ) (x : Space n) : ℝ :=
  (max (1 - ‖x‖ ^ 2) 0) ^ s
noncomputable def rayRootB {n : ℕ} (r : ℝ) (x θ : Space n) : ℝ :=
  -inner ℝ x θ + Real.sqrt ((inner ℝ x θ) ^ 2 + (r ^ 2 - ‖x‖ ^ 2))
noncomputable def rayRootA {n : ℕ} (r : ℝ) (x θ : Space n) : ℝ :=
  inner ℝ x θ + Real.sqrt ((inner ℝ x θ) ^ 2 + (r ^ 2 - ‖x‖ ^ 2))
lemma rayRootB_pos {n : ℕ} {r : ℝ} {x θ : Space n} (hr : 0 < r) (hx : ‖x‖ < r) :
    0 < rayRootB r x θ := by
  unfold rayRootB
  have hgap : 0 < r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hlt : |inner ℝ x θ| < Real.sqrt ((inner ℝ x θ) ^ 2 + (r ^ 2 - ‖x‖ ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [le_abs_self (inner ℝ x θ)]
lemma rayRootA_pos {n : ℕ} {r : ℝ} {x θ : Space n} (hr : 0 < r) (hx : ‖x‖ < r) :
    0 < rayRootA r x θ := by
  have h := rayRootB_pos (θ := -θ) hr hx
  simpa [rayRootB, rayRootA, inner_neg_right] using h
lemma rayRootA_eq_rayRootB_neg {n : ℕ} (r : ℝ) (x θ : Space n) :
    rayRootA r x θ = rayRootB r x (-θ) := by
  simp [rayRootA, rayRootB, inner_neg_right]
lemma rayRoot_mul {n : ℕ} {r : ℝ} {x θ : Space n} (hr : 0 < r) (hx : ‖x‖ < r) :
    rayRootA r x θ * rayRootB r x θ = r ^ 2 - ‖x‖ ^ 2 := by
  unfold rayRootA rayRootB
  have hgap : 0 ≤ (inner ℝ x θ) ^ 2 + (r ^ 2 - ‖x‖ ^ 2) := by
    nlinarith [sq_nonneg (inner ℝ x θ), norm_nonneg x]
  calc (inner ℝ x θ + Real.sqrt ((inner ℝ x θ) ^ 2 + (r ^ 2 - ‖x‖ ^ 2))) *
        (-inner ℝ x θ + Real.sqrt ((inner ℝ x θ) ^ 2 + (r ^ 2 - ‖x‖ ^ 2)))
      = Real.sqrt ((inner ℝ x θ) ^ 2 + (r ^ 2 - ‖x‖ ^ 2)) ^ 2 - (inner ℝ x θ) ^ 2 := by ring
    _ = r ^ 2 - ‖x‖ ^ 2 := by rw [Real.sq_sqrt hgap]; ring
lemma ray_norm_sq_sub {n : ℕ} {r : ℝ} {x θ : Space n} (hr : 0 < r) (hx : ‖x‖ < r)
    (hθ : ‖θ‖ = 1) (t : ℝ) :
    r ^ 2 - ‖x + t • θ‖ ^ 2 = (rayRootB r x θ - t) * (rayRootA r x θ + t) := by
  have hnorm : ‖x + t • θ‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * inner ℝ x θ + t ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]
    ring
  have hprod := rayRoot_mul (θ := θ) hr hx
  have hdiff : rayRootB r x θ - rayRootA r x θ = -2 * inner ℝ x θ := by
    unfold rayRootA rayRootB; ring
  calc r ^ 2 - ‖x + t • θ‖ ^ 2
      = (r ^ 2 - ‖x‖ ^ 2) + t * (-2 * inner ℝ x θ) - t ^ 2 := by rw [hnorm]; ring
    _ = rayRootA r x θ * rayRootB r x θ + t * (rayRootB r x θ - rayRootA r x θ) - t ^ 2 := by
        rw [← hprod, ← hdiff]
    _ = (rayRootB r x θ - t) * (rayRootA r x θ + t) := by ring
lemma ray_norm_gt_iff {n : ℕ} {r : ℝ} {x θ : Space n} (hr : 0 < r) (hx : ‖x‖ < r)
    (hθ : ‖θ‖ = 1) {t : ℝ} (ht : 0 < t) :
    r < ‖x + t • θ‖ ↔ rayRootB r x θ < t := by
  have ha := rayRootA_pos (θ := θ) hr hx
  have hsq : r < ‖x + t • θ‖ ↔ r ^ 2 < ‖x + t • θ‖ ^ 2 := by
    constructor <;> intro h <;> nlinarith [norm_nonneg (x + t • θ)]
  rw [hsq]
  have hfac := ray_norm_sq_sub hr hx hθ t
  constructor
  · intro h
    by_contra hle; push Not at hle
    have : 0 ≤ (rayRootB r x θ - t) * (rayRootA r x θ + t) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · intro h
    have : (rayRootB r x θ - t) * (rayRootA r x θ + t) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
lemma poisson_1d_branch_integrable_orig {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ => ((a * b) / ((t - b) * (t + a))) ^ s / t) (Ioi b) := by
  have hm : Measurable (fun t : ℝ => ((a * b) / ((t - b) * (t + a))) ^ s / t) := by fun_prop
  have h1 : IntegrableOn (fun t : ℝ => ((a * b) / ((t - b) * (t + a))) ^ s / t) (Ioc b (2 * b)) := by
    have hshift : IntegrableOn (fun t : ℝ => (t - b) ^ (-s)) (Ioc b (2 * b)) := by
      have h0 : IntegrableOn (fun u : ℝ => u ^ (-s)) (Ioc 0 b) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)).1
      rw [← integrable_indicator_iff measurableSet_Ioc] at h0 ⊢
      refine (h0.comp_sub_right b).congr (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioc b (2 * b)
      · have ht' : t - b ∈ Ioc 0 b := ⟨sub_pos.mpr ht.1, by linarith [ht.2]⟩
        dsimp only; rw [indicator_of_mem ht', indicator_of_mem ht]
      · have ht' : t - b ∉ Ioc 0 b := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
        dsimp only; rw [indicator_of_notMem ht', indicator_of_notMem ht]
    have hdom := hshift.const_mul (b ^ s / b)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := lt_trans hb ht.1
    have htb : 0 < t - b := sub_pos.mpr ht.1
    have hta : a < t + a := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hfrac : (a * b) / ((t - b) * (t + a)) ≤ b / (t - b) := by
      rw [div_le_div_iff₀ (mul_pos htb (by linarith)) htb]
      have : a * (b * (t - b)) ≤ (t + a) * (b * (t - b)) :=
        mul_le_mul_of_nonneg_right hta.le (mul_pos hb htb).le
      linarith
    calc ((a * b) / ((t - b) * (t + a))) ^ s / t
        ≤ (b / (t - b)) ^ s / b :=
          div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) hfrac hs0.le) hb ht.1.le
      _ = b ^ s / b * (t - b) ^ (-s) := by
          rw [Real.div_rpow hb.le htb.le, Real.rpow_neg htb.le]; ring
  have h2 : IntegrableOn (fun t : ℝ => ((a * b) / ((t - b) * (t + a))) ^ s / t) (Ioi (2 * b)) := by
    have hdom : IntegrableOn (fun t : ℝ => (2 * a * b) ^ s * t ^ (-(1 + 2 * s))) (Ioi (2 * b)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) (by positivity)).const_mul _
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht
    have htb : t / 2 ≤ t - b := by linarith [mem_Ioi.mp ht]
    have htb0 : 0 < t - b := by linarith
    have hta : t ≤ t + a := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hfrac : (a * b) / ((t - b) * (t + a)) ≤ (2 * a * b) / t ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos htb0 (by linarith)) (sq_pos_of_pos ht0)]
      have : t / 2 * t ≤ (t - b) * (t + a) := mul_le_mul htb hta ht0.le htb0.le
      nlinarith [mul_pos ha hb]
    calc ((a * b) / ((t - b) * (t + a))) ^ s / t
        ≤ ((2 * a * b) / t ^ 2) ^ s / t :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hfrac hs0.le) ht0.le
      _ = (2 * a * b) ^ s * t ^ (-(1 + 2 * s)) := by
          rw [Real.div_rpow (by positivity) (sq_nonneg t),
            show (t ^ 2) ^ s = t ^ (2 * s) by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; norm_cast,
            Real.rpow_neg ht0.le, Real.rpow_add ht0, Real.rpow_one]
          field_simp [ht0.ne', (Real.rpow_pos_of_pos ht0 (2 * s)).ne']
  rw [← Ioc_union_Ioi_eq_Ioi (by linarith : b ≤ 2 * b)]
  exact h1.union h2
theorem poissonKernel_integral_eq_one {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {x : Space n} (hx : ‖x‖ < r) :
    IntegrableOn (pK n s r x) {y : Space n | r < ‖y‖} ∧
      ∫ y in {y : Space n | r < ‖y‖}, pK n s r x y = 1 := by
  have hopen : IsOpen {y : Space n | r < ‖y‖} := isOpen_lt continuous_const continuous_norm
  let F : Space n → ℝ := fun h =>
    ({y : Space n | r < ‖y‖}).indicator (pK n s r x) (x + h)
  have hF_meas : Measurable F := by
    have : Measurable (pK n s r x) := by unfold pK; fun_prop
    exact (this.indicator hopen.measurableSet).comp (measurable_const.add measurable_id)
  have hF_nonneg : ∀ h, 0 ≤ F h := fun h => by
    unfold F
    by_cases hy : r < ‖x + h‖
    · rw [indicator_of_mem (show x + h ∈ {y : Space n | r < ‖y‖} from hy)]
      unfold pK
      have hc := cns_pos hn hs0 hs1
      have h1 : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have h2 : 0 ≤ ‖x + h‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg (x + h)]
      positivity
    · rw [indicator_of_notMem (show x + h ∉ {y : Space n | r < ‖y‖} from hy)]
  have hrad_int_eq : ∀ θ : sphere (0 : Space n) 1,
      IntegrableOn (fun t : ℝ => t ^ (n - 1) * F (t • θ.1)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), t ^ (n - 1) * F (t • θ.1)) =
        cns n s * ∫ t in Ioi (rayRootB r x θ.1),
          ((rayRootA r x θ.1 * rayRootB r x θ.1) /
            ((t - rayRootB r x θ.1) * (t + rayRootA r x θ.1))) ^ s / t := by
    intro θ
    have hθ : ‖θ.1‖ = 1 := by simp
    have ha := rayRootA_pos (θ := θ.1) hr hx
    have hb := rayRootB_pos (θ := θ.1) hr hx
    have hcongr_gt : ∀ t ∈ Ioi (rayRootB r x θ.1),
        t ^ (n - 1) * F (t • θ.1) =
          cns n s * (((rayRootA r x θ.1 * rayRootB r x θ.1) /
            ((t - rayRootB r x θ.1) * (t + rayRootA r x θ.1))) ^ s / t) := by
      intro t ht
      have ht0 : 0 < t := lt_trans hb ht
      have hgt : r < ‖x + t • θ.1‖ := (ray_norm_gt_iff hr hx hθ ht0).mpr ht
      change t ^ (n - 1) * ({y : Space n | r < ‖y‖}).indicator (pK n s r x) (x + t • θ.1) = _
      rw [indicator_of_mem (show x + t • θ.1 ∈ {y : Space n | r < ‖y‖} from hgt)]
      unfold pK
      have hnorm_diff : ‖x - (x + t • θ.1)‖ = t := by
        rw [sub_add_cancel_left, norm_neg, norm_smul, hθ, mul_one, Real.norm_of_nonneg ht0.le]
      rw [hnorm_diff, ← rayRoot_mul (θ := θ.1) hr hx]
      have hden : ‖x + t • θ.1‖ ^ 2 - r ^ 2 = (t - rayRootB r x θ.1) * (t + rayRootA r x θ.1) := by
        linarith [ray_norm_sq_sub hr hx hθ t]
      rw [hden]
      have htn : t ^ (n - 1) / t ^ n = 1 / t := by
        have hpow : t ^ n = t ^ (n - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hn]
        rw [hpow]; field_simp [ht0.ne']
      calc t ^ (n - 1) * (cns n s *
            (rayRootA r x θ.1 * rayRootB r x θ.1 / ((t - rayRootB r x θ.1) * (t + rayRootA r x θ.1))) ^ s / t ^ n)
          = cns n s * ((rayRootA r x θ.1 * rayRootB r x θ.1 /
              ((t - rayRootB r x θ.1) * (t + rayRootA r x θ.1))) ^ s * (t ^ (n - 1) / t ^ n)) := by ring
        _ = cns n s * ((rayRootA r x θ.1 * rayRootB r x θ.1 /
              ((t - rayRootB r x θ.1) * (t + rayRootA r x θ.1))) ^ s / t) := by rw [htn]; ring
    have hint_right : IntegrableOn (fun t : ℝ => t ^ (n - 1) * F (t • θ.1))
        (Ioi (rayRootB r x θ.1)) :=
      IntegrableOn.congr_fun ((poisson_1d_branch_integrable_orig ha hb hs0 hs1).const_mul (cns n s))
        (fun t ht => (hcongr_gt t ht).symm) measurableSet_Ioi
    have hint_left : IntegrableOn (fun t : ℝ => t ^ (n - 1) * F (t • θ.1))
        (Ioc 0 (rayRootB r x θ.1)) :=
      IntegrableOn.congr_fun integrableOn_zero (fun t ht => by
        have hnot : ¬ (r < ‖x + t • θ.1‖) := by
          rw [ray_norm_gt_iff hr hx hθ ht.1]; exact not_lt.mpr ht.2
        change (0 : ℝ) = t ^ (n - 1) * ({y : Space n | r < ‖y‖}).indicator (pK n s r x) (x + t • θ.1)
        rw [indicator_of_notMem (show x + t • θ.1 ∉ {y : Space n | r < ‖y‖} from hnot), mul_zero])
        measurableSet_Ioc
    have hdecomp : Ioi (0 : ℝ) = Ioc 0 (rayRootB r x θ.1) ∪ Ioi (rayRootB r x θ.1) :=
      (Ioc_union_Ioi_eq_Ioi hb.le).symm
    refine ⟨by rw [hdecomp]; exact hint_left.union hint_right, ?_⟩
    rw [hdecomp, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_left hint_right]
    have hzero : ∫ t in Ioc 0 (rayRootB r x θ.1), t ^ (n - 1) * F (t • θ.1) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hnot : ¬ (r < ‖x + t • θ.1‖) := by
        rw [ray_norm_gt_iff hr hx hθ ht.1]; exact not_lt.mpr ht.2
      change t ^ (n - 1) * ({y : Space n | r < ‖y‖}).indicator (pK n s r x) (x + t • θ.1) = 0
      rw [indicator_of_notMem (show x + t • θ.1 ∉ {y : Space n | r < ‖y‖} from hnot), mul_zero]
    rw [hzero, zero_add, setIntegral_congr_fun measurableSet_Ioi hcongr_gt, integral_const_mul]
  have hF_int : Integrable F volume := by
    refine integrable_of_polar_bound hn hF_meas (C := cns n s * Cs s) ?_ ?_
    · intro θ
      refine IntegrableOn.congr_fun (hrad_int_eq θ).1 (fun t _ => ?_) measurableSet_Ioi
      rw [Real.norm_of_nonneg (hF_nonneg _)]
    · intro θ
      have heq_norm : (∫ t in Ioi (0 : ℝ), t ^ (n - 1) * ‖F (t • θ.1)‖) =
          ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * F (t • θ.1) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [Real.norm_of_nonneg (hF_nonneg _)]
      rw [heq_norm, (hrad_int_eq θ).2]
      have ha := rayRootA_pos (θ := θ.1) hr hx
      have hb := rayRootB_pos (θ := θ.1) hr hx
      have hsum := poisson_1d_sum_eq_Cs ha hb hs0 hs1
      have hnn2 : 0 ≤ ∫ t in Ioi (rayRootA r x θ.1),
          ((rayRootA r x θ.1 * rayRootB r x θ.1) /
            ((t - rayRootA r x θ.1) * (t + rayRootB r x θ.1))) ^ s / t := by
        refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
        have h1 : 0 < t - rayRootA r x θ.1 := sub_pos.mpr ht
        have h2 : 0 < t := lt_trans ha ht
        positivity
      exact mul_le_mul_of_nonneg_left (by linarith) (cns_pos hn hs0 hs1).le
  have hint_orig : IntegrableOn (pK n s r x) {y : Space n | r < ‖y‖} := by
    rw [← integrable_indicator_iff hopen.measurableSet]
    refine (hF_int.comp_sub_right x).congr (Eventually.of_forall fun y => ?_)
    simp only [F, add_sub_cancel]
  refine ⟨hint_orig, ?_⟩
  have htrans : ∫ y in {y : Space n | r < ‖y‖}, pK n s r x y = ∫ h, F h := by
    rw [← integral_indicator hopen.measurableSet, ← integral_add_left_eq_self _ x]
  rw [htrans, integral_eq_integral_toSphere_Ioi hn hF_int]
  let gS : sphere (0 : Space n) 1 → ℝ := fun θ => ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * F (t • θ.1)
  have hgS_int : Integrable gS (volume : Measure (Space n)).toSphere := by
    have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
    have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
    have hmp := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at hmp
    let Fp : sphere (0 : Space n) 1 × Ioi (0 : ℝ) → ℝ := fun p => F (p.2.1 • p.1.1)
    have hFp_comp : (F ∘ (Subtype.val : ({(0 : Space n)}ᶜ : Set (Space n)) → Space n)) =
        Fp ∘ homeomorphUnitSphereProd (Space n) := by
      ext ⟨z, hz⟩
      simp only [Function.comp_apply, Fp, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
    have hFp_int : Integrable Fp ((volume : Measure (Space n)).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
      rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), ← hFp_comp]
      exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hF_int.integrableOn
    refine hFp_int.integral_prod_left.congr (Eventually.of_forall fun θ => ?_)
    simp only [gS, Fp, Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (by fun_prop),
      integral_subtype_comap measurableSet_Ioi
        (fun t : ℝ => Real.toNNReal (t ^ (n - 1)) • F (t • θ.1))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg ht.le _), smul_eq_mul]
  have hneg_int : Integrable (fun θ : sphere (0 : Space n) 1 => gS ⟨-θ.1, by simp⟩)
      (volume : Measure (Space n)).toSphere := by
    let negS : sphere (0 : Space n) 1 ≃ₜ sphere (0 : Space n) 1 :=
      { toFun := fun θ => ⟨-θ.1, by simp⟩
        invFun := fun θ => ⟨-θ.1, by simp⟩
        left_inv := fun θ => Subtype.ext (neg_neg θ.1)
        right_inv := fun θ => Subtype.ext (neg_neg θ.1)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (toSphere_neg_measurePreserving.integrable_comp_emb negS.measurableEmbedding).mpr hgS_int
  have hsum_eq : (∫ θ, gS θ ∂(volume : Measure (Space n)).toSphere) +
      (∫ θ, gS ⟨-θ.1, by simp⟩ ∂(volume : Measure (Space n)).toSphere) = 2 := by
    rw [← integral_add hgS_int hneg_int]
    have hpt : ∀ θ : sphere (0 : Space n) 1, gS θ + gS ⟨-θ.1, by simp⟩ = cns n s * Cs s := by
      intro θ
      change (∫ t in Ioi (0 : ℝ), t ^ (n - 1) * F (t • θ.1)) +
        (∫ t in Ioi (0 : ℝ), t ^ (n - 1) * F (t • (-θ.1))) = cns n s * Cs s
      rw [(hrad_int_eq θ).2, (hrad_int_eq ⟨-θ.1, by simp⟩).2, ← mul_add,
        rayRootA_eq_rayRootB_neg r x (-θ.1), neg_neg,
        ← rayRootA_eq_rayRootB_neg r x θ.1,
        show rayRootB r x θ.1 * rayRootA r x θ.1 = rayRootA r x θ.1 * rayRootB r x θ.1 by ring,
        poisson_1d_sum_eq_Cs (rayRootA_pos hr hx) (rayRootB_pos hr hx) hs0 hs1]
    simp_rw [hpt]
    rw [integral_const, smul_eq_mul]
    unfold cns
    have hsp := (toSphere_real_univ_pos hn).ne'
    have hcs := (Cs_pos hs0 hs1).ne'
    field_simp [hsp, hcs]
  have hsym := toSphere_neg_invariant gS
  linarith
theorem torsion_fractionalLaplacian_eq {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {x : Space n} (hx : ‖x‖ < 1) :
    Integrable (testKernel s (torsion n s) x) volume ∧
      ∫ h, testKernel s (torsion n s) x h = 2 / cns n s := by
  have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  let f := torsion n s
  have hmeas_ker : Measurable (testKernel s f x) := by
    unfold testKernel f torsion; fun_prop
  set ρ := (1 - ‖x‖) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  set a0 := 1 - (1 - ρ) ^ 2
  have ha0 : 0 < a0 := by simp only [a0, ρ]; nlinarith [norm_nonneg x]
  set B := 4 * s * (1 - s) * a0 ^ (s - 2) + 2 * s * a0 ^ (s - 1) + 1
  have hB : 0 < B := by positivity
  have hint_small : IntegrableOn (testKernel s f x) (ball (0 : Space n) ρ) := by
    have hdom : IntegrableOn (fun h : Space n => B * ‖h‖ ^ (2 - ((n : ℝ) + 2 * s)))
        (ball (0 : Space n) ρ) := by
      refine (integrableOn_fun_norm_addHaar (E := Space n) (μ := volume)
        (f := fun r : ℝ => B * r ^ (2 - ((n : ℝ) + 2 * s))) (r := ρ)).mpr ?_
      rw [hdim, ← integrableOn_Ioc_iff_integrableOn_Ioo]
      have h1 : IntegrableOn (fun r : ℝ => B * r ^ (1 - 2 * s)) (Ioc 0 ρ) :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * s)).1).const_mul B
      refine IntegrableOn.congr_fun h1 (fun r hr => ?_) measurableSet_Ioc
      rw [smul_eq_mul, ← mul_assoc, mul_comm (r ^ (n - 1)) B, mul_assoc,
        ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr.1]
      congr 2; rw [Nat.cast_sub hn, Nat.cast_one]; ring
    refine hdom.mono' hmeas_ker.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with h hh
    by_cases hh0 : h = 0
    · subst hh0
      simp only [testKernel, norm_zero,
        Real.zero_rpow (by positivity : ((n : ℝ) + 2 * s) ≠ 0), div_zero, norm_zero]
      exact mul_nonneg hB.le (Real.rpow_nonneg le_rfl _)
    have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    rw [mem_ball_zero_iff] at hh
    let A : ℝ → ℝ := fun τ => 1 - ‖x + τ • h‖ ^ 2
    let A' : ℝ → ℝ := fun τ => -2 * inner ℝ (x + τ • h) h
    let g : ℝ → ℝ := fun τ => (A τ) ^ s
    let g' : ℝ → ℝ := fun τ => s * (A τ) ^ (s - 1) * A' τ
    let g'' : ℝ → ℝ := fun τ => s * (s - 1) * (A τ) ^ (s - 2) * (A' τ) ^ 2 + s * (A τ) ^ (s - 1) * (-2 * ‖h‖ ^ 2)
    have hnorm_z : ∀ τ ∈ Icc (-1 : ℝ) 1, ‖x + τ • h‖ ≤ 1 - ρ := fun τ hτ => by
      have hτ1 : |τ| ≤ 1 := abs_le.mpr hτ
      calc ‖x + τ • h‖ ≤ ‖x‖ + ‖τ • h‖ := norm_add_le _ _
        _ = ‖x‖ + |τ| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖x‖ + 1 * ρ := by nlinarith [norm_nonneg h]
        _ = 1 - ρ := by simp only [ρ]; ring
    have hA_lo : ∀ τ ∈ Icc (-1 : ℝ) 1, a0 ≤ A τ := fun τ hτ => by
      have h1 := hnorm_z τ hτ
      simp only [A, a0]; nlinarith [norm_nonneg (x + τ • h)]
    have hnorm_sq : ∀ τ : ℝ, ‖x + τ • h‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x h * τ + ‖h‖ ^ 2 * τ ^ 2 := fun τ => by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hA_d : ∀ τ, HasDerivAt A (A' τ) τ := fun τ => by
      have hA_eq : A = fun t => (1 - ‖x‖ ^ 2) - 2 * inner ℝ x h * t - ‖h‖ ^ 2 * t ^ 2 := by
        ext t; simp only [A, hnorm_sq]; ring
      have hA'_eq : A' τ = -2 * inner ℝ x h - 2 * ‖h‖ ^ 2 * τ := by
        simp only [A', inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
      rw [hA_eq, hA'_eq]
      have h1 : HasDerivAt (fun t : ℝ => (1 - ‖x‖ ^ 2) - 2 * inner ℝ x h * t) (-(2 * inner ℝ x h)) τ :=
        (((hasDerivAt_id τ).const_mul (2 * inner ℝ x h)).const_sub (1 - ‖x‖ ^ 2)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => ‖h‖ ^ 2 * t ^ 2) (‖h‖ ^ 2 * (2 * τ)) τ :=
        ((hasDerivAt_pow 2 τ).const_mul (‖h‖ ^ 2)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hA'_d : ∀ τ, HasDerivAt A' (-2 * ‖h‖ ^ 2) τ := fun τ => by
      have hA'_eq : A' = fun t => -2 * inner ℝ x h - 2 * ‖h‖ ^ 2 * t := by
        ext t; simp only [A', inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
      rw [hA'_eq]
      exact (((hasDerivAt_id τ).const_mul (2 * ‖h‖ ^ 2)).const_sub (-2 * inner ℝ x h)).congr_deriv (by ring)
    have hg_d : ∀ τ ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' τ) τ := fun τ hτ =>
      (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha0 (hA_lo τ hτ)).ne') (p := s)).comp τ (hA_d τ)
    have hg'_d : ∀ τ ∈ Icc (-1 : ℝ) 1, HasDerivAt g' (g'' τ) τ := fun τ hτ => by
      have hAp : 0 < A τ := lt_of_lt_of_le ha0 (hA_lo τ hτ)
      have h1 := ((Real.hasDerivAt_rpow_const (Or.inl hAp.ne') (p := s - 1)).comp τ (hA_d τ)).const_mul s
      exact (h1.mul (hA'_d τ)).congr_deriv (by simp only [g'', Function.comp_apply]; ring)
    have hg''_bd : ∀ τ ∈ Icc (-1 : ℝ) 1, |g'' τ| ≤ B * ‖h‖ ^ 2 := fun τ hτ => by
      have hAg := hA_lo τ hτ
      have hAp : 0 < A τ := lt_of_lt_of_le ha0 hAg
      have hzn : ‖x + τ • h‖ ≤ 1 := by linarith [hnorm_z τ hτ]
      have hA'b : |A' τ| ≤ 2 * ‖h‖ := by
        simp only [A', abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        calc 2 * |inner ℝ (x + τ • h) h| ≤ 2 * (‖x + τ • h‖ * ‖h‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
          _ ≤ 2 * (1 * ‖h‖) := by gcongr
          _ = 2 * ‖h‖ := by ring
      have hsqA' : (A' τ) ^ 2 ≤ (2 * ‖h‖) ^ 2 := by
        rw [← sq_abs (A' τ)]; exact pow_le_pow_left₀ (abs_nonneg _) hA'b 2
      have hAr1 : (A τ) ^ (s - 1) ≤ a0 ^ (s - 1) := Real.rpow_le_rpow_of_nonpos ha0 hAg (by linarith)
      have hAr2 : (A τ) ^ (s - 2) ≤ a0 ^ (s - 2) := Real.rpow_le_rpow_of_nonpos ha0 hAg (by linarith)
      have ht1 : |s * (s - 1) * (A τ) ^ (s - 2) * (A' τ) ^ 2| ≤ 4 * s * (1 - s) * a0 ^ (s - 2) * ‖h‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs0,
          show |s - 1| = 1 - s by rw [abs_of_neg (by linarith)]; ring,
          abs_of_nonneg (Real.rpow_nonneg hAp.le _), abs_of_nonneg (sq_nonneg _)]
        calc s * (1 - s) * (A τ) ^ (s - 2) * (A' τ) ^ 2
            ≤ s * (1 - s) * a0 ^ (s - 2) * (2 * ‖h‖) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hAr2 (by nlinarith)) hsqA' (sq_nonneg _) (by positivity)
          _ = 4 * s * (1 - s) * a0 ^ (s - 2) * ‖h‖ ^ 2 := by ring
      have ht2 : |s * (A τ) ^ (s - 1) * (-2 * ‖h‖ ^ 2)| ≤ 2 * s * a0 ^ (s - 1) * ‖h‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg (Real.rpow_nonneg hAp.le _),
          abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg _)]
        calc s * (A τ) ^ (s - 1) * (2 * ‖h‖ ^ 2)
            ≤ s * a0 ^ (s - 1) * (2 * ‖h‖ ^ 2) := by gcongr
          _ = 2 * s * a0 ^ (s - 1) * ‖h‖ ^ 2 := by ring
      calc |g'' τ| ≤ |s * (s - 1) * (A τ) ^ (s - 2) * (A' τ) ^ 2| + |s * (A τ) ^ (s - 1) * (-2 * ‖h‖ ^ 2)| :=
            abs_add_le _ _
        _ ≤ 4 * s * (1 - s) * a0 ^ (s - 2) * ‖h‖ ^ 2 + 2 * s * a0 ^ (s - 1) * ‖h‖ ^ 2 := add_le_add ht1 ht2
        _ ≤ B * ‖h‖ ^ 2 := by simp only [B]; nlinarith [sq_nonneg ‖h‖]
    let φ : ℝ → ℝ := fun τ => g τ + g (-τ) - 2 * g 0
    let ψ : ℝ → ℝ := fun τ => g' τ - g' (-τ)
    have hψ_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖ψ τ‖ ≤ 2 * B * ‖h‖ ^ 2 * τ := fun τ hτ => by
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (s := Icc 0 τ)
        (C := 2 * B * ‖h‖ ^ 2)
        (fun t ht => by
          have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], le_trans ht.2 hτ.2⟩
          have ht2 : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [le_trans ht.2 hτ.2], by linarith [ht.1]⟩
          have hd2 : HasDerivAt (fun u => g' (-u)) (-g'' (-t)) t :=
            ((hg'_d (-t) ht2).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
          exact ((hg'_d t ht1).sub hd2).hasDerivWithinAt)
        (fun t ht => by
          have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], le_trans ht.2 hτ.2⟩
          have ht2 : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [le_trans ht.2 hτ.2], by linarith [ht.1]⟩
          rw [sub_neg_eq_add, Real.norm_eq_abs]
          calc |g'' t + g'' (-t)| ≤ |g'' t| + |g'' (-t)| := abs_add_le _ _
            _ ≤ B * ‖h‖ ^ 2 + B * ‖h‖ ^ 2 := add_le_add (hg''_bd t ht1) (hg''_bd (-t) ht2)
            _ = 2 * B * ‖h‖ ^ 2 := by ring)
        (convex_Icc 0 τ) (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
      simpa [hψ0, Real.norm_of_nonneg hτ.1] using hmvt
    have hφ1_bd : |φ 1| ≤ B * ‖h‖ ^ 2 := by
      have hψ_cont : ContinuousOn ψ (Icc 0 1) := fun τ hτ => by
        have h1 := (hg'_d τ ⟨by linarith [hτ.1], hτ.2⟩).continuousAt
        have h2 := (hg'_d (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).continuousAt.comp continuousAt_neg
        exact (h1.sub h2).continuousWithinAt
      have hftc : φ 1 - φ 0 = ∫ τ in (0 : ℝ)..1, ψ τ := by
        symm
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => ?_)
          (hψ_cont.intervalIntegrable_of_Icc zero_le_one)
        rw [Set.uIcc_of_le zero_le_one] at hτ
        have h1 := hg_d τ ⟨by linarith [hτ.1], hτ.2⟩
        have h2 : HasDerivAt (fun u => g (-u)) (-g' (-τ)) τ :=
          ((hg_d (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)
        exact ((h1.add h2).sub_const (2 * g 0)).congr_deriv (by simp only [ψ]; ring)
      have hφ0 : φ 0 = 0 := by simp [φ]; ring
      rw [← Real.norm_eq_abs]
      calc ‖φ 1‖ = ‖φ 1 - φ 0‖ := by rw [hφ0, sub_zero]
        _ = ‖∫ τ in (0 : ℝ)..1, ψ τ‖ := by rw [hftc]
        _ ≤ ∫ τ in (0 : ℝ)..1, ‖ψ τ‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ τ in (0 : ℝ)..1, (2 * B * ‖h‖ ^ 2 * τ) :=
            intervalIntegral.integral_mono_on zero_le_one (hψ_cont.norm.intervalIntegrable_of_Icc zero_le_one)
              ((continuous_const.mul continuous_id).intervalIntegrable 0 1) (fun τ hτ => hψ_bd τ hτ)
        _ = B * ‖h‖ ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have heq_ker : 2 * f x - f (x + h) - f (x - h) = -φ 1 := by
      have h0 : f x = g 0 := by
        have hle0 := le_trans ha0.le (hA_lo 0 ⟨by norm_num, by norm_num⟩)
        simp only [f, torsion, g, A, zero_smul, add_zero] at hle0 ⊢; rw [max_eq_left hle0]
      have h1 : f (x + h) = g 1 := by
        have := le_trans ha0.le (hA_lo 1 ⟨by norm_num, le_rfl⟩)
        simp only [f, torsion, g, A, one_smul] at this ⊢; rw [max_eq_left this]
      have h2 : f (x - h) = g (-1) := by
        have := le_trans ha0.le (hA_lo (-1) ⟨le_rfl, by norm_num⟩)
        simp only [f, torsion, g, A, neg_smul, one_smul, ← sub_eq_add_neg] at this ⊢; rw [max_eq_left this]
      rw [h0, h1, h2]; simp only [φ]; ring
    unfold testKernel
    rw [heq_ker, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hhn _)]
    calc |φ 1| / ‖h‖ ^ ((n : ℝ) + 2 * s)
        ≤ (B * ‖h‖ ^ 2) / ‖h‖ ^ ((n : ℝ) + 2 * s) :=
          div_le_div_of_nonneg_right hφ1_bd (Real.rpow_nonneg hhn.le _)
      _ = B * ‖h‖ ^ (2 - ((n : ℝ) + 2 * s)) := by
          rw [mul_div_assoc, ← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_sub hhn]; congr 2
  have hint_large : IntegrableOn (testKernel s f x) (ball (0 : Space n) ρ)ᶜ := by
    have hdom : IntegrableOn (fun h : Space n => 4 * ‖h‖ ^ (-((n : ℝ) + 2 * s)))
        (ball (0 : Space n) ρ)ᶜ := by
      rw [← integrable_indicator_iff measurableSet_ball.compl]
      have hrad := (integrable_fun_norm_addHaar (E := Space n) (μ := volume)
        (f := fun r : ℝ => if ρ ≤ r then 4 * r ^ (-((n : ℝ) + 2 * s)) else 0)).mpr ?_
      · refine hrad.congr (Eventually.of_forall fun h => ?_)
        by_cases hh : h ∈ (ball (0 : Space n) ρ)ᶜ
        · rw [indicator_of_mem hh]; dsimp only
          rw [if_pos (by simpa [mem_ball_zero_iff] using hh)]
        · rw [indicator_of_notMem hh]; dsimp only
          rw [if_neg (not_le.mpr (by simpa [mem_ball_zero_iff] using hh))]
      · rw [hdim, ← Ioo_union_Ici_eq_Ioi hρ]
        refine IntegrableOn.union
          (IntegrableOn.congr_fun integrableOn_zero (fun r hr => by simp [not_le.mpr hr.2]) measurableSet_Ioo) ?_
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        have hi : IntegrableOn (fun r : ℝ => 4 * r ^ (-(1 + 2 * s))) (Ioi ρ) :=
          (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) hρ).const_mul 4
        refine IntegrableOn.congr_fun hi (fun r hr => ?_) measurableSet_Ioi
        have hr0 : 0 < r := lt_trans hρ hr
        rw [if_pos hr.le, smul_eq_mul, ← mul_assoc, mul_comm (r ^ (n - 1)) 4, mul_assoc,
          ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr0]
        congr 2; rw [Nat.cast_sub hn, Nat.cast_one]; ring
    refine hdom.mono' hmeas_ker.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with h hh
    have hhn : 0 < ‖h‖ := lt_of_lt_of_le hρ (by simpa [mem_ball_zero_iff] using hh)
    have hf01 : ∀ z : Space n, 0 ≤ f z ∧ f z ≤ 1 := fun z => by
      refine ⟨Real.rpow_nonneg (le_max_right _ _) _, ?_⟩
      calc (max (1 - ‖z‖ ^ 2) 0) ^ s ≤ (1 : ℝ) ^ s :=
            Real.rpow_le_rpow (le_max_right _ _) (max_le (by nlinarith [norm_nonneg z]) zero_le_one) hs0.le
        _ = 1 := Real.one_rpow s
    unfold testKernel
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hhn _),
      Real.rpow_neg hhn.le, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hhn.le _)
    rw [abs_le]; constructor <;> linarith [hf01 x, hf01 (x + h), hf01 (x - h)]
  have hint_all : Integrable (testKernel s f x) volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : Space n) ρ)]
    exact hint_small.union hint_large
  refine ⟨hint_all, ?_⟩
  rw [integral_eq_integral_toSphere_Ioi hn hint_all]
  have hslice : ∀ θ : sphere (0 : Space n) 1,
      (∫ t in Ioi (0 : ℝ), t ^ (n - 1) * testKernel s f x (t • θ.1)) = Cs s := by
    intro θ
    have hθ : ‖θ.1‖ = 1 := by simp
    have ha := rayRootA_pos (r := 1) (θ := θ.1) one_pos hx
    have hb := rayRootB_pos (r := 1) (θ := θ.1) one_pos hx
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        t ^ (n - 1) * testKernel s f x (t • θ.1) =
          (2 * (rayRootA 1 x θ.1 * rayRootB 1 x θ.1) ^ s -
            (max ((rayRootB 1 x θ.1 - t) * (rayRootA 1 x θ.1 + t)) 0) ^ s -
            (max ((rayRootB 1 x θ.1 + t) * (rayRootA 1 x θ.1 - t)) 0) ^ s) / t ^ (1 + 2 * s) := by
      intro t ht
      have ht0 : 0 < t := ht
      unfold testKernel f torsion
      have hnt : ‖t • θ.1‖ = t := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg ht0.le]
      have hx0 : max (1 - ‖x‖ ^ 2) 0 = rayRootA 1 x θ.1 * rayRootB 1 x θ.1 := by
        rw [rayRoot_mul one_pos hx, one_pow, max_eq_left (by nlinarith [norm_nonneg x])]
      have hxp : 1 - ‖x + t • θ.1‖ ^ 2 = (rayRootB 1 x θ.1 - t) * (rayRootA 1 x θ.1 + t) := by
        simpa [one_pow] using ray_norm_sq_sub one_pos hx hθ t
      have hxm : 1 - ‖x - t • θ.1‖ ^ 2 = (rayRootB 1 x θ.1 + t) * (rayRootA 1 x θ.1 - t) := by
        rw [show x - t • θ.1 = x + (-t) • θ.1 by rw [neg_smul, sub_eq_add_neg]]
        simpa only [one_pow, sub_neg_eq_add, ← sub_eq_add_neg] using ray_norm_sq_sub one_pos hx hθ (-t)
      rw [hnt, hx0, hxp, hxm]
      have hexp : t ^ (n - 1) / t ^ ((n : ℝ) + 2 * s) = 1 / t ^ (1 + 2 * s) := by
        rw [← Real.rpow_natCast t (n - 1), ← Real.rpow_sub ht0,
          show ((n - 1 : ℕ) : ℝ) - ((n : ℝ) + 2 * s) = -(1 + 2 * s) by
            rw [Nat.cast_sub hn, Nat.cast_one]; ring,
          Real.rpow_neg ht0.le, one_div]
      calc t ^ (n - 1) * ((2 * (rayRootA 1 x θ.1 * rayRootB 1 x θ.1) ^ s -
              (max ((rayRootB 1 x θ.1 - t) * (rayRootA 1 x θ.1 + t)) 0) ^ s -
              (max ((rayRootB 1 x θ.1 + t) * (rayRootA 1 x θ.1 - t)) 0) ^ s) / t ^ ((n : ℝ) + 2 * s))
          = (2 * (rayRootA 1 x θ.1 * rayRootB 1 x θ.1) ^ s -
              (max ((rayRootB 1 x θ.1 - t) * (rayRootA 1 x θ.1 + t)) 0) ^ s -
              (max ((rayRootB 1 x θ.1 + t) * (rayRootA 1 x θ.1 - t)) 0) ^ s) *
            (t ^ (n - 1) / t ^ ((n : ℝ) + 2 * s)) := by ring
        _ = (2 * (rayRootA 1 x θ.1 * rayRootB 1 x θ.1) ^ s -
              (max ((rayRootB 1 x θ.1 - t) * (rayRootA 1 x θ.1 + t)) 0) ^ s -
              (max ((rayRootB 1 x θ.1 + t) * (rayRootA 1 x θ.1 - t)) 0) ^ s) / t ^ (1 + 2 * s) := by
            rw [hexp]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact torsion_1d_eq_Cs ha hb hs0 hs1
  simp_rw [hslice]
  rw [integral_const, smul_eq_mul]
  unfold cns
  have hsp := (toSphere_real_univ_pos hn).ne'
  have hcs := (Cs_pos hs0 hs1).ne'
  field_simp [hsp, hcs]
end Mod1

section Mod2
open Set Filter MeasureTheory Metric Topology
open scoped Topology
lemma volume_singleton_space {n : ℕ} (hn : 0 < n) (x : Space n) :
    (volume : Measure (Space n)) {x} = 0 := by
  have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  exact measure_singleton x
lemma integrableOn_singleton_space {n : ℕ} (hn : 0 < n) (f : Space n → ℝ) (y : Space n) :
    IntegrableOn f {y} :=
  integrableOn_singleton (hx := by rw [volume_singleton_space hn y]; exact ENNReal.zero_lt_top)
lemma setIntegral_diff_singleton_eq {n : ℕ} (hn : 0 < n) (f : Space n → ℝ)
    (s : Set (Space n)) (y : Space n) :
    ∫ z in (s \ {y}), f z = ∫ z in s, f z := by
  refine setIntegral_congr_set ?_
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have : (s \ {y}) \ s = ∅ := by ext z; simp
    rw [this, measure_empty]
  · refine measure_mono_null (t := {y}) ?_ (volume_singleton_space hn y)
    intro z hz; simp only [Set.mem_sdiff, mem_singleton_iff, not_and, not_not] at hz
    exact hz.2 hz.1
lemma integrableOn_comp_sub_right {n : ℕ} {f : Space n → ℝ} {s : Set (Space n)}
    (hs : MeasurableSet s) (hf : IntegrableOn f s) (c : Space n) :
    IntegrableOn (fun w => f (w - c)) ((fun w => w - c) ⁻¹' s) := by
  have hs' : MeasurableSet ((fun w : Space n => w - c) ⁻¹' s) :=
    hs.preimage (continuous_id.sub continuous_const).measurable
  rw [← integrable_indicator_iff hs']
  have h0 := ((integrable_indicator_iff hs).mpr hf).comp_sub_right c
  refine h0.congr (Eventually.of_forall fun w => ?_)
  by_cases hw : w - c ∈ s
  · dsimp only; rw [indicator_of_mem hw, indicator_of_mem (show w ∈ (fun w => w - c) ⁻¹' s from hw)]
  · dsimp only; rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ (fun w => w - c) ⁻¹' s from hw)]
noncomputable def sInv {n : ℕ} (y : Space n) (R : ℝ) (w : Space n) : Space n :=
  y + (R ^ 2 / ‖w - y‖ ^ 2) • (w - y)
lemma sphereInv_sub_norm {n : ℕ} {y w : Space n} {R : ℝ} (hR : 0 < R) (hw : w ≠ y) :
    ‖sInv y R w - y‖ = R ^ 2 / ‖w - y‖ := by
  unfold sInv
  have hwy : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [hwy.ne']
lemma sphereInv_ne {n : ℕ} {y w : Space n} {R : ℝ} (hR : 0 < R) (hw : w ≠ y) :
    sInv y R w ≠ y := by
  intro h
  have := sphereInv_sub_norm hR hw
  rw [h, sub_self, norm_zero] at this
  have hpos : 0 < R ^ 2 / ‖w - y‖ := div_pos (sq_pos_of_pos hR) (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
  linarith
lemma sphereInv_invol {n : ℕ} {y w : Space n} {R : ℝ} (hR : 0 < R) (hw : w ≠ y) :
    sInv y R (sInv y R w) = w := by
  have hwy : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hnorm := sphereInv_sub_norm hR hw
  unfold sInv
  simp only [add_sub_cancel_left]
  rw [show ‖(R ^ 2 / ‖w - y‖ ^ 2) • (w - y)‖ = R ^ 2 / ‖w - y‖ by
    simpa [sInv] using hnorm, smul_smul]
  have h1 : R ^ 2 / (R ^ 2 / ‖w - y‖) ^ 2 * (R ^ 2 / ‖w - y‖ ^ 2) = 1 := by
    field_simp [hR.ne', hwy.ne']
  rw [h1, one_smul, add_sub_cancel]
lemma sphereInv_injOn {n : ℕ} (y : Space n) {R : ℝ} (hR : 0 < R) :
    InjOn (sInv y R) ({y}ᶜ) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 := congrArg (sInv y R) heq
  rwa [sphereInv_invol hR hw₁, sphereInv_invol hR hw₂] at h1
lemma sphereInv_dist {n : ℕ} {y w₁ w₂ : Space n} {R : ℝ} (hR : 0 < R)
    (hw₁ : w₁ ≠ y) (hw₂ : w₂ ≠ y) :
    ‖sInv y R w₁ - sInv y R w₂‖ =
      R ^ 2 / (‖w₁ - y‖ * ‖w₂ - y‖) * ‖w₁ - w₂‖ := by
  have h1 : 0 < ‖w₁ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁)
  have h2 : 0 < ‖w₂ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₂)
  set u := w₁ - y
  set v := w₂ - y
  have huv : u - v = w₁ - w₂ := by simp only [u, v]; abel
  have hsq : ‖sInv y R w₁ - sInv y R w₂‖ ^ 2 =
      (R ^ 2 / (‖u‖ * ‖v‖) * ‖u - v‖) ^ 2 := by
    have hdiff : sInv y R w₁ - sInv y R w₂ =
        (R ^ 2 / ‖u‖ ^ 2) • u - (R ^ 2 / ‖v‖ ^ 2) • v := by
      unfold sInv; simp only [u, v]; abel
    rw [hdiff, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ R ^ 2 / ‖u‖ ^ 2),
      Real.norm_of_nonneg (by positivity : 0 ≤ R ^ 2 / ‖v‖ ^ 2),
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    conv_rhs => rw [mul_pow]
    rw [show ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 from norm_sub_sq_real u v]
    field_simp [h1.ne', h2.ne']
    ring
  rw [← huv]
  have hl : 0 ≤ ‖sInv y R w₁ - sInv y R w₂‖ := norm_nonneg _
  have hr : 0 ≤ R ^ 2 / (‖u‖ * ‖v‖) * ‖u - v‖ := by positivity
  nlinarith [hsq]
lemma sphereInv_unitBall_eq {n : ℕ} {y w : Space n} {R : ℝ}
    (hRsq : R ^ 2 = ‖y‖ ^ 2 - 1) (hw : w ≠ y) :
    1 - ‖sInv y R w‖ ^ 2 = (R ^ 2 / ‖w - y‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  have hwy : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  set u := w - y
  set c := R ^ 2 / ‖u‖ ^ 2
  have hnorm_w : ‖w‖ ^ 2 = ‖y‖ ^ 2 + 2 * inner ℝ y u + ‖u‖ ^ 2 := by
    have : w = y + u := by simp only [u]; abel
    conv_lhs => rw [this, norm_add_sq_real]
  have hnorm_T : ‖sInv y R w‖ ^ 2 = ‖y‖ ^ 2 + 2 * c * inner ℝ y u + c ^ 2 * ‖u‖ ^ 2 := by
    unfold sInv
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    simp only [u, c]; ring
  have hc_mul : c * ‖u‖ ^ 2 = R ^ 2 := div_mul_cancel₀ _ (sq_pos_of_pos hwy).ne'
  rw [hnorm_T]
  have h2inn : 2 * inner ℝ y u = ‖w‖ ^ 2 - ‖y‖ ^ 2 - ‖u‖ ^ 2 := by linarith
  calc 1 - (‖y‖ ^ 2 + 2 * c * inner ℝ y u + c ^ 2 * ‖u‖ ^ 2)
      = 1 - ‖y‖ ^ 2 - c * (2 * inner ℝ y u) - c * (c * ‖u‖ ^ 2) := by ring
    _ = -R ^ 2 - c * (‖w‖ ^ 2 - ‖y‖ ^ 2 - ‖u‖ ^ 2) - c * R ^ 2 := by rw [h2inn, hc_mul, hRsq]; ring
    _ = -R ^ 2 - c * (‖w‖ ^ 2 - (R ^ 2 + 1) - ‖u‖ ^ 2) - c * R ^ 2 := by
          have : ‖y‖ ^ 2 = R ^ 2 + 1 := by linarith
          rw [this]
    _ = c * (1 - ‖w‖ ^ 2) + (c * ‖u‖ ^ 2 - R ^ 2) := by ring
    _ = c * (1 - ‖w‖ ^ 2) := by rw [hc_mul]; ring
noncomputable def householderCLM {n : ℕ} (u : Space n) : Space n →L[ℝ] Space n :=
  ContinuousLinearMap.id ℝ (Space n) -
    (2 / ‖u‖ ^ 2) • (innerSL ℝ u).smulRight u
lemma householderCLM_apply {n : ℕ} (u h : Space n) :
    householderCLM u h = h - (2 / ‖u‖ ^ 2 * inner ℝ u h) • u := by
  simp [householderCLM, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
lemma householderCLM_comp_self {n : ℕ} {u : Space n} (hu : u ≠ 0) :
    (householderCLM u).comp (householderCLM u) = ContinuousLinearMap.id ℝ (Space n) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, householderCLM_apply,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : 2 / ‖u‖ ^ 2 * (inner ℝ u h - 2 / ‖u‖ ^ 2 * inner ℝ u h * ‖u‖ ^ 2) =
      -(2 / ‖u‖ ^ 2 * inner ℝ u h) := by
    field_simp [hun.ne']; ring
  rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
lemma abs_det_householderCLM {n : ℕ} {u : Space n} (hu : u ≠ 0) :
    |LinearMap.det (householderCLM u).toLinearMap| = 1 := by
  have hcomp : (householderCLM u).toLinearMap.comp (householderCLM u).toLinearMap = LinearMap.id := by
    have h := congrArg ContinuousLinearMap.toLinearMap (householderCLM_comp_self hu)
    simpa using h
  have hsq : (LinearMap.det (householderCLM u).toLinearMap) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |LinearMap.det (householderCLM u).toLinearMap| ^ 2 = 1 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (LinearMap.det (householderCLM u).toLinearMap)]
noncomputable def sphereInvDeriv {n : ℕ} (y : Space n) (R : ℝ) (w : Space n) :
    Space n →L[ℝ] Space n :=
  (R ^ 2 / ‖w - y‖ ^ 2) • householderCLM (w - y)
lemma hasFDerivAt_sphereInv {n : ℕ} {y w : Space n} (R : ℝ) (hw : w ≠ y) :
    HasFDerivAt (sInv y R) (sphereInvDeriv y R w) w := by
  have hwy : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hsub : HasFDerivAt (fun z : Space n => z - y) (ContinuousLinearMap.id ℝ (Space n)) w :=
    (hasFDerivAt_id w).sub_const y
  have hnsq : HasFDerivAt (fun z : Space n => ‖z - y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (w - y)) w := by
    have h1 := (hasStrictFDerivAt_norm_sq (w - y)).hasFDerivAt.comp w hsub
    refine h1.congr_fderiv ?_
    ext h; simp [nsmul_eq_mul, innerSL_apply_apply]
  have hcoeff : HasFDerivAt (fun z : Space n => R ^ 2 / ‖z - y‖ ^ 2)
      ((-R ^ 2 / ‖w - y‖ ^ 4) • ((2 : ℝ) • innerSL ℝ (w - y))) w := by
    have hinv := ((hasDerivAt_inv (sq_pos_of_pos hwy).ne').comp_hasFDerivAt w hnsq).const_mul (R ^ 2)
    have hfun : (fun z : Space n => R ^ 2 * ((fun t : ℝ => t⁻¹) ∘ fun z => ‖z - y‖ ^ 2) z) =
        fun z => R ^ 2 / ‖z - y‖ ^ 2 := by
      ext z; simp [div_eq_mul_inv]
    rw [hfun] at hinv
    refine hinv.congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hwy.ne']
  have hsmul := hcoeff.smul hsub
  have hadd := (hasFDerivAt_const y w).add hsmul
  refine hadd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro h
  simp only [sphereInvDeriv, householderCLM_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    zero_add, smul_eq_mul]
  conv_rhs => rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  field_simp [hwy.ne']
lemma abs_det_sphereInvDeriv {n : ℕ} {y w : Space n} {R : ℝ} (hR : 0 < R) (hw : w ≠ y) :
    |(sphereInvDeriv y R w).det| = (R ^ 2 / ‖w - y‖ ^ 2) ^ n := by
  have hwy : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  change |LinearMap.det ((R ^ 2 / ‖w - y‖ ^ 2) • (householderCLM (w - y)).toLinearMap)| = _
  rw [LinearMap.det_smul, hdim, abs_mul, abs_det_householderCLM (sub_ne_zero.mpr hw), mul_one,
    abs_of_nonneg (by positivity)]
lemma integral_norm_rpow_annulus {n : ℕ} (hn : 0 < n) {a b α : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun h : Space n => ‖h‖ ^ α) {h : Space n | a ≤ ‖h‖ ∧ ‖h‖ ≤ b} ∧
      ∫ h in {h : Space n | a ≤ ‖h‖ ∧ ‖h‖ ≤ b}, ‖h‖ ^ α =
        (n : ℝ) * (volume : Measure (Space n)).real (ball 0 1) *
          ∫ r in Ioc a b, r ^ ((n : ℝ) - 1 + α) := by
  haveI : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hset_meas : MeasurableSet {h : Space n | a ≤ ‖h‖ ∧ ‖h‖ ≤ b} :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  let g : ℝ → ℝ := fun r => if a ≤ r ∧ r ≤ b then r ^ α else 0
  have hind : ({h : Space n | a ≤ ‖h‖ ∧ ‖h‖ ≤ b}).indicator (fun h : Space n => ‖h‖ ^ α) =
      fun h => g ‖h‖ := by
    ext h
    by_cases hh : a ≤ ‖h‖ ∧ ‖h‖ ≤ b
    · simp [indicator_of_mem hh, g, hh]
    · simp [indicator_of_notMem hh, g, hh]
  have h1d_int : IntegrableOn (fun r : ℝ => r ^ (n - 1) * g r) (Ioi 0) := by
    have hcont : ContinuousOn (fun r : ℝ => r ^ ((n : ℝ) - 1 + α)) (Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id fun r hr => Or.inl (lt_of_lt_of_le ha hr.1).ne'
    have hioc : IntegrableOn (fun r : ℝ => r ^ (n - 1) * g r) (Ioc a b) := by
      refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun r hr => ?_) measurableSet_Ioc
      have hr0 : 0 < r := lt_trans ha hr.1
      dsimp only [g]
      rw [if_pos (show a ≤ r ∧ r ≤ b from ⟨hr.1.le, hr.2⟩), ← Real.rpow_natCast r (n - 1),
        ← Real.rpow_add hr0, Nat.cast_sub hn, Nat.cast_one]
    have hu1 : Ioc 0 a ∪ Ioc a b = Ioc 0 b := Ioc_union_Ioc_eq_Ioc ha.le hab
    have hu2 : Ioc 0 b ∪ Ioi b = Ioi 0 := Ioc_union_Ioi_eq_Ioi (le_trans ha.le hab)
    rw [← hu2, ← hu1]
    refine (IntegrableOn.union ?_ hioc).union ?_
    · refine Integrable.congr integrableOn_zero ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton a))] with r hr hne
      have hlt : r < a := lt_of_le_of_ne hr.2 hne
      simp [g, not_le.mpr hlt]
    · exact IntegrableOn.congr_fun integrableOn_zero
        (fun r hr => by simp [g, not_le.mpr (mem_Ioi.mp hr)]) measurableSet_Ioi
  have hint_g : Integrable (fun h : Space n => g ‖h‖) volume := by
    rw [integrable_fun_norm_addHaar (E := Space n) (μ := volume)]
    simpa [hdim, smul_eq_mul] using h1d_int
  refine ⟨by rwa [← integrable_indicator_iff hset_meas, hind], ?_⟩
  rw [← integral_indicator hset_meas, hind, integral_fun_norm_addHaar (E := Space n) (μ := volume) g,
    hdim]
  simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have hu1 : Ioc 0 a ∪ Ioc a b = Ioc 0 b := Ioc_union_Ioc_eq_Ioc ha.le hab
  have hu2 : Ioc 0 b ∪ Ioi b = Ioi 0 := Ioc_union_Ioi_eq_Ioi (le_trans ha.le hab)
  rw [← hu2, setIntegral_union (s := Ioc 0 b) (t := Ioi b)
    (disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2)
    measurableSet_Ioi (h1d_int.mono_set (by rw [← hu2]; exact subset_union_left))
    (h1d_int.mono_set (by rw [← hu2]; exact subset_union_right))]
  have hzero_hi : ∫ r in Ioi b, r ^ (n - 1) * g r = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun r hr => by simp [g, not_le.mpr (mem_Ioi.mp hr)]
  rw [hzero_hi, add_zero, ← hu1,
    setIntegral_union (s := Ioc 0 a) (t := Ioc a b)
      (disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1)
      measurableSet_Ioc (h1d_int.mono_set (by rw [← hu2, ← hu1]; exact subset_union_left.trans subset_union_left))
      (h1d_int.mono_set (by rw [← hu2, ← hu1]; exact subset_union_right.trans subset_union_left))]
  have hzero_lo : ∫ r in Ioc 0 a, r ^ (n - 1) * g r = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with r hne hr
    have hlt : r < a := lt_of_le_of_ne hr.2 hne
    simp [g, not_le.mpr hlt]
  rw [hzero_lo, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have hr0 : 0 < r := lt_trans ha hr.1
  dsimp only [g]
  rw [if_pos (show a ≤ r ∧ r ≤ b from ⟨hr.1.le, hr.2⟩), ← Real.rpow_natCast r (n - 1),
    ← Real.rpow_add hr0, Nat.cast_sub hn, Nat.cast_one]
lemma pv_shell_diff_tendsto_zero {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {x' : Space n} {F : Space n → ℝ}
    {ρ₀ L C : ℝ} (hρ₀ : 0 < ρ₀) (hL : 0 < L) (hC : 0 < C)
    (hlip : ∀ w, ‖w - x'‖ ≤ ρ₀ → |F x' - F w| ≤ L * ‖w - x'‖)
    (S : ℝ → Set (Space n))
    (hS_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MeasurableSet (S ε))
    (hS_symm : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      symmDiff (S ε) {w : Space n | ε < ‖w - x'‖} ⊆
        {w : Space n | ε * (1 - C * ε) ≤ ‖w - x'‖ ∧ ‖w - x'‖ ≤ ε * (1 + C * ε)})
    (hInt_std : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun w : Space n => (F x' - F w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s))
        {w : Space n | ε < ‖w - x'‖})
    (hInt_S : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun w : Space n => (F x' - F w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s)) (S ε)) :
    Tendsto (fun ε =>
      (∫ w in S ε, (F x' - F w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s)) -
        (∫ w in {w : Space n | ε < ‖w - x'‖}, (F x' - F w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s)))
      (𝓝[>] 0) (𝓝 0) := by
  let g : Space n → ℝ := fun w => (F x' - F w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s)
  set K := L * (n : ℝ) * (volume : Measure (Space n)).real (ball 0 1) * (2 * C) * 2 ^ (2 * s)
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(∫ w in S ε, g w) - (∫ w in {w : Space n | ε < ‖w - x'‖}, g w)| ≤ K * ε ^ (2 - 2 * s) := by
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < ε ∧ C * ε < 1 / 2 ∧ 2 * ε ≤ ρ₀ := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity : (0 : ℝ) < 1 / (2 * C)) (by positivity : (0 : ℝ) < ρ₀ / 2))]
        with ε hε
      refine ⟨hε.1, ?_, ?_⟩
      · have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp (lt_of_lt_of_le hε.2 (min_le_left _ _))
        nlinarith
      · have := lt_of_lt_of_le hε.2 (min_le_right _ _)
        linarith
    filter_upwards [hS_meas, hS_symm, hInt_std, hInt_S, hsmall] with ε hSm hSsym hI1 hI2 ⟨hε, hCε, h2ε⟩
    have hstd_meas : MeasurableSet {w : Space n | ε < ‖w - x'‖} :=
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
    set A := {w : Space n | ε * (1 - C * ε) ≤ ‖w - x'‖ ∧ ‖w - x'‖ ≤ ε * (1 + C * ε)}
    have hA_meas : MeasurableSet A :=
      (measurableSet_le measurable_const (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).inter
        (measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable measurable_const)
    have ha : 0 < ε * (1 - C * ε) := mul_pos hε (by linarith)
    have hab : ε * (1 - C * ε) ≤ ε * (1 + C * ε) := by nlinarith [mul_pos hC hε]
    have hA_dom_tr : IntegrableOn (fun h : Space n => L * ‖h‖ ^ (1 - ((n : ℝ) + 2 * s)))
        {h : Space n | ε * (1 - C * ε) ≤ ‖h‖ ∧ ‖h‖ ≤ ε * (1 + C * ε)} :=
      (integral_norm_rpow_annulus hn ha hab).1.const_mul L
    have hA_dom : IntegrableOn (fun w : Space n => L * ‖w - x'‖ ^ (1 - ((n : ℝ) + 2 * s))) A :=
      integrableOn_comp_sub_right
        ((measurableSet_le measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)) hA_dom_tr x'
    have hdiff_eq : (∫ w in S ε, g w) - (∫ w in {w : Space n | ε < ‖w - x'‖}, g w) =
        ∫ w, ((S ε).indicator g w - ({w : Space n | ε < ‖w - x'‖}).indicator g w) := by
      rw [← integral_indicator hSm, ← integral_indicator hstd_meas,
        ← integral_sub ((integrable_indicator_iff hSm).mpr hI2)
          ((integrable_indicator_iff hstd_meas).mpr hI1)]
    have hpt_le : ∀ w, ‖(S ε).indicator g w - ({w : Space n | ε < ‖w - x'‖}).indicator g w‖ ≤
        A.indicator (fun w => L * ‖w - x'‖ ^ (1 - ((n : ℝ) + 2 * s))) w := by
      intro w
      by_cases hw1 : w ∈ S ε <;> by_cases hw2 : w ∈ {w : Space n | ε < ‖w - x'‖}
      · simp [indicator_of_mem hw1, indicator_of_mem hw2]
        exact indicator_nonneg (fun _ _ => by positivity) w
      · have hwA : w ∈ A := hSsym (Or.inl ⟨hw1, hw2⟩)
        simp only [indicator_of_mem hw1, indicator_of_notMem hw2, sub_zero, indicator_of_mem hwA]
        have hwn : 0 < ‖w - x'‖ := lt_of_lt_of_le ha hwA.1
        have hwρ : ‖w - x'‖ ≤ ρ₀ := le_trans hwA.2 (by nlinarith)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hwn _)]
        calc |F x' - F w| / ‖w - x'‖ ^ ((n : ℝ) + 2 * s)
            ≤ (L * ‖w - x'‖) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s) :=
              div_le_div_of_nonneg_right (hlip w hwρ) (Real.rpow_nonneg hwn.le _)
          _ = L * (‖w - x'‖ ^ (1 : ℝ) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s)) := by rw [Real.rpow_one]; ring
          _ = L * ‖w - x'‖ ^ (1 - ((n : ℝ) + 2 * s)) := by rw [← Real.rpow_sub hwn]
      · have hwA : w ∈ A := hSsym (Or.inr ⟨hw2, hw1⟩)
        simp only [indicator_of_notMem hw1, indicator_of_mem hw2, zero_sub, norm_neg, indicator_of_mem hwA]
        have hwn : 0 < ‖w - x'‖ := lt_of_lt_of_le ha hwA.1
        have hwρ : ‖w - x'‖ ≤ ρ₀ := le_trans hwA.2 (by nlinarith)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hwn _)]
        calc |F x' - F w| / ‖w - x'‖ ^ ((n : ℝ) + 2 * s)
            ≤ (L * ‖w - x'‖) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s) :=
              div_le_div_of_nonneg_right (hlip w hwρ) (Real.rpow_nonneg hwn.le _)
          _ = L * (‖w - x'‖ ^ (1 : ℝ) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s)) := by rw [Real.rpow_one]; ring
          _ = L * ‖w - x'‖ ^ (1 - ((n : ℝ) + 2 * s)) := by rw [← Real.rpow_sub hwn]
      · simp [indicator_of_notMem hw1, indicator_of_notMem hw2]
        exact indicator_nonneg (fun _ _ => by positivity) w
    have hnorm_le : |(∫ w in S ε, g w) - (∫ w in {w : Space n | ε < ‖w - x'‖}, g w)| ≤
        ∫ w in A, L * ‖w - x'‖ ^ (1 - ((n : ℝ) + 2 * s)) := by
      rw [hdiff_eq, ← Real.norm_eq_abs, ← integral_indicator hA_meas]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((integrable_indicator_iff hA_meas).mpr hA_dom) (Eventually.of_forall hpt_le)
    refine hnorm_le.trans ?_
    have htr_eq : ∫ w in A, L * ‖w - x'‖ ^ (1 - ((n : ℝ) + 2 * s)) =
        L * ∫ h in {h : Space n | ε * (1 - C * ε) ≤ ‖h‖ ∧ ‖h‖ ≤ ε * (1 + C * ε)},
          ‖h‖ ^ (1 - ((n : ℝ) + 2 * s)) := by
      rw [integral_const_mul]
      congr 1
      have hA0_meas : MeasurableSet
          {h : Space n | ε * (1 - C * ε) ≤ ‖h‖ ∧ ‖h‖ ≤ ε * (1 + C * ε)} :=
        (measurableSet_le measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)
      have := integral_sub_right_eq_self (μ := (volume : Measure (Space n)))
        (fun h : Space n => ({h : Space n | ε * (1 - C * ε) ≤ ‖h‖ ∧ ‖h‖ ≤ ε * (1 + C * ε)}).indicator
          (fun z => ‖z‖ ^ (1 - ((n : ℝ) + 2 * s))) h) x'
      rw [← integral_indicator hA_meas, ← integral_indicator hA0_meas]
      simpa [A, indicator] using this
    rw [htr_eq, (integral_norm_rpow_annulus hn ha hab).2]
    have hexp : (n : ℝ) - 1 + (1 - ((n : ℝ) + 2 * s)) = -(2 * s) := by ring
    rw [hexp]
    have h1d_le : ∫ r in Ioc (ε * (1 - C * ε)) (ε * (1 + C * ε)), r ^ (-(2 * s)) ≤
        (2 * C * ε ^ 2) * (ε / 2) ^ (-(2 * s)) := by
      have hcont : ContinuousOn (fun r : ℝ => r ^ (-(2 * s))) (Icc (ε * (1 - C * ε)) (ε * (1 + C * ε))) :=
        ContinuousOn.rpow_const continuousOn_id fun r hr => Or.inl (lt_of_lt_of_le ha hr.1).ne'
      have hmono := setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (integrableOn_const (μ := (volume : Measure ℝ)) (C := (ε / 2) ^ (-(2 * s)))
          (hs := (measure_Ioc_lt_top (μ := (volume : Measure ℝ))).ne)) measurableSet_Ioc fun r hr => by
        have hr_lo : ε / 2 ≤ r := by nlinarith [hr.1]
        rw [Real.rpow_neg (lt_of_lt_of_le (by positivity) hr_lo).le,
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hr_lo (by linarith))
      refine hmono.trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      have : ε * (1 + C * ε) - ε * (1 - C * ε) = 2 * C * ε ^ 2 := by ring
      rw [this]
    have hvol_nn : 0 ≤ (n : ℝ) * (volume : Measure (Space n)).real (ball 0 1) := by positivity
    have hpow_simp : ε ^ 2 * (ε / 2) ^ (-(2 * s)) = 2 ^ (2 * s) * ε ^ (2 - 2 * s) := by
      rw [Real.div_rpow hε.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, ← mul_assoc, mul_comm (ε ^ 2 * ε ^ (-(2 * s))),
        ← Real.rpow_natCast ε 2, ← Real.rpow_add hε, Nat.cast_ofNat, ← sub_eq_add_neg]
    calc L * ((n : ℝ) * (volume : Measure (Space n)).real (ball 0 1) *
            ∫ r in Ioc (ε * (1 - C * ε)) (ε * (1 + C * ε)), r ^ (-(2 * s)))
        ≤ L * ((n : ℝ) * (volume : Measure (Space n)).real (ball 0 1) *
            ((2 * C * ε ^ 2) * (ε / 2) ^ (-(2 * s)))) := by gcongr
      _ = L * (n : ℝ) * (volume : Measure (Space n)).real (ball 0 1) * (2 * C) *
            (ε ^ 2 * (ε / 2) ^ (-(2 * s))) := by ring
      _ = K * ε ^ (2 - 2 * s) := by rw [hpow_simp]; simp only [K]; ring
  refine squeeze_zero_norm' hbound ?_
  have hc := (Real.continuousAt_rpow_const (0 : ℝ) (2 - 2 * s) (Or.inr (by linarith))).tendsto
  rw [Real.zero_rpow (by linarith)] at hc
  simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul K
private lemma riesz_integrableOn_outside {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {x' y : Space n} (hxy : x' ≠ y) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun w : Space n => (‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) /
      ‖x' - w‖ ^ ((n : ℝ) + 2 * s)) {w : Space n | ε < ‖w - x'‖} := by
  haveI : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  set R := ‖x' - y‖
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have h1 : IntegrableOn (fun w : Space n => ‖x' - y‖ ^ (2 * s - (n : ℝ)) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s))
      {w : Space n | ε < ‖w - x'‖} := by
    have hrad : IntegrableOn (fun h : Space n => ‖h‖ ^ (-((n : ℝ) + 2 * s))) {h : Space n | ε < ‖h‖} := by
      have hopen : MeasurableSet {h : Space n | ε < ‖h‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
      rw [← integrable_indicator_iff hopen]
      have := (integrable_fun_norm_addHaar (E := Space n) (μ := volume)
        (f := fun r : ℝ => if ε < r then r ^ (-((n : ℝ) + 2 * s)) else 0)).mpr ?_
      · refine this.congr (Eventually.of_forall fun h => ?_)
        by_cases hh : ε < ‖h‖ <;> simp [indicator, hh]
      · rw [hdim]
        have hdecomp : Ioi (0 : ℝ) = Ioc 0 ε ∪ Ioi ε := (Ioc_union_Ioi_eq_Ioi hε.le).symm
        rw [hdecomp]
        refine IntegrableOn.union ?_ ?_
        · exact integrableOn_zero.congr_fun (fun r hr => by simp [not_lt.mpr hr.2]) measurableSet_Ioc
        · have hi := integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (c := ε) (by linarith) hε
          refine IntegrableOn.congr_fun hi (fun r hr => ?_) measurableSet_Ioi
          have hr0 : 0 < r := lt_trans hε hr
          rw [if_pos (mem_Ioi.mp hr), smul_eq_mul, ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr0]
          congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
    have htr : IntegrableOn (fun w : Space n => R ^ (2 * s - (n : ℝ)) * ‖w - x'‖ ^ (-((n : ℝ) + 2 * s)))
        {w : Space n | ε < ‖w - x'‖} :=
      integrableOn_comp_sub_right (isOpen_lt continuous_const continuous_norm).measurableSet
        (hrad.const_mul (R ^ (2 * s - (n : ℝ)))) x'
    refine IntegrableOn.congr_fun htr (fun w hw => ?_)
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
    have hwn : 0 < ‖w - x'‖ := lt_trans hε hw
    rw [norm_sub_rev x' w, Real.rpow_neg hwn.le, div_eq_mul_inv]
  have h2 : IntegrableOn (fun w : Space n => ‖w - y‖ ^ (2 * s - (n : ℝ)) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s))
      {w : Space n | ε < ‖w - x'‖} := by
    have hnear_y : IntegrableOn (fun w : Space n => ‖w - y‖ ^ (2 * s - (n : ℝ)) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s))
        ({w : Space n | ε < ‖w - x'‖} ∩ ball y (R / 2)) := by
      have hdom_tr : IntegrableOn (fun h : Space n => (R / 2) ^ (-((n : ℝ) + 2 * s)) * ‖h‖ ^ (2 * s - (n : ℝ)))
          (ball (0 : Space n) (R / 2)) := by
        have hrad := (integrableOn_fun_norm_addHaar (E := Space n) (μ := volume)
          (f := fun r : ℝ => r ^ (2 * s - (n : ℝ))) (r := R / 2)).mpr ?_
        · exact hrad.const_mul _
        · rw [hdim, ← integrableOn_Ioc_iff_integrableOn_Ioo]
          have hi : IntegrableOn (fun r : ℝ => r ^ (2 * s - 1)) (Ioc 0 (R / 2)) :=
            (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * s - 1)).1
          refine hi.congr_fun (fun r hr => ?_) measurableSet_Ioc
          rw [smul_eq_mul, ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr.1]
          congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
      have hdom : IntegrableOn (fun w : Space n => (R / 2) ^ (-((n : ℝ) + 2 * s)) * ‖w - y‖ ^ (2 * s - (n : ℝ)))
          (ball y (R / 2)) := by
        have himg : (fun w : Space n => w - y) ⁻¹' ball (0 : Space n) (R / 2) = ball y (R / 2) := by
          ext w; simp [mem_ball, dist_eq_norm]
        rw [← himg]; exact integrableOn_comp_sub_right measurableSet_ball hdom_tr y
      refine (hdom.mono_set inter_subset_right).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem
        ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet.inter
          measurableSet_ball)] with w ⟨_, hwy⟩
      rw [mem_ball, dist_eq_norm] at hwy
      have hwx : R / 2 ≤ ‖x' - w‖ := by
        have := norm_sub_norm_le (x' - y) (w - y)
        rw [show (x' - y) - (w - y) = x' - w by abel] at this
        linarith
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
        mul_comm ((R / 2) ^ ((n : ℝ) + 2 * s))⁻¹, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        (Real.rpow_le_rpow (by positivity) hwx (by positivity))
    have hmid : IntegrableOn (fun w : Space n => ‖w - y‖ ^ (2 * s - (n : ℝ)) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s))
        ({w : Space n | ε < ‖w - x'‖} ∩ (closedBall y (2 * R) \ ball y (R / 2))) := by
      have hbd : ∀ w ∈ {w : Space n | ε < ‖w - x'‖} ∩ (closedBall y (2 * R) \ ball y (R / 2)),
          ‖‖w - y‖ ^ (2 * s - (n : ℝ)) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s)‖ ≤
            max ((R / 2) ^ (2 * s - (n : ℝ))) ((2 * R) ^ (2 * s - (n : ℝ))) / ε ^ ((n : ℝ) + 2 * s) := by
        intro w ⟨hwx, hhi, hlo⟩
        rw [mem_closedBall, dist_eq_norm] at hhi
        rw [mem_ball, dist_eq_norm, not_lt] at hlo
        rw [Real.norm_of_nonneg (by positivity)]
        refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
        · by_cases hexp : 0 ≤ 2 * s - (n : ℝ)
          · exact le_trans (Real.rpow_le_rpow (by positivity) hhi hexp) (le_max_right _ _)
          · push Not at hexp
            exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hlo hexp.le) (le_max_left _ _)
        · rw [norm_sub_rev]; exact Real.rpow_le_rpow hε.le hwx.le (by positivity)
      have hfin : volume ({w : Space n | ε < ‖w - x'‖} ∩ (closedBall y (2 * R) \ ball y (R / 2))) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_closedBall_lt_top.ne
          (measure_mono (inter_subset_right.trans diff_subset))
      refine (integrableOn_const
        (C := max ((R / 2) ^ (2 * s - (n : ℝ))) ((2 * R) ^ (2 * s - (n : ℝ))) / ε ^ ((n : ℝ) + 2 * s))
        (hs := hfin)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem
        ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet.inter
          (measurableSet_closedBall.diff measurableSet_ball))] with w hw
      exact hbd w hw
    have hfar : IntegrableOn (fun w : Space n => ‖w - y‖ ^ (2 * s - (n : ℝ)) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s))
        ({w : Space n | ε < ‖w - x'‖} ∩ (closedBall y (2 * R))ᶜ) := by
      have hrad : IntegrableOn (fun h : Space n => 2 ^ ((n : ℝ) + 2 * s) * ‖h‖ ^ (-(2 * (n : ℝ))))
          {h : Space n | 2 * R < ‖h‖} := by
        have hopen : MeasurableSet {h : Space n | 2 * R < ‖h‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
        rw [← integrable_indicator_iff hopen]
        have := (integrable_fun_norm_addHaar (E := Space n) (μ := volume)
          (f := fun r : ℝ => if 2 * R < r then 2 ^ ((n : ℝ) + 2 * s) * r ^ (-(2 * (n : ℝ))) else 0)).mpr ?_
        · refine this.congr (Eventually.of_forall fun h => ?_)
          by_cases hh : 2 * R < ‖h‖ <;> simp [indicator, hh]
        · rw [hdim]
          have hdecomp : Ioi (0 : ℝ) = Ioc 0 (2 * R) ∪ Ioi (2 * R) := (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
          rw [hdecomp]
          refine IntegrableOn.union ?_ ?_
          · exact integrableOn_zero.congr_fun (fun r hr => by simp [not_lt.mpr hr.2]) measurableSet_Ioc
          · have hlt : -((n : ℝ) + 1) < -1 := by
              have : (1 : ℝ) ≤ n := by exact_mod_cast hn
              linarith
            have hi := (integrableOn_Ioi_rpow_of_lt (c := 2 * R) hlt (by positivity)).const_mul (2 ^ ((n : ℝ) + 2 * s))
            refine IntegrableOn.congr_fun hi (fun r hr => ?_) measurableSet_Ioi
            have hr0 : 0 < r := lt_trans (by positivity) hr
            rw [if_pos (mem_Ioi.mp hr), smul_eq_mul, ← mul_assoc, mul_comm (r ^ (n - 1)), mul_assoc,
              ← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr0]
            congr 2; rw [Nat.cast_sub hn, Nat.cast_one]; ring
      have hdom : IntegrableOn (fun w : Space n => 2 ^ ((n : ℝ) + 2 * s) * ‖w - y‖ ^ (-(2 * (n : ℝ))))
          (closedBall y (2 * R))ᶜ := by
        have himg : (fun w : Space n => w - y) ⁻¹' {h : Space n | 2 * R < ‖h‖} = (closedBall y (2 * R))ᶜ := by
          ext w; simp [mem_closedBall, dist_eq_norm]
        rw [← himg]
        exact integrableOn_comp_sub_right (isOpen_lt continuous_const continuous_norm).measurableSet hrad y
      refine (hdom.mono_set inter_subset_right).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem
        ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet.inter
          measurableSet_closedBall.compl)] with w ⟨_, hfar_w⟩
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hfar_w
      have hwy0 : 0 < ‖w - y‖ := lt_trans (by positivity) hfar_w
      have hwx : ‖w - y‖ / 2 ≤ ‖x' - w‖ := by
        have := norm_sub_norm_le (w - y) (x' - y)
        rw [show (w - y) - (x' - y) = w - x' by abel, norm_sub_rev w x'] at this
        linarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖w - y‖ ^ (2 * s - (n : ℝ)) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s)
          ≤ ‖w - y‖ ^ (2 * s - (n : ℝ)) / (‖w - y‖ / 2) ^ ((n : ℝ) + 2 * s) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hwy0.le _) (by positivity)
              (Real.rpow_le_rpow (by positivity) hwx (by positivity))
        _ = 2 ^ ((n : ℝ) + 2 * s) * ‖w - y‖ ^ (-(2 * (n : ℝ))) := by
            rw [Real.div_rpow hwy0.le (by norm_num : (0 : ℝ) ≤ 2), div_div_eq_mul_div, mul_comm,
              mul_div_assoc, ← Real.rpow_sub hwy0]
            congr 2; ring
    have hunion : {w : Space n | ε < ‖w - x'‖} =
        ({w : Space n | ε < ‖w - x'‖} ∩ ball y (R / 2)) ∪
          ({w : Space n | ε < ‖w - x'‖} ∩ (closedBall y (2 * R) \ ball y (R / 2))) ∪
          ({w : Space n | ε < ‖w - x'‖} ∩ (closedBall y (2 * R))ᶜ) := by
      ext w; simp only [mem_union, mem_inter_iff, mem_diff, mem_compl_iff]
      tauto
    rw [hunion]
    exact (hnear_y.union hmid).union hfar
  refine (h1.sub h2).congr_fun (fun w _ => ?_)
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
  exact (sub_div _ _ _).symm
theorem riesz_pv_eq_zero {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {x' y : Space n} (hxy : x' ≠ y) :
    Tendsto (fun ε : ℝ =>
      ∫ w in {w : Space n | ε < ‖w - x'‖},
        (‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) /
          ‖x' - w‖ ^ ((n : ℝ) + 2 * s)) (𝓝[>] 0) (𝓝 0) := by
  set R := ‖x' - y‖
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let T := sInv y R
  have hTx' : T x' = x' := by
    unfold T sInv
    rw [div_self (sq_pos_of_pos hR).ne', one_smul, add_sub_cancel]
  let g : Space n → ℝ := fun w =>
    (R ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s)
  let S : ℝ → Set (Space n) := fun ε => {w : Space n | w ≠ y ∧ ε * ‖w - y‖ / R < ‖w - x'‖}
  have hS_meas_all : ∀ ε : ℝ, MeasurableSet (S ε) := fun ε =>
    (measurableSet_singleton y).compl.inter
      (isOpen_lt ((continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))).div_const R)
        (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
  have himg_all : ∀ ε > 0, T '' S ε = {z : Space n | ε < ‖z - x'‖} \ {y} := fun ε hε => by
    ext z
    constructor
    · rintro ⟨w, ⟨hwy, hlt⟩, rfl⟩
      refine ⟨?_, sphereInv_ne hR hwy⟩
      change ε < ‖T w - x'‖
      rw [← hTx', sphereInv_dist hR hwy hxy]
      have hwn : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy)
      have hlt' : ε * ‖w - y‖ < R * ‖w - x'‖ := by have := (div_lt_iff₀ hR).mp hlt; linarith
      calc ε = (ε * ‖w - y‖) / ‖w - y‖ := by field_simp [hwn.ne']
        _ < (R * ‖w - x'‖) / ‖w - y‖ := div_lt_div_of_pos_right hlt' hwn
        _ = R ^ 2 / (‖w - y‖ * R) * ‖w - x'‖ := by field_simp [hR.ne', hwn.ne']
    · rintro ⟨hz, hzy⟩
      have hzy' : z ≠ y := hzy
      refine ⟨T z, ⟨sphereInv_ne hR hzy', ?_⟩, sphereInv_invol hR hzy'⟩
      have hzn : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy')
      have hdist : ‖T z - x'‖ = R / ‖z - y‖ * ‖z - x'‖ := by
        conv_lhs => rw [← hTx']
        rw [sphereInv_dist hR hzy' hxy, show ‖x' - y‖ = R from rfl]
        field_simp [hR.ne', hzn.ne']
      rw [sphereInv_sub_norm hR hzy', hdist]
      calc ε * (R ^ 2 / ‖z - y‖) / R = R / ‖z - y‖ * ε := by field_simp [hR.ne', hzn.ne']
        _ < R / ‖z - y‖ * ‖z - x'‖ := mul_lt_mul_of_pos_left hz (by positivity)
  have hodd_pt : ∀ ε > 0, ∀ w ∈ S ε,
      |(sphereInvDeriv y R w).det| • g (T w) = -g w := fun ε hε w hw => by
    have hwy : w ≠ y := hw.1
    have hwn : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy)
    rw [abs_det_sphereInvDeriv hR hwy, smul_eq_mul]
    have hnorm_T : ‖T w - y‖ = R ^ 2 / ‖w - y‖ := sphereInv_sub_norm hR hwy
    have hdist_T : ‖x' - T w‖ = R / ‖w - y‖ * ‖x' - w‖ := by
      rw [norm_sub_rev x' (T w)]
      conv_lhs => rw [← hTx']
      rw [sphereInv_dist hR hwy hxy, show ‖x' - y‖ = R from rfl, norm_sub_rev w x']
      field_simp [hR.ne', hwn.ne']
    have hwx_pos : 0 < ‖x' - w‖ := by
      rw [norm_sub_rev]; exact lt_trans (by positivity : 0 < ε * ‖w - y‖ / R) hw.2
    simp only [g, hnorm_T, hdist_T]
    rw [show (R / ‖w - y‖ * ‖x' - w‖) ^ ((n : ℝ) + 2 * s) =
          (R / ‖w - y‖) ^ ((n : ℝ) + 2 * s) * ‖x' - w‖ ^ ((n : ℝ) + 2 * s) from
        Real.mul_rpow (by positivity) hwx_pos.le,
      Real.div_rpow hR.le hwn.le,
      Real.div_rpow (sq_nonneg R) hwn.le,
      show (R ^ 2) ^ (2 * s - (n : ℝ)) = R ^ (4 * s - 2 * (n : ℝ)) by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]; ring_nf,
      show (R ^ 2 / ‖w - y‖ ^ 2) ^ n = R ^ (2 * (n : ℝ)) / ‖w - y‖ ^ (2 * (n : ℝ)) by
        rw [div_pow, ← pow_mul, ← pow_mul, ← Real.rpow_natCast R (2 * n), ← Real.rpow_natCast ‖w - y‖ (2 * n)]
        push_cast; rfl]
    have hRne1 : R ^ ((n : ℝ) + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    have hwne1 : ‖w - y‖ ^ ((n : ℝ) + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hwn _).ne'
    have hwne2 : ‖w - y‖ ^ (2 * (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hwn _).ne'
    have hwne3 : ‖w - y‖ ^ (2 * s - (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hwn _).ne'
    have hwxne : ‖x' - w‖ ^ ((n : ℝ) + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hwx_pos _).ne'
    have h1 : R ^ (2 * (n : ℝ)) / R ^ ((n : ℝ) + 2 * s) = R ^ ((n : ℝ) - 2 * s) := by
      rw [← Real.rpow_sub hR]; congr 1; ring
    have h2 : ‖w - y‖ ^ ((n : ℝ) + 2 * s) / ‖w - y‖ ^ (2 * (n : ℝ)) = ‖w - y‖ ^ (2 * s - (n : ℝ)) := by
      rw [← Real.rpow_sub hwn]; congr 1; ring
    have h3 : R ^ ((n : ℝ) - 2 * s) * R ^ (2 * s - (n : ℝ)) = 1 := by
      rw [← Real.rpow_add hR, show ((n : ℝ) - 2 * s) + (2 * s - (n : ℝ)) = 0 by ring, Real.rpow_zero]
    have h4 : R ^ ((n : ℝ) - 2 * s) * R ^ (4 * s - 2 * (n : ℝ)) = R ^ (2 * s - (n : ℝ)) := by
      rw [← Real.rpow_add hR]; congr 1; ring
    have hfac : R ^ (2 * (n : ℝ)) / ‖w - y‖ ^ (2 * (n : ℝ)) *
        ((R ^ (2 * s - (n : ℝ)) - R ^ (4 * s - 2 * (n : ℝ)) / ‖w - y‖ ^ (2 * s - (n : ℝ))) /
          (R ^ ((n : ℝ) + 2 * s) / ‖w - y‖ ^ ((n : ℝ) + 2 * s) * ‖x' - w‖ ^ ((n : ℝ) + 2 * s))) =
        (R ^ ((n : ℝ) - 2 * s) * ‖w - y‖ ^ (2 * s - (n : ℝ))) *
          (R ^ (2 * s - (n : ℝ)) - R ^ (4 * s - 2 * (n : ℝ)) / ‖w - y‖ ^ (2 * s - (n : ℝ))) /
            ‖x' - w‖ ^ ((n : ℝ) + 2 * s) := by
      rw [← h1, ← h2]; field_simp [hRne1, hwne1, hwne2, hwne3, hwxne]
    rw [hfac, mul_sub, ← neg_div]
    congr 1
    have ht1 : R ^ ((n : ℝ) - 2 * s) * ‖w - y‖ ^ (2 * s - (n : ℝ)) * R ^ (2 * s - (n : ℝ)) =
        ‖w - y‖ ^ (2 * s - (n : ℝ)) := by rw [mul_right_comm, h3, one_mul]
    have ht2 : R ^ ((n : ℝ) - 2 * s) * ‖w - y‖ ^ (2 * s - (n : ℝ)) *
        (R ^ (4 * s - 2 * (n : ℝ)) / ‖w - y‖ ^ (2 * s - (n : ℝ))) = R ^ (2 * s - (n : ℝ)) := by
      rw [mul_div_assoc', mul_right_comm (R ^ ((n : ℝ) - 2 * s)), h4, mul_div_cancel_right₀ _ hwne3]
    rw [ht1, ht2]; ring
  have hS_int_all : ∀ ε > 0, IntegrableOn g (S ε) := fun ε hε => by
    have h1 : IntegrableOn g (T '' S ε) := by
      rw [himg_all ε hε]; exact (riesz_integrableOn_outside hn hs0 hs1 hxy hε).mono_set diff_subset
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hS_meas_all ε)
      (fun w hw => (hasFDerivAt_sphereInv R hw.1).hasFDerivWithinAt)
      ((sphereInv_injOn y hR).mono (fun w hw => hw.1))] at h1
    refine IntegrableOn.congr_fun h1.neg (fun w hw => ?_) (hS_meas_all ε)
    change -(|(sphereInvDeriv y R w).det| • g (T w)) = g w
    rw [hodd_pt ε hε w hw, neg_neg]
  have hodd : ∀ ε > 0, (∫ z in {z : Space n | ε < ‖z - x'‖}, g z) = -(∫ w in S ε, g w) := by
    intro ε hε
    rw [← setIntegral_diff_singleton_eq hn g {z : Space n | ε < ‖z - x'‖} y, ← himg_all ε hε,
      integral_image_eq_integral_abs_det_fderiv_smul volume (hS_meas_all ε)
        (fun w hw => (hasFDerivAt_sphereInv R hw.1).hasFDerivWithinAt)
        ((sphereInv_injOn y hR).mono (fun w hw => hw.1)),
      ← integral_neg]
    refine setIntegral_congr_fun (hS_meas_all ε) fun w hw => hodd_pt ε hε w hw
  let S' : ℝ → Set (Space n) := fun ε => S ε ∪ {y}
  have hS'_int_eq : ∀ ε > 0, (∫ w in S' ε, g w) = ∫ w in S ε, g w := fun ε hε => by
    have hdisj : Disjoint (S ε) {y} := disjoint_singleton_right.mpr fun h => h.1 rfl
    rw [setIntegral_union hdisj (measurableSet_singleton y) (hS_int_all ε hε) (integrableOn_singleton_space hn g y)]
    simp [volume_singleton_space hn y]
  have hS'_symm : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      symmDiff (S' ε) {w : Space n | ε < ‖w - x'‖} ⊆
        {w : Space n | ε * (1 - (2 / R) * ε) ≤ ‖w - x'‖ ∧ ‖w - x'‖ ≤ ε * (1 + (2 / R) * ε)} := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < R / 4)] with ε ⟨hε, hεR⟩
    intro w hw
    have htri1 : ‖w - y‖ ≤ R + ‖w - x'‖ := by
      have := norm_add_le (w - x') (x' - y)
      rw [show (w - x') + (x' - y) = w - y by abel] at this; linarith
    have htri2 : R - ‖w - x'‖ ≤ ‖w - y‖ := by
      have := norm_sub_norm_le (x' - y) (x' - w)
      rw [show (x' - y) - (x' - w) = w - y by abel, norm_sub_rev x' w] at this; linarith
    rcases hw with ⟨hwS', hle⟩ | ⟨hgt, hnot⟩
    · simp only [mem_setOf_eq, not_lt] at hle
      have hwy : w ≠ y := by
        intro h; subst h; rw [norm_sub_rev] at hle; linarith
      have hlt : ε * ‖w - y‖ / R < ‖w - x'‖ := by
        rcases hwS' with h | h
        · exact h.2
        · exact absurd h hwy
      have h1 : ε * (1 - (2 / R) * ε) ≤ ‖w - x'‖ := by
        have hlo : R - ε ≤ ‖w - y‖ := by linarith
        have hlt2 : ε * (R - ε) / R ≤ ε * ‖w - y‖ / R :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hε.le) hR.le
        have : ε * (1 - (2 / R) * ε) ≤ ε * (R - ε) / R := by
          field_simp [hR.ne']; nlinarith [sq_nonneg ε]
        linarith
      exact ⟨h1, by nlinarith⟩
    · simp only [mem_setOf_eq] at hgt
      have hwy : w ≠ y := fun h => hnot (Or.inr h)
      have hle : ‖w - x'‖ ≤ ε * ‖w - y‖ / R := by
        by_contra hlt; push Not at hlt; exact hnot (Or.inl ⟨hwy, hlt⟩)
      have hhi : ‖w - x'‖ ≤ ε * (1 + (2 / R) * ε) := by
        have h1 : ‖w - x'‖ ≤ ε * (R + ‖w - x'‖) / R :=
          hle.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri1 hε.le) hR.le)
        have h2 : (1 - ε / R) * ‖w - x'‖ ≤ ε := by
          have : R * ‖w - x'‖ ≤ ε * (R + ‖w - x'‖) := by have := (le_div_iff₀ hR).mp h1; linarith
          field_simp [hR.ne']; nlinarith
        have h3 : (1 - ε / R) * (ε * (1 + (2 / R) * ε)) ≥ ε := by
          field_simp [hR.ne']; nlinarith [sq_nonneg ε]
        have hpos : 0 < 1 - ε / R := by
          rw [sub_pos, div_lt_one hR]; linarith
        nlinarith
      exact ⟨by nlinarith, hhi⟩
  let F : Space n → ℝ := fun w => ‖w - y‖ ^ (2 * s - (n : ℝ))
  have hF_C1 : ContDiffOn ℝ 1 F (ball x' (3 * R / 4)) := by
    have hnsq : ContDiffOn ℝ 1 (fun w : Space n => ‖w - y‖ ^ 2) (ball x' (3 * R / 4)) :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffOn
    have hpos : ∀ w ∈ ball x' (3 * R / 4), ‖w - y‖ ^ 2 ≠ 0 := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      have hlb : R / 4 < ‖w - y‖ := by
        have := norm_sub_norm_le (x' - y) (x' - w)
        rw [show (x' - y) - (x' - w) = w - y by abel, norm_sub_rev x' w] at this; linarith
      exact (sq_pos_of_pos (lt_trans (by positivity) hlb)).ne'
    refine (hnsq.rpow_const_of_ne hpos (p := (2 * s - (n : ℝ)) / 2)).congr fun w _ => ?_
    dsimp only [F]
    rw [← Real.rpow_natCast ‖w - y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hcont_df : ContinuousOn (fderiv ℝ F) (closedBall x' (R / 2)) := by
    have hsub : closedBall x' (R / 2) ⊆ ball x' (3 * R / 4) := by
      intro w hw; rw [mem_closedBall] at hw; rw [mem_ball]; linarith
    exact (hF_C1.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr
      (fun w hw => (fderivWithin_of_isOpen isOpen_ball hw).symm) |>.mono hsub
  obtain ⟨L0, hL0⟩ := (isCompact_closedBall x' (R / 2)).exists_bound_of_continuousOn hcont_df
  set L := max L0 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlip : ∀ w, ‖w - x'‖ ≤ R / 2 → |F x' - F w| ≤ L * ‖w - x'‖ := by
    intro w hw
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := F)
      (s := closedBall x' (R / 2)) (C := L)
      (fun z hz => by
        have hmem : z ∈ ball x' (3 * R / 4) := by
          rw [mem_closedBall] at hz; rw [mem_ball]; linarith
        exact ((hF_C1.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => le_trans (hL0 z hz) (le_max_left _ _))
      (convex_closedBall x' (R / 2)) (mem_closedBall_self (by positivity))
      (by rwa [mem_closedBall, dist_eq_norm])
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
  have hshell := pv_shell_diff_tendsto_zero hn hs0 hs1 (x' := x') (F := F)
    (ρ₀ := R / 2) (L := L) (C := 2 / R) (by positivity) hL (by positivity) hlip S'
    (by
      filter_upwards [self_mem_nhdsWithin] with ε _
      exact (hS_meas_all ε).union (measurableSet_singleton y))
    hS'_symm
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (riesz_integrableOn_outside hn hs0 hs1 hxy hε).congr_fun
        (fun w _ => by simp only [F, norm_sub_rev x' w])
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hS'_int : IntegrableOn g (S' ε) := (hS_int_all ε hε).union (integrableOn_singleton_space hn g y)
      exact hS'_int.congr_fun (fun w _ => by simp only [g, F, R, norm_sub_rev x' w])
        ((hS_meas_all ε).union (measurableSet_singleton y)))
  have h2I : Tendsto (fun ε : ℝ => (-2 : ℝ) * ∫ w in {w : Space n | ε < ‖w - x'‖}, g w) (𝓝[>] 0) (𝓝 0) := by
    refine hshell.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h1 : (∫ w in S' ε, (F x' - F w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s)) = ∫ w in S' ε, g w :=
      setIntegral_congr_fun
        (((measurableSet_singleton y).compl.inter
          (isOpen_lt ((continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))).div_const R)
            (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet).union
          (measurableSet_singleton y)) (fun w _ => by simp only [g, F, R, norm_sub_rev x' w])
    have h2 : (∫ w in {w : Space n | ε < ‖w - x'‖}, (F x' - F w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s)) =
        ∫ w in {w : Space n | ε < ‖w - x'‖}, g w :=
      setIntegral_congr_fun
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
        (fun w _ => by simp only [g, F, R, norm_sub_rev x' w])
    rw [h1, h2, hS'_int_eq ε hε]
    linarith [hodd ε hε]
  have hfinal := h2I.const_mul (-2 : ℝ)⁻¹
  simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0), one_mul] at hfinal
  exact hfinal
noncomputable def pKExt (n : ℕ) (s r : ℝ) (y z : Space n) : ℝ :=
  if ‖z‖ < r then pK n s r z y else 0
lemma pv_tendsto_half_testFractionalLaplacian {n : ℕ} (hn : 0 < n) {s : ℝ}
    {f : Space n → ℝ} {x : Space n}
    (hint : Integrable (testKernel s f x) volume)
    (hout : ∀ ε > 0, IntegrableOn (fun z : Space n => (f x - f z) / ‖x - z‖ ^ ((n : ℝ) + 2 * s))
      {z : Space n | ε < ‖z - x‖}) :
    Tendsto (fun ε : ℝ => ∫ z in {z : Space n | ε < ‖z - x‖}, (f x - f z) / ‖x - z‖ ^ ((n : ℝ) + 2 * s))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ∫ h, testKernel s f x h)) := by
  have hsymm_eq : ∀ ε > 0,
      ∫ z in {z : Space n | ε < ‖z - x‖}, (f x - f z) / ‖x - z‖ ^ ((n : ℝ) + 2 * s) =
        (1 / 2 : ℝ) * ∫ h in {h : Space n | ε < ‖h‖}, testKernel s f x h := by
    intro ε hε
    have hopen : MeasurableSet {h : Space n | ε < ‖h‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hopenx : MeasurableSet {z : Space n | ε < ‖z - x‖} :=
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
    have htr1 : ∫ z in {z : Space n | ε < ‖z - x‖}, (f x - f z) / ‖x - z‖ ^ ((n : ℝ) + 2 * s) =
        ∫ h in {h : Space n | ε < ‖h‖}, (f x - f (x + h)) / ‖h‖ ^ ((n : ℝ) + 2 * s) := by
      rw [← integral_indicator hopenx, ← integral_indicator hopen, ← integral_add_left_eq_self _ x]
      congr 1; ext h
      by_cases hh : ε < ‖h‖
      · have hmem : x + h ∈ {z : Space n | ε < ‖z - x‖} := by simpa [add_sub_cancel_left] using hh
        rw [indicator_of_mem hmem, indicator_of_mem (show h ∈ {h : Space n | ε < ‖h‖} from hh),
          sub_add_cancel_left, norm_neg]
      · have hmem : x + h ∉ {z : Space n | ε < ‖z - x‖} := by simpa [add_sub_cancel_left] using hh
        rw [indicator_of_notMem hmem, indicator_of_notMem (show h ∉ {h : Space n | ε < ‖h‖} from hh)]
    have htr2 : ∫ h in {h : Space n | ε < ‖h‖}, (f x - f (x + h)) / ‖h‖ ^ ((n : ℝ) + 2 * s) =
        ∫ h in {h : Space n | ε < ‖h‖}, (f x - f (x - h)) / ‖h‖ ^ ((n : ℝ) + 2 * s) := by
      rw [← integral_indicator hopen, ← integral_indicator hopen, ← integral_neg_eq_self]
      congr 1; ext h
      by_cases hh : ε < ‖h‖
      · have hneg : -h ∈ {h : Space n | ε < ‖h‖} := by simpa [norm_neg] using hh
        rw [indicator_of_mem hneg, indicator_of_mem (show h ∈ {h : Space n | ε < ‖h‖} from hh),
          norm_neg, ← sub_eq_add_neg]
      · have hneg : -h ∉ {h : Space n | ε < ‖h‖} := by simpa [norm_neg] using hh
        rw [indicator_of_notMem hneg, indicator_of_notMem (show h ∉ {h : Space n | ε < ‖h‖} from hh)]
    have hi1 : IntegrableOn (fun h : Space n => (f x - f (x + h)) / ‖h‖ ^ ((n : ℝ) + 2 * s))
        {h : Space n | ε < ‖h‖} := by
      rw [← integrable_indicator_iff hopen]
      have h0 := (integrable_indicator_iff hopenx).mpr (hout ε hε)
      have h1 := h0.comp_add_left x
      refine h1.congr (Eventually.of_forall fun h => ?_)
      by_cases hh : ε < ‖h‖
      · have hmem : x + h ∈ {z : Space n | ε < ‖z - x‖} := by simpa [add_sub_cancel_left] using hh
        dsimp only
        rw [indicator_of_mem hmem, indicator_of_mem (show h ∈ {h : Space n | ε < ‖h‖} from hh),
          sub_add_cancel_left, norm_neg]
      · have hmem : x + h ∉ {z : Space n | ε < ‖z - x‖} := by simpa [add_sub_cancel_left] using hh
        dsimp only
        rw [indicator_of_notMem hmem, indicator_of_notMem (show h ∉ {h : Space n | ε < ‖h‖} from hh)]
    have hi2 : IntegrableOn (fun h : Space n => (f x - f (x - h)) / ‖h‖ ^ ((n : ℝ) + 2 * s))
        {h : Space n | ε < ‖h‖} := by
      rw [← integrable_indicator_iff hopen]
      have h0 := ((integrable_indicator_iff hopen).mpr hi1).comp_neg
      refine h0.congr (Eventually.of_forall fun h => ?_)
      by_cases hh : ε < ‖h‖
      · have hneg : -h ∈ {h : Space n | ε < ‖h‖} := by simpa [norm_neg] using hh
        dsimp only
        rw [indicator_of_mem hneg, indicator_of_mem (show h ∈ {h : Space n | ε < ‖h‖} from hh),
          norm_neg, ← sub_eq_add_neg]
      · have hneg : -h ∉ {h : Space n | ε < ‖h‖} := by simpa [norm_neg] using hh
        dsimp only
        rw [indicator_of_notMem hneg, indicator_of_notMem (show h ∉ {h : Space n | ε < ‖h‖} from hh)]
    have hsum : (∫ h in {h : Space n | ε < ‖h‖}, (f x - f (x + h)) / ‖h‖ ^ ((n : ℝ) + 2 * s)) +
        (∫ h in {h : Space n | ε < ‖h‖}, (f x - f (x - h)) / ‖h‖ ^ ((n : ℝ) + 2 * s)) =
        ∫ h in {h : Space n | ε < ‖h‖}, testKernel s f x h := by
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun hopen fun h _ => ?_
      unfold testKernel; ring
    linarith [htr1, htr2, hsum]
  have hlim : Tendsto (fun ε : ℝ => ∫ h in {h : Space n | ε < ‖h‖}, testKernel s f x h)
      (𝓝[>] 0) (𝓝 (∫ h, testKernel s f x h)) := by
    have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ h in {h : Space n | ε < ‖h‖}, testKernel s f x h =
          ∫ h, ({h : Space n | ε < ‖h‖}).indicator (testKernel s f x) h :=
      Eventually.of_forall fun ε =>
        (integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet).symm
    refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun h => ‖testKernel s f x h‖)
      ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun ε =>
        hint.aestronglyMeasurable.indicator (isOpen_lt continuous_const continuous_norm).measurableSet
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun h => norm_indicator_le_norm_self _ _
    · filter_upwards [compl_mem_ae_iff.mpr (volume_singleton_space hn 0)] with h hh
      have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hhn] with ε hε
      rw [indicator_of_mem (show h ∈ {h : Space n | ε < ‖h‖} from hε.2)]
  refine (hlim.const_mul (1 / 2 : ℝ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hsymm_eq ε hε).symm
lemma integrable_testKernel_poissonKernelExt {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {x y : Space n} (hx : ‖x‖ < r) (hy : r < ‖y‖) :
    Integrable (testKernel s (pKExt n s r y) x) volume := by
  haveI : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  let f := pKExt n s r y
  set ρ := (r - ‖x‖) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  let g : Space n → ℝ := fun z => pK n s r z y
  have hg_smooth : ContDiffOn ℝ 2 g (ball (0 : Space n) r) := by
    have h1 : ContDiffOn ℝ 2 (fun z : Space n => ((r ^ 2 - ‖z‖ ^ 2) / (‖y‖ ^ 2 - r ^ 2)) ^ s)
        (ball (0 : Space n) r) := by
      refine ContDiffOn.rpow_const_of_ne ?_ (fun z hz => ?_)
      · exact (contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).div_const _
      · rw [mem_ball_zero_iff] at hz
        exact (div_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg y])).ne'
    have h2 : ContDiffOn ℝ 2 (fun z : Space n => ‖z - y‖ ^ n) (ball (0 : Space n) r) := by
      have hsq : ContDiffOn ℝ 2 (fun z : Space n => (‖z - y‖ ^ 2) ^ ((n : ℝ) / 2)) (ball (0 : Space n) r) := by
        refine ContDiffOn.rpow_const_of_ne
          ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffOn (fun z hz => ?_)
        rw [mem_ball_zero_iff] at hz
        have hne : z ≠ y := fun h => by subst h; linarith
        exact (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).ne'
      refine hsq.congr fun z _ => ?_
      symm
      rw [← Real.rpow_natCast ‖z - y‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = n by push_cast; ring, Real.rpow_natCast]
    have h2ne : ∀ z ∈ ball (0 : Space n) r, ‖z - y‖ ^ n ≠ 0 := fun z hz => by
      rw [mem_ball_zero_iff] at hz
      have hne : z ≠ y := fun h => by subst h; linarith
      exact pow_ne_zero n (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).ne'
    exact (contDiffOn_const.mul h1).div h2 h2ne
  have hsub_ball : closedBall x ρ ⊆ ball (0 : Space n) r := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le z x; simp only [ρ] at hz; linarith
  have hcont2 : ContinuousOn (iteratedFDeriv ℝ 2 g) (closedBall x ρ) :=
    ((hg_smooth.continuousOn_iteratedFDerivWithin (by norm_num) isOpen_ball.uniqueDiffOn).congr
      fun z hz => (iteratedFDerivWithin_of_isOpen 2 isOpen_ball hz).symm).mono hsub_ball
  obtain ⟨B0, hB0⟩ := (isCompact_closedBall x ρ).exists_bound_of_continuousOn hcont2
  set B := max B0 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmeas_f : Measurable f := by
    have : Measurable g := by unfold g pK; fun_prop
    exact this.ite (isOpen_lt continuous_norm continuous_const).measurableSet measurable_const
  have hmeas_ker : Measurable (testKernel s f x) := by
    unfold testKernel
    have h1 : Measurable (fun h : Space n => f (x + h)) := hmeas_f.comp (measurable_const.add measurable_id)
    have h2 : Measurable (fun h : Space n => f (x - h)) := hmeas_f.comp (measurable_const.sub measurable_id)
    exact ((measurable_const.sub h1).sub h2).div (continuous_norm.measurable.pow_const _)
  have hint_small : IntegrableOn (testKernel s f x) (ball (0 : Space n) ρ) := by
    have hdom : IntegrableOn (fun h : Space n => B * ‖h‖ ^ (2 - ((n : ℝ) + 2 * s))) (ball (0 : Space n) ρ) := by
      refine (integrableOn_fun_norm_addHaar (E := Space n) (μ := volume)
        (f := fun t : ℝ => B * t ^ (2 - ((n : ℝ) + 2 * s))) (r := ρ)).mpr ?_
      rw [hdim, ← integrableOn_Ioc_iff_integrableOn_Ioo]
      have h1 : IntegrableOn (fun t : ℝ => B * t ^ (1 - 2 * s)) (Ioc 0 ρ) :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * s)).1).const_mul B
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioc
      rw [smul_eq_mul, ← mul_assoc, mul_comm (t ^ (n - 1)) B, mul_assoc,
        ← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht.1]
      congr 2; rw [Nat.cast_sub hn, Nat.cast_one]; ring
    refine hdom.mono' hmeas_ker.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with h hh
    by_cases hh0 : h = 0
    · subst hh0; simp [testKernel, Real.zero_rpow (by positivity : ((n : ℝ) + 2 * s) ≠ 0)]
      exact mul_nonneg hB.le (Real.rpow_nonneg le_rfl _)
    have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    rw [mem_ball_zero_iff] at hh
    have hline : ∀ τ ∈ Icc (-1 : ℝ) 1, x + τ • h ∈ closedBall x ρ := fun τ hτ => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have : |τ| ≤ 1 := abs_le.mpr hτ; nlinarith [hh]
    have hgt : ∀ τ ∈ Icc (-1 : ℝ) 1, f (x + τ • h) = g (x + τ • h) := fun τ hτ => by
      have hmem : ‖x + τ • h‖ < r := by simpa [mem_ball_zero_iff] using hsub_ball (hline τ hτ)
      simp [f, pKExt, g, if_pos hmem]
    let φ : ℝ → ℝ := fun τ => g (x + τ • h) + g (x - τ • h) - 2 * g x
    let ψ : ℝ → ℝ := fun τ => fderiv ℝ g (x + τ • h) h - fderiv ℝ g (x - τ • h) h
    have hφ1 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (ψ τ) τ := fun τ hτ => by
      have hp : x + τ • h ∈ ball (0 : Space n) r := hsub_ball (hline τ ⟨by linarith [hτ.1], hτ.2⟩)
      have hm : x - τ • h ∈ ball (0 : Space n) r := by
        rw [sub_eq_add_neg, ← neg_smul]; exact hsub_ball (hline (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      have hlp : HasDerivAt (fun t : ℝ => x + t • h) h τ := by
        simpa [Pi.add_def] using (hasDerivAt_const τ x).add ((hasDerivAt_id τ).smul_const h)
      have hlm : HasDerivAt (fun t : ℝ => x - t • h) (-h) τ := by
        simpa [Pi.sub_def] using (hasDerivAt_const τ x).sub ((hasDerivAt_id τ).smul_const h)
      have hd1 : HasDerivAt (fun t : ℝ => g (x + t • h)) (fderiv ℝ g (x + τ • h) h) τ := by
        have hdg := ((hg_smooth.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
        exact hdg.comp_hasDerivAt τ hlp
      have hd2 : HasDerivAt (fun t : ℝ => g (x - t • h)) (-(fderiv ℝ g (x - τ • h) h)) τ := by
        have h2 := ((hg_smooth.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ hlm
        rw [map_neg] at h2; exact h2
      simpa [φ, ψ, Pi.add_def, sub_eq_add_neg] using (hd1.add hd2).sub_const (2 * g x)
    have hψ1 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt ψ
        (fderiv ℝ (fderiv ℝ g) (x + τ • h) h h + fderiv ℝ (fderiv ℝ g) (x - τ • h) h h) τ := fun τ hτ => by
      have hp : x + τ • h ∈ ball (0 : Space n) r := hsub_ball (hline τ ⟨by linarith [hτ.1], hτ.2⟩)
      have hm : x - τ • h ∈ ball (0 : Space n) r := by
        rw [sub_eq_add_neg, ← neg_smul]; exact hsub_ball (hline (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      have hlp : HasDerivAt (fun t : ℝ => x + t • h) h τ := by
        simpa [Pi.add_def] using (hasDerivAt_const τ x).add ((hasDerivAt_id τ).smul_const h)
      have hlm : HasDerivAt (fun t : ℝ => x - t • h) (-h) τ := by
        simpa [Pi.sub_def] using (hasDerivAt_const τ x).sub ((hasDerivAt_id τ).smul_const h)
      have hfd1 := ((hg_smooth.contDiffAt (isOpen_ball.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hfd2 := ((hg_smooth.contDiffAt (isOpen_ball.mem_nhds hm)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hl1 := hfd1.hasFDerivAt.comp_hasDerivAt τ hlp
      have hl2 : HasDerivAt (fun t : ℝ => fderiv ℝ g (x - t • h)) (-(fderiv ℝ (fderiv ℝ g) (x - τ • h) h)) τ := by
        have h2 := hfd2.hasFDerivAt.comp_hasDerivAt τ hlm
        rw [map_neg] at h2; exact h2
      have hev1 := (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt τ hl1
      have hev2 : HasDerivAt (fun t : ℝ => fderiv ℝ g (x - t • h) h) (-(fderiv ℝ (fderiv ℝ g) (x - τ • h) h h)) τ := by
        have h2 := (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt τ hl2
        rw [map_neg] at h2; exact h2
      simpa [ψ, Pi.sub_def, sub_neg_eq_add] using hev1.sub hev2
    have hψ_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖ψ τ‖ ≤ 2 * B * ‖h‖ ^ 2 * τ := fun τ hτ => by
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (s := Icc 0 τ)
        (C := 2 * B * ‖h‖ ^ 2)
        (fun t ht => (hψ1 t ⟨ht.1, le_trans ht.2 hτ.2⟩).hasDerivWithinAt)
        (fun t ht => by
          have hp_cl := hline t ⟨by linarith [ht.1], le_trans ht.2 hτ.2⟩
          have hm_cl : x - t • h ∈ closedBall x ρ := by
            rw [sub_eq_add_neg, ← neg_smul]; exact hline (-t) ⟨by linarith [le_trans ht.2 hτ.2], by linarith [ht.1]⟩
          have hb_pt : ∀ z ∈ closedBall x ρ, ‖fderiv ℝ (fderiv ℝ g) z h h‖ ≤ B * ‖h‖ ^ 2 := fun z hz => by
            calc ‖fderiv ℝ (fderiv ℝ g) z h h‖
                ≤ ‖fderiv ℝ (fderiv ℝ g) z h‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖h‖ * ‖h‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg h)
              _ = ‖iteratedFDeriv ℝ 2 g z‖ * ‖h‖ ^ 2 := by
                  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]; ring
              _ ≤ B * ‖h‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (le_trans (hB0 z hz) (le_max_left _ _)) (sq_nonneg _)
          calc ‖fderiv ℝ (fderiv ℝ g) (x + t • h) h h + fderiv ℝ (fderiv ℝ g) (x - t • h) h h‖
              ≤ ‖fderiv ℝ (fderiv ℝ g) (x + t • h) h h‖ + ‖fderiv ℝ (fderiv ℝ g) (x - t • h) h h‖ := norm_add_le _ _
            _ ≤ B * ‖h‖ ^ 2 + B * ‖h‖ ^ 2 := add_le_add (hb_pt _ hp_cl) (hb_pt _ hm_cl)
            _ = 2 * B * ‖h‖ ^ 2 := by ring)
        (convex_Icc 0 τ) (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
      simpa [hψ0, Real.norm_of_nonneg hτ.1] using hmvt
    have hφ1_bd : ‖φ 1‖ ≤ B * ‖h‖ ^ 2 := by
      have hftc : φ 1 - φ 0 = ∫ τ in (0 : ℝ)..1, ψ τ := by
        symm
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => ?_) ?_
        · rw [Set.uIcc_of_le zero_le_one] at hτ; exact hφ1 τ hτ
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le zero_le_one]
          exact fun τ hτ => (hψ1 τ hτ).continuousAt.continuousWithinAt
      have hφ0 : φ 0 = 0 := by simp [φ]; ring
      rw [← sub_zero (φ 1), ← hφ0, hftc]
      calc ‖∫ τ in (0 : ℝ)..1, ψ τ‖
          ≤ ∫ τ in (0 : ℝ)..1, ‖ψ τ‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ τ in (0 : ℝ)..1, (2 * B * ‖h‖ ^ 2 * τ) :=
            intervalIntegral.integral_mono_on zero_le_one
              (ContinuousOn.intervalIntegrable fun τ hτ =>
                (hψ1 τ (by rwa [Set.uIcc_of_le zero_le_one] at hτ)).continuousAt.norm.continuousWithinAt)
              ((continuous_const.mul continuous_id).intervalIntegrable 0 1) (fun τ hτ => hψ_bd τ hτ)
        _ = B * ‖h‖ ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring
    have heq_ker : 2 * f x - f (x + h) - f (x - h) = -φ 1 := by
      have h1 := hgt 0 ⟨by norm_num, by norm_num⟩
      have h2 := hgt 1 ⟨by norm_num, le_rfl⟩
      have h3 := hgt (-1) ⟨le_rfl, by norm_num⟩
      simp only [zero_smul, add_zero, one_smul, neg_smul, ← sub_eq_add_neg] at h1 h2 h3
      rw [h1, h2, h3]; simp only [φ, one_smul]; ring
    unfold testKernel
    rw [heq_ker, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hhn _)]
    calc |φ 1| / ‖h‖ ^ ((n : ℝ) + 2 * s)
        ≤ (B * ‖h‖ ^ 2) / ‖h‖ ^ ((n : ℝ) + 2 * s) :=
          div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using hφ1_bd) (Real.rpow_nonneg hhn.le _)
      _ = B * ‖h‖ ^ (2 - ((n : ℝ) + 2 * s)) := by
          rw [mul_div_assoc, ← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_sub hhn]; congr 2
  set M := cns n s * (r ^ 2 / (‖y‖ ^ 2 - r ^ 2)) ^ s / (‖y‖ - r) ^ n
  have hf_bd : ∀ z : Space n, 0 ≤ f z ∧ f z ≤ M := fun z => by
    unfold f pKExt
    by_cases hz : ‖z‖ < r
    · rw [if_pos hz]; unfold pK
      have hc := cns_pos hn hs0 hs1
      have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
      have hdz : 0 < r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hzy : ‖y‖ - r ≤ ‖z - y‖ := by
        have := norm_sub_norm_le y z; rw [norm_sub_rev]; linarith
      refine ⟨by positivity, ?_⟩
      refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by linarith) hzy n)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (by nlinarith [norm_nonneg z]) hdy.le) hs0.le) hc.le
    · rw [if_neg hz]
      have hc := cns_pos hn hs0 hs1
      have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
      exact ⟨le_rfl, by positivity⟩
  have hint_large : IntegrableOn (testKernel s f x) (ball (0 : Space n) ρ)ᶜ := by
    have hdom : IntegrableOn (fun h : Space n => (4 * M) * ‖h‖ ^ (-((n : ℝ) + 2 * s))) (ball (0 : Space n) ρ)ᶜ := by
      rw [← integrable_indicator_iff measurableSet_ball.compl]
      have hrad := (integrable_fun_norm_addHaar (E := Space n) (μ := volume)
        (f := fun t : ℝ => if ρ ≤ t then (4 * M) * t ^ (-((n : ℝ) + 2 * s)) else 0)).mpr ?_
      · refine hrad.congr (Eventually.of_forall fun h => ?_)
        by_cases hh : h ∈ (ball (0 : Space n) ρ)ᶜ
        · dsimp only
          rw [indicator_of_mem hh, if_pos (by simpa [mem_ball_zero_iff] using hh)]
        · dsimp only
          rw [indicator_of_notMem hh, if_neg (not_le.mpr (by simpa [mem_ball_zero_iff] using hh))]
      · rw [hdim]
        have hdecomp : Ioi (0 : ℝ) = Ioo 0 ρ ∪ Ici ρ := (Ioo_union_Ici_eq_Ioi hρ).symm
        rw [hdecomp]
        refine IntegrableOn.union ?_ ?_
        · exact integrableOn_zero.congr_fun (fun t ht => by simp [not_le.mpr ht.2]) measurableSet_Ioo
        · rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have hi := (integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (c := ρ) (by linarith) hρ).const_mul (4 * M)
          refine IntegrableOn.congr_fun hi (fun t ht => ?_) measurableSet_Ioi
          have ht0 : 0 < t := lt_trans hρ ht
          rw [if_pos (le_of_lt (mem_Ioi.mp ht)), smul_eq_mul, ← mul_assoc, mul_comm (t ^ (n - 1)), mul_assoc,
            ← Real.rpow_natCast t (n - 1), mul_assoc (4 * M), ← Real.rpow_add ht0, ← mul_assoc]
          congr 2; rw [Nat.cast_sub hn, Nat.cast_one]; ring
    refine hdom.mono' hmeas_ker.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with h hh
    have hhn : 0 < ‖h‖ := lt_of_lt_of_le hρ (by simpa [mem_ball_zero_iff] using hh)
    unfold testKernel
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hhn _),
      Real.rpow_neg hhn.le, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hhn.le _)
    rw [abs_le]
    constructor <;> linarith [hf_bd x, hf_bd (x + h), hf_bd (x - h)]
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : Space n) ρ)]
  exact hint_small.union hint_large
private lemma integrableOn_outside_of_bounded {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) {f : Space n → ℝ} (hmeas : Measurable f)
    {M : ℝ} (hM : ∀ z, |f z| ≤ M) (x : Space n) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun z : Space n => (f x - f z) / ‖x - z‖ ^ ((n : ℝ) + 2 * s))
      {z : Space n | ε < ‖z - x‖} := by
  haveI : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hrad : IntegrableOn (fun h : Space n => (2 * M) * ‖h‖ ^ (-((n : ℝ) + 2 * s))) {h : Space n | ε < ‖h‖} := by
    have hopen : MeasurableSet {h : Space n | ε < ‖h‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
    rw [← integrable_indicator_iff hopen]
    have := (integrable_fun_norm_addHaar (E := Space n) (μ := volume)
      (f := fun t : ℝ => if ε < t then (2 * M) * t ^ (-((n : ℝ) + 2 * s)) else 0)).mpr ?_
    · refine this.congr (Eventually.of_forall fun h => ?_)
      by_cases hh : ε < ‖h‖ <;> simp [indicator, hh]
    · rw [hdim]
      have hdecomp : Ioi (0 : ℝ) = Ioc 0 ε ∪ Ioi ε := (Ioc_union_Ioi_eq_Ioi hε.le).symm
      rw [hdecomp]
      refine IntegrableOn.union ?_ ?_
      · exact integrableOn_zero.congr_fun (fun t ht => by simp [not_lt.mpr ht.2]) measurableSet_Ioc
      · have hi := (integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (c := ε) (by linarith) hε).const_mul (2 * M)
        refine IntegrableOn.congr_fun hi (fun t ht => ?_) measurableSet_Ioi
        have ht0 : 0 < t := lt_trans hε ht
        rw [if_pos (mem_Ioi.mp ht), smul_eq_mul, ← mul_assoc, mul_comm (t ^ (n - 1)), mul_assoc,
          ← Real.rpow_natCast t (n - 1), mul_assoc (2 * M), ← Real.rpow_add ht0, ← mul_assoc]
        congr 2; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hdom : IntegrableOn (fun z : Space n => (2 * M) * ‖z - x‖ ^ (-((n : ℝ) + 2 * s)))
      {z : Space n | ε < ‖z - x‖} :=
    integrableOn_comp_sub_right (isOpen_lt continuous_const continuous_norm).measurableSet hrad x
  refine hdom.mono' ((measurable_const.sub hmeas).div
    ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet] with z hz
  have hzn : 0 < ‖z - x‖ := lt_trans hε hz
  rw [norm_sub_rev x z, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hzn _),
    Real.rpow_neg hzn.le, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hzn.le _)
  calc |f x - f z| ≤ |f x| + |f z| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM x) (hM z)
    _ = 2 * M := by ring
private lemma poissonKernelExt_unit_kelvin_formula {n : ℕ} {s : ℝ}
    (hs0 : 0 < s) {y w : Space n} (hy : 1 < ‖y‖) (hwy : w ≠ y) :
    pKExt n s 1 y (sInv y (Real.sqrt (‖y‖ ^ 2 - 1)) w) =
      cns n s * (Real.sqrt (‖y‖ ^ 2 - 1)) ^ (-(2 * (n : ℝ))) *
        ‖w - y‖ ^ ((n : ℝ) - 2 * s) * torsion n s w := by
  set R := Real.sqrt (‖y‖ ^ 2 - 1)
  have hRsq : R ^ 2 = ‖y‖ ^ 2 - 1 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
  have hR : 0 < R := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
  let T := sInv y R
  have hwn : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy)
  have hball_iff : ‖T w‖ < 1 ↔ ‖w‖ < 1 := by
    have h1 := sphereInv_unitBall_eq (w := w) hRsq hwy
    have hc : 0 < R ^ 2 / ‖w - y‖ ^ 2 := by positivity
    constructor <;> intro h
    · have : 0 < 1 - ‖T w‖ ^ 2 := by nlinarith [norm_nonneg (T w)]
      have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [h1]
      nlinarith [norm_nonneg w]
    · have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have : 0 < 1 - ‖T w‖ ^ 2 := by rw [show T w = sInv y R w from rfl, h1]; exact mul_pos hc this
      nlinarith [norm_nonneg (T w)]
  unfold pKExt torsion
  by_cases hw1 : ‖w‖ < 1
  · rw [if_pos (hball_iff.mpr hw1)]
    unfold pK
    have hTw_y : ‖T w - y‖ = R ^ 2 / ‖w - y‖ := sphereInv_sub_norm hR hwy
    have h1sub : 1 ^ 2 - ‖T w‖ ^ 2 = (R ^ 2 / ‖w - y‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      simpa [one_pow] using sphereInv_unitBall_eq (w := w) hRsq hwy
    have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hfrac_eq : (R ^ 2 / ‖w - y‖ ^ 2 * (1 - ‖w‖ ^ 2)) / R ^ 2 = (‖w - y‖ ^ 2)⁻¹ * (1 - ‖w‖ ^ 2) := by
      field_simp [hR.ne', hwn.ne']
    rw [max_eq_left h1w, h1sub, show ‖y‖ ^ 2 - 1 ^ 2 = R ^ 2 by rw [one_pow, hRsq], hTw_y, hfrac_eq,
      Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) h1w, Real.inv_rpow (sq_nonneg _),
      show (‖w - y‖ ^ 2) ^ s = ‖w - y‖ ^ (2 * s) by
        rw [← Real.rpow_natCast ‖w - y‖ 2, ← Real.rpow_mul hwn.le]; norm_cast,
      div_pow, ← pow_mul, ← Real.rpow_natCast R (2 * n), ← Real.rpow_natCast ‖w - y‖ n,
      show ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) by push_cast; rfl,
      Real.rpow_neg hR.le, Real.rpow_sub hwn]
    field_simp [(Real.rpow_pos_of_pos hwn (2 * s)).ne', (Real.rpow_pos_of_pos hR (2 * (n : ℝ))).ne']
  · rw [if_neg (mt hball_iff.mp hw1),
      max_eq_right (by nlinarith [norm_nonneg w] : 1 - ‖w‖ ^ 2 ≤ 0), Real.zero_rpow hs0.ne', mul_zero]
private lemma poissonKernelExt_unit_pullback {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) {x y : Space n} (hx : ‖x‖ < 1) (hy : 1 < ‖y‖) {ε : ℝ} (hε : 0 < ε) :
    let R := Real.sqrt (‖y‖ ^ 2 - 1)
    let x' := sInv y R x
    let δ := ε * R ^ 2 / ‖x - y‖ ^ 2
    ∫ z in {z : Space n | ε < ‖z - x‖},
        (pKExt n s 1 y x - pKExt n s 1 y z) / ‖x - z‖ ^ ((n : ℝ) + 2 * s) =
      (cns n s / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) *
        ∫ w in {w : Space n | w ≠ y ∧ δ * ‖w - y‖ / ‖x' - y‖ < ‖w - x'‖},
          ((torsion n s x' - torsion n s w) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s) -
            torsion n s x' * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) *
              ((‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) /
                ‖x' - w‖ ^ ((n : ℝ) + 2 * s))) := by
  intro R x' δ
  have hRsq : R ^ 2 = ‖y‖ ^ 2 - 1 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
  have hR : 0 < R := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
  let T := sInv y R
  have hxy : x ≠ y := fun h => by subst h; linarith
  have hx'y : x' ≠ y := sphereInv_ne hR hxy
  have hxy_n : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hx'y_n : 0 < ‖x' - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx'y)
  have hx'y_eq : ‖x' - y‖ = R ^ 2 / ‖x - y‖ := sphereInv_sub_norm hR hxy
  have hδ : 0 < δ := by positivity
  let S : Set (Space n) := {w : Space n | w ≠ y ∧ δ * ‖w - y‖ / ‖x' - y‖ < ‖w - x'‖}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton y).compl.inter
      (isOpen_lt ((continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))).div_const ‖x' - y‖)
        (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
  have himg : T '' S = {z : Space n | ε < ‖z - x‖} \ {y} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hwy, hlt⟩, rfl⟩
      refine ⟨?_, sphereInv_ne hR hwy⟩
      change ε < ‖T w - x‖
      rw [show x = T x' from (sphereInv_invol hR hxy).symm, sphereInv_dist hR hwy hx'y]
      have hwn : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy)
      have hlt' : δ * ‖w - y‖ < ‖x' - y‖ * ‖w - x'‖ := by have := (div_lt_iff₀ hx'y_n).mp hlt; linarith
      have hdeq : δ = ε * ‖x' - y‖ ^ 2 / R ^ 2 := by
        simp only [δ]; rw [hx'y_eq]; field_simp [hR.ne', hxy_n.ne']
      rw [hdeq, div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hR)] at hlt'
      have hden : 0 < ‖x' - y‖ ^ 2 * ‖w - y‖ := by positivity
      calc ε = (ε * ‖x' - y‖ ^ 2 * ‖w - y‖) / (‖x' - y‖ ^ 2 * ‖w - y‖) := by field_simp [hx'y_n.ne', hwn.ne']
        _ < (R ^ 2 * ‖x' - y‖ * ‖w - x'‖) / (‖x' - y‖ ^ 2 * ‖w - y‖) :=
            div_lt_div_of_pos_right (by linarith) hden
        _ = R ^ 2 / (‖w - y‖ * ‖x' - y‖) * ‖w - x'‖ := by field_simp [hx'y_n.ne', hwn.ne']
    · rintro ⟨hz, hzy⟩
      have hzy' : z ≠ y := hzy
      refine ⟨T z, ⟨sphereInv_ne hR hzy', ?_⟩, sphereInv_invol hR hzy'⟩
      have hzn : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy')
      have hdist : ‖T z - x'‖ = R ^ 2 / (‖z - y‖ * ‖x - y‖) * ‖z - x‖ := by
        simpa [x'] using sphereInv_dist hR hzy' hxy
      rw [sphereInv_sub_norm hR hzy', hdist, hx'y_eq]
      have : δ * (R ^ 2 / ‖z - y‖) / (R ^ 2 / ‖x - y‖) =
          R ^ 2 / (‖z - y‖ * ‖x - y‖) * ε := by
        simp only [δ]; field_simp [hR.ne', hxy_n.ne', hzn.ne']
      rw [this]
      exact mul_lt_mul_of_pos_left hz (by positivity)
  rw [← setIntegral_diff_singleton_eq hn _ {z : Space n | ε < ‖z - x‖} y, ← himg,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas
      (fun w hw => (hasFDerivAt_sphereInv R hw.1).hasFDerivWithinAt)
      ((sphereInv_injOn y hR).mono (fun w hw => hw.1)),
    ← integral_const_mul]
  refine setIntegral_congr_fun hS_meas fun w hw => ?_
  have hwy : w ≠ y := hw.1
  have hwn : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy)
  have hwx'_pos : 0 < ‖x' - w‖ := by
    rw [norm_sub_rev]; exact lt_trans (by positivity : 0 < δ * ‖w - y‖ / ‖x' - y‖) hw.2
  rw [abs_det_sphereInvDeriv hR hwy, smul_eq_mul]
  have hKx : pKExt n s 1 y x =
      cns n s * R ^ (-(2 * (n : ℝ))) * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * torsion n s x' := by
    simpa [R, x', sphereInv_invol hR hxy] using poissonKernelExt_unit_kelvin_formula hs0 hy hx'y
  have hKT : pKExt n s 1 y (T w) =
      cns n s * R ^ (-(2 * (n : ℝ))) * ‖w - y‖ ^ ((n : ℝ) - 2 * s) * torsion n s w :=
    poissonKernelExt_unit_kelvin_formula hs0 hy hwy
  have hdist_xT : ‖x - T w‖ = R ^ 2 / (‖x' - y‖ * ‖w - y‖) * ‖x' - w‖ := by
    conv_lhs => rw [show x = T x' from (sphereInv_invol hR hxy).symm]
    exact sphereInv_dist hR hx'y hwy
  rw [hKx, hKT, hdist_xT]
  let f := torsion n s
  let lam := cns n s / ‖x - y‖ ^ ((n : ℝ) + 2 * s)
  have hdet : (R ^ 2 / ‖w - y‖ ^ 2) ^ n = R ^ (2 * (n : ℝ)) / ‖w - y‖ ^ (2 * (n : ℝ)) := by
    rw [div_pow, ← pow_mul, ← pow_mul, ← Real.rpow_natCast R (2 * n), ← Real.rpow_natCast ‖w - y‖ (2 * n)]
    push_cast; rfl
  rw [hdet, Real.mul_rpow (by positivity) hwx'_pos.le,
    Real.div_rpow (sq_nonneg R) (by positivity),
    Real.mul_rpow hx'y_n.le hwn.le,
    show (R ^ 2) ^ ((n : ℝ) + 2 * s) = R ^ (2 * (n : ℝ) + 4 * s) by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]; ring_nf]
  have hRxy : R ^ (2 * (n : ℝ) + 4 * s) / ‖x' - y‖ ^ ((n : ℝ) + 2 * s) =
      ‖x - y‖ ^ ((n : ℝ) + 2 * s) := by
    rw [hx'y_eq, Real.div_rpow (sq_nonneg R) hxy_n.le,
      show (R ^ 2) ^ ((n : ℝ) + 2 * s) = R ^ (2 * (n : ℝ) + 4 * s) by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]; ring_nf]
    field_simp [(Real.rpow_pos_of_pos hR _).ne', (Real.rpow_pos_of_pos hxy_n _).ne']
  have hR0 : R ^ (2 * (n : ℝ)) * R ^ (-(2 * (n : ℝ))) = 1 := by
    rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
  have hwn_comb : ‖w - y‖ ^ ((n : ℝ) + 2 * s) / ‖w - y‖ ^ (2 * (n : ℝ)) = ‖w - y‖ ^ (2 * s - (n : ℝ)) := by
    rw [← Real.rpow_sub hwn]; congr 1; ring
  have hwn_inv : ‖w - y‖ ^ (2 * s - (n : ℝ)) * ‖w - y‖ ^ ((n : ℝ) - 2 * s) = 1 := by
    rw [← Real.rpow_add hwn, show (2 * s - (n : ℝ)) + ((n : ℝ) - 2 * s) = 0 by ring, Real.rpow_zero]
  have hx'n_inv : ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * ‖x' - y‖ ^ (2 * s - (n : ℝ)) = 1 := by
    rw [← Real.rpow_add hx'y_n, show ((n : ℝ) - 2 * s) + (2 * s - (n : ℝ)) = 0 by ring, Real.rpow_zero]
  have hne1 : ‖w - y‖ ^ (2 * (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hwn _).ne'
  have hne2 : ‖w - y‖ ^ ((n : ℝ) + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hwn _).ne'
  have hne3 : ‖x' - y‖ ^ ((n : ℝ) + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hx'y_n _).ne'
  have hne5 : ‖x' - w‖ ^ ((n : ℝ) + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hwx'_pos _).ne'
  have hne6 : R ^ (2 * (n : ℝ) + 4 * s) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hstep1 : R ^ (2 * (n : ℝ)) / ‖w - y‖ ^ (2 * (n : ℝ)) *
      ((cns n s * R ^ (-(2 * (n : ℝ))) * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * f x' -
        cns n s * R ^ (-(2 * (n : ℝ))) * ‖w - y‖ ^ ((n : ℝ) - 2 * s) * f w) /
        (R ^ (2 * (n : ℝ) + 4 * s) / (‖x' - y‖ ^ ((n : ℝ) + 2 * s) * ‖w - y‖ ^ ((n : ℝ) + 2 * s)) *
          ‖x' - w‖ ^ ((n : ℝ) + 2 * s))) =
      lam * ((‖w - y‖ ^ (2 * s - (n : ℝ)) * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * f x' - f w) /
        ‖x' - w‖ ^ ((n : ℝ) + 2 * s)) := by
    simp only [lam]
    rw [← hRxy, ← hwn_comb]
    have hfactor : cns n s * R ^ (-(2 * (n : ℝ))) * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * f x' -
        cns n s * R ^ (-(2 * (n : ℝ))) * ‖w - y‖ ^ ((n : ℝ) - 2 * s) * f w =
        cns n s * R ^ (-(2 * (n : ℝ))) * (‖x' - y‖ ^ ((n : ℝ) - 2 * s) * f x' - ‖w - y‖ ^ ((n : ℝ) - 2 * s) * f w) := by ring
    rw [hfactor]
    have hcancel : R ^ (2 * (n : ℝ)) / ‖w - y‖ ^ (2 * (n : ℝ)) *
        (cns n s * R ^ (-(2 * (n : ℝ))) * (‖x' - y‖ ^ ((n : ℝ) - 2 * s) * f x' - ‖w - y‖ ^ ((n : ℝ) - 2 * s) * f w) /
          (R ^ (2 * (n : ℝ) + 4 * s) / (‖x' - y‖ ^ ((n : ℝ) + 2 * s) * ‖w - y‖ ^ ((n : ℝ) + 2 * s)) *
            ‖x' - w‖ ^ ((n : ℝ) + 2 * s))) =
        cns n s / (R ^ (2 * (n : ℝ) + 4 * s) / ‖x' - y‖ ^ ((n : ℝ) + 2 * s)) *
          ((R ^ (2 * (n : ℝ)) * R ^ (-(2 * (n : ℝ)))) *
            ((‖w - y‖ ^ ((n : ℝ) + 2 * s) / ‖w - y‖ ^ (2 * (n : ℝ))) *
              (‖x' - y‖ ^ ((n : ℝ) - 2 * s) * f x' - ‖w - y‖ ^ ((n : ℝ) - 2 * s) * f w)) /
            ‖x' - w‖ ^ ((n : ℝ) + 2 * s)) := by
      field_simp [hne1, hne2, hne3, hne5, hne6]
    rw [hcancel, hR0, one_mul, hwn_comb, mul_sub]
    congr 2
    have : ‖w - y‖ ^ (2 * s - (n : ℝ)) * (‖w - y‖ ^ ((n : ℝ) - 2 * s) * f w) = f w := by
      rw [← mul_assoc, hwn_inv, one_mul]
    rw [this]; ring
  rw [hstep1]
  congr 1
  have hnum : ‖w - y‖ ^ (2 * s - (n : ℝ)) * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * f x' - f w =
      (f x' - f w) - f x' * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) *
        (‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) := by
    have h1 : f x' * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * ‖x' - y‖ ^ (2 * s - (n : ℝ)) = f x' := by
      rw [mul_assoc, hx'n_inv, mul_one]
    linarith [show f x' * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) *
        (‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) =
        f x' * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * ‖x' - y‖ ^ (2 * s - (n : ℝ)) -
        ‖w - y‖ ^ (2 * s - (n : ℝ)) * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * f x' by ring]
  rw [hnum, sub_div, mul_div_assoc]
private lemma poissonKernelExt_unit_shell_symm {n : ℕ} {x' y : Space n} (hx'y : x' ≠ y) :
    let S : ℝ → Set (Space n) := fun δ => {w : Space n | w ≠ y ∧ δ * ‖w - y‖ / ‖x' - y‖ < ‖w - x'‖}
    let S' : ℝ → Set (Space n) := fun δ => S δ ∪ {y}
    (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      symmDiff (S' δ) {w : Space n | δ < ‖w - x'‖} ⊆
        {w : Space n | δ * (1 - (2 / ‖x' - y‖) * δ) ≤ ‖w - x'‖ ∧ ‖w - x'‖ ≤ δ * (1 + (2 / ‖x' - y‖) * δ)}) ∧
    (∀ δ ∈ Ioo (0 : ℝ) (‖x' - y‖ / 2), S δ ⊆ {w : Space n | δ / 2 < ‖w - x'‖}) := by
  intro S S'
  have hx'y_n : 0 < ‖x' - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx'y)
  refine ⟨?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ‖x' - y‖ / 4)] with δ ⟨hδ, hδR⟩
    intro w hw
    have htri1 : ‖w - y‖ ≤ ‖x' - y‖ + ‖w - x'‖ := by
      have := norm_add_le (w - x') (x' - y); rw [show (w - x') + (x' - y) = w - y by abel] at this; linarith
    have htri2 : ‖x' - y‖ - ‖w - x'‖ ≤ ‖w - y‖ := by
      have := norm_sub_norm_le (x' - y) (x' - w)
      rw [show (x' - y) - (x' - w) = w - y by abel, norm_sub_rev x' w] at this; linarith
    rcases hw with ⟨hwS', hle⟩ | ⟨hgt, hnot⟩
    · simp only [Set.mem_ofPred_eq, not_lt] at hle
      have hwy : w ≠ y := fun h => by subst h; rw [norm_sub_rev] at hle; linarith
      have hlt : δ * ‖w - y‖ / ‖x' - y‖ < ‖w - x'‖ := by rcases hwS' with h | h; exact h.2; exact absurd h hwy
      have h1 : δ * (1 - (2 / ‖x' - y‖) * δ) ≤ ‖w - x'‖ := by
        have hlo : ‖x' - y‖ - δ ≤ ‖w - y‖ := by linarith
        have hlt2 : δ * (‖x' - y‖ - δ) / ‖x' - y‖ ≤ δ * ‖w - y‖ / ‖x' - y‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hδ.le) hx'y_n.le
        have : δ * (1 - (2 / ‖x' - y‖) * δ) ≤ δ * (‖x' - y‖ - δ) / ‖x' - y‖ := by
          field_simp [hx'y_n.ne']; nlinarith [sq_nonneg δ]
        linarith
      exact ⟨h1, by nlinarith⟩
    · simp only [Set.mem_ofPred_eq] at hgt
      have hwy : w ≠ y := fun h => hnot (Or.inr h)
      have hle : ‖w - x'‖ ≤ δ * ‖w - y‖ / ‖x' - y‖ := by
        by_contra hlt; push Not at hlt; exact hnot (Or.inl ⟨hwy, hlt⟩)
      have hhi : ‖w - x'‖ ≤ δ * (1 + (2 / ‖x' - y‖) * δ) := by
        have h1 : ‖w - x'‖ ≤ δ * (‖x' - y‖ + ‖w - x'‖) / ‖x' - y‖ :=
          hle.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri1 hδ.le) hx'y_n.le)
        have h2 : (1 - δ / ‖x' - y‖) * ‖w - x'‖ ≤ δ := by
          have : ‖x' - y‖ * ‖w - x'‖ ≤ δ * (‖x' - y‖ + ‖w - x'‖) := by have := (le_div_iff₀ hx'y_n).mp h1; linarith
          field_simp [hx'y_n.ne']; nlinarith
        have h3 : (1 - δ / ‖x' - y‖) * (δ * (1 + (2 / ‖x' - y‖) * δ)) ≥ δ := by
          field_simp [hx'y_n.ne']; nlinarith [sq_nonneg δ]
        have hpos : 0 < 1 - δ / ‖x' - y‖ := by rw [sub_pos, div_lt_one hx'y_n]; linarith
        nlinarith
      exact ⟨by nlinarith, hhi⟩
  · intro δ ⟨hδ, hδR⟩ w ⟨_, hlt⟩
    change δ / 2 < ‖w - x'‖
    by_cases hwy : ‖w - y‖ < ‖x' - y‖ / 2
    · have := norm_sub_norm_le (x' - y) (w - y)
      rw [show (x' - y) - (w - y) = x' - w by abel, norm_sub_rev x' w] at this
      linarith
    · push Not at hwy
      have : δ / 2 ≤ δ * ‖w - y‖ / ‖x' - y‖ := by
        rw [div_le_div_iff₀ (two_pos : (0 : ℝ) < 2) hx'y_n]; nlinarith
      linarith
private lemma poissonKernelExt_unit_lim_torsion {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {x' y : Space n} (hx'_ball : ‖x'‖ < 1) (hx'y : x' ≠ y) :
    Tendsto (fun δ : ℝ =>
      ∫ w in {w : Space n | w ≠ y ∧ δ * ‖w - y‖ / ‖x' - y‖ < ‖w - x'‖},
        (torsion n s x' - torsion n s w) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s))
      (𝓝[>] 0) (𝓝 (1 / cns n s)) := by
  have hx'y_n : 0 < ‖x' - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx'y)
  let f := torsion n s
  let S : ℝ → Set (Space n) := fun δ => {w : Space n | w ≠ y ∧ δ * ‖w - y‖ / ‖x' - y‖ < ‖w - x'‖}
  let S' : ℝ → Set (Space n) := fun δ => S δ ∪ {y}
  obtain ⟨hS'_symm, hS_sub⟩ := poissonKernelExt_unit_shell_symm hx'y
  have hf_meas : Measurable f := by unfold f torsion; fun_prop
  have hf_bd : ∀ w, |f w| ≤ 1 := fun w => by
    unfold f torsion
    rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    calc (max (1 - ‖w‖ ^ 2) 0) ^ s ≤ (1 : ℝ) ^ s :=
          Real.rpow_le_rpow (le_max_right _ _) (max_le (by nlinarith [norm_nonneg w]) zero_le_one) hs0.le
      _ = 1 := Real.one_rpow s
  have htor := torsion_fractionalLaplacian_eq hn hs0 hs1 hx'_ball
  have hlim_std := pv_tendsto_half_testFractionalLaplacian hn htor.1
    (fun δ hδ => integrableOn_outside_of_bounded hn hs0 hf_meas hf_bd x' hδ)
  rw [htor.2, show (1 / 2 : ℝ) * (2 / cns n s) = 1 / cns n s by ring] at hlim_std
  set ρf := (1 - ‖x'‖) / 2
  have hρf : 0 < ρf := by simp only [ρf]; linarith
  have hf_C1 : ContDiffOn ℝ 1 (fun z : Space n => (1 - ‖z‖ ^ 2) ^ s) (ball (0 : Space n) 1) := by
    refine ContDiffOn.rpow_const_of_ne (contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn) fun z hz => ?_
    rw [mem_ball_zero_iff] at hz; exact (by nlinarith [norm_nonneg z] : 0 < 1 - ‖z‖ ^ 2).ne'
  have hsub_f : closedBall x' ρf ⊆ ball (0 : Space n) 1 := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball_zero_iff]
    have := norm_sub_norm_le z x'; simp only [ρf] at hz; linarith
  obtain ⟨Lf0, hLf0⟩ := (isCompact_closedBall x' ρf).exists_bound_of_continuousOn
    (((hf_C1.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr
      fun z hz => (fderivWithin_of_isOpen isOpen_ball hz).symm).mono hsub_f)
  set Lf := max Lf0 1
  have hlip_f : ∀ w, ‖w - x'‖ ≤ ρf → |f x' - f w| ≤ Lf * ‖w - x'‖ := fun w hw => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z : Space n => (1 - ‖z‖ ^ 2) ^ s)
      (s := closedBall x' ρf) (C := Lf)
      (fun z hz => ((hf_C1.contDiffAt (isOpen_ball.mem_nhds (hsub_f hz))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => le_trans (hLf0 z hz) (le_max_left _ _))
      (convex_closedBall x' ρf) (mem_closedBall_self hρf.le) (by rwa [mem_closedBall, dist_eq_norm])
    have hfx' : f x' = (1 - ‖x'‖ ^ 2) ^ s := by
      simp [f, torsion, max_eq_left (by nlinarith [norm_nonneg x'] : 0 ≤ 1 - ‖x'‖ ^ 2)]
    have hfw : f w = (1 - ‖w‖ ^ 2) ^ s := by
      have hmem : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hsub_f (by rwa [mem_closedBall, dist_eq_norm])
      simp [f, torsion, max_eq_left (by nlinarith [norm_nonneg w] : 0 ≤ 1 - ‖w‖ ^ 2)]
    rw [hfx', hfw]; simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
  have hS'_meas : ∀ δ : ℝ, MeasurableSet (S' δ) := fun δ =>
    ((measurableSet_singleton y).compl.inter
      (isOpen_lt ((continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))).div_const ‖x' - y‖)
        (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet).union
      (measurableSet_singleton y)
  have hsh := pv_shell_diff_tendsto_zero hn hs0 hs1 (x' := x') (F := f)
    (ρ₀ := ρf) (L := Lf) (C := 2 / ‖x' - y‖) hρf (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (by positivity) hlip_f S' (Eventually.of_forall hS'_meas) hS'_symm
    (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (integrableOn_outside_of_bounded hn hs0 hf_meas hf_bd x' hδ).congr_fun
        (fun w _ => by dsimp only; rw [norm_sub_rev x' w])
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet)
    (by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ‖x' - y‖ / 2)] with δ hδ
      have h1 := (integrableOn_outside_of_bounded hn hs0 hf_meas hf_bd x' (half_pos hδ.1)).mono_set (hS_sub δ hδ)
      exact (h1.union (integrableOn_singleton_space hn _ y)).congr_fun
        (fun w _ => by dsimp only; rw [norm_sub_rev x' w]) (hS'_meas δ))
  have hsum := hlim_std.add hsh
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ‖x' - y‖ / 2)] with δ hδ
  have hdisj : Disjoint (S δ) {y} := disjoint_singleton_right.mpr fun h => h.1 rfl
  have h1 := (integrableOn_outside_of_bounded hn hs0 hf_meas hf_bd x' (half_pos hδ.1)).mono_set (hS_sub δ hδ)
  have hS'_eq : ∫ w in S' δ, (f x' - f w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s) =
      ∫ w in S δ, (f x' - f w) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s) := by
    have hcon : ∫ w in S' δ, (f x' - f w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s) =
        ∫ w in S' δ, (f x' - f w) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s) :=
      setIntegral_congr_fun (hS'_meas δ) (fun w _ => by rw [norm_sub_rev])
    rw [hcon, setIntegral_union hdisj (measurableSet_singleton y) h1 (integrableOn_singleton_space hn _ y)]
    simp [volume_singleton_space hn y]
  have hstd_eq : ∫ w in {w : Space n | δ < ‖w - x'‖}, (f x' - f w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s) =
      ∫ w in {w : Space n | δ < ‖w - x'‖}, (f x' - f w) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s) :=
    setIntegral_congr_fun
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
      (fun w _ => by rw [norm_sub_rev])
  rw [hS'_eq, hstd_eq]; ring
private lemma poissonKernelExt_unit_lim_riesz {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {x' y : Space n} (hx'y : x' ≠ y) :
    Tendsto (fun δ : ℝ =>
      ∫ w in {w : Space n | w ≠ y ∧ δ * ‖w - y‖ / ‖x' - y‖ < ‖w - x'‖},
        (‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s))
      (𝓝[>] 0) (𝓝 0) := by
  have hx'y_n : 0 < ‖x' - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx'y)
  let S : ℝ → Set (Space n) := fun δ => {w : Space n | w ≠ y ∧ δ * ‖w - y‖ / ‖x' - y‖ < ‖w - x'‖}
  let S' : ℝ → Set (Space n) := fun δ => S δ ∪ {y}
  obtain ⟨hS'_symm, hS_sub⟩ := poissonKernelExt_unit_shell_symm hx'y
  have hr0 := riesz_pv_eq_zero hn hs0 hs1 hx'y
  let Fr : Space n → ℝ := fun w => ‖w - y‖ ^ (2 * s - (n : ℝ))
  have hFr_C1 : ContDiffOn ℝ 1 Fr (ball x' (3 * ‖x' - y‖ / 4)) := by
    have hnsq : ContDiffOn ℝ 1 (fun w : Space n => ‖w - y‖ ^ 2) (ball x' (3 * ‖x' - y‖ / 4)) :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffOn
    have hpos : ∀ w ∈ ball x' (3 * ‖x' - y‖ / 4), ‖w - y‖ ^ 2 ≠ 0 := fun w hw => by
      rw [mem_ball, dist_eq_norm] at hw
      have := norm_sub_norm_le (x' - y) (x' - w)
      rw [show (x' - y) - (x' - w) = w - y by abel, norm_sub_rev x' w] at this
      exact (sq_pos_of_pos (by linarith)).ne'
    refine (hnsq.rpow_const_of_ne hpos (p := (2 * s - (n : ℝ)) / 2)).congr fun w _ => ?_
    dsimp only [Fr]
    rw [← Real.rpow_natCast ‖w - y‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  obtain ⟨Lr0, hLr0⟩ := (isCompact_closedBall x' (‖x' - y‖ / 2)).exists_bound_of_continuousOn
    (((hFr_C1.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr
      fun z hz => (fderivWithin_of_isOpen isOpen_ball hz).symm).mono fun z hz => by
      rw [mem_closedBall] at hz; rw [mem_ball]; linarith)
  set Lr := max Lr0 1
  have hlip_r : ∀ w, ‖w - x'‖ ≤ ‖x' - y‖ / 2 → |Fr x' - Fr w| ≤ Lr * ‖w - x'‖ := fun w hw => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Fr)
      (s := closedBall x' (‖x' - y‖ / 2)) (C := Lr)
      (fun z hz => ((hFr_C1.contDiffAt (isOpen_ball.mem_nhds (by rw [mem_closedBall] at hz; rw [mem_ball]; linarith))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => le_trans (hLr0 z hz) (le_max_left _ _))
      (convex_closedBall x' (‖x' - y‖ / 2)) (mem_closedBall_self (by positivity))
      (by rwa [mem_closedBall, dist_eq_norm])
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
  have hS'_meas : ∀ δ : ℝ, MeasurableSet (S' δ) := fun δ =>
    ((measurableSet_singleton y).compl.inter
      (isOpen_lt ((continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))).div_const ‖x' - y‖)
        (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet).union
      (measurableSet_singleton y)
  have hsh := pv_shell_diff_tendsto_zero hn hs0 hs1 (x' := x') (F := Fr)
    (ρ₀ := ‖x' - y‖ / 2) (L := Lr) (C := 2 / ‖x' - y‖) (by positivity)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (by positivity) hlip_r S'
    (Eventually.of_forall hS'_meas) hS'_symm
    (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (riesz_integrableOn_outside hn hs0 hs1 hx'y hδ).congr_fun
        (fun w _ => by dsimp only [Fr]; rw [norm_sub_rev x' w])
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet)
    (by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ‖x' - y‖ / 2)] with δ hδ
      have h1 := (riesz_integrableOn_outside hn hs0 hs1 hx'y (half_pos hδ.1)).mono_set (hS_sub δ hδ)
      exact (h1.union (integrableOn_singleton_space hn _ y)).congr_fun
        (fun w _ => by dsimp only [Fr]; rw [norm_sub_rev x' w]) (hS'_meas δ))
  have hsum := hr0.add hsh
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ‖x' - y‖ / 2)] with δ hδ
  have hdisj : Disjoint (S δ) {y} := disjoint_singleton_right.mpr fun h => h.1 rfl
  have h1 := (riesz_integrableOn_outside hn hs0 hs1 hx'y (half_pos hδ.1)).mono_set (hS_sub δ hδ)
  have hS'_eq : ∫ w in S' δ, (Fr x' - Fr w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s) =
      ∫ w in S δ, (‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s) := by
    have hcon : ∫ w in S' δ, (Fr x' - Fr w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s) =
        ∫ w in S' δ, (‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s) :=
      setIntegral_congr_fun (hS'_meas δ) (fun w _ => by simp only [Fr, norm_sub_rev])
    rw [hcon, setIntegral_union hdisj (measurableSet_singleton y) h1 (integrableOn_singleton_space hn _ y)]
    simp [volume_singleton_space hn y]
  have hstd_eq : ∫ w in {w : Space n | δ < ‖w - x'‖}, (Fr x' - Fr w) / ‖w - x'‖ ^ ((n : ℝ) + 2 * s) =
      ∫ w in {w : Space n | δ < ‖w - x'‖},
        (‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s) :=
    setIntegral_congr_fun
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet
      (fun w _ => by simp only [Fr, norm_sub_rev])
  rw [hS'_eq, hstd_eq]; ring
theorem poissonKernelExt_unit_fractionalLaplacian_eq {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {x y : Space n} (hx : ‖x‖ < 1) (hy : 1 < ‖y‖) :
    ∫ h, testKernel s (pKExt n s 1 y) x h =
      2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) := by
  set R := Real.sqrt (‖y‖ ^ 2 - 1)
  have hRsq : R ^ 2 = ‖y‖ ^ 2 - 1 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
  have hR : 0 < R := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
  have hxy : x ≠ y := fun h => by subst h; linarith
  set x' := sInv y R x
  have hx'y : x' ≠ y := sphereInv_ne hR hxy
  have hx'_ball : ‖x'‖ < 1 := by
    have h1 := sphereInv_unitBall_eq (w := x) hRsq hxy
    have hpos : 0 < 1 - ‖x'‖ ^ 2 := by
      rw [show x' = sInv y R x from rfl, h1]
      exact mul_pos (div_pos (sq_pos_of_pos hR) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))))
        (by nlinarith [norm_nonneg x])
    nlinarith [norm_nonneg x']
  have hxy_n : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hx'y_n : 0 < ‖x' - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx'y)
  let K := pKExt n s 1 y
  let f := torsion n s
  let lam : ℝ := cns n s / ‖x - y‖ ^ ((n : ℝ) + 2 * s)
  let delta : ℝ → ℝ := fun ε => ε * R ^ 2 / ‖x - y‖ ^ 2
  have hdelta_tendsto : Tendsto delta (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : ContinuousAt delta 0 := by unfold delta; fun_prop
      simpa [delta] using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      change 0 < ε * R ^ 2 / ‖x - y‖ ^ 2; positivity
  let S : ℝ → Set (Space n) := fun δ => {w : Space n | w ≠ y ∧ δ * ‖w - y‖ / ‖x' - y‖ < ‖w - x'‖}
  have hpullback : ∀ ε > 0,
      ∫ z in {z : Space n | ε < ‖z - x‖}, (K x - K z) / ‖x - z‖ ^ ((n : ℝ) + 2 * s) =
        lam * ∫ w in S (delta ε),
          ((f x' - f w) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s) -
            f x' * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) *
              ((‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) /
                ‖x' - w‖ ^ ((n : ℝ) + 2 * s))) := fun ε hε =>
    poissonKernelExt_unit_pullback hn hs0 hx hy hε
  have hint_K := integrable_testKernel_poissonKernelExt hn hs0 hs1 one_pos hx hy
  have hK_meas : Measurable K := by
    have : Measurable (fun z => pK n s 1 z y) := by unfold pK; fun_prop
    exact this.ite (isOpen_lt continuous_norm continuous_const).measurableSet measurable_const
  set MK := cns n s * (1 ^ 2 / (‖y‖ ^ 2 - 1 ^ 2)) ^ s / (‖y‖ - 1) ^ n
  have hK_bd : ∀ z, |K z| ≤ MK := fun z => by
    unfold K pKExt
    by_cases hz : ‖z‖ < 1
    · rw [if_pos hz]; unfold pK
      have hc := cns_pos hn hs0 hs1
      have hdy : 0 < ‖y‖ ^ 2 - 1 ^ 2 := by nlinarith [norm_nonneg y]
      have hdz : 0 < 1 ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hzy : ‖y‖ - 1 ≤ ‖z - y‖ := by have := norm_sub_norm_le y z; rw [norm_sub_rev]; linarith
      rw [abs_of_nonneg (by positivity)]
      refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by linarith) hzy n)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by nlinarith [norm_nonneg z]) hdy.le) hs0.le) hc.le
    · rw [if_neg hz, abs_zero]
      have hc := cns_pos hn hs0 hs1
      have hdy : 0 < ‖y‖ ^ 2 - 1 ^ 2 := by nlinarith [norm_nonneg y]
      have hy1 : 0 < ‖y‖ - 1 := by linarith
      positivity
  have hlim_L := pv_tendsto_half_testFractionalLaplacian hn hint_K
    (fun ε hε => integrableOn_outside_of_bounded hn hs0 hK_meas hK_bd x hε)
  have hS_sub := (poissonKernelExt_unit_shell_symm hx'y).2
  have hf_meas : Measurable f := by unfold f torsion; fun_prop
  have hf_bd : ∀ w, |f w| ≤ 1 := fun w => by
    unfold f torsion
    rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    calc (max (1 - ‖w‖ ^ 2) 0) ^ s ≤ (1 : ℝ) ^ s :=
          Real.rpow_le_rpow (le_max_right _ _) (max_le (by nlinarith [norm_nonneg w]) zero_le_one) hs0.le
      _ = 1 := Real.one_rpow s
  have hlim_f := poissonKernelExt_unit_lim_torsion hn hs0 hs1 hx'_ball hx'y
  have hlim_r := poissonKernelExt_unit_lim_riesz hn hs0 hs1 hx'y
  have hlim_R : Tendsto (fun ε : ℝ => ∫ z in {z : Space n | ε < ‖z - x‖},
      (K x - K z) / ‖x - z‖ ^ ((n : ℝ) + 2 * s)) (𝓝[>] 0) (𝓝 (1 / ‖x - y‖ ^ ((n : ℝ) + 2 * s))) := by
    have hcomb : Tendsto (fun δ : ℝ => lam * ((∫ w in S δ, (f x' - f w) / ‖x' - w‖ ^ ((n : ℝ) + 2 * s)) -
        f x' * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) *
          ∫ w in S δ, (‖x' - y‖ ^ (2 * s - (n : ℝ)) - ‖w - y‖ ^ (2 * s - (n : ℝ))) /
            ‖x' - w‖ ^ ((n : ℝ) + 2 * s)))
        (𝓝[>] 0) (𝓝 (lam * (1 / cns n s - f x' * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * 0))) :=
      (hlim_f.sub (hlim_r.const_mul _)).const_mul lam
    have hval : lam * (1 / cns n s - f x' * ‖x' - y‖ ^ ((n : ℝ) - 2 * s) * 0) =
        1 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) := by
      simp only [lam, mul_zero, sub_zero]
      field_simp [(cns_pos hn hs0 hs1).ne']
    rw [hval] at hcomb
    refine (hcomb.comp hdelta_tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hdelta_tendsto.eventually (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ‖x' - y‖ / 2))] with ε hε hδ
    rw [Function.comp_apply, hpullback ε hε]
    congr 1
    have hi1 := (integrableOn_outside_of_bounded hn hs0 hf_meas hf_bd x' (half_pos hδ.1)).mono_set (hS_sub _ hδ)
    have hi2 := ((riesz_integrableOn_outside hn hs0 hs1 hx'y (half_pos hδ.1)).mono_set (hS_sub _ hδ)).const_mul
      (f x' * ‖x' - y‖ ^ ((n : ℝ) - 2 * s))
    rw [integral_sub hi1 hi2, integral_const_mul]
  have heq := tendsto_nhds_unique hlim_L hlim_R
  rw [show (2 : ℝ) / ‖x - y‖ ^ ((n : ℝ) + 2 * s) = 2 * (1 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) by ring]
  linarith
theorem poissonKernelExt_fractionalLaplacian_eq {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {x y : Space n} (hx : ‖x‖ < r) (hy : r < ‖y‖) :
    Integrable (testKernel s (pKExt n s r y) x) volume ∧
      ∫ h, testKernel s (pKExt n s r y) x h =
        2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) := by
  refine ⟨integrable_testKernel_poissonKernelExt hn hs0 hs1 hr hx hy, ?_⟩
  set x0 := r⁻¹ • x
  set y0 := r⁻¹ • y
  have hx0 : ‖x0‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]; linarith
  have hy0 : 1 < ‖y0‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), lt_inv_mul_iff₀ hr]; linarith
  have hscale_K : ∀ z : Space n, pKExt n s r y (r • z) = r ^ (-(n : ℝ)) * pKExt n s 1 y0 z := by
    intro z
    unfold pKExt
    have hnorm : ‖r • z‖ < r ↔ ‖z‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, mul_lt_iff_lt_one_right hr]
    by_cases hz : ‖z‖ < 1
    · rw [if_pos (hnorm.mpr hz), if_pos hz]
      unfold pK
      have hy0_eq : ‖y0‖ = ‖y‖ / r := by
        simp only [y0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div]
      have hfrac : (r ^ 2 - ‖r • z‖ ^ 2) / (‖y‖ ^ 2 - r ^ 2) = (1 ^ 2 - ‖z‖ ^ 2) / (‖y0‖ ^ 2 - 1 ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, hy0_eq]
        field_simp [hr.ne', (by nlinarith [norm_nonneg y] : ‖y‖ ^ 2 - r ^ 2 ≠ 0)]
      have hdiff : ‖r • z - y‖ = r * ‖z - y0‖ := by
        have : r • z - y = r • (z - y0) := by simp only [y0, smul_sub, smul_inv_smul₀ hr.ne']
        rw [this, norm_smul, Real.norm_of_nonneg hr.le]
      rw [hfrac, hdiff, mul_pow, Real.rpow_neg hr.le, Real.rpow_natCast]
      field_simp [hr.ne']
    · rw [if_neg (mt hnorm.mp hz), if_neg hz, mul_zero]
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hcov : ∫ h, testKernel s (pKExt n s r y) x h =
      r ^ n * ∫ h', testKernel s (pKExt n s r y) x (r • h') := by
    have h := Measure.integral_comp_smul (μ := (volume : Measure (Space n)))
      (f := testKernel s (pKExt n s r y) x) r
    rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hr n)), smul_eq_mul] at h
    rw [h]; field_simp [hr.ne']
  rw [hcov]
  have hpt : ∀ h' : Space n,
      testKernel s (pKExt n s r y) x (r • h') =
        r ^ (-(2 * (n : ℝ) + 2 * s)) *
          testKernel s (pKExt n s 1 y0) x0 h' := by
    intro h'
    unfold testKernel
    have hx_eq : x = r • x0 := by simp only [x0, smul_inv_smul₀ hr.ne']
    have hxp : x + r • h' = r • (x0 + h') := by rw [smul_add, ← hx_eq]
    have hxm : x - r • h' = r • (x0 - h') := by rw [smul_sub, ← hx_eq]
    rw [hxp, hxm, hx_eq, hscale_K, hscale_K, hscale_K,
      norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg h')]
    have hfac : 2 * (r ^ (-(n : ℝ)) * pKExt n s 1 y0 x0) -
        r ^ (-(n : ℝ)) * pKExt n s 1 y0 (x0 + h') -
        r ^ (-(n : ℝ)) * pKExt n s 1 y0 (x0 - h') =
        r ^ (-(n : ℝ)) * (2 * pKExt n s 1 y0 x0 -
          pKExt n s 1 y0 (x0 + h') - pKExt n s 1 y0 (x0 - h')) := by ring
    rw [hfac, mul_div_mul_comm, ← Real.rpow_sub hr]
    congr 2; ring
  simp_rw [hpt]
  rw [integral_const_mul, poissonKernelExt_unit_fractionalLaplacian_eq hn hs0 hs1 hx0 hy0]
  have hxy0 : ‖x - y‖ = r * ‖x0 - y0‖ := by
    have : x - y = r • (x0 - y0) := by simp only [x0, y0, smul_sub, smul_inv_smul₀ hr.ne']
    rw [this, norm_smul, Real.norm_of_nonneg hr.le]
  rw [hxy0, Real.mul_rpow hr.le (norm_nonneg _), ← mul_assoc,
    ← Real.rpow_natCast r n, ← Real.rpow_add hr,
    show (n : ℝ) + -(2 * (n : ℝ) + 2 * s) = -((n : ℝ) + 2 * s) by ring,
    Real.rpow_neg hr.le]
  field_simp [(Real.rpow_pos_of_pos hr _).ne']
end Mod2

section Mod3
open Set Filter MeasureTheory Metric Topology
open scoped Topology
def L1Wt (n : ℕ) (s : ℝ) (w : Space n → ℝ) : Prop :=
  Integrable (fun y : Space n => w y / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) volume
lemma integrableOn_boundary_weight_of_continuous {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {w : Space n → ℝ}
    (hw_cont : Continuous w) (hw_wt : L1Wt n s w) :
    IntegrableOn (fun y : Space n => |w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)))
      {y : Space n | r < ‖y‖} := by
  haveI : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hmeas : Measurable (fun y : Space n => |w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) :=
    (continuous_abs.comp hw_cont).measurable.div
      ((((continuous_norm.pow 2).sub continuous_const).measurable.pow_const s).mul
        (measurable_const.add (continuous_norm.pow n).measurable))
  have hunion : {y : Space n | r < ‖y‖} =
      {y : Space n | r < ‖y‖ ∧ ‖y‖ ≤ 2 * r} ∪ {y : Space n | 2 * r < ‖y‖} := by
    ext y; simp only [mem_union, mem_setOf_eq]
    constructor
    · intro h; by_cases h2 : ‖y‖ ≤ 2 * r; exact Or.inl ⟨h, h2⟩; exact Or.inr (not_le.mp h2)
    · rintro (⟨h, _⟩ | h); exact h; linarith
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  ·
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Space n) (2 * r)).exists_bound_of_continuousOn hw_cont.continuousOn
    set M := max M0 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hset_meas : MeasurableSet {y : Space n | r < ‖y‖ ∧ ‖y‖ ≤ 2 * r} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hdom : IntegrableOn (fun y : Space n => M * r ^ (-s) * (‖y‖ - r) ^ (-s))
        {y : Space n | r < ‖y‖ ∧ ‖y‖ ≤ 2 * r} := by
      rw [← integrable_indicator_iff hset_meas]
      have hrad := (integrable_fun_norm_addHaar (E := Space n) (μ := volume)
        (f := fun t : ℝ => if r < t ∧ t ≤ 2 * r then M * r ^ (-s) * (t - r) ^ (-s) else 0)).mpr ?_
      · refine hrad.congr (Eventually.of_forall fun y => ?_)
        by_cases hy : r < ‖y‖ ∧ ‖y‖ ≤ 2 * r <;> simp [indicator, hy]
      · rw [hdim]
        have hu1 : Ioc 0 r ∪ Ioc r (2 * r) = Ioc 0 (2 * r) := Ioc_union_Ioc_eq_Ioc hr.le (by linarith)
        have hu2 : Ioc 0 (2 * r) ∪ Ioi (2 * r) = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by linarith)
        rw [← hu2, ← hu1]
        refine (IntegrableOn.union ?_ ?_).union ?_
        · exact integrableOn_zero.congr_fun (fun t ht => by simp [not_lt.mpr ht.2]) measurableSet_Ioc
        · have hshift : IntegrableOn (fun t : ℝ => (t - r) ^ (-s)) (Ioc r (2 * r)) := by
            have h0 : IntegrableOn (fun u : ℝ => u ^ (-s)) (Ioc 0 r) :=
              (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)).1
            rw [← integrable_indicator_iff measurableSet_Ioc]
            refine (((integrable_indicator_iff measurableSet_Ioc).mpr h0).comp_sub_right r).congr
              (Eventually.of_forall fun t => ?_)
            by_cases ht : t ∈ Ioc r (2 * r)
            · have ht' : t - r ∈ Ioc 0 r := ⟨by linarith [ht.1], by linarith [ht.2]⟩
              dsimp only; rw [indicator_of_mem ht', indicator_of_mem ht]
            · have ht' : t - r ∉ Ioc 0 r := fun ⟨h1, h2⟩ => ht ⟨by linarith, by linarith⟩
              dsimp only; rw [indicator_of_notMem ht', indicator_of_notMem ht]
          refine (hshift.const_mul ((2 * r) ^ (n - 1) * (M * r ^ (-s)))).mono' ?_ ?_
          · exact (Measurable.aestronglyMeasurable (by
              have hm : Measurable (fun t : ℝ => if r < t ∧ t ≤ 2 * r then M * r ^ (-s) * (t - r) ^ (-s) else 0) :=
                Measurable.ite ((isOpen_lt continuous_const continuous_id).measurableSet.inter
                  (isClosed_le continuous_id continuous_const).measurableSet) (by fun_prop) measurable_const
              exact (measurable_id.pow_const (n - 1)).smul hm))
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht0 : 0 < t := lt_trans hr ht.1
          have htr : 0 < t - r := sub_pos.mpr ht.1
          rw [smul_eq_mul, if_pos (show r < t ∧ t ≤ 2 * r from ht), Real.norm_of_nonneg (by positivity)]
          have hpow : t ^ (n - 1) ≤ (2 * r) ^ (n - 1) :=
            pow_le_pow_left₀ (lt_trans hr ht.1).le ht.2 _
          calc t ^ (n - 1) * (M * r ^ (-s) * (t - r) ^ (-s))
              ≤ (2 * r) ^ (n - 1) * (M * r ^ (-s) * (t - r) ^ (-s)) :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
            _ = (2 * r) ^ (n - 1) * (M * r ^ (-s)) * (t - r) ^ (-s) := by ring
        · exact IntegrableOn.congr_fun integrableOn_zero
            (fun t ht => by simp [not_le.mpr (mem_Ioi.mp ht)]) measurableSet_Ioi
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hset_meas] with y ⟨hyr, hy2r⟩
    have hyr_pos : 0 < ‖y‖ - r := sub_pos.mpr hyr
    have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
    have hwy : |w y| ≤ M := by
      have hm : y ∈ closedBall (0 : Space n) (2 * r) := by rwa [mem_closedBall_zero_iff]
      exact le_trans (by simpa [Real.norm_eq_abs] using hM0 y hm) (le_max_left _ _)
    have hdiff : r * (‖y‖ - r) ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith
    have h1y : (1 : ℝ) ≤ 1 + ‖y‖ ^ n := by linarith [pow_nonneg (norm_nonneg y) n]
    rw [Real.norm_of_nonneg (by positivity)]
    calc |w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))
        ≤ M / ((r * (‖y‖ - r)) ^ s * 1) := by
          refine div_le_div₀ hM.le hwy (by positivity) ?_
          exact mul_le_mul (Real.rpow_le_rpow (by positivity) hdiff hs0.le) h1y zero_le_one (by positivity)
      _ = M * r ^ (-s) * (‖y‖ - r) ^ (-s) := by
          rw [mul_one, Real.mul_rpow hr.le hyr_pos.le,
            Real.rpow_neg hr.le, Real.rpow_neg hyr_pos.le]
          field_simp [(Real.rpow_pos_of_pos hr s).ne', (Real.rpow_pos_of_pos hyr_pos s).ne']
  ·
    set C := (4 / 3 : ℝ) ^ s * (1 + (2 * r) ^ (-((n : ℝ) + 2 * s)))
    have hC_nn : 0 ≤ C := by simp only [C]; positivity
    have hdom : IntegrableOn (fun y : Space n => C * (|w y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))))
        {y : Space n | 2 * r < ‖y‖} := by
      have h1 : Integrable (fun y : Space n => |w y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) volume := by
        refine hw_wt.norm.congr (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + ‖y‖ ^ ((n : ℝ) + 2 * s))]
      exact (h1.const_mul C).integrableOn
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with y hy
    have hy0 : 0 < ‖y‖ := lt_trans (by positivity) hy
    have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
    have hsq : (3 / 4 : ℝ) * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith
    have hpow1 : (3 / 4 : ℝ) ^ s * ‖y‖ ^ (2 * s) ≤ (‖y‖ ^ 2 - r ^ 2) ^ s := by
      have : ((3 / 4 : ℝ) * ‖y‖ ^ 2) ^ s = (3 / 4 : ℝ) ^ s * ‖y‖ ^ (2 * s) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
          ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy0.le]; norm_cast
      rw [← this]
      exact Real.rpow_le_rpow (by positivity) hsq hs0.le
    have hden_lo : (3 / 4 : ℝ) ^ s * ‖y‖ ^ ((n : ℝ) + 2 * s) ≤ (‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n) := by
      have hprod : ‖y‖ ^ (2 * s) * ‖y‖ ^ n = ‖y‖ ^ ((n : ℝ) + 2 * s) := by
        rw [← Real.rpow_natCast ‖y‖ n, ← Real.rpow_add hy0]; congr 1; ring
      have h1 : ‖y‖ ^ n ≤ 1 + ‖y‖ ^ n := by linarith
      calc (3 / 4 : ℝ) ^ s * ‖y‖ ^ ((n : ℝ) + 2 * s)
          = ((3 / 4 : ℝ) ^ s * ‖y‖ ^ (2 * s)) * ‖y‖ ^ n := by rw [← hprod]; ring
        _ ≤ (‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n) :=
            mul_le_mul hpow1 h1 (pow_nonneg hy0.le n) (by positivity)
    have hcmp : 1 + ‖y‖ ^ ((n : ℝ) + 2 * s) ≤ (1 + (2 * r) ^ (-((n : ℝ) + 2 * s))) * ‖y‖ ^ ((n : ℝ) + 2 * s) := by
      have h2r : (2 * r) ^ ((n : ℝ) + 2 * s) ≤ ‖y‖ ^ ((n : ℝ) + 2 * s) :=
        Real.rpow_le_rpow (by positivity) hy.le (by positivity)
      have hinv : 1 ≤ (2 * r) ^ (-((n : ℝ) + 2 * s)) * ‖y‖ ^ ((n : ℝ) + 2 * s) := by
        rw [Real.rpow_neg (by positivity), inv_mul_eq_div, one_le_div (by positivity)]
        exact h2r
      linarith
    have h43 : (3 / 4 : ℝ) ^ s * (4 / 3 : ℝ) ^ s = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num, Real.one_rpow]
    rw [Real.norm_of_nonneg (by positivity)]
    have hkey : 1 / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) ≤ C / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc 1 + ‖y‖ ^ ((n : ℝ) + 2 * s)
          ≤ (1 + (2 * r) ^ (-((n : ℝ) + 2 * s))) * ‖y‖ ^ ((n : ℝ) + 2 * s) := hcmp
        _ = C * ((3 / 4 : ℝ) ^ s * ‖y‖ ^ ((n : ℝ) + 2 * s)) := by
            simp only [C]
            calc (1 + (2 * r) ^ (-((n : ℝ) + 2 * s))) * ‖y‖ ^ ((n : ℝ) + 2 * s)
                = ((3 / 4 : ℝ) ^ s * (4 / 3 : ℝ) ^ s) *
                    (1 + (2 * r) ^ (-((n : ℝ) + 2 * s))) * ‖y‖ ^ ((n : ℝ) + 2 * s) := by rw [h43, one_mul]
              _ = (4 / 3 : ℝ) ^ s * (1 + (2 * r) ^ (-((n : ℝ) + 2 * s))) *
                    ((3 / 4 : ℝ) ^ s * ‖y‖ ^ ((n : ℝ) + 2 * s)) := by ring
        _ ≤ C * ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := mul_le_mul_of_nonneg_left hden_lo hC_nn
    calc |w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))
        = |w y| * (1 / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) := by ring
      _ ≤ |w y| * (C / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) := mul_le_mul_of_nonneg_left hkey (abs_nonneg _)
      _ = C * (|w y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) := by ring
lemma integrableOn_tail_of_hasL1Weight {n : ℕ} {s ρ : ℝ}
    (hs0 : 0 < s) (hρ : 0 < ρ) {w : Space n → ℝ} (hw : L1Wt n s w) (x : Space n) :
    IntegrableOn (fun y : Space n => w y / ‖x - y‖ ^ ((n : ℝ) + 2 * s))
      {y : Space n | ρ ≤ ‖y - x‖} := by
  set α := (n : ℝ) + 2 * s
  have hα : 0 < α := by positivity
  set K := max (1 / ρ) (1 + ‖x‖ / ρ)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C := (1 / ρ) ^ α + (2 * K) ^ α
  have hdom : IntegrableOn (fun y : Space n => C * (|w y| / (1 + ‖y‖ ^ α)))
      {y : Space n | ρ ≤ ‖y - x‖} := by
    have h1 : Integrable (fun y : Space n => |w y| / (1 + ‖y‖ ^ α)) volume := by
      refine hw.norm.congr (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + ‖y‖ ^ α)]
    exact (h1.const_mul C).integrableOn
  have hmeas : AEStronglyMeasurable (fun y : Space n => w y / ‖x - y‖ ^ α)
      (volume.restrict {y : Space n | ρ ≤ ‖y - x‖}) := by
    have hw_m : AEStronglyMeasurable w volume := by
      have hwt_c : Continuous (fun y : Space n => (1 : ℝ) + ‖y‖ ^ α) :=
        continuous_const.add (continuous_norm.rpow_const (fun _ => Or.inr hα.le))
      have hprod := hw.aestronglyMeasurable.mul hwt_c.aestronglyMeasurable
      refine hprod.congr (Eventually.of_forall fun y => ?_)
      exact div_mul_cancel₀ _ (by positivity : (1 : ℝ) + ‖y‖ ^ α ≠ 0)
    have hinv_m : Measurable (fun y : Space n => (‖x - y‖ ^ α)⁻¹) :=
      ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const α).inv
    exact (hw_m.restrict.mul hinv_m.aestronglyMeasurable).congr
      (Eventually.of_forall fun y => (div_eq_mul_inv _ _).symm)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem
    (measurableSet_le measurable_const (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)] with y hy
  have hxy : ρ ≤ ‖x - y‖ := by rwa [norm_sub_rev]
  have hxy0 : 0 < ‖x - y‖ := lt_of_lt_of_le hρ hxy
  have h1 : 1 ≤ (1 / ρ) ^ α * ‖x - y‖ ^ α := by
    rw [← Real.mul_rpow (by positivity) hxy0.le]
    exact Real.one_le_rpow (by rw [one_div_mul_eq_div, one_le_div hρ]; exact hxy) hα.le
  have hy_le : ‖y‖ ≤ 2 * K * ‖x - y‖ := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have := norm_add_le x (y - x); rw [add_sub_cancel, norm_sub_rev] at this; exact this
    have hx_le : ‖x‖ ≤ (‖x‖ / ρ) * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; exact mul_le_mul_of_nonneg_left hxy (norm_nonneg x)
    have hK2 : 1 + ‖x‖ / ρ ≤ K := le_max_right _ _
    nlinarith [norm_nonneg x]
  have h2 : ‖y‖ ^ α ≤ (2 * K) ^ α * ‖x - y‖ ^ α := by
    rw [← Real.mul_rpow (by positivity) hxy0.le]
    exact Real.rpow_le_rpow (norm_nonneg y) hy_le hα.le
  have hsum : 1 + ‖y‖ ^ α ≤ C * ‖x - y‖ ^ α := by simp only [C]; linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy0 α)]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  calc |w y| * (1 + ‖y‖ ^ α) ≤ |w y| * (C * ‖x - y‖ ^ α) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = C * |w y| * ‖x - y‖ ^ α := by ring
noncomputable def pExt (n : ℕ) (s r : ℝ) (w : Space n → ℝ) (x : Space n) : ℝ :=
  if ‖x‖ < r then ∫ y in {y : Space n | r < ‖y‖}, pK n s r x y * w y else w x
private lemma norm_sub_ge_linear_outside {n : ℕ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {x y : Space n} (hx : ‖x‖ ≤ r - δ) (hy : r < ‖y‖) :
    (δ / (r + 1)) * (1 + ‖y‖) ≤ ‖x - y‖ := by
  have hxy1 : δ ≤ ‖x - y‖ := by
    have := norm_sub_norm_le y x; rw [norm_sub_rev]; linarith
  have hxy2 : ‖y‖ - (r - δ) ≤ ‖x - y‖ := by
    have := norm_sub_norm_le y x; rw [norm_sub_rev]; linarith
  have hmul : δ * (1 + ‖y‖) ≤ (r + 1) * ‖x - y‖ := by
    have hrm : 0 ≤ r - δ := by linarith [norm_nonneg x]
    have ha : (r - δ) * δ ≤ (r - δ) * ‖x - y‖ := mul_le_mul_of_nonneg_left hxy1 hrm
    have hb : δ * (‖y‖ - (r - δ)) ≤ δ * ‖x - y‖ := mul_le_mul_of_nonneg_left hxy2 hδ.le
    nlinarith
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by linarith : 0 < r + 1)).mpr (by linarith)
lemma poissonKernel_mul_le_boundary_weight {n : ℕ} (hn : 0 < n) {s r δ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) (hδ : 0 < δ)
    {x y : Space n} (hx : ‖x‖ ≤ r - δ) (hy : r < ‖y‖) :
    pK n s r x y ≤
      (cns n s * r ^ (2 * s) * (2 * (r + 1) / δ) ^ n) /
        ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
  unfold pK
  have hc := cns_pos hn hs0 hs1
  have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
  have hdx : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hxy_lo := norm_sub_ge_linear_outside hr hδ hx hy
  have h1yn2 : 1 + ‖y‖ ^ n ≤ (2 * (1 + ‖y‖)) ^ n := by
    have h1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ n := one_le_pow₀ (by linarith [norm_nonneg y])
    have h2 : ‖y‖ ^ n ≤ (1 + ‖y‖) ^ n := pow_le_pow_left₀ (norm_nonneg y) (by linarith) n
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      simpa using this
    rw [mul_pow]; nlinarith
  have hpow_xy : (δ / (2 * (r + 1))) ^ n * (1 + ‖y‖ ^ n) ≤ ‖x - y‖ ^ n := by
    calc (δ / (2 * (r + 1))) ^ n * (1 + ‖y‖ ^ n)
        ≤ (δ / (2 * (r + 1))) ^ n * (2 * (1 + ‖y‖)) ^ n :=
          mul_le_mul_of_nonneg_left h1yn2 (by positivity)
      _ = ((δ / (r + 1)) * (1 + ‖y‖)) ^ n := by
          rw [← mul_pow]; congr 1; field_simp [(by linarith : (r : ℝ) + 1 ≠ 0)]
      _ ≤ ‖x - y‖ ^ n := pow_le_pow_left₀ (by positivity) hxy_lo n
  have hnum : ((r ^ 2 - ‖x‖ ^ 2) / (‖y‖ ^ 2 - r ^ 2)) ^ s ≤ r ^ (2 * s) / (‖y‖ ^ 2 - r ^ 2) ^ s := by
    rw [Real.div_rpow hdx hdy.le]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hdy.le s)
    calc (r ^ 2 - ‖x‖ ^ 2) ^ s ≤ (r ^ 2) ^ s :=
          Real.rpow_le_rpow hdx (by nlinarith [norm_nonneg x]) hs0.le
      _ = r ^ (2 * s) := by rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1
  have hinv_xy : 1 / ‖x - y‖ ^ n ≤ (2 * (r + 1) / δ) ^ n / (1 + ‖y‖ ^ n) := by
    have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hxy_lo
    rw [div_le_div_iff₀ (pow_pos hxy_pos n) (by positivity), one_mul]
    calc 1 + ‖y‖ ^ n
        = (2 * (r + 1) / δ) ^ n * ((δ / (2 * (r + 1))) ^ n * (1 + ‖y‖ ^ n)) := by
            rw [← mul_assoc, ← mul_pow,
              show 2 * (r + 1) / δ * (δ / (2 * (r + 1))) = 1 by field_simp [hδ.ne', (by linarith : (r : ℝ) + 1 ≠ 0)],
              one_pow, one_mul]
      _ ≤ (2 * (r + 1) / δ) ^ n * ‖x - y‖ ^ n := mul_le_mul_of_nonneg_left hpow_xy (by positivity)
  calc cns n s * ((r ^ 2 - ‖x‖ ^ 2) / (‖y‖ ^ 2 - r ^ 2)) ^ s / ‖x - y‖ ^ n
      = cns n s * ((r ^ 2 - ‖x‖ ^ 2) / (‖y‖ ^ 2 - r ^ 2)) ^ s * (1 / ‖x - y‖ ^ n) := by ring
    _ ≤ cns n s * (r ^ (2 * s) / (‖y‖ ^ 2 - r ^ 2) ^ s) * ((2 * (r + 1) / δ) ^ n / (1 + ‖y‖ ^ n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnum hc.le) hinv_xy (by positivity) (by positivity)
    _ = (cns n s * r ^ (2 * s) * (2 * (r + 1) / δ) ^ n) / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
        field_simp [(Real.rpow_pos_of_pos hdy s).ne', (by positivity : (1 : ℝ) + ‖y‖ ^ n ≠ 0)]
lemma integrableOn_poissonKernel_mul {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {w : Space n → ℝ}
    (hw_cont : Continuous w) (hw_wt : L1Wt n s w) {x : Space n} (hx : ‖x‖ < r) :
    IntegrableOn (fun y : Space n => pK n s r x y * w y) {y : Space n | r < ‖y‖} := by
  set δ := r - ‖x‖
  have hδ : 0 < δ := sub_pos.mpr hx
  have hdom := (integrableOn_boundary_weight_of_continuous hn hs0 hs1 hr hw_cont hw_wt).const_mul
    (cns n s * r ^ (2 * s) * (2 * (r + 1) / δ) ^ n)
  have hmeas : Measurable (fun y : Space n => pK n s r x y * w y) := by
    unfold pK; exact (by fun_prop : Measurable _).mul hw_cont.measurable
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with y hy
  have hpk_nn : 0 ≤ pK n s r x y := by
    unfold pK
    have hc := cns_pos hn hs0 hs1
    have h1 : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have h2 : 0 ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
    positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpk_nn, mul_div_assoc']
  have hbd := poissonKernel_mul_le_boundary_weight hn hs0 hs1 hr hδ
    (show ‖x‖ ≤ r - δ by dsimp only [δ]; linarith) hy
  calc pK n s r x y * |w y|
      ≤ ((cns n s * r ^ (2 * s) * (2 * (r + 1) / δ) ^ n) / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) * |w y| :=
        mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    _ = cns n s * r ^ (2 * s) * (2 * (r + 1) / δ) ^ n * |w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by ring
private lemma continuousAt_poissonExt_boundary {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {w : Space n → ℝ}
    (hw_cont : Continuous w) (hw_wt : L1Wt n s w) {x₀ : Space n} (hx_eq : ‖x₀‖ = r) :
    ContinuousAt (pExt n s r w) x₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hx₀_val : pExt n s r w x₀ = w x₀ := by simp [pExt, hx_eq]
  rw [hx₀_val]
  obtain ⟨η, hη, hwη⟩ := Metric.continuousAt_iff.mp hw_cont.continuousAt (ε / 2) (half_pos hε)
  have hwt_sub : L1Wt n s (fun y => w y - w x₀) := by
    have hc : Integrable (fun y : Space n => w x₀ / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) volume := by
      have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
      have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
      have hrad := (integrable_fun_norm_addHaar (E := Space n) (μ := volume)
        (f := fun t : ℝ => w x₀ / (1 + t ^ ((n : ℝ) + 2 * s)))).mpr ?_
      · exact hrad
      · rw [hdim]
        have h1 : IntegrableOn (fun t : ℝ => t ^ (n - 1) • (w x₀ / (1 + t ^ ((n : ℝ) + 2 * s)))) (Ioc 0 1) := by
          have hcont : ContinuousOn (fun t : ℝ => t ^ (n - 1) * (w x₀ / (1 + t ^ ((n : ℝ) + 2 * s)))) (Icc 0 1) :=
            (continuousOn_pow (n - 1)).mul (continuousOn_const.div
              (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ => Or.inr (by positivity)))
              fun t ht => by
                have ht0 : 0 ≤ t := ht.1
                exact (by positivity : 0 < 1 + t ^ ((n : ℝ) + 2 * s)).ne')
          simpa [smul_eq_mul] using hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have h2 : IntegrableOn (fun t : ℝ => t ^ (n - 1) • (w x₀ / (1 + t ^ ((n : ℝ) + 2 * s)))) (Ioi 1) := by
          have hdom := (integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (c := 1) (by linarith) one_pos).const_mul |w x₀|
          refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos ht0 _),
            abs_of_pos (by positivity : 0 < 1 + t ^ ((n : ℝ) + 2 * s)), Real.rpow_neg ht0.le]
          calc t ^ (n - 1) * (|w x₀| / (1 + t ^ ((n : ℝ) + 2 * s)))
              ≤ t ^ (n - 1) * (|w x₀| / t ^ ((n : ℝ) + 2 * s)) := by gcongr; linarith
            _ = |w x₀| * (t ^ ((n : ℝ) + 2 * s))⁻¹ * t ^ (n - 1) := by ring
            _ = |w x₀| * (t ^ (1 + 2 * s))⁻¹ := by
                rw [mul_assoc]; congr 1
                rw [← Real.rpow_natCast t (n - 1), ← div_eq_inv_mul, ← Real.rpow_sub ht0,
                  ← Real.rpow_neg ht0.le]
                congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
        rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
        exact h1.union h2
    refine (hw_wt.sub hc).congr (Eventually.of_forall fun y => by dsimp only [Pi.sub_apply]; ring)
  have hI_int : IntegrableOn
      (fun y : Space n => |w y - w x₀| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)))
      {y : Space n | r < ‖y‖} :=
    integrableOn_boundary_weight_of_continuous hn hs0 hs1 hr (hw_cont.sub continuous_const) hwt_sub
  set I := ∫ y in {y : Space n | r < ‖y‖},
    |w y - w x₀| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))
  have hI_nn : 0 ≤ I := setIntegral_nonneg (isOpen_lt continuous_const continuous_norm).measurableSet
    fun y hy => by
      have hyr : r < ‖y‖ := hy
      have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
      positivity
  set c_η := min (η / (4 * (r + 1))) (1 / 2)
  have hcη : 0 < c_η := lt_min (by positivity) (by norm_num)
  set K := cns n s * (2 / c_η) ^ n * (I + 1)
  have hK : 0 < K := by have := cns_pos hn hs0 hs1; positivity
  have hlim_rad : Tendsto (fun x : Space n => K * (max (r ^ 2 - ‖x‖ ^ 2) 0) ^ s) (𝓝 x₀) (𝓝 0) := by
    have hc : ContinuousAt (fun x : Space n => K * (max (r ^ 2 - ‖x‖ ^ 2) 0) ^ s) x₀ :=
      continuousAt_const.mul
        (((continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).max continuousAt_const).rpow_const
          (Or.inr hs0.le))
    simpa [hx_eq, Real.zero_rpow hs0.ne'] using hc.tendsto
  obtain ⟨δ1, hδ1, hδ1_lt⟩ := Metric.tendsto_nhds.mp hlim_rad (ε / 2) (half_pos hε) |> fun h =>
    Metric.mem_nhds_iff.mp h
  refine ⟨min (η / 2) δ1, lt_min (half_pos hη) hδ1, ?_⟩
  intro x hx
  have hx_η : dist x x₀ < η / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_δ1 : dist x x₀ < δ1 := lt_of_lt_of_le hx (min_le_right _ _)
  by_cases hxr : ‖x‖ < r
  · simp only [pExt, if_pos hxr]
    have hp1 := poissonKernel_integral_eq_one hn hs0 hs1 hr hxr
    have hsub_eq : (∫ y in {y : Space n | r < ‖y‖}, pK n s r x y * w y) - w x₀ =
        ∫ y in {y : Space n | r < ‖y‖}, pK n s r x y * (w y - w x₀) := by
      have hconst : w x₀ = ∫ y in {y : Space n | r < ‖y‖}, pK n s r x y * w x₀ := by
        rw [integral_mul_const, hp1.2, one_mul]
      conv_lhs => rw [hconst]
      rw [← integral_sub (integrableOn_poissonKernel_mul hn hs0 hs1 hr hw_cont hw_wt hxr)
        (hp1.1.mul_const (w x₀))]
      refine setIntegral_congr_fun (isOpen_lt continuous_const continuous_norm).measurableSet fun y _ => by ring
    rw [Real.dist_eq, hsub_eq]
    have hopen : MeasurableSet {y : Space n | r < ‖y‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hpk_nn : ∀ y, r < ‖y‖ → 0 ≤ pK n s r x y := fun y hy => by
      unfold pK
      have hc := cns_pos hn hs0 hs1
      have h1 : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have h2 : 0 ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
      positivity
    set M_x := cns n s * (2 / c_η) ^ n * (r ^ 2 - ‖x‖ ^ 2) ^ s
    have hpt : ∀ y ∈ {y : Space n | r < ‖y‖},
        ‖pK n s r x y * (w y - w x₀)‖ ≤
          (ε / 2) * pK n s r x y +
            M_x * (|w y - w x₀| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) := by
      intro y hy
      have hyr : r < ‖y‖ := hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpk_nn y hyr)]
      by_cases hyn : dist y x₀ < η
      · have hwlt := hwη hyn
        rw [Real.dist_eq] at hwlt
        have h1 : pK n s r x y * |w y - w x₀| ≤ (ε / 2) * pK n s r x y := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hwlt.le (hpk_nn y hyr)
        have h2 : 0 ≤ M_x * (|w y - w x₀| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) := by
          have hc := cns_pos hn hs0 hs1
          have h1' : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
          have h2' : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
          positivity
        linarith
      · push Not at hyn
        have hxy_ge : c_η * (1 + ‖y‖) ≤ ‖x - y‖ := by
          have hd1 : η / 2 ≤ ‖x - y‖ := by
            have htri := dist_triangle y x x₀
            rw [dist_comm y x, dist_eq_norm x y] at htri; linarith
          by_cases hyb : ‖y‖ ≤ 2 * r + 1
          · calc c_η * (1 + ‖y‖) ≤ (η / (4 * (r + 1))) * (2 * r + 2) :=
                  mul_le_mul (min_le_left _ _) (by linarith) (by linarith [norm_nonneg y]) (by positivity)
              _ = η / 2 := by field_simp [(by linarith : r + 1 ≠ 0)]; ring
              _ ≤ ‖x - y‖ := hd1
          · push Not at hyb
            have h2 : ‖y‖ - r ≤ ‖x - y‖ := by
              have := norm_sub_norm_le y x; rw [norm_sub_rev]; linarith
            calc c_η * (1 + ‖y‖) ≤ (1 / 2) * (1 + ‖y‖) :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith [norm_nonneg y])
              _ ≤ ‖y‖ - r := by linarith
              _ ≤ ‖x - y‖ := h2
        have hpk_bd : pK n s r x y ≤ M_x / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
          unfold pK
          have h1yn2 : 1 + ‖y‖ ^ n ≤ (2 * (1 + ‖y‖)) ^ n := by
            have h1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ n := one_le_pow₀ (by linarith [norm_nonneg y])
            have h2 : ‖y‖ ^ n ≤ (1 + ‖y‖) ^ n := pow_le_pow_left₀ (norm_nonneg y) (by linarith) n
            have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
              have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn; simpa using this
            rw [mul_pow]; nlinarith
          have hpow : (c_η / 2) ^ n * (1 + ‖y‖ ^ n) ≤ ‖x - y‖ ^ n := by
            calc (c_η / 2) ^ n * (1 + ‖y‖ ^ n)
                ≤ (c_η / 2) ^ n * (2 * (1 + ‖y‖)) ^ n := mul_le_mul_of_nonneg_left h1yn2 (by positivity)
              _ = (c_η * (1 + ‖y‖)) ^ n := by rw [← mul_pow]; congr 1; ring
              _ ≤ ‖x - y‖ ^ n := pow_le_pow_left₀ (by positivity) hxy_ge n
          have hinv : 1 / ‖x - y‖ ^ n ≤ (2 / c_η) ^ n / (1 + ‖y‖ ^ n) := by
            have hxy0 : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hxy_ge
            rw [div_le_div_iff₀ (pow_pos hxy0 n) (by positivity), one_mul]
            calc 1 + ‖y‖ ^ n
                = (2 / c_η) ^ n * ((c_η / 2) ^ n * (1 + ‖y‖ ^ n)) := by
                    rw [← mul_assoc, ← mul_pow, show 2 / c_η * (c_η / 2) = 1 by field_simp [hcη.ne'], one_pow, one_mul]
              _ ≤ (2 / c_η) ^ n * ‖x - y‖ ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
          have hc := cns_pos hn hs0 hs1
          have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
          have hdx : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
          rw [Real.div_rpow hdx hdy.le]
          calc cns n s * ((r ^ 2 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) / ‖x - y‖ ^ n
              = cns n s * ((r ^ 2 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) * (1 / ‖x - y‖ ^ n) := by ring
            _ ≤ cns n s * ((r ^ 2 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) * ((2 / c_η) ^ n / (1 + ‖y‖ ^ n)) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = M_x / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
                simp only [M_x]
                field_simp [(Real.rpow_pos_of_pos hdy s).ne', (by positivity : (1 : ℝ) + ‖y‖ ^ n ≠ 0)]
        have h1 : 0 ≤ (ε / 2) * pK n s r x y := mul_nonneg (half_pos hε).le (hpk_nn y hyr)
        have h2 : pK n s r x y * |w y - w x₀| ≤
            M_x * (|w y - w x₀| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) := by
          calc pK n s r x y * |w y - w x₀|
              ≤ (M_x / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) * |w y - w x₀| :=
                mul_le_mul_of_nonneg_right hpk_bd (abs_nonneg _)
            _ = M_x * (|w y - w x₀| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) := by ring
        linarith
    have hdom_int : IntegrableOn (fun y : Space n =>
        (ε / 2) * pK n s r x y +
          M_x * (|w y - w x₀| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))))
        {y : Space n | r < ‖y‖} :=
      (hp1.1.const_mul (ε / 2)).add (hI_int.const_mul M_x)
    have hint_sub : IntegrableOn (fun y : Space n => pK n s r x y * (w y - w x₀))
        {y : Space n | r < ‖y‖} := by
      refine ((integrableOn_poissonKernel_mul hn hs0 hs1 hr hw_cont hw_wt hxr).sub
        (hp1.1.mul_const (w x₀))).congr_fun (fun y _ => by dsimp only [Pi.sub_apply]; ring) hopen
    have hle : |∫ y in {y : Space n | r < ‖y‖}, pK n s r x y * (w y - w x₀)| ≤
        (ε / 2) * 1 + M_x * I := by
      calc |∫ y in {y : Space n | r < ‖y‖}, pK n s r x y * (w y - w x₀)|
          = ‖∫ y in {y : Space n | r < ‖y‖}, pK n s r x y * (w y - w x₀)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y in {y : Space n | r < ‖y‖}, ‖pK n s r x y * (w y - w x₀)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in {y : Space n | r < ‖y‖},
              ((ε / 2) * pK n s r x y +
                M_x * (|w y - w x₀| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)))) :=
            setIntegral_mono_on hint_sub.norm hdom_int hopen hpt
        _ = (ε / 2) * 1 + M_x * I := by
            rw [integral_add (hp1.1.const_mul _) (hI_int.const_mul _),
              integral_const_mul, integral_const_mul, hp1.2]
    have hMxI : M_x * I < ε / 2 := by
      have hlt := hδ1_lt (mem_ball.mpr hx_δ1)
      have hdx : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, max_eq_left hdx] at hlt
      rw [abs_of_nonneg (by positivity)] at hlt
      have hle' : M_x * I ≤ K * (r ^ 2 - ‖x‖ ^ 2) ^ s := by
        have hc := cns_pos hn hs0 hs1
        have h1 : 0 ≤ (r ^ 2 - ‖x‖ ^ 2) ^ s := Real.rpow_nonneg hdx s
        calc M_x * I
            = cns n s * (2 / c_η) ^ n * I * (r ^ 2 - ‖x‖ ^ 2) ^ s := by simp only [M_x]; ring
          _ ≤ cns n s * (2 / c_η) ^ n * (I + 1) * (r ^ 2 - ‖x‖ ^ 2) ^ s := by
              refine mul_le_mul_of_nonneg_right ?_ h1
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = K * (r ^ 2 - ‖x‖ ^ 2) ^ s := by simp only [K]
      exact lt_of_le_of_lt hle' hlt
    exact lt_of_le_of_lt hle (by linarith)
  · simp only [pExt, if_neg hxr]
    exact lt_trans (hwη (lt_trans hx_η (half_lt_self hη))) (half_lt_self hε)
theorem continuous_poissonExt {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {w : Space n → ℝ}
    (hw_cont : Continuous w) (hw_wt : L1Wt n s w) :
    Continuous (pExt n s r w) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy ‖x₀‖ r with hx_lt | hx_eq | hx_gt
  ·
    set δ := (r - ‖x₀‖) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    have hopen : IsOpen {y : Space n | r < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hcont_int : ContinuousAt (fun x => ∫ y in {y : Space n | r < ‖y‖}, pK n s r x y * w y) x₀ := by
      refine continuousAt_of_dominated
        (bound := fun y : Space n => (cns n s * r ^ (2 * s) * (2 * (r + 1) / δ) ^ n) *
          (|w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)))) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun x => ?_
        have : Measurable (fun y : Space n => pK n s r x y * w y) := by
          unfold pK; exact (by fun_prop : Measurable _).mul hw_cont.measurable
        exact this.aestronglyMeasurable
      · filter_upwards [ball_mem_nhds x₀ hδ] with x hx
        filter_upwards [ae_restrict_mem hopen.measurableSet] with y hy
        have hx_le : ‖x‖ ≤ r - δ := by
          rw [mem_ball, dist_eq_norm] at hx
          have := norm_sub_norm_le x x₀; simp only [δ] at *; linarith
        have hpk_nn : 0 ≤ pK n s r x y := by
          unfold pK
          have hc := cns_pos hn hs0 hs1
          have h1 : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
          have h2 : 0 ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
          positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpk_nn]
        have hbd := poissonKernel_mul_le_boundary_weight hn hs0 hs1 hr hδ hx_le hy
        calc pK n s r x y * |w y|
            ≤ ((cns n s * r ^ (2 * s) * (2 * (r + 1) / δ) ^ n) / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) * |w y| :=
              mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
          _ = cns n s * r ^ (2 * s) * (2 * (r + 1) / δ) ^ n * (|w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) := by ring
      · exact (integrableOn_boundary_weight_of_continuous hn hs0 hs1 hr hw_cont hw_wt).const_mul _
      · filter_upwards [ae_restrict_mem hopen.measurableSet] with y hy
        unfold pK
        have hxy0 : ‖x₀ - y‖ ≠ 0 := by
          have : ‖y‖ - ‖x₀‖ ≤ ‖x₀ - y‖ := by have := norm_sub_norm_le y x₀; rwa [norm_sub_rev]
          linarith
        have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
        have hdx : 0 < r ^ 2 - ‖x₀‖ ^ 2 := by nlinarith [norm_nonneg x₀]
        have h1 : ContinuousAt (fun x : Space n => ((r ^ 2 - ‖x‖ ^ 2) / (‖y‖ ^ 2 - r ^ 2)) ^ s) x₀ :=
          ((continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).div_const _).rpow_const
            (Or.inl (div_pos hdx hdy).ne')
        have h2 : ContinuousAt (fun x : Space n => ‖x - y‖ ^ n) x₀ :=
          ((continuous_id.sub continuous_const).norm.pow n).continuousAt
        exact ((continuousAt_const.mul h1).div h2 (pow_ne_zero n hxy0)).mul continuousAt_const
    refine hcont_int.congr ?_
    filter_upwards [ball_mem_nhds x₀ hδ] with x hx
    have hxr : ‖x‖ < r := by
      rw [mem_ball, dist_eq_norm] at hx
      have := norm_sub_norm_le x x₀; simp only [δ] at *; linarith
    simp [pExt, if_pos hxr]
  · exact continuousAt_poissonExt_boundary hn hs0 hs1 hr hw_cont hw_wt hx_eq
  ·
    refine hw_cont.continuousAt.congr ?_
    have hopen : IsOpen {x : Space n | r < ‖x‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hx_gt] with x hx
    simp [pExt, not_lt.mpr (le_of_lt hx)]
lemma poissonKernelExt_second_diff_bound {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {x : Space n} (hx : ‖x‖ < r) :
    ∃ C > 0, ∀ (ζ y : Space n), ‖ζ‖ < (r - ‖x‖) / 4 → r < ‖y‖ →
      |2 * pKExt n s r y x - pKExt n s r y (x + ζ) -
        pKExt n s r y (x - ζ)| ≤
        C * ‖ζ‖ ^ 2 / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
  set ρ := (r - ‖x‖) / 4
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  set a0 := 3 * r * ρ
  have ha0 : 0 < a0 := by positivity
  set c_lin := 3 * ρ / (2 * (r + 1))
  have hc_lin : 0 < c_lin := by positivity
  set K_n := (2 * (r + 1) / (3 * ρ)) ^ n
  have hKn : 0 < K_n := by positivity
  set P0 := r ^ (2 * s)
  set P1 := 2 * s * r * a0 ^ (s - 1)
  set P2 := 4 * s * (1 - s) * r ^ 2 * a0 ^ (s - 2) + 2 * s * a0 ^ (s - 1)
  set Q0 := K_n
  set Q1 := (n : ℝ) * (3 * ρ)⁻¹ * K_n
  set Q2 := (n : ℝ) * ((n : ℝ) + 3) * (3 * ρ) ^ (-(2 : ℝ)) * K_n
  set C := cns n s * (P2 * Q0 + 2 * P1 * Q1 + P0 * Q2) + 1
  refine ⟨C, by have := cns_pos hn hs0 hs1; positivity, ?_⟩
  intro ζ y hζ hy
  have hnorm_z : ∀ τ ∈ Icc (-1 : ℝ) 1, ‖x + τ • ζ‖ ≤ r - 3 * ρ := fun τ hτ => by
    have hτ1 : |τ| ≤ 1 := abs_le.mpr hτ
    calc ‖x + τ • ζ‖ ≤ ‖x‖ + ‖τ • ζ‖ := norm_add_le _ _
      _ = ‖x‖ + |τ| * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x‖ + 1 * ρ := by nlinarith [norm_nonneg ζ]
      _ = r - 3 * ρ := by simp only [ρ]; ring
  have hA_lo : ∀ τ ∈ Icc (-1 : ℝ) 1, a0 ≤ r ^ 2 - ‖x + τ • ζ‖ ^ 2 := fun τ hτ => by
    have h1 := hnorm_z τ hτ
    have h2 : 0 ≤ ‖x + τ • ζ‖ := norm_nonneg _
    have h3 : ‖x + τ • ζ‖ < r := by linarith
    simp only [a0]; nlinarith
  have hB_lo1 : ∀ τ ∈ Icc (-1 : ℝ) 1, 3 * ρ ≤ ‖x + τ • ζ - y‖ := fun τ hτ => by
    have h1 := hnorm_z τ hτ
    have := norm_sub_norm_le y (x + τ • ζ); rw [norm_sub_rev]; linarith
  have hB_inv_n : ∀ τ ∈ Icc (-1 : ℝ) 1, ‖x + τ • ζ - y‖ ^ (-(n : ℝ)) ≤ K_n / (1 + ‖y‖ ^ n) := fun τ hτ => by
    have h1 := hnorm_z τ hτ
    have hlin := norm_sub_ge_linear_outside hr (by positivity : 0 < 3 * ρ) h1 hy
    have h1yn2 : 1 + ‖y‖ ^ n ≤ (2 * (1 + ‖y‖)) ^ n := by
      have ha : (1 : ℝ) ≤ (1 + ‖y‖) ^ n := one_le_pow₀ (by linarith [norm_nonneg y])
      have hb : ‖y‖ ^ n ≤ (1 + ‖y‖) ^ n := pow_le_pow_left₀ (norm_nonneg y) (by linarith) n
      have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn; simpa using this
      rw [mul_pow]; nlinarith
    have hpow : (3 * ρ / (2 * (r + 1))) ^ n * (1 + ‖y‖ ^ n) ≤ ‖x + τ • ζ - y‖ ^ n := by
      calc (3 * ρ / (2 * (r + 1))) ^ n * (1 + ‖y‖ ^ n)
          ≤ (3 * ρ / (2 * (r + 1))) ^ n * (2 * (1 + ‖y‖)) ^ n := mul_le_mul_of_nonneg_left h1yn2 (by positivity)
        _ = ((3 * ρ / (r + 1)) * (1 + ‖y‖)) ^ n := by
            rw [← mul_pow]; congr 1; field_simp [(by linarith : r + 1 ≠ 0)]
        _ ≤ ‖x + τ • ζ - y‖ ^ n := pow_le_pow_left₀ (by positivity) hlin n
    have hpos : 0 < ‖x + τ • ζ - y‖ := lt_of_lt_of_le (by positivity) (hB_lo1 τ hτ)
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← one_div, div_le_div_iff₀ (pow_pos hpos n) (by positivity), one_mul]
    calc 1 + ‖y‖ ^ n
        = K_n * ((3 * ρ / (2 * (r + 1))) ^ n * (1 + ‖y‖ ^ n)) := by
            simp only [K_n]; rw [← mul_assoc, ← mul_pow,
              show 2 * (r + 1) / (3 * ρ) * (3 * ρ / (2 * (r + 1))) = 1 by
                field_simp [(by positivity : 3 * ρ ≠ 0), (by linarith : r + 1 ≠ 0)], one_pow, one_mul]
      _ ≤ K_n * ‖x + τ • ζ - y‖ ^ n := mul_le_mul_of_nonneg_left hpow hKn.le
  let A : ℝ → ℝ := fun τ => r ^ 2 - ‖x + τ • ζ‖ ^ 2
  let A' : ℝ → ℝ := fun τ => -2 * inner ℝ (x + τ • ζ) ζ
  let B : ℝ → ℝ := fun τ => ‖x + τ • ζ - y‖ ^ 2
  let B' : ℝ → ℝ := fun τ => 2 * inner ℝ (x + τ • ζ - y) ζ
  let p : ℝ → ℝ := fun τ => (A τ) ^ s
  let p' : ℝ → ℝ := fun τ => s * (A τ) ^ (s - 1) * A' τ
  let p'' : ℝ → ℝ := fun τ => s * (s - 1) * (A τ) ^ (s - 2) * (A' τ) ^ 2 + s * (A τ) ^ (s - 1) * (-2 * ‖ζ‖ ^ 2)
  let q : ℝ → ℝ := fun τ => (B τ) ^ (-(n : ℝ) / 2)
  let q' : ℝ → ℝ := fun τ => (-(n : ℝ) / 2) * (B τ) ^ (-(n : ℝ) / 2 - 1) * B' τ
  let q'' : ℝ → ℝ := fun τ => (-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1) * (B τ) ^ (-(n : ℝ) / 2 - 2) * (B' τ) ^ 2 +
    (-(n : ℝ) / 2) * (B τ) ^ (-(n : ℝ) / 2 - 1) * (2 * ‖ζ‖ ^ 2)
  have hA_d : ∀ τ, HasDerivAt A (A' τ) τ := fun τ => by
    have hnsq : ∀ t : ℝ, ‖x + t • ζ‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x ζ * t + ‖ζ‖ ^ 2 * t ^ 2 := fun t => by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hA_eq : A = fun t => (r ^ 2 - ‖x‖ ^ 2) - 2 * inner ℝ x ζ * t - ‖ζ‖ ^ 2 * t ^ 2 := by
      ext t; simp only [A, hnsq]; ring
    have hA'_eq : A' τ = -2 * inner ℝ x ζ - 2 * ‖ζ‖ ^ 2 * τ := by
      simp only [A', inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
    rw [hA_eq, hA'_eq]
    have h1 := ((hasDerivAt_id τ).const_mul (2 * inner ℝ x ζ)).const_sub (r ^ 2 - ‖x‖ ^ 2)
    have h2 := (hasDerivAt_pow 2 τ).const_mul (‖ζ‖ ^ 2)
    exact (h1.sub h2).congr_deriv (by simp; ring)
  have hA'_d : ∀ τ, HasDerivAt A' (-2 * ‖ζ‖ ^ 2) τ := fun τ => by
    have hA'_eq : A' = fun t => -2 * inner ℝ x ζ - 2 * ‖ζ‖ ^ 2 * t := by
      ext t; simp only [A', inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
    rw [hA'_eq]
    exact (((hasDerivAt_id τ).const_mul (2 * ‖ζ‖ ^ 2)).const_sub (-2 * inner ℝ x ζ)).congr_deriv (by ring)
  have hB_d : ∀ τ, HasDerivAt B (B' τ) τ := fun τ => by
    have hnsq : ∀ t : ℝ, ‖x + t • ζ - y‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * inner ℝ (x - y) ζ * t + ‖ζ‖ ^ 2 * t ^ 2 := fun t => by
      rw [show x + t • ζ - y = (x - y) + t • ζ by abel, norm_add_sq_real, inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hB_eq : B = fun t => ‖x - y‖ ^ 2 + 2 * inner ℝ (x - y) ζ * t + ‖ζ‖ ^ 2 * t ^ 2 := by
      ext t; simp only [B, hnsq]
    have hB'_eq : B' τ = 2 * inner ℝ (x - y) ζ + 2 * ‖ζ‖ ^ 2 * τ := by
      simp only [B']
      rw [show x + τ • ζ - y = (x - y) + τ • ζ by abel]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
    rw [hB_eq, hB'_eq]
    have h1 := ((hasDerivAt_id τ).const_mul (2 * inner ℝ (x - y) ζ)).const_add (‖x - y‖ ^ 2)
    have h2 := (hasDerivAt_pow 2 τ).const_mul (‖ζ‖ ^ 2)
    exact (h1.add h2).congr_deriv (by simp; ring)
  have hB'_d : ∀ τ, HasDerivAt B' (2 * ‖ζ‖ ^ 2) τ := fun τ => by
    have hB'_eq : B' = fun t => 2 * inner ℝ (x - y) ζ + 2 * ‖ζ‖ ^ 2 * t := by
      ext t; simp only [B']
      rw [show x + t • ζ - y = (x - y) + t • ζ by abel]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]; ring
    rw [hB'_eq]
    exact (((hasDerivAt_id τ).const_mul (2 * ‖ζ‖ ^ 2)).const_add (2 * inner ℝ (x - y) ζ)).congr_deriv (by ring)
  have hp_d : ∀ τ ∈ Icc (-1 : ℝ) 1, HasDerivAt p (p' τ) τ := fun τ hτ =>
    (Real.hasDerivAt_rpow_const (x := A τ) (p := s)
      (Or.inl (lt_of_lt_of_le ha0 (hA_lo τ hτ)).ne')).comp τ (hA_d τ)
  have hp'_d : ∀ τ ∈ Icc (-1 : ℝ) 1, HasDerivAt p' (p'' τ) τ := fun τ hτ => by
    have hAp : 0 < A τ := lt_of_lt_of_le ha0 (hA_lo τ hτ)
    have h1 := ((Real.hasDerivAt_rpow_const (x := A τ) (p := s - 1) (Or.inl hAp.ne')).comp τ (hA_d τ)).const_mul s
    exact (h1.mul (hA'_d τ)).congr_deriv (by simp only [p'', Function.comp_apply]; ring)
  have hq_d : ∀ τ ∈ Icc (-1 : ℝ) 1, HasDerivAt q (q' τ) τ := fun τ hτ =>
    (Real.hasDerivAt_rpow_const (x := B τ) (p := -(n : ℝ) / 2)
      (Or.inl (sq_pos_of_pos (lt_of_lt_of_le (by positivity) (hB_lo1 τ hτ))).ne')).comp τ (hB_d τ)
  have hq'_d : ∀ τ ∈ Icc (-1 : ℝ) 1, HasDerivAt q' (q'' τ) τ := fun τ hτ => by
    have hBp : 0 < B τ := sq_pos_of_pos (lt_of_lt_of_le (by positivity) (hB_lo1 τ hτ))
    have h1 := ((Real.hasDerivAt_rpow_const (x := B τ) (p := -(n : ℝ) / 2 - 1) (Or.inl hBp.ne')).comp τ (hB_d τ)).const_mul (-(n : ℝ) / 2)
    exact (h1.mul (hB'_d τ)).congr_deriv (by simp only [q'', Function.comp_apply]; ring)
  have hsec_bd : ∀ τ ∈ Icc (-1 : ℝ) 1,
      |p'' τ * q τ + 2 * p' τ * q' τ + p τ * q'' τ| ≤
        (P2 * Q0 + 2 * P1 * Q1 + P0 * Q2) * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by
    intro τ hτ
    have hA_ge : a0 ≤ A τ := hA_lo τ hτ
    have hA_le : A τ ≤ r ^ 2 := by simp only [A]; nlinarith [norm_nonneg (x + τ • ζ)]
    have hA_pos : 0 < A τ := lt_of_lt_of_le ha0 hA_ge
    have hzn_le : ‖x + τ • ζ‖ ≤ r := by linarith [hnorm_z τ hτ]
    have hA'_bd : |A' τ| ≤ 2 * r * ‖ζ‖ := by
      simp only [A', abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      calc 2 * |inner ℝ (x + τ • ζ) ζ| ≤ 2 * (‖x + τ • ζ‖ * ‖ζ‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
        _ ≤ 2 * (r * ‖ζ‖) := by gcongr
        _ = 2 * r * ‖ζ‖ := by ring
    have hp0 : |p τ| ≤ P0 := by
      simp only [p, P0, abs_of_nonneg (Real.rpow_nonneg hA_pos.le s)]
      calc (A τ) ^ s ≤ (r ^ 2) ^ s := Real.rpow_le_rpow hA_pos.le hA_le hs0.le
        _ = r ^ (2 * s) := by rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_cast
    have hp1 : |p' τ| ≤ P1 * ‖ζ‖ := by
      simp only [p', P1, abs_mul, abs_of_pos hs0, abs_of_nonneg (Real.rpow_nonneg hA_pos.le _)]
      have hAr : (A τ) ^ (s - 1) ≤ a0 ^ (s - 1) :=
        Real.rpow_le_rpow_of_nonpos ha0 hA_ge (by linarith)
      calc s * (A τ) ^ (s - 1) * |A' τ|
          ≤ s * a0 ^ (s - 1) * (2 * r * ‖ζ‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hAr hs0.le) hA'_bd (abs_nonneg _) (by positivity)
        _ = 2 * s * r * a0 ^ (s - 1) * ‖ζ‖ := by ring
    have hp2 : |p'' τ| ≤ P2 * ‖ζ‖ ^ 2 := by
      simp only [p'', P2]
      have hAr1 : (A τ) ^ (s - 1) ≤ a0 ^ (s - 1) := Real.rpow_le_rpow_of_nonpos ha0 hA_ge (by linarith)
      have hAr2 : (A τ) ^ (s - 2) ≤ a0 ^ (s - 2) := Real.rpow_le_rpow_of_nonpos ha0 hA_ge (by linarith)
      have hsqA' : (A' τ) ^ 2 ≤ (2 * r * ‖ζ‖) ^ 2 := by
        rw [← sq_abs (A' τ)]; exact pow_le_pow_left₀ (abs_nonneg _) hA'_bd 2
      have ht1 : |s * (s - 1) * (A τ) ^ (s - 2) * (A' τ) ^ 2| ≤ 4 * s * (1 - s) * r ^ 2 * a0 ^ (s - 2) * ‖ζ‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs0,
          show |s - 1| = 1 - s by rw [abs_of_neg (by linarith)]; ring,
          abs_of_nonneg (Real.rpow_nonneg hA_pos.le _), abs_of_nonneg (sq_nonneg _)]
        calc s * (1 - s) * (A τ) ^ (s - 2) * (A' τ) ^ 2
            ≤ s * (1 - s) * a0 ^ (s - 2) * (2 * r * ‖ζ‖) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hAr2 (by nlinarith)) hsqA' (sq_nonneg _) (by positivity)
          _ = 4 * s * (1 - s) * r ^ 2 * a0 ^ (s - 2) * ‖ζ‖ ^ 2 := by ring
      have ht2 : |s * (A τ) ^ (s - 1) * (-2 * ‖ζ‖ ^ 2)| ≤ 2 * s * a0 ^ (s - 1) * ‖ζ‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg (Real.rpow_nonneg hA_pos.le _),
          abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg _)]
        calc s * (A τ) ^ (s - 1) * (2 * ‖ζ‖ ^ 2)
            ≤ s * a0 ^ (s - 1) * (2 * ‖ζ‖ ^ 2) := by gcongr
          _ = 2 * s * a0 ^ (s - 1) * ‖ζ‖ ^ 2 := by ring
      calc |s * (s - 1) * (A τ) ^ (s - 2) * (A' τ) ^ 2 + s * (A τ) ^ (s - 1) * (-2 * ‖ζ‖ ^ 2)|
          ≤ |s * (s - 1) * (A τ) ^ (s - 2) * (A' τ) ^ 2| + |s * (A τ) ^ (s - 1) * (-2 * ‖ζ‖ ^ 2)| := abs_add_le _ _
        _ ≤ 4 * s * (1 - s) * r ^ 2 * a0 ^ (s - 2) * ‖ζ‖ ^ 2 + 2 * s * a0 ^ (s - 1) * ‖ζ‖ ^ 2 := add_le_add ht1 ht2
        _ = (4 * s * (1 - s) * r ^ 2 * a0 ^ (s - 2) + 2 * s * a0 ^ (s - 1)) * ‖ζ‖ ^ 2 := by ring
    set u := ‖x + τ • ζ - y‖
    have hu_ge : 3 * ρ ≤ u := hB_lo1 τ hτ
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
    have hu_inv : u ^ (-(n : ℝ)) ≤ K_n / (1 + ‖y‖ ^ n) := hB_inv_n τ hτ
    have hB_pow : ∀ k : ℝ, (B τ) ^ k = u ^ (2 * k) := fun k => by
      simp only [B, u]; rw [← Real.rpow_natCast ‖x + τ • ζ - y‖ 2, ← Real.rpow_mul hu_pos.le]; norm_cast
    have hB'_bd : |B' τ| ≤ 2 * u * ‖ζ‖ := by
      simp only [B', abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
    have hq0 : |q τ| ≤ Q0 / (1 + ‖y‖ ^ n) := by
      simp only [q, Q0, hB_pow, show 2 * (-(n : ℝ) / 2) = -(n : ℝ) by ring,
        abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
      exact hu_inv
    have hq1 : |q' τ| ≤ Q1 * ‖ζ‖ / (1 + ‖y‖ ^ n) := by
      simp only [q', Q1, hB_pow, show 2 * (-(n : ℝ) / 2 - 1) = -(n : ℝ) - 2 by ring]
      rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
      have hu1 : u ^ (-(n : ℝ) - 2) * u = u ^ (-(n : ℝ)) * u⁻¹ := by
        rw [show -(n : ℝ) - 2 = -(n : ℝ) + (-2) by ring, Real.rpow_add hu_pos, mul_assoc]
        congr 1
        calc u ^ (-2 : ℝ) * u = u ^ (-2 : ℝ) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = u ^ ((-2 : ℝ) + 1) := (Real.rpow_add hu_pos (-2) 1).symm
          _ = u ^ (-1 : ℝ) := by norm_num
          _ = u⁻¹ := Real.rpow_neg_one u
      have hu_inv1 : u⁻¹ ≤ (3 * ρ)⁻¹ := inv_anti₀ (by positivity) hu_ge
      calc (n : ℝ) / 2 * u ^ (-(n : ℝ) - 2) * |B' τ|
          ≤ (n : ℝ) / 2 * u ^ (-(n : ℝ) - 2) * (2 * u * ‖ζ‖) :=
            mul_le_mul_of_nonneg_left hB'_bd (by positivity)
        _ = (n : ℝ) * (u ^ (-(n : ℝ) - 2) * u) * ‖ζ‖ := by ring
        _ = (n : ℝ) * (u ^ (-(n : ℝ)) * u⁻¹) * ‖ζ‖ := by rw [hu1]
        _ ≤ (n : ℝ) * ((K_n / (1 + ‖y‖ ^ n)) * (3 * ρ)⁻¹) * ‖ζ‖ := by gcongr
        _ = (n : ℝ) * (3 * ρ)⁻¹ * K_n * ‖ζ‖ / (1 + ‖y‖ ^ n) := by ring
    have hq2 : |q'' τ| ≤ Q2 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by
      simp only [q'', Q2, hB_pow, show 2 * (-(n : ℝ) / 2 - 2) = -(n : ℝ) - 4 by ring,
        show 2 * (-(n : ℝ) / 2 - 1) = -(n : ℝ) - 2 by ring]
      have hsqB' : (B' τ) ^ 2 ≤ (2 * u * ‖ζ‖) ^ 2 := by
        rw [← sq_abs (B' τ)]; exact pow_le_pow_left₀ (abs_nonneg _) hB'_bd 2
      have hu2 : u ^ (-(n : ℝ) - 4) * u ^ 2 = u ^ (-(n : ℝ)) * u ^ (-(2 : ℝ)) := by
        rw [show -(n : ℝ) - 4 = -(n : ℝ) + (-4) by ring, Real.rpow_add hu_pos, mul_assoc,
          ← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]; congr 2; norm_cast
      have hu2' : u ^ (-(n : ℝ) - 2) = u ^ (-(n : ℝ)) * u ^ (-(2 : ℝ)) := by
        rw [show -(n : ℝ) - 2 = -(n : ℝ) + (-2) by ring, Real.rpow_add hu_pos]
      have hu_inv2 : u ^ (-(2 : ℝ)) ≤ (3 * ρ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (by norm_num)
      have ht1 : |(-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1) * u ^ (-(n : ℝ) - 4) * (B' τ) ^ 2| ≤
          (n : ℝ) * ((n : ℝ) + 2) * (3 * ρ) ^ (-(2 : ℝ)) * K_n * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by
        have hcoef : |(-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1)| = (n : ℝ) * ((n : ℝ) + 2) / 4 := by
          rw [show (-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1) = (n : ℝ) * ((n : ℝ) + 2) / 4 by ring,
            abs_of_nonneg (by positivity)]
        rw [abs_mul, abs_mul, hcoef, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _), abs_of_nonneg (sq_nonneg _)]
        calc (n : ℝ) * ((n : ℝ) + 2) / 4 * u ^ (-(n : ℝ) - 4) * (B' τ) ^ 2
            ≤ (n : ℝ) * ((n : ℝ) + 2) / 4 * u ^ (-(n : ℝ) - 4) * (2 * u * ‖ζ‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsqB' (by positivity)
          _ = (n : ℝ) * ((n : ℝ) + 2) * (u ^ (-(n : ℝ) - 4) * u ^ 2) * ‖ζ‖ ^ 2 := by ring
          _ = (n : ℝ) * ((n : ℝ) + 2) * (u ^ (-(n : ℝ)) * u ^ (-(2 : ℝ))) * ‖ζ‖ ^ 2 := by rw [hu2]
          _ ≤ (n : ℝ) * ((n : ℝ) + 2) * ((K_n / (1 + ‖y‖ ^ n)) * (3 * ρ) ^ (-(2 : ℝ))) * ‖ζ‖ ^ 2 := by gcongr
          _ = (n : ℝ) * ((n : ℝ) + 2) * (3 * ρ) ^ (-(2 : ℝ)) * K_n * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by ring
      have ht2 : |(-(n : ℝ) / 2) * u ^ (-(n : ℝ) - 2) * (2 * ‖ζ‖ ^ 2)| ≤
          (n : ℝ) * (3 * ρ) ^ (-(2 : ℝ)) * K_n * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by
        rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos (two_pos : (0 : ℝ) < 2),
          abs_of_nonneg (Real.rpow_nonneg hu_pos.le _), abs_of_nonneg (by positivity : 0 ≤ 2 * ‖ζ‖ ^ 2), hu2']
        calc (n : ℝ) / 2 * (u ^ (-(n : ℝ)) * u ^ (-(2 : ℝ))) * (2 * ‖ζ‖ ^ 2)
            = (n : ℝ) * (u ^ (-(n : ℝ)) * u ^ (-(2 : ℝ))) * ‖ζ‖ ^ 2 := by ring
          _ ≤ (n : ℝ) * ((K_n / (1 + ‖y‖ ^ n)) * (3 * ρ) ^ (-(2 : ℝ))) * ‖ζ‖ ^ 2 := by gcongr
          _ = (n : ℝ) * (3 * ρ) ^ (-(2 : ℝ)) * K_n * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by ring
      calc |(-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1) * u ^ (-(n : ℝ) - 4) * (B' τ) ^ 2 +
            (-(n : ℝ) / 2) * u ^ (-(n : ℝ) - 2) * (2 * ‖ζ‖ ^ 2)|
          ≤ |(-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1) * u ^ (-(n : ℝ) - 4) * (B' τ) ^ 2| +
            |(-(n : ℝ) / 2) * u ^ (-(n : ℝ) - 2) * (2 * ‖ζ‖ ^ 2)| := abs_add_le _ _
        _ ≤ (n : ℝ) * ((n : ℝ) + 2) * (3 * ρ) ^ (-(2 : ℝ)) * K_n * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) +
            (n : ℝ) * (3 * ρ) ^ (-(2 : ℝ)) * K_n * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := add_le_add ht1 ht2
        _ = (n : ℝ) * ((n : ℝ) + 3) * (3 * ρ) ^ (-(2 : ℝ)) * K_n * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by ring
    have htri1 := abs_add_le (p'' τ * q τ + 2 * p' τ * q' τ) (p τ * q'' τ)
    have htri2 := abs_add_le (p'' τ * q τ) (2 * p' τ * q' τ)
    have hm1 : |p'' τ * q τ| ≤ P2 * Q0 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by
      rw [abs_mul]
      calc |p'' τ| * |q τ| ≤ (P2 * ‖ζ‖ ^ 2) * (Q0 / (1 + ‖y‖ ^ n)) :=
            mul_le_mul hp2 hq0 (abs_nonneg _) (by positivity)
        _ = P2 * Q0 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by ring
    have hm2 : |2 * p' τ * q' τ| ≤ 2 * P1 * Q1 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by
      rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      calc 2 * |p' τ| * |q' τ| ≤ 2 * (P1 * ‖ζ‖) * (Q1 * ‖ζ‖ / (1 + ‖y‖ ^ n)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp1 two_pos.le) hq1 (abs_nonneg _) (by positivity)
        _ = 2 * P1 * Q1 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by ring
    have hm3 : |p τ * q'' τ| ≤ P0 * Q2 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by
      rw [abs_mul]
      calc |p τ| * |q'' τ| ≤ P0 * (Q2 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n)) :=
            mul_le_mul hp0 hq2 (abs_nonneg _) (by positivity)
        _ = P0 * Q2 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by ring
    calc |p'' τ * q τ + 2 * p' τ * q' τ + p τ * q'' τ|
        ≤ |p'' τ * q τ + 2 * p' τ * q' τ| + |p τ * q'' τ| := htri1
      _ ≤ (|p'' τ * q τ| + |2 * p' τ * q' τ|) + |p τ * q'' τ| := add_le_add htri2 le_rfl
      _ ≤ (P2 * Q0 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) + 2 * P1 * Q1 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n)) +
            P0 * Q2 * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := add_le_add (add_le_add hm1 hm2) hm3
      _ = (P2 * Q0 + 2 * P1 * Q1 + P0 * Q2) * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n) := by ring
  let pq : ℝ → ℝ := fun τ => p τ * q τ
  let pq' : ℝ → ℝ := fun τ => p' τ * q τ + p τ * q' τ
  let pq'' : ℝ → ℝ := fun τ => p'' τ * q τ + 2 * p' τ * q' τ + p τ * q'' τ
  have hpq1 : ∀ τ ∈ Icc (-1 : ℝ) 1, HasDerivAt pq (pq' τ) τ := fun τ hτ =>
    (hp_d τ hτ).mul (hq_d τ hτ)
  have hpq2 : ∀ τ ∈ Icc (-1 : ℝ) 1, HasDerivAt pq' (pq'' τ) τ := fun τ hτ => by
    have h1 := (hp'_d τ hτ).mul (hq_d τ hτ)
    have h2 := (hp_d τ hτ).mul (hq'_d τ hτ)
    exact (h1.add h2).congr_deriv (by simp only [pq'']; ring)
  let φ : ℝ → ℝ := fun τ => pq τ + pq (-τ) - 2 * pq 0
  let ψ : ℝ → ℝ := fun τ => pq' τ - pq' (-τ)
  set M_sec := (P2 * Q0 + 2 * P1 * Q1 + P0 * Q2) * ‖ζ‖ ^ 2 / (1 + ‖y‖ ^ n)
  have hψ_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖ψ τ‖ ≤ 2 * M_sec * τ := fun τ hτ => by
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (s := Icc 0 τ)
      (C := 2 * M_sec)
      (fun t ht => by
        have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], le_trans ht.2 hτ.2⟩
        have ht2 : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [le_trans ht.2 hτ.2], by linarith [ht.1]⟩
        have hd2 : HasDerivAt (fun u => pq' (-u)) (-(pq'' (-t))) t :=
          ((hpq2 (-t) ht2).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
        have hψ' : HasDerivAt ψ (pq'' t + pq'' (-t)) t :=
          ((hpq2 t ht1).sub hd2).congr_deriv (by ring)
        exact hψ'.hasDerivWithinAt)
      (fun t ht => by
        have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], le_trans ht.2 hτ.2⟩
        have ht2 : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [le_trans ht.2 hτ.2], by linarith [ht.1]⟩
        rw [Real.norm_eq_abs]
        calc |pq'' t + pq'' (-t)| ≤ |pq'' t| + |pq'' (-t)| := abs_add_le _ _
          _ ≤ M_sec + M_sec := add_le_add (hsec_bd t ht1) (hsec_bd (-t) ht2)
          _ = 2 * M_sec := by ring)
      (convex_Icc 0 τ) (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
    simpa [hψ0, Real.norm_of_nonneg hτ.1] using hmvt
  have hφ1_bd : |φ 1| ≤ M_sec := by
    have hftc : φ 1 - φ 0 = ∫ τ in (0 : ℝ)..1, ψ τ := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => ?_) ?_
      · rw [Set.uIcc_of_le zero_le_one] at hτ
        have ht1 : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
        have ht2 : -τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        have hd2 : HasDerivAt (fun u => pq (-u)) (-(pq' (-τ))) τ :=
          ((hpq1 (-τ) ht2).comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)
        exact (((hpq1 τ ht1).add hd2).sub_const (2 * pq 0)).congr_deriv (by simp only [ψ]; ring)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        intro τ hτ
        have ht1 : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
        have ht2 : -τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        exact ((hpq2 τ ht1).continuousAt.sub
          ((hpq2 (-τ) ht2).continuousAt.comp continuousAt_neg)).continuousWithinAt
    have hφ0 : φ 0 = 0 := by simp [φ]; ring
    rw [← Real.norm_eq_abs, ← sub_zero (φ 1), ← hφ0, hftc]
    calc ‖∫ τ in (0 : ℝ)..1, ψ τ‖
        ≤ ∫ τ in (0 : ℝ)..1, ‖ψ τ‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ τ in (0 : ℝ)..1, (2 * M_sec * τ) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_
            ((continuous_const.mul continuous_id).intervalIntegrable 0 1) (fun τ hτ => hψ_bd τ hτ)
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le zero_le_one]
          intro τ hτ
          have ht1 : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
          have ht2 : -τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
          exact (((hpq2 τ ht1).continuousAt.sub
            ((hpq2 (-τ) ht2).continuousAt.comp continuousAt_neg)).norm).continuousWithinAt
      _ = M_sec := by rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring
  have hK_eq : ∀ τ ∈ Icc (-1 : ℝ) 1,
      pKExt n s r y (x + τ • ζ) = cns n s / (‖y‖ ^ 2 - r ^ 2) ^ s * pq τ := fun τ hτ => by
    have hlt : ‖x + τ • ζ‖ < r := by linarith [hnorm_z τ hτ]
    have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
    have hdx : 0 ≤ r ^ 2 - ‖x + τ • ζ‖ ^ 2 := by nlinarith [norm_nonneg (x + τ • ζ)]
    have hpos_u : 0 < ‖x + τ • ζ - y‖ := lt_of_lt_of_le (by positivity) (hB_lo1 τ hτ)
    simp only [pKExt, if_pos hlt, pK, pq, p, q, A, B]
    rw [Real.div_rpow hdx hdy.le, ← Real.rpow_natCast ‖x + τ • ζ - y‖ 2,
      ← Real.rpow_mul hpos_u.le, show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg hpos_u.le, Real.rpow_natCast]
    ring
  have h0 := hK_eq 0 ⟨by norm_num, by norm_num⟩
  have h1 := hK_eq 1 ⟨by norm_num, le_rfl⟩
  have hm1 := hK_eq (-1) ⟨le_rfl, by norm_num⟩
  simp only [zero_smul, add_zero, one_smul, neg_smul, ← sub_eq_add_neg] at h0 h1 hm1
  rw [h0, h1, hm1]
  have hcomb : 2 * (cns n s / (‖y‖ ^ 2 - r ^ 2) ^ s * pq 0) -
      cns n s / (‖y‖ ^ 2 - r ^ 2) ^ s * pq 1 -
      cns n s / (‖y‖ ^ 2 - r ^ 2) ^ s * pq (-1) =
      -(cns n s / (‖y‖ ^ 2 - r ^ 2) ^ s * φ 1) := by simp only [φ]; ring
  have hc := cns_pos hn hs0 hs1
  have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
  rw [hcomb, abs_neg, abs_mul, abs_of_pos (by positivity)]
  calc cns n s / (‖y‖ ^ 2 - r ^ 2) ^ s * |φ 1|
      ≤ cns n s / (‖y‖ ^ 2 - r ^ 2) ^ s * M_sec := mul_le_mul_of_nonneg_left hφ1_bd (by positivity)
    _ = (cns n s * (P2 * Q0 + 2 * P1 * Q1 + P0 * Q2)) * ‖ζ‖ ^ 2 / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
        simp only [M_sec]; rw [div_mul_div_comm]; ring
    _ ≤ C * ‖ζ‖ ^ 2 / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
        simp only [C]; linarith
private lemma measurable_poissonKernel_left (n : ℕ) (s r : ℝ) (y : Space n) :
    Measurable (fun z : Space n => pK n s r z y) := by
  unfold pK
  exact (measurable_const.mul (((measurable_const.sub (continuous_norm.measurable.pow_const 2)).div
    measurable_const).pow_const s)).div
    ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const n)
private lemma poissonKernel_ball_L1_bound_near {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r)
    (hrad_int : IntegrableOn (fun u : Space n => ‖u‖ ^ (s - (n : ℝ))) (ball (0 : Space n) (3 * r)))
    {y : Space n} (hy : r < ‖y‖) (hy2 : ‖y‖ ≤ 2 * r) :
    IntegrableOn (fun z : Space n => pK n s r z y) (ball (0 : Space n) r) ∧
      ∫ z in ball (0 : Space n) r, pK n s r z y ≤
        (cns n s * ((2 * r) ^ s * (1 + (2 * r) ^ n) *
          ∫ u in ball (0 : Space n) (3 * r), ‖u‖ ^ (s - (n : ℝ)))) /
        ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
  have hc := cns_pos hn hs0 hs1
  have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
  set I_rad := ∫ u in ball (0 : Space n) (3 * r), ‖u‖ ^ (s - (n : ℝ))
  have hIrad_nn : 0 ≤ I_rad := setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hdom_tr : IntegrableOn (fun z : Space n =>
      (cns n s * (2 * r) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) * ‖z - y‖ ^ (s - (n : ℝ))) (ball y (3 * r)) := by
    have himg : (fun z : Space n => z - y) ⁻¹' ball (0 : Space n) (3 * r) = ball y (3 * r) := by
      ext z; simp [mem_ball, dist_eq_norm]
    rw [← himg]; exact integrableOn_comp_sub_right measurableSet_ball (hrad_int.const_mul _) y
  have hsub : ball (0 : Space n) r ⊆ ball y (3 * r) := fun z hz => by
    rw [mem_ball_zero_iff] at hz; rw [mem_ball, dist_eq_norm]
    calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
      _ < 3 * r := by linarith
  have hpt : ∀ z ∈ ball (0 : Space n) r,
      pK n s r z y ≤ (cns n s * (2 * r) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) * ‖z - y‖ ^ (s - (n : ℝ)) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hzy_pos : 0 < ‖z - y‖ := by
      have := norm_sub_norm_le y z; rw [norm_sub_rev]; linarith
    have hrz : r - ‖z‖ ≤ ‖z - y‖ := by
      have := norm_sub_norm_le y z; rw [norm_sub_rev]; linarith
    have hsq : r ^ 2 - ‖z‖ ^ 2 ≤ (2 * r) * ‖z - y‖ := by nlinarith [norm_nonneg z]
    unfold pK
    rw [Real.div_rpow (by nlinarith [norm_nonneg z]) hdy.le]
    have hp1 : (r ^ 2 - ‖z‖ ^ 2) ^ s ≤ (2 * r) ^ s * ‖z - y‖ ^ s := by
      rw [← Real.mul_rpow (by positivity) hzy_pos.le]
      exact Real.rpow_le_rpow (by nlinarith [norm_nonneg z]) hsq hs0.le
    calc cns n s * ((r ^ 2 - ‖z‖ ^ 2) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) / ‖z - y‖ ^ n
        ≤ cns n s * (((2 * r) ^ s * ‖z - y‖ ^ s) / (‖y‖ ^ 2 - r ^ 2) ^ s) / ‖z - y‖ ^ n := by gcongr
      _ = (cns n s * (2 * r) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) * (‖z - y‖ ^ s / ‖z - y‖ ^ n) := by ring
      _ = (cns n s * (2 * r) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) * ‖z - y‖ ^ (s - (n : ℝ)) := by
          rw [← Real.rpow_natCast ‖z - y‖ n, ← Real.rpow_sub hzy_pos]
  have hint_z : IntegrableOn (fun z : Space n => pK n s r z y) (ball (0 : Space n) r) := by
    refine (hdom_tr.mono_set hsub).mono' (measurable_poissonKernel_left n s r y).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hnn : 0 ≤ pK n s r z y := by
      unfold pK; rw [mem_ball_zero_iff] at hz
      have : 0 ≤ r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    rw [Real.norm_of_nonneg hnn]; exact hpt z hz
  refine ⟨hint_z, ?_⟩
  have htr_val : ∫ z in ball y (3 * r), ‖z - y‖ ^ (s - (n : ℝ)) = I_rad := by
    dsimp only [I_rad]
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_sub_right_eq_self (μ := (volume : Measure (Space n)))
        ((ball (0 : Space n) (3 * r)).indicator (fun u => ‖u‖ ^ (s - (n : ℝ)))) y]
    congr 1; ext z
    by_cases hz : z ∈ ball y (3 * r)
    · have hz' : z - y ∈ ball (0 : Space n) (3 * r) := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_mem hz, indicator_of_mem hz']
    · have hz' : z - y ∉ ball (0 : Space n) (3 * r) := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_notMem hz, indicator_of_notMem hz']
  have hmono := setIntegral_mono_on hint_z (hdom_tr.mono_set hsub) measurableSet_ball hpt
  have hmono2 : ∫ z in ball (0 : Space n) r, (cns n s * (2 * r) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) * ‖z - y‖ ^ (s - (n : ℝ)) ≤
      ∫ z in ball y (3 * r), (cns n s * (2 * r) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) * ‖z - y‖ ^ (s - (n : ℝ)) :=
    setIntegral_mono_set hdom_tr (Eventually.of_forall fun _ => by positivity) hsub.eventuallyLE
  rw [integral_const_mul, integral_const_mul, htr_val] at hmono2
  have hmono' : ∫ z in ball (0 : Space n) r, pK n s r z y ≤
      cns n s * (2 * r) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s * I_rad := by
    calc ∫ z in ball (0 : Space n) r, pK n s r z y
        ≤ ∫ z in ball (0 : Space n) r, (cns n s * (2 * r) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) * ‖z - y‖ ^ (s - (n : ℝ)) := hmono
      _ = cns n s * (2 * r) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s * ∫ z in ball (0 : Space n) r, ‖z - y‖ ^ (s - (n : ℝ)) :=
          integral_const_mul _ _
      _ ≤ cns n s * (2 * r) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s * I_rad := hmono2
  refine hmono'.trans ?_
  have h1y : 1 + ‖y‖ ^ n ≤ 1 + (2 * r) ^ n := add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg y) hy2 n)
  have hdy_s : 0 < (‖y‖ ^ 2 - r ^ 2) ^ s := Real.rpow_pos_of_pos hdy s
  have h1y_pos : 0 < 1 + ‖y‖ ^ n := add_pos_of_pos_of_nonneg one_pos (pow_nonneg (norm_nonneg y) n)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hdy_s (mul_pos hdy_s h1y_pos)]
  have h1 : (cns n s * (2 * r) ^ s * I_rad) * ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) =
      (cns n s * ((2 * r) ^ s * (1 + ‖y‖ ^ n) * I_rad)) * (‖y‖ ^ 2 - r ^ 2) ^ s := by ring
  rw [h1]
  have h2 : cns n s * ((2 * r) ^ s * (1 + ‖y‖ ^ n) * I_rad) ≤
      cns n s * ((2 * r) ^ s * (1 + (2 * r) ^ n) * I_rad) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1y (Real.rpow_nonneg (by linarith) s)) hIrad_nn)
      hc.le
  exact mul_le_mul_of_nonneg_right h2 hdy_s.le
private lemma poissonKernel_ball_L1_bound_far {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r)
    {y : Space n} (hy2 : 2 * r < ‖y‖) :
    IntegrableOn (fun z : Space n => pK n s r z y) (ball (0 : Space n) r) ∧
      ∫ z in ball (0 : Space n) r, pK n s r z y ≤
        (cns n s * (r ^ (2 * s) * (2 ^ n * (1 + (2 * r) ^ (-(n : ℝ)))) *
          (volume : Measure (Space n)).real (ball (0 : Space n) r))) /
        ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
  have hc := cns_pos hn hs0 hs1
  have hhy0 : 0 < ‖y‖ := lt_trans (by positivity) hy2
  have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
  set V_r := (volume : Measure (Space n)).real (ball (0 : Space n) r)
  have hVr_nn : 0 ≤ V_r := ENNReal.toReal_nonneg
  set M := cns n s * r ^ (2 * s) / (‖y‖ ^ 2 - r ^ 2) ^ s * (2 / ‖y‖) ^ n
  have hpt : ∀ z ∈ ball (0 : Space n) r, pK n s r z y ≤ M := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    have hzy : ‖y‖ / 2 ≤ ‖z - y‖ := by
      have := norm_sub_norm_le y z; rw [norm_sub_rev]; linarith
    unfold pK
    rw [Real.div_rpow (by nlinarith [norm_nonneg z]) hdy.le]
    have hp1 : (r ^ 2 - ‖z‖ ^ 2) ^ s ≤ r ^ (2 * s) := by
      calc (r ^ 2 - ‖z‖ ^ 2) ^ s ≤ (r ^ 2) ^ s :=
            Real.rpow_le_rpow (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg z]) hs0.le
        _ = r ^ (2 * s) := by rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1
    have hinv : 1 / ‖z - y‖ ^ n ≤ (2 / ‖y‖) ^ n := by
      rw [one_div, ← inv_pow, show (2 / ‖y‖ : ℝ) = (‖y‖ / 2)⁻¹ by rw [inv_div]]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hzy) n
    calc cns n s * ((r ^ 2 - ‖z‖ ^ 2) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) / ‖z - y‖ ^ n
        = cns n s * ((r ^ 2 - ‖z‖ ^ 2) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) * (1 / ‖z - y‖ ^ n) := by ring
      _ ≤ cns n s * (r ^ (2 * s) / (‖y‖ ^ 2 - r ^ 2) ^ s) * (2 / ‖y‖) ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp1 (by positivity)) hc.le)
            hinv (by positivity) (by positivity)
      _ = M := by simp only [M]; ring
  have hint_z : IntegrableOn (fun z : Space n => pK n s r z y) (ball (0 : Space n) r) := by
    refine (integrableOn_const (C := M) (hs := measure_ball_lt_top.ne)).mono'
      (measurable_poissonKernel_left n s r y).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hnn : 0 ≤ pK n s r z y := by
      unfold pK; rw [mem_ball_zero_iff] at hz
      have : 0 ≤ r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    rw [Real.norm_of_nonneg hnn]; exact hpt z hz
  refine ⟨hint_z, ?_⟩
  have hmono := setIntegral_mono_on hint_z (integrableOn_const (C := M) (hs := measure_ball_lt_top.ne))
    measurableSet_ball hpt
  rw [setIntegral_const, smul_eq_mul] at hmono
  refine hmono.trans ?_
  have h1y : 1 + ‖y‖ ^ n ≤ (1 + (2 * r) ^ (-(n : ℝ))) * ‖y‖ ^ n := by
    have h2r : (2 * r) ^ n ≤ ‖y‖ ^ n := pow_le_pow_left₀ (by positivity) hy2.le n
    have hinv : 1 ≤ (2 * r) ^ (-(n : ℝ)) * ‖y‖ ^ n := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_mul_eq_div, one_le_div (by positivity)]
      exact h2r
    linarith
  have hdy_s : 0 < (‖y‖ ^ 2 - r ^ 2) ^ s := Real.rpow_pos_of_pos hdy s
  have h1y_pos : 0 < 1 + ‖y‖ ^ n := add_pos_of_pos_of_nonneg one_pos (pow_nonneg (norm_nonneg y) n)
  calc V_r * M
      = (cns n s * r ^ (2 * s) * 2 ^ n * V_r) / ((‖y‖ ^ 2 - r ^ 2) ^ s * ‖y‖ ^ n) := by
          simp only [M]; rw [div_pow, div_mul_div_comm]; ring
    _ ≤ (cns n s * (r ^ (2 * s) * (2 ^ n * (1 + (2 * r) ^ (-(n : ℝ)))) * V_r)) /
          ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
          rw [div_le_div_iff₀ (mul_pos hdy_s (pow_pos hhy0 n)) (mul_pos hdy_s h1y_pos)]
          have hle : (cns n s * r ^ (2 * s) * 2 ^ n * V_r) * (1 + ‖y‖ ^ n) ≤
              (cns n s * r ^ (2 * s) * 2 ^ n * V_r) * ((1 + (2 * r) ^ (-(n : ℝ))) * ‖y‖ ^ n) :=
            mul_le_mul_of_nonneg_left h1y (by positivity)
          have hle2 := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hdy.le s)
          linarith
lemma poissonKernel_ball_L1_bound {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) :
    ∃ C > 0, ∀ y : Space n, r < ‖y‖ →
      IntegrableOn (fun z : Space n => pK n s r z y) (ball (0 : Space n) r) ∧
      ∫ z in ball (0 : Space n) r, pK n s r z y ≤
        C / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n)) := by
  haveI : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hc := cns_pos hn hs0 hs1
  have hrad_int : IntegrableOn (fun u : Space n => ‖u‖ ^ (s - (n : ℝ))) (ball (0 : Space n) (3 * r)) := by
    refine (integrableOn_fun_norm_addHaar (E := Space n) (μ := volume)
      (f := fun t : ℝ => t ^ (s - (n : ℝ))) (r := 3 * r)).mpr ?_
    rw [hdim, ← integrableOn_Ioc_iff_integrableOn_Ioo]
    have hi : IntegrableOn (fun t : ℝ => t ^ (s - 1)) (Ioc 0 (3 * r)) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)).1
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [smul_eq_mul, ← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht.1]
    congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  set I_rad := ∫ u in ball (0 : Space n) (3 * r), ‖u‖ ^ (s - (n : ℝ))
  have hIrad_nn : 0 ≤ I_rad := setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  set V_r := (volume : Measure (Space n)).real (ball (0 : Space n) r)
  have hVr_nn : 0 ≤ V_r := ENNReal.toReal_nonneg
  set C := cns n s * max ((2 * r) ^ s * (1 + (2 * r) ^ n) * I_rad)
    (r ^ (2 * s) * (2 ^ n * (1 + (2 * r) ^ (-(n : ℝ)))) * V_r) + 1
  refine ⟨C, by positivity, fun y hy => ?_⟩
  have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
  by_cases hy2 : ‖y‖ ≤ 2 * r
  · obtain ⟨hint, hle⟩ := poissonKernel_ball_L1_bound_near hn hs0 hs1 hr hrad_int hy hy2
    refine ⟨hint, hle.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    simp only [C]
    linarith [mul_le_mul_of_nonneg_left (le_max_left ((2 * r) ^ s * (1 + (2 * r) ^ n) * I_rad)
      (r ^ (2 * s) * (2 ^ n * (1 + (2 * r) ^ (-(n : ℝ)))) * V_r)) hc.le]
  · obtain ⟨hint, hle⟩ := poissonKernel_ball_L1_bound_far hn hs0 hs1 hr (not_le.mp hy2)
    refine ⟨hint, hle.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    simp only [C]
    linarith [mul_le_mul_of_nonneg_left (le_max_right ((2 * r) ^ s * (1 + (2 * r) ^ n) * I_rad)
      (r ^ (2 * s) * (2 ^ n * (1 + (2 * r) ^ (-(n : ℝ)))) * V_r)) hc.le]
private lemma measurable_poissonKernelExt_comp {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (n : ℕ) (s r : ℝ) {f g : α → Space n}
    (hf : Continuous f) (hg : Continuous g) :
    Measurable (fun a : α => pKExt n s r (g a) (f a)) := by
  have h1 : Measurable (fun a : α => pK n s r (f a) (g a)) := by
    unfold pK
    have hm1 : Measurable (fun a : α => r ^ 2 - ‖f a‖ ^ 2) :=
      measurable_const.sub ((continuous_norm.comp hf).measurable.pow_const 2)
    have hm2 : Measurable (fun a : α => ‖g a‖ ^ 2 - r ^ 2) :=
      ((continuous_norm.comp hg).measurable.pow_const 2).sub measurable_const
    have hm3 : Measurable (fun a : α => ‖f a - g a‖ ^ n) :=
      (continuous_norm.comp (hf.sub hg)).measurable.pow_const n
    exact (measurable_const.mul ((hm1.div hm2).pow_const s)).div hm3
  exact h1.ite (isOpen_lt (continuous_norm.comp hf) continuous_const).measurableSet measurable_const
private lemma poissonExt_prod_integrable_small {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {w : Space n → ℝ}
    (hw_cont : Continuous w) (hw_wt : L1Wt n s w) {x : Space n} (hx : ‖x‖ < r) :
    Integrable
      (fun p : Space n × Space n => w p.2 * testKernel s (pKExt n s r p.2) x p.1)
      ((volume.restrict (ball (0 : Space n) ((r - ‖x‖) / 4))).prod (volume.restrict {y : Space n | r < ‖y‖})) := by
  have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hopen_y : MeasurableSet {y : Space n | r < ‖y‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  set ρ := (r - ‖x‖) / 4
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  have hbw := integrableOn_boundary_weight_of_continuous hn hs0 hs1 hr hw_cont hw_wt
  obtain ⟨C2, hC2, h2diff⟩ := poissonKernelExt_second_diff_bound hn hs0 hs1 hr hx
  have hrad_small : IntegrableOn (fun ζ : Space n => ‖ζ‖ ^ (2 - ((n : ℝ) + 2 * s))) (ball (0 : Space n) ρ) := by
    refine (integrableOn_fun_norm_addHaar (E := Space n) (μ := volume)
      (f := fun t : ℝ => t ^ (2 - ((n : ℝ) + 2 * s))) (r := ρ)).mpr ?_
    rw [hdim, ← integrableOn_Ioc_iff_integrableOn_Ioo]
    have hi : IntegrableOn (fun t : ℝ => t ^ (1 - 2 * s)) (Ioc 0 ρ) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * s)).1
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [smul_eq_mul, ← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht.1]
    congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hΦ_meas : Measurable
      (fun p : Space n × Space n => w p.2 * testKernel s (pKExt n s r p.2) x p.1) := by
    unfold testKernel
    have hm0 : Measurable (fun p : Space n × Space n => pKExt n s r p.2 x) :=
      measurable_poissonKernelExt_comp n s r continuous_const continuous_snd
    have hm1 : Measurable (fun p : Space n × Space n => pKExt n s r p.2 (x + p.1)) :=
      measurable_poissonKernelExt_comp n s r (continuous_const.add continuous_fst) continuous_snd
    have hm2 : Measurable (fun p : Space n × Space n => pKExt n s r p.2 (x - p.1)) :=
      measurable_poissonKernelExt_comp n s r (continuous_const.sub continuous_fst) continuous_snd
    exact (hw_cont.measurable.comp measurable_snd).mul
      ((((measurable_const.mul hm0).sub hm1).sub hm2).div
        ((continuous_norm.comp continuous_fst).measurable.pow_const _))
  have hdom_prod : Integrable (fun p : Space n × Space n =>
      (C2 * ‖p.1‖ ^ (2 - ((n : ℝ) + 2 * s))) *
        (|w p.2| / ((‖p.2‖ ^ 2 - r ^ 2) ^ s * (1 + ‖p.2‖ ^ n))))
      ((volume.restrict (ball (0 : Space n) ρ)).prod (volume.restrict {y : Space n | r < ‖y‖})) :=
    (hrad_small.const_mul C2).mul_prod hbw
  refine hdom_prod.mono' hΦ_meas.aestronglyMeasurable ?_
  have hprod_ae : ∀ᵐ p ∂((volume.restrict (ball (0 : Space n) ρ)).prod (volume.restrict {y : Space n | r < ‖y‖})),
      p.1 ∈ ball (0 : Space n) ρ ∧ p.2 ∈ {y : Space n | r < ‖y‖} := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_ball.prod hopen_y)
  filter_upwards [hprod_ae] with ⟨ζ, y⟩ ⟨hζ, hy⟩
  rw [mem_ball_zero_iff] at hζ
  have hyr : r < ‖y‖ := hy
  by_cases hζ0 : ζ = 0
  · subst hζ0
    simp only [testKernel, norm_zero,
      Real.zero_rpow (by positivity : ((n : ℝ) + 2 * s) ≠ 0), div_zero, mul_zero]
    have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
    exact mul_nonneg (mul_nonneg hC2.le (Real.rpow_nonneg le_rfl _)) (by positivity)
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  simp only [testKernel]
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hζn _)]
  have h2 := h2diff ζ y hζ hyr
  calc |w y| * (|2 * pKExt n s r y x - pKExt n s r y (x + ζ) -
        pKExt n s r y (x - ζ)| / ‖ζ‖ ^ ((n : ℝ) + 2 * s))
      ≤ |w y| * ((C2 * ‖ζ‖ ^ 2 / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)) := by
        gcongr
    _ = C2 * (‖ζ‖ ^ 2 / ‖ζ‖ ^ ((n : ℝ) + 2 * s)) *
          (|w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) := by ring
    _ = C2 * ‖ζ‖ ^ (2 - ((n : ℝ) + 2 * s)) *
          (|w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) := by
        rw [← Real.rpow_natCast ‖ζ‖ 2, ← Real.rpow_sub hζn]; norm_cast
private lemma poissonKernelExt_shift_integrable {n : ℕ} {s r : ℝ}
    {x y : Space n} {sign : ℝ} (hsign : sign = 1 ∨ sign = -1)
    (hball : IntegrableOn (fun z : Space n => pK n s r z y) (ball (0 : Space n) r)) :
    Integrable (fun ζ : Space n => pKExt n s r y (x + sign • ζ)) volume ∧
      ∫ ζ, pKExt n s r y (x + sign • ζ) = ∫ z in ball (0 : Space n) r, pK n s r z y := by
  have hwhole : Integrable (fun z : Space n => pKExt n s r y z) volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : Space n) r)]
    refine IntegrableOn.union
      (hball.congr_fun
        (fun z hz => by simp [pKExt, if_pos (mem_ball_zero_iff.mp hz)]) measurableSet_ball)
      (integrableOn_zero.congr_fun
        (fun z hz => by simp [pKExt, if_neg (not_lt.mpr (by simpa [mem_ball_zero_iff] using hz))])
        measurableSet_ball.compl)
  have htr_int : Integrable (fun ζ : Space n => pKExt n s r y (x + sign • ζ)) volume := by
    rcases hsign with rfl | rfl
    · simpa only [one_smul] using hwhole.comp_add_left x
    · exact (hwhole.comp_add_left x).comp_neg.congr
        (Eventually.of_forall fun ζ => by simp [neg_smul])
  refine ⟨htr_int, ?_⟩
  have h1 : ∫ ζ, pKExt n s r y (x + sign • ζ) = ∫ z, pKExt n s r y z := by
    rcases hsign with rfl | rfl
    · simpa only [one_smul] using integral_add_left_eq_self (pKExt n s r y) x
    · rw [show (fun ζ => pKExt n s r y (x + (-1 : ℝ) • ζ)) =
        fun ζ => pKExt n s r y (x + (-ζ)) by ext ζ; simp [neg_smul],
        integral_neg_eq_self (fun ζ => pKExt n s r y (x + ζ)),
        integral_add_left_eq_self (pKExt n s r y) x]
  rw [h1, ← integral_indicator measurableSet_ball]
  congr 1; ext z
  by_cases hz : z ∈ ball (0 : Space n) r
  · rw [indicator_of_mem hz, pKExt, if_pos (mem_ball_zero_iff.mp hz)]
  · rw [indicator_of_notMem hz, pKExt, if_neg (by simpa [mem_ball_zero_iff] using hz)]
private lemma poissonKernelExt_nonneg_of_gt {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {y : Space n} (hy : r < ‖y‖) (z : Space n) :
    0 ≤ pKExt n s r y z := by
  unfold pKExt
  split_ifs with hlt
  · unfold pK
    have hc := cns_pos hn hs0 hs1
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg z) hlt
    have hdz : 0 ≤ r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y]
    positivity
  · exact le_rfl
private lemma poissonExt_shift_slice_bound {n : ℕ} (hn : 0 < n) {s r ρ CB : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hρ : 0 < ρ) {w : Space n → ℝ}
    {x y : Space n} (hy : r < ‖y‖) {sign : ℝ} (hsign : sign = 1 ∨ sign = -1)
    (hball : IntegrableOn (fun z : Space n => pK n s r z y) (ball (0 : Space n) r))
    (hball_le : ∫ z in ball (0 : Space n) r, pK n s r z y ≤
      CB / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) :
    IntegrableOn (fun ζ : Space n => w y * pKExt n s r y (x + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s))
      (ball (0 : Space n) ρ)ᶜ ∧
    ‖∫ ζ in (ball (0 : Space n) ρ)ᶜ, ‖w y * pKExt n s r y (x + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)‖‖ ≤
      CB / ρ ^ ((n : ℝ) + 2 * s) * (|w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) := by
  have hcont_shift : Continuous (fun ζ : Space n => x + sign • ζ) := by
    rcases hsign with rfl | rfl
    · have h : (fun ζ : Space n => x + (1 : ℝ) • ζ) = fun ζ => x + ζ := by ext ζ; simp
      rw [h]; exact continuous_const.add continuous_id
    · have h : (fun ζ : Space n => x + (-1 : ℝ) • ζ) = fun ζ => x - ζ := by ext ζ; simp [sub_eq_add_neg]
      rw [h]; exact continuous_const.sub continuous_id
  have hmeas_slice : Measurable (fun ζ : Space n =>
      w y * pKExt n s r y (x + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)) :=
    (measurable_const.mul
      (measurable_poissonKernelExt_comp n s r hcont_shift continuous_const)).div
      (continuous_norm.measurable.pow_const _)
  have hpt_le : ∀ ζ ∈ (ball (0 : Space n) ρ)ᶜ,
      ‖w y * pKExt n s r y (x + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)‖ ≤
        (|w y| / ρ ^ ((n : ℝ) + 2 * s)) * pKExt n s r y (x + sign • ζ) := fun ζ hζ => by
    have hζρ : ρ ≤ ‖ζ‖ := by simpa [mem_ball_zero_iff] using hζ
    have hK_nn := poissonKernelExt_nonneg_of_gt hn hs0 hs1 hy (x + sign • ζ)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hK_nn,
      abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hρ hζρ) _)]
    calc |w y| * pKExt n s r y (x + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)
        ≤ |w y| * pKExt n s r y (x + sign • ζ) / ρ ^ ((n : ℝ) + 2 * s) :=
          div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hK_nn)
            (Real.rpow_pos_of_pos hρ _) (Real.rpow_le_rpow hρ.le hζρ (by positivity))
      _ = |w y| / ρ ^ ((n : ℝ) + 2 * s) * pKExt n s r y (x + sign • ζ) := by ring
  obtain ⟨htr_int, htr_eq⟩ := poissonKernelExt_shift_integrable (x := x) hsign hball
  have hint_slice : IntegrableOn (fun ζ : Space n =>
      w y * pKExt n s r y (x + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)) (ball (0 : Space n) ρ)ᶜ := by
    refine (htr_int.const_mul (|w y| / ρ ^ ((n : ℝ) + 2 * s))).integrableOn.mono' hmeas_slice.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with ζ hζ
    exact hpt_le ζ hζ
  refine ⟨hint_slice, ?_⟩
  have hnn_int : 0 ≤ ∫ ζ in (ball (0 : Space n) ρ)ᶜ,
      ‖w y * pKExt n s r y (x + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)‖ :=
    setIntegral_nonneg measurableSet_ball.compl fun _ _ => norm_nonneg _
  rw [Real.norm_of_nonneg hnn_int]
  have hstep1 : ∫ ζ in (ball (0 : Space n) ρ)ᶜ,
      ‖w y * pKExt n s r y (x + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)‖ ≤
      ∫ ζ in (ball (0 : Space n) ρ)ᶜ, (|w y| / ρ ^ ((n : ℝ) + 2 * s)) * pKExt n s r y (x + sign • ζ) :=
    setIntegral_mono_on hint_slice.norm (htr_int.const_mul _).integrableOn measurableSet_ball.compl hpt_le
  have hstep2 : ∫ ζ in (ball (0 : Space n) ρ)ᶜ, (|w y| / ρ ^ ((n : ℝ) + 2 * s)) * pKExt n s r y (x + sign • ζ) ≤
      (|w y| / ρ ^ ((n : ℝ) + 2 * s)) * ∫ z in ball (0 : Space n) r, pK n s r z y := by
    rw [← htr_eq, ← integral_const_mul]
    exact setIntegral_le_integral (htr_int.const_mul _)
      (Eventually.of_forall fun ζ => mul_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hρ.le _))
        (poissonKernelExt_nonneg_of_gt hn hs0 hs1 hy _))
  refine (hstep1.trans hstep2).trans ?_
  calc |w y| / ρ ^ ((n : ℝ) + 2 * s) * ∫ z in ball (0 : Space n) r, pK n s r z y
      ≤ |w y| / ρ ^ ((n : ℝ) + 2 * s) * (CB / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) :=
        mul_le_mul_of_nonneg_left hball_le (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hρ.le _))
    _ = CB / ρ ^ ((n : ℝ) + 2 * s) * (|w y| / ((‖y‖ ^ 2 - r ^ 2) ^ s * (1 + ‖y‖ ^ n))) := by ring
private lemma poissonExt_prod_integrable_large_shift {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {w : Space n → ℝ}
    (hw_cont : Continuous w) (hw_wt : L1Wt n s w) {x : Space n} (hx : ‖x‖ < r)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    Integrable
      (fun p : Space n × Space n => w p.2 * pKExt n s r p.2 (x + sign • p.1) / ‖p.1‖ ^ ((n : ℝ) + 2 * s))
      ((volume.restrict (ball (0 : Space n) ((r - ‖x‖) / 4))ᶜ).prod (volume.restrict {y : Space n | r < ‖y‖})) := by
  have hopen_y : MeasurableSet {y : Space n | r < ‖y‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  set ρ := (r - ‖x‖) / 4
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  have hbw := integrableOn_boundary_weight_of_continuous hn hs0 hs1 hr hw_cont hw_wt
  obtain ⟨CB, _, hball_L1⟩ := poissonKernel_ball_L1_bound hn hs0 hs1 hr
  have hcont_shift : Continuous (fun p : Space n × Space n => x + sign • p.1) := by
    rcases hsign with rfl | rfl
    · have h : (fun p : Space n × Space n => x + (1 : ℝ) • p.1) = fun p => x + p.1 := by ext p; simp
      rw [h]; exact continuous_const.add continuous_fst
    · have h : (fun p : Space n × Space n => x + (-1 : ℝ) • p.1) = fun p => x - p.1 := by
        ext p; simp [sub_eq_add_neg]
      rw [h]; exact continuous_const.sub continuous_fst
  have hmeas_b : Measurable (fun p : Space n × Space n =>
      w p.2 * pKExt n s r p.2 (x + sign • p.1) / ‖p.1‖ ^ ((n : ℝ) + 2 * s)) :=
    ((hw_cont.measurable.comp measurable_snd).mul
      (measurable_poissonKernelExt_comp n s r hcont_shift continuous_snd)).div
      ((continuous_norm.comp continuous_fst).measurable.pow_const _)
  rw [integrable_prod_iff' hmeas_b.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem hopen_y] with y hy
    have hyr : r < ‖y‖ := hy
    exact (poissonExt_shift_slice_bound hn hs0 hs1 hρ (w := w) (x := x) hyr hsign
      (hball_L1 y hyr).1 (hball_L1 y hyr).2).1
  · refine (hbw.const_mul (CB / ρ ^ ((n : ℝ) + 2 * s))).mono'
      hmeas_b.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hopen_y] with y hy
    have hyr : r < ‖y‖ := hy
    exact (poissonExt_shift_slice_bound hn hs0 hs1 hρ (w := w) (x := x) hyr hsign
      (hball_L1 y hyr).1 (hball_L1 y hyr).2).2
private lemma poissonExt_prod_integrable_large {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {w : Space n → ℝ}
    (hw_cont : Continuous w) (hw_wt : L1Wt n s w) {x : Space n} (hx : ‖x‖ < r) :
    Integrable
      (fun p : Space n × Space n => w p.2 * testKernel s (pKExt n s r p.2) x p.1)
      ((volume.restrict (ball (0 : Space n) ((r - ‖x‖) / 4))ᶜ).prod (volume.restrict {y : Space n | r < ‖y‖})) := by
  have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hopen_y : MeasurableSet {y : Space n | r < ‖y‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  set ρ := (r - ‖x‖) / 4
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  have hrad_large : IntegrableOn (fun ζ : Space n => ‖ζ‖ ^ (-((n : ℝ) + 2 * s))) (ball (0 : Space n) ρ)ᶜ := by
    rw [← integrable_indicator_iff measurableSet_ball.compl]
    have := (integrable_fun_norm_addHaar (E := Space n) (μ := volume)
      (f := fun t : ℝ => if ρ ≤ t then t ^ (-((n : ℝ) + 2 * s)) else 0)).mpr ?_
    · refine this.congr (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ζ ∈ (ball (0 : Space n) ρ)ᶜ
      · dsimp only; rw [indicator_of_mem hζ, if_pos (by simpa [mem_ball_zero_iff] using hζ)]
      · dsimp only; rw [indicator_of_notMem hζ, if_neg (not_le.mpr (by simpa [mem_ball_zero_iff] using hζ))]
    · rw [hdim, ← Ioo_union_Ici_eq_Ioi hρ]
      refine IntegrableOn.union
        (integrableOn_zero.congr_fun (fun t ht => by simp [not_le.mpr ht.2]) measurableSet_Ioo) ?_
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      have hi := integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (c := ρ) (by linarith) hρ
      refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := lt_trans hρ ht
      rw [if_pos (le_of_lt (mem_Ioi.mp ht)), smul_eq_mul, ← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht0]
      congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have ha : Integrable (fun p : Space n × Space n =>
      (2 * ‖p.1‖ ^ (-((n : ℝ) + 2 * s))) * (pKExt n s r p.2 x * w p.2))
      ((volume.restrict (ball (0 : Space n) ρ)ᶜ).prod (volume.restrict {y : Space n | r < ‖y‖})) := by
    have hi_y : IntegrableOn (fun y : Space n => pKExt n s r y x * w y) {y : Space n | r < ‖y‖} := by
      refine (integrableOn_poissonKernel_mul hn hs0 hs1 hr hw_cont hw_wt hx).congr_fun (fun y _ => ?_) hopen_y
      simp [pKExt, if_pos hx]
    exact (hrad_large.const_mul 2).mul_prod hi_y
  have hb1 := poissonExt_prod_integrable_large_shift hn hs0 hs1 hr hw_cont hw_wt hx 1 (Or.inl rfl)
  have hb2 := poissonExt_prod_integrable_large_shift hn hs0 hs1 hr hw_cont hw_wt hx (-1) (Or.inr rfl)
  have hcomb := (ha.sub hb1).sub hb2
  refine hcomb.congr ?_
  have hprod_ae : ∀ᵐ p ∂((volume.restrict (ball (0 : Space n) ρ)ᶜ).prod (volume.restrict {y : Space n | r < ‖y‖})),
      p.1 ∈ (ball (0 : Space n) ρ)ᶜ ∧ p.2 ∈ {y : Space n | r < ‖y‖} := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_ball.compl.prod hopen_y)
  filter_upwards [hprod_ae] with ⟨ζ, y⟩ ⟨hζ, _⟩
  have hζ0 : 0 < ‖ζ‖ := lt_of_lt_of_le hρ (by simpa [mem_ball_zero_iff] using hζ)
  dsimp only [Pi.sub_apply]
  simp only [testKernel, one_smul, neg_smul, ← sub_eq_add_neg, Real.rpow_neg hζ0.le]
  field_simp [(Real.rpow_pos_of_pos hζ0 _).ne']
theorem poissonExt_fractionalLaplacian_eq_zero {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {w : Space n → ℝ}
    (hw_cont : Continuous w) (hw_wt : L1Wt n s w) {x : Space n} (hx : ‖x‖ < r) :
    Integrable (testKernel s (pExt n s r w) x) volume ∧
      ∫ ζ, testKernel s (pExt n s r w) x ζ = 0 := by
  have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  let h := pExt n s r w
  have hopen_y : MeasurableSet {y : Space n | r < ‖y‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  set ρ := (r - ‖x‖) / 4
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  let Φ : Space n × Space n → ℝ := fun p =>
    w p.2 * testKernel s (pKExt n s r p.2) x p.1
  have hΦ_prod_small : Integrable Φ
      ((volume.restrict (ball (0 : Space n) ρ)).prod (volume.restrict {y : Space n | r < ‖y‖})) :=
    poissonExt_prod_integrable_small hn hs0 hs1 hr hw_cont hw_wt hx
  have hΦ_prod_large : Integrable Φ
      ((volume.restrict (ball (0 : Space n) ρ)ᶜ).prod (volume.restrict {y : Space n | r < ‖y‖})) :=
    poissonExt_prod_integrable_large hn hs0 hs1 hr hw_cont hw_wt hx
  have hker_small_eq : ∀ ζ ∈ ball (0 : Space n) ρ,
      testKernel s h x ζ = ∫ y in {y : Space n | r < ‖y‖}, Φ (ζ, y) := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    have hx_lt : ‖x‖ < r := hx
    have hxp_lt : ‖x + ζ‖ < r := by
      calc ‖x + ζ‖ ≤ ‖x‖ + ‖ζ‖ := norm_add_le _ _
        _ < r := by simp only [ρ] at hζ; linarith
    have hxm_lt : ‖x - ζ‖ < r := by
      calc ‖x - ζ‖ ≤ ‖x‖ + ‖ζ‖ := norm_sub_le _ _
        _ < r := by simp only [ρ] at hζ; linarith
    have hi0 := integrableOn_poissonKernel_mul hn hs0 hs1 hr hw_cont hw_wt hx_lt
    have hi1 := integrableOn_poissonKernel_mul hn hs0 hs1 hr hw_cont hw_wt hxp_lt
    have hi2 := integrableOn_poissonKernel_mul hn hs0 hs1 hr hw_cont hw_wt hxm_lt
    have hi01 : IntegrableOn
        (fun y : Space n => 2 * (pK n s r x y * w y) - pK n s r (x + ζ) y * w y)
        {y : Space n | r < ‖y‖} := (hi0.const_mul 2).sub hi1
    unfold testKernel h pExt
    rw [if_pos hx_lt, if_pos hxp_lt, if_pos hxm_lt, ← integral_const_mul,
      ← integral_sub (hi0.const_mul 2) hi1, ← integral_sub hi01 hi2, ← integral_div]
    refine setIntegral_congr_fun hopen_y fun y _ => ?_
    simp only [Φ, testKernel, pKExt, if_pos hx_lt, if_pos hxp_lt, if_pos hxm_lt]
    ring
  have hint_small : IntegrableOn (testKernel s h x) (ball (0 : Space n) ρ) :=
    IntegrableOn.congr_fun hΦ_prod_small.integral_prod_left (fun ζ hζ => (hker_small_eq ζ hζ).symm) measurableSet_ball
  let E_ext : Space n → ℝ := fun ζ =>
    (if r ≤ ‖x + ζ‖ then w (x + ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) else 0) +
      (if r ≤ ‖x - ζ‖ then w (x - ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) else 0)
  have ht_meas : MeasurableSet {y : Space n | ρ ≤ ‖y - x‖} :=
    measurableSet_le measurable_const (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  have hE1_int : IntegrableOn (fun ζ : Space n => if r ≤ ‖x + ζ‖ then w (x + ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) else 0)
      (ball (0 : Space n) ρ)ᶜ := by
    have ht := integrableOn_tail_of_hasL1Weight hs0 hρ hw_wt x
    have htr : IntegrableOn (fun ζ : Space n => w (x + ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)) (ball (0 : Space n) ρ)ᶜ := by
      rw [← integrable_indicator_iff measurableSet_ball.compl]
      have h0 := (integrable_indicator_iff ht_meas).mpr ht
      have h1' := h0.comp_add_left x
      refine h1'.congr (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ζ ∈ (ball (0 : Space n) ρ)ᶜ
      · have hmem : x + ζ ∈ {y : Space n | ρ ≤ ‖y - x‖} := by
          simpa [mem_ball_zero_iff, add_sub_cancel_left] using hζ
        dsimp only; rw [indicator_of_mem hmem, indicator_of_mem hζ, sub_add_cancel_left, norm_neg]
      · have hmem : x + ζ ∉ {y : Space n | ρ ≤ ‖y - x‖} := by
          simpa [mem_ball_zero_iff, add_sub_cancel_left] using hζ
        dsimp only; rw [indicator_of_notMem hmem, indicator_of_notMem hζ]
    refine htr.norm.mono' (by
      have hm : Measurable (fun ζ : Space n => w (x + ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)) :=
        ((hw_cont.comp (continuous_const.add continuous_id)).measurable).div (continuous_norm.measurable.pow_const _)
      exact (hm.ite (measurableSet_le measurable_const (continuous_norm.comp (continuous_const.add continuous_id)).measurable)
        measurable_const).aestronglyMeasurable) ?_
    filter_upwards with ζ
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hE2_int : IntegrableOn (fun ζ : Space n => if r ≤ ‖x - ζ‖ then w (x - ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) else 0)
      (ball (0 : Space n) ρ)ᶜ := by
    rw [← integrable_indicator_iff measurableSet_ball.compl]
    have h0 := ((integrable_indicator_iff measurableSet_ball.compl).mpr hE1_int).comp_neg
    refine h0.congr (Eventually.of_forall fun ζ => ?_)
    by_cases hζ : ζ ∈ (ball (0 : Space n) ρ)ᶜ
    · have hnζ : -ζ ∈ (ball (0 : Space n) ρ)ᶜ := by simpa [mem_ball_zero_iff, norm_neg] using hζ
      dsimp only; rw [indicator_of_mem hnζ, indicator_of_mem hζ, norm_neg, ← sub_eq_add_neg]
    · have hnζ : -ζ ∉ (ball (0 : Space n) ρ)ᶜ := by simpa [mem_ball_zero_iff, norm_neg] using hζ
      dsimp only; rw [indicator_of_notMem hnζ, indicator_of_notMem hζ]
  have hE_ext_int : IntegrableOn E_ext (ball (0 : Space n) ρ)ᶜ := hE1_int.add hE2_int
  have hker_large_eq : ∀ ζ ∈ (ball (0 : Space n) ρ)ᶜ,
      testKernel s h x ζ = (∫ y in {y : Space n | r < ‖y‖}, Φ (ζ, y)) - E_ext ζ := by
    intro ζ _
    have hbranch : ∀ z : Space n,
        h z = (∫ y in {y : Space n | r < ‖y‖}, pKExt n s r y z * w y) +
          (if r ≤ ‖z‖ then w z else 0) := fun z => by
      by_cases hz : ‖z‖ < r
      · simp only [h, pExt, if_pos hz, not_le.mpr hz, if_false, add_zero]
        refine setIntegral_congr_fun hopen_y fun y _ => by simp [pKExt, if_pos hz]
      · have hge : r ≤ ‖z‖ := not_lt.mp hz
        simp only [h, pExt, if_neg hz, if_pos hge]
        have hzero : ∫ y in {y : Space n | r < ‖y‖}, pKExt n s r y z * w y = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun y _ => by simp [pKExt, if_neg hz]
        rw [hzero, zero_add]
    have hint_K : ∀ z : Space n, IntegrableOn (fun y : Space n => pKExt n s r y z * w y) {y : Space n | r < ‖y‖} := fun z => by
      by_cases hz : ‖z‖ < r
      · exact (integrableOn_poissonKernel_mul hn hs0 hs1 hr hw_cont hw_wt hz).congr_fun
          (fun y _ => by simp [pKExt, if_pos hz]) hopen_y
      · exact integrableOn_zero.congr_fun (fun y _ => by simp [pKExt, if_neg hz]) hopen_y
    unfold testKernel
    rw [hbranch x, hbranch (x + ζ), hbranch (x - ζ), if_neg (not_le.mpr hx), add_zero]
    have hint_K01 : IntegrableOn
        (fun y : Space n => 2 * (pKExt n s r y x * w y) - pKExt n s r y (x + ζ) * w y)
        {y : Space n | r < ‖y‖} := ((hint_K x).const_mul 2).sub (hint_K (x + ζ))
    have hint_comb : ∫ y in {y : Space n | r < ‖y‖}, Φ (ζ, y) =
        (2 * (∫ y in {y : Space n | r < ‖y‖}, pKExt n s r y x * w y) -
          (∫ y in {y : Space n | r < ‖y‖}, pKExt n s r y (x + ζ) * w y) -
          (∫ y in {y : Space n | r < ‖y‖}, pKExt n s r y (x - ζ) * w y)) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) := by
      rw [← integral_const_mul, ← integral_sub ((hint_K x).const_mul 2) (hint_K (x + ζ)),
        ← integral_sub hint_K01 (hint_K (x - ζ)), ← integral_div]
      refine setIntegral_congr_fun hopen_y fun y _ => ?_
      simp only [Φ, testKernel]; ring
    rw [hint_comb]
    simp only [E_ext]
    split_ifs <;> ring
  have hint_large : IntegrableOn (testKernel s h x) (ball (0 : Space n) ρ)ᶜ :=
    IntegrableOn.congr_fun (hΦ_prod_large.integral_prod_left.sub hE_ext_int)
      (fun ζ hζ => (hker_large_eq ζ hζ).symm) measurableSet_ball.compl
  have hint_all : Integrable (testKernel s h x) volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : Space n) ρ)]
    exact hint_small.union hint_large
  refine ⟨hint_all, ?_⟩
  have hE_val : ∫ ζ in (ball (0 : Space n) ρ)ᶜ, E_ext ζ =
      ∫ y in {y : Space n | r < ‖y‖}, w y * (2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
    have hplus : ∫ ζ in (ball (0 : Space n) ρ)ᶜ,
        (if r ≤ ‖x + ζ‖ then w (x + ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) else 0) =
        ∫ y in {y : Space n | r < ‖y‖}, w y / ‖x - y‖ ^ ((n : ℝ) + 2 * s) := by
      have hset_eq : ∫ ζ in (ball (0 : Space n) ρ)ᶜ,
          (if r ≤ ‖x + ζ‖ then w (x + ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) else 0) =
          ∫ ζ, ({y : Space n | r ≤ ‖y‖}).indicator (fun y => w y / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) (x + ζ) := by
        rw [← integral_indicator measurableSet_ball.compl]
        congr 1; ext ζ
        by_cases hge : r ≤ ‖x + ζ‖
        · have hζρ : ζ ∈ (ball (0 : Space n) ρ)ᶜ := by
            rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
            have := norm_add_le x ζ; simp only [ρ]; linarith
          rw [indicator_of_mem hζρ, if_pos hge,
            indicator_of_mem (show x + ζ ∈ {y : Space n | r ≤ ‖y‖} from hge),
            sub_add_cancel_left, norm_neg]
        · rw [indicator_of_notMem (show x + ζ ∉ {y : Space n | r ≤ ‖y‖} from hge)]
          by_cases hζρ : ζ ∈ (ball (0 : Space n) ρ)ᶜ
          · rw [indicator_of_mem hζρ, if_neg hge]
          · rw [indicator_of_notMem hζρ]
      rw [hset_eq, integral_add_left_eq_self _ x,
        integral_indicator (measurableSet_le measurable_const continuous_norm.measurable)]
      have hae : {y : Space n | r ≤ ‖y‖} =ᵐ[volume] {y : Space n | r < ‖y‖} := by
        have hdiff : {y : Space n | r ≤ ‖y‖} \ {y : Space n | r < ‖y‖} = sphere (0 : Space n) r := by
          ext y; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm, not_lt]
          exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
        have hnull : volume (sphere (0 : Space n) r) = 0 := Measure.addHaar_sphere volume 0 r
        refine Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨?_, ?_⟩)
        · have : {y : Space n | r < ‖y‖} \ {y : Space n | r ≤ ‖y‖} = ∅ := by
            ext y; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
            exact le_of_lt
          rw [this, measure_empty]
        · rw [hdiff, hnull]
      exact setIntegral_congr_set hae
    have hminus : ∫ ζ in (ball (0 : Space n) ρ)ᶜ,
        (if r ≤ ‖x - ζ‖ then w (x - ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) else 0) =
        ∫ ζ in (ball (0 : Space n) ρ)ᶜ,
          (if r ≤ ‖x + ζ‖ then w (x + ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) else 0) := by
      rw [← integral_indicator measurableSet_ball.compl, ← integral_indicator measurableSet_ball.compl,
        ← integral_neg_eq_self]
      congr 1; ext ζ
      by_cases hζ : ζ ∈ (ball (0 : Space n) ρ)ᶜ
      · have hnζ : -ζ ∈ (ball (0 : Space n) ρ)ᶜ := by simpa [mem_ball_zero_iff, norm_neg] using hζ
        rw [indicator_of_mem hnζ, indicator_of_mem hζ, norm_neg, sub_neg_eq_add]
      · have hnζ : -ζ ∉ (ball (0 : Space n) ρ)ᶜ := by simpa [mem_ball_zero_iff, norm_neg] using hζ
        rw [indicator_of_notMem hnζ, indicator_of_notMem hζ]
    have hi_tail : IntegrableOn (fun y : Space n => w y / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) {y : Space n | r < ‖y‖} :=
      (integrableOn_tail_of_hasL1Weight hs0 hρ hw_wt x).mono_set fun y hy => by
        have hyr : r < ‖y‖ := hy
        change ρ ≤ ‖y - x‖
        have := norm_sub_norm_le y x; simp only [ρ]; linarith
    calc ∫ ζ in (ball (0 : Space n) ρ)ᶜ, E_ext ζ
        = (∫ ζ in (ball (0 : Space n) ρ)ᶜ, if r ≤ ‖x + ζ‖ then w (x + ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) else 0) +
          (∫ ζ in (ball (0 : Space n) ρ)ᶜ, if r ≤ ‖x - ζ‖ then w (x - ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) else 0) :=
          integral_add hE1_int hE2_int
      _ = (∫ y in {y : Space n | r < ‖y‖}, w y / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) +
          (∫ y in {y : Space n | r < ‖y‖}, w y / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by rw [hminus, hplus]
      _ = ∫ y in {y : Space n | r < ‖y‖}, w y * (2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
          rw [← integral_add hi_tail hi_tail]
          refine setIntegral_congr_fun hopen_y fun y _ => by ring
  have hsplit : ∫ ζ, testKernel s h x ζ =
      (∫ ζ in ball (0 : Space n) ρ, testKernel s h x ζ) +
        (∫ ζ in (ball (0 : Space n) ρ)ᶜ, testKernel s h x ζ) := by
    rw [← setIntegral_univ, ← union_compl_self (ball (0 : Space n) ρ),
      setIntegral_union disjoint_compl_right measurableSet_ball.compl hint_small hint_large]
  have hsw1 := integral_integral_swap (f := fun ζ y => Φ (ζ, y)) hΦ_prod_small
  have hsw2 := integral_integral_swap (f := fun ζ y => Φ (ζ, y)) hΦ_prod_large
  rw [hsplit, setIntegral_congr_fun measurableSet_ball hker_small_eq,
    setIntegral_congr_fun measurableSet_ball.compl hker_large_eq,
    integral_sub hΦ_prod_large.integral_prod_left hE_ext_int, hsw1, hsw2, hE_val]
  have hi_tail2 : IntegrableOn (fun y : Space n => w y * (2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s))) {y : Space n | r < ‖y‖} := by
    have h1 := ((integrableOn_tail_of_hasL1Weight hs0 hρ hw_wt x).mono_set fun y hy => by
      have hyr : r < ‖y‖ := hy
      change ρ ≤ ‖y - x‖
      have := norm_sub_norm_le y x; simp only [ρ]; linarith).const_mul 2
    exact IntegrableOn.congr_fun h1 (fun y _ => by ring) hopen_y
  have hsub_int : IntegrableOn
      (fun y : Space n => (∫ ζ in (ball (0 : Space n) ρ)ᶜ, Φ (ζ, y)) - w y * (2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)))
      {y : Space n | r < ‖y‖} :=
    hΦ_prod_large.integral_prod_right.sub hi_tail2
  rw [← integral_sub hΦ_prod_large.integral_prod_right hi_tail2,
    ← integral_add hΦ_prod_small.integral_prod_right hsub_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hdom4 := poissonKernelExt_fractionalLaplacian_eq hn hs0 hs1 hr hx hy
  have hsum_ζ : (∫ ζ in ball (0 : Space n) ρ, Φ (ζ, y)) +
      (∫ ζ in (ball (0 : Space n) ρ)ᶜ, Φ (ζ, y)) =
      w y * (2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
    simp only [Φ, integral_const_mul]
    rw [← mul_add, ← setIntegral_union disjoint_compl_right measurableSet_ball.compl
      hdom4.1.integrableOn hdom4.1.integrableOn, union_compl_self, setIntegral_univ, hdom4.2]
  linarith
theorem fractionalLaplacian_max_principle {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hr : 0 < r) {d : Space n → ℝ}
    (hd_cont : Continuous d)
    (hd_out : ∀ x : Space n, r ≤ ‖x‖ → d x = 0)
    (hd_harm : ∀ x : Space n, ‖x‖ < r →
      Integrable (testKernel s d x) volume ∧
        ∫ y, testKernel s d x y = 0) :
    ∀ x : Space n, d x = 0 := by
  have hnonpos : ∀ g : Space n → ℝ, Continuous g → (∀ x, r ≤ ‖x‖ → g x = 0) →
      (∀ x, ‖x‖ < r → Integrable (testKernel s g x) volume ∧
        ∫ y, testKernel s g x y = 0) → ∀ x, g x ≤ 0 := by
    intro g hg_cont hg_out hg_harm x
    by_contra hgt
    push Not at hgt
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := (isCompact_closedBall (0 : Space n) r).exists_isMaxOn
      (nonempty_closedBall.mpr hr.le) hg_cont.continuousOn
    have hx_cl : x ∈ closedBall (0 : Space n) r := by
      rw [mem_closedBall_zero_iff]
      by_contra hfar; push Not at hfar
      linarith [hg_out x hfar.le]
    have hg0_pos : 0 < g x₀ := lt_of_lt_of_le hgt (hx₀_max hx_cl)
    have hx₀_lt : ‖x₀‖ < r := by
      rw [mem_closedBall_zero_iff] at hx₀_mem
      refine lt_of_le_of_ne hx₀_mem ?_
      intro heq; linarith [hg_out x₀ heq.ge]
    have hglobal_max : ∀ z : Space n, g z ≤ g x₀ := fun z => by
      by_cases hz : ‖z‖ ≤ r
      · exact hx₀_max (by rwa [mem_closedBall_zero_iff])
      · push Not at hz; rw [hg_out z hz.le]; exact hg0_pos.le
    have hker_nn : ∀ y : Space n, 0 ≤ testKernel s g x₀ y := fun y => by
      unfold testKernel
      refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg y) _)
      linarith [hglobal_max (x₀ + y), hglobal_max (x₀ - y)]
    set e₀ : Space n := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    set B := ball ((3 * r) • e₀) (r / 2)
    have hB_pos : ∀ y ∈ B, 2 * g x₀ / (4 * r) ^ ((n : ℝ) + 2 * s) ≤ testKernel s g x₀ y := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have hy_lo : 2 * r < ‖y‖ := by
        have h1 := norm_sub_norm_le ((3 * r) • e₀) y
        rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one, norm_sub_rev] at h1
        linarith
      have hy0 : 0 < ‖y‖ := lt_trans (by positivity) hy_lo
      have hy_hi : ‖y‖ ≤ 4 * r := by
        have h1 := norm_add_le (y - (3 * r) • e₀) ((3 * r) • e₀)
        rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one] at h1
        linarith
      have hxp : r ≤ ‖x₀ + y‖ := by
        have := norm_sub_norm_le y (-x₀); rw [sub_neg_eq_add, norm_neg, add_comm] at this; linarith
      have hxm : r ≤ ‖x₀ - y‖ := by
        have := norm_sub_norm_le y x₀; rw [norm_sub_rev] at this; linarith
      unfold testKernel
      rw [hg_out _ hxp, hg_out _ hxm, sub_zero, sub_zero]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow (norm_nonneg y) hy_hi (by positivity))
    have hB_int_pos : 0 < ∫ y in B, testKernel s g x₀ y := by
      have hconst_pos : 0 < 2 * g x₀ / (4 * r) ^ ((n : ℝ) + 2 * s) := by positivity
      have hvol_pos : 0 < (volume : Measure (Space n)).real B := by
        rw [Measure.real]
        exact ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr (by positivity)))
          measure_ball_lt_top.ne
      have hle := setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hg_harm x₀ hx₀_lt).1.integrableOn measurableSet_ball hB_pos
      rw [setIntegral_const, smul_eq_mul] at hle
      exact lt_of_lt_of_le (mul_pos hvol_pos hconst_pos) hle
    have htot_pos : 0 < ∫ y, testKernel s g x₀ y :=
      lt_of_lt_of_le hB_int_pos (setIntegral_le_integral (hg_harm x₀ hx₀_lt).1 (Eventually.of_forall hker_nn))
    linarith [(hg_harm x₀ hx₀_lt).2]
  intro x
  have h1 := hnonpos d hd_cont hd_out hd_harm x
  have h2 := hnonpos (fun z => -d z) hd_cont.neg (fun z hz => by simp [hd_out z hz]) (fun z hz => by
    have hne : testKernel s (fun z => -d z) z = fun y => -testKernel s d z y := by
      ext y; unfold testKernel; ring
    rw [hne]
    exact ⟨(hd_harm z hz).1.neg, by rw [integral_neg, (hd_harm z hz).2, neg_zero]⟩) x
  linarith
theorem smooth_poisson_representation {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr : 0 < r) {w : Space n → ℝ}
    (hw_cont : Continuous w) (hw_wt : L1Wt n s w)
    (hw_harm : ∀ x : Space n, ‖x‖ < r →
      Integrable (testKernel s w x) volume ∧
        ∫ y, testKernel s w x y = 0) :
    ∀ x : Space n, ‖x‖ < r →
      w x = ∫ y in {y : Space n | r < ‖y‖}, pK n s r x y * w y := by
  let d : Space n → ℝ := fun z => w z - pExt n s r w z
  have hd_zero := fractionalLaplacian_max_principle hn hs0 hr (d := d)
    (hw_cont.sub (continuous_poissonExt hn hs0 hs1 hr hw_cont hw_wt))
    (fun z hz => by simp [d, pExt, not_lt.mpr hz])
    (fun z hz => by
      have h1 := hw_harm z hz
      have h2 := poissonExt_fractionalLaplacian_eq_zero hn hs0 hs1 hr hw_cont hw_wt hz
      have hsub : testKernel s d z =
          fun y => testKernel s w z y -
            testKernel s (pExt n s r w) z y := by
        ext y; unfold testKernel d; ring
      rw [hsub]
      exact ⟨h1.1.sub h2.1, by rw [integral_sub h1.1 h2.1, h1.2, h2.2, sub_zero]⟩)
  intro x hx
  have hdx := hd_zero x
  simp only [d, pExt, if_pos hx, sub_eq_zero] at hdx
  exact hdx
end Mod3

section Mod4
open Set Filter MeasureTheory Metric Topology ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal RealInnerProductSpace
noncomputable def sBump (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ContDiffBump (0 : Space n) where
  rIn := δ / 2
  rOut := δ
  rIn_pos := half_pos hδ
  rIn_lt_rOut := half_lt_self hδ
noncomputable def mK (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : Space n → ℝ :=
  (sBump n hδ).normed volume
noncomputable def mollify {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (u : Space n → ℝ) : Space n → ℝ :=
  mK n hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
lemma mollify_eq_integral {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (u : Space n → ℝ) (x : Space n) :
    mollify hδ u x = ∫ z : Space n, mK n hδ z * u (x - z) := by
  simp [mollify, convolution_def]
lemma mollify_eq_swap {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (u : Space n → ℝ) (x : Space n) :
    mollify hδ u x = ∫ y : Space n, mK n hδ (x - y) * u y := by
  simp [mollify, convolution_eq_swap]
lemma mollKernel_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (z : Space n) :
    0 ≤ mK n hδ z :=
  (sBump n hδ).nonneg_normed z
lemma mollKernel_integral {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∫ z : Space n, mK n hδ z = 1 :=
  (sBump n hδ).integral_normed
lemma mollKernel_eq_zero_of_gt {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {z : Space n} (hz : δ < ‖z‖) :
    mK n hδ z = 0 := by
  refine Function.notMem_support.mp ?_
  rw [mK, (sBump n hδ).support_normed_eq, mem_ball_zero_iff]
  exact not_lt.mpr hz.le
lemma hasL1Weight_aestronglyMeasurable {n : ℕ} {s : ℝ} {u : Space n → ℝ}
    (hu : L1Wt n s u) : AEStronglyMeasurable u volume := by
  have h1 : AEStronglyMeasurable
      (fun x : Space n => (u x / (1 + ‖x‖ ^ ((n : ℝ) + 2 * s))) * (1 + ‖x‖ ^ ((n : ℝ) + 2 * s))) volume :=
    hu.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  refine h1.congr (Eventually.of_forall fun x => ?_)
  have hpos : (1 + ‖x‖ ^ ((n : ℝ) + 2 * s)) ≠ 0 := by
    have : 0 ≤ ‖x‖ ^ ((n : ℝ) + 2 * s) := Real.rpow_nonneg (norm_nonneg x) _
    linarith
  exact div_mul_cancel₀ (u x) hpos
lemma integrableOn_isCompact_of_hasL1Weight {n : ℕ} {s : ℝ} (hs0 : 0 < s) {u : Space n → ℝ}
    (hu : L1Wt n s u) {K : Set (Space n)} (hK : IsCompact K) :
    IntegrableOn u K volume := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space n)
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have hdom : IntegrableOn (fun x : Space n => (1 + R' ^ ((n : ℝ) + 2 * s)) *
      ‖u x / (1 + ‖x‖ ^ ((n : ℝ) + 2 * s))‖) K :=
    (hu.norm.const_mul (1 + R' ^ ((n : ℝ) + 2 * s))).integrableOn
  refine hdom.mono' (hasL1Weight_aestronglyMeasurable hu).restrict ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hxR : ‖x‖ ≤ R' := le_trans (by simpa [mem_closedBall_zero_iff] using hR hx) (le_max_left _ _)
  have hden_pos : 0 < 1 + ‖x‖ ^ ((n : ℝ) + 2 * s) := by
    have : 0 ≤ ‖x‖ ^ ((n : ℝ) + 2 * s) := Real.rpow_nonneg (norm_nonneg x) _
    linarith
  have hden_le : 1 + ‖x‖ ^ ((n : ℝ) + 2 * s) ≤ 1 + R' ^ ((n : ℝ) + 2 * s) := by
    gcongr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc |u x| = (1 + ‖x‖ ^ ((n : ℝ) + 2 * s)) * (|u x| / (1 + ‖x‖ ^ ((n : ℝ) + 2 * s))) := by
        field_simp [hden_pos.ne']
    _ ≤ (1 + R' ^ ((n : ℝ) + 2 * s)) * (|u x| / (1 + ‖x‖ ^ ((n : ℝ) + 2 * s))) :=
        mul_le_mul_of_nonneg_right hden_le (by positivity)
lemma locallyIntegrable_of_hasL1Weight {n : ℕ} {s : ℝ} (hs0 : 0 < s) {u : Space n → ℝ}
    (hu : L1Wt n s u) : LocallyIntegrable u volume := fun x =>
  ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    integrableOn_isCompact_of_hasL1Weight hs0 hu (isCompact_closedBall x 1)⟩
lemma contDiff_mollify {n : ℕ} {s δ : ℝ} (hs0 : 0 < s) (hδ : 0 < δ) {u : Space n → ℝ}
    (hu : L1Wt n s u) : ContDiff ℝ ∞ (mollify hδ u) :=
  (sBump n hδ).hasCompactSupport_normed.contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (sBump n hδ).contDiff_normed
    (locallyIntegrable_of_hasL1Weight hs0 hu)
lemma weight_ratio_sub_le {n : ℕ} {α : ℝ} (hα : 1 ≤ α) {y z : Space n} (hz : ‖z‖ ≤ 1) :
    |(1 + ‖y - z‖ ^ α) / (1 + ‖y‖ ^ α) - 1| ≤ α * 2 ^ α * ‖z‖ := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hden_pos : 0 < 1 + ‖y‖ ^ α := by
    have : 0 ≤ ‖y‖ ^ α := Real.rpow_nonneg (norm_nonneg y) α
    linarith
  have hnum : |(1 + ‖y - z‖ ^ α) / (1 + ‖y‖ ^ α) - 1| = |‖y - z‖ ^ α - ‖y‖ ^ α| / (1 + ‖y‖ ^ α) := by
    rw [show (1 + ‖y - z‖ ^ α) / (1 + ‖y‖ ^ α) - 1 = (‖y - z‖ ^ α - ‖y‖ ^ α) / (1 + ‖y‖ ^ α) by
      field_simp [hden_pos.ne']; ring, abs_div, abs_of_pos hden_pos]
  rw [hnum, div_le_iff₀ hden_pos]
  have hmax : max ‖y‖ ‖y - z‖ ≤ ‖y‖ + 1 := max_le (by linarith) (le_trans (norm_sub_le y z) (by linarith))
  have hpow_diff : |‖y - z‖ ^ α - ‖y‖ ^ α| ≤ α * (‖y‖ + 1) ^ (α - 1) * ‖z‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => t ^ α) (f' := fun t : ℝ => α * t ^ (α - 1))
      (s := Icc 0 (‖y‖ + 1)) (C := α * (‖y‖ + 1) ^ (α - 1))
      (fun t _ => (Real.hasDerivAt_rpow_const (p := α) (Or.inr hα)).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg ht.1 _))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) hα0.le)
      (convex_Icc 0 (‖y‖ + 1))
      ⟨norm_nonneg y, by linarith⟩
      ⟨norm_nonneg (y - z), le_trans (le_max_right _ _) hmax⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa [abs_sub_comm, sub_sub_cancel] using abs_norm_sub_norm_le y (y - z)
  have haux : (‖y‖ + 1) ^ (α - 1) ≤ 2 ^ α * (1 + ‖y‖ ^ α) := by
    have hm1 : ‖y‖ + 1 ≤ 2 * max ‖y‖ 1 := by
      rcases le_total ‖y‖ 1 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hm2 : (max ‖y‖ 1) ^ (α - 1) ≤ 1 + ‖y‖ ^ α := by
      rcases le_total ‖y‖ 1 with h | h
      · rw [max_eq_right h, Real.one_rpow]; linarith [Real.rpow_nonneg (norm_nonneg y) α]
      · rw [max_eq_left h]
        have hle := Real.rpow_le_rpow_of_exponent_le h (by linarith : α - 1 ≤ α)
        linarith
    have h2 : (2 : ℝ) ^ (α - 1) ≤ (2 : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (‖y‖ + 1) ^ (α - 1)
        ≤ (2 * max ‖y‖ 1) ^ (α - 1) := Real.rpow_le_rpow (by positivity) hm1 (by linarith)
      _ = 2 ^ (α - 1) * (max ‖y‖ 1) ^ (α - 1) :=
          Real.mul_rpow zero_le_two (le_trans zero_le_one (le_max_right _ _))
      _ ≤ 2 ^ α * (1 + ‖y‖ ^ α) :=
          mul_le_mul h2 hm2 (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _) (by positivity)
  calc |‖y - z‖ ^ α - ‖y‖ ^ α| ≤ α * (‖y‖ + 1) ^ (α - 1) * ‖z‖ := hpow_diff
    _ ≤ α * (2 ^ α * (1 + ‖y‖ ^ α)) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haux hα0.le) (norm_nonneg z)
    _ = α * 2 ^ α * ‖z‖ * (1 + ‖y‖ ^ α) := by ring
lemma weight_ratio_le {n : ℕ} {α : ℝ} (hα : 1 ≤ α) {y z : Space n} (hz : ‖z‖ ≤ 1) :
    (1 + ‖y - z‖ ^ α) / (1 + ‖y‖ ^ α) ≤ 1 + α * 2 ^ α := by
  have h1 := (abs_sub_le_iff.mp (weight_ratio_sub_le (y := y) hα hz)).1
  have h2 : α * 2 ^ α * ‖z‖ ≤ α * 2 ^ α := by
    calc α * 2 ^ α * ‖z‖ ≤ α * 2 ^ α * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = α * 2 ^ α := mul_one _
  linarith
lemma hasL1Weight_mollify {n : ℕ} (hn : 0 < n) {s δ : ℝ}
    (hs0 : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {u : Space n → ℝ}
    (hu_meas : Measurable u) (hu : L1Wt n s u) :
    L1Wt n s (mollify hδ u) := by
  have hα : (1 : ℝ) ≤ (n : ℝ) + 2 * s := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set α := (n : ℝ) + 2 * s
  set K := 1 + α * 2 ^ α
  have hK : 0 < K := by positivity
  let F : Space n × Space n → ℝ := fun p =>
    mK n hδ p.2 * u (p.1 - p.2) / (1 + ‖p.1‖ ^ α)
  have hF_meas : Measurable F := by
    unfold F
    have hm1 : Measurable (fun p : Space n × Space n => mK n hδ p.2) :=
      (sBump n hδ).continuous_normed.measurable.comp measurable_snd
    have hm2 : Measurable (fun p : Space n × Space n => u (p.1 - p.2)) :=
      hu_meas.comp (measurable_fst.sub measurable_snd)
    have hm3 : Measurable (fun p : Space n × Space n => 1 + ‖p.1‖ ^ α) := by fun_prop
    exact (hm1.mul hm2).div hm3
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
    · by_cases hz : ‖z‖ ≤ δ
      · have hdom : Integrable (fun y : Space n => (K * mK n hδ z) *
            ‖u (y - z) / (1 + ‖y - z‖ ^ α)‖) volume :=
          (hu.norm.comp_sub_right z).const_mul (K * mK n hδ z)
        refine hdom.mono' (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
        filter_upwards with y
        have hd1 : 0 < 1 + ‖y‖ ^ α := by have := Real.rpow_nonneg (norm_nonneg y) α; linarith
        have hd2 : 0 < 1 + ‖y - z‖ ^ α := by have := Real.rpow_nonneg (norm_nonneg (y - z)) α; linarith
        simp only [F]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (mollKernel_nonneg hδ z),
          abs_of_pos hd1, Real.norm_eq_abs, abs_div, abs_of_pos hd2]
        have hrat := weight_ratio_le hα (le_trans hz hδ1) (y := y)
        calc mK n hδ z * |u (y - z)| / (1 + ‖y‖ ^ α)
            = mK n hδ z * ((1 + ‖y - z‖ ^ α) / (1 + ‖y‖ ^ α)) * (|u (y - z)| / (1 + ‖y - z‖ ^ α)) := by
              field_simp [hd1.ne', hd2.ne']
          _ ≤ mK n hδ z * K * (|u (y - z)| / (1 + ‖y - z‖ ^ α)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrat (mollKernel_nonneg hδ z))
                (div_nonneg (abs_nonneg _) hd2.le)
          _ = K * mK n hδ z * (|u (y - z)| / (1 + ‖y - z‖ ^ α)) := by ring
      · push Not at hz
        exact (integrable_zero _ _ _).congr (Eventually.of_forall fun y => by
          simp [F, mollKernel_eq_zero_of_gt hδ hz])
    · have hdom : Integrable (fun z : Space n => (K * ∫ y : Space n, ‖u y / (1 + ‖y‖ ^ α)‖) * mK n hδ z) volume :=
        (sBump n hδ).integrable_normed.const_mul _
      refine hdom.mono' hF_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards with z
      have hnn : 0 ≤ ∫ y : Space n, ‖F (y, z)‖ := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      by_cases hz : ‖z‖ ≤ δ
      · have hdom_y : Integrable (fun y : Space n => (K * mK n hδ z) *
            ‖u (y - z) / (1 + ‖y - z‖ ^ α)‖) volume :=
          (hu.norm.comp_sub_right z).const_mul (K * mK n hδ z)
        have hpt : ∀ y : Space n, ‖F (y, z)‖ ≤ (K * mK n hδ z) * ‖u (y - z) / (1 + ‖y - z‖ ^ α)‖ := fun y => by
          have hd1 : 0 < 1 + ‖y‖ ^ α := by have := Real.rpow_nonneg (norm_nonneg y) α; linarith
          have hd2 : 0 < 1 + ‖y - z‖ ^ α := by have := Real.rpow_nonneg (norm_nonneg (y - z)) α; linarith
          simp only [F]
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (mollKernel_nonneg hδ z),
            abs_of_pos hd1, Real.norm_eq_abs, abs_div, abs_of_pos hd2]
          have hrat := weight_ratio_le hα (le_trans hz hδ1) (y := y)
          calc mK n hδ z * |u (y - z)| / (1 + ‖y‖ ^ α)
              = mK n hδ z * ((1 + ‖y - z‖ ^ α) / (1 + ‖y‖ ^ α)) * (|u (y - z)| / (1 + ‖y - z‖ ^ α)) := by
                field_simp [hd1.ne', hd2.ne']
            _ ≤ mK n hδ z * K * (|u (y - z)| / (1 + ‖y - z‖ ^ α)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrat (mollKernel_nonneg hδ z))
                  (div_nonneg (abs_nonneg _) hd2.le)
            _ = K * mK n hδ z * (|u (y - z)| / (1 + ‖y - z‖ ^ α)) := by ring
        have h1 := integral_mono (hdom_y.mono'
          (hF_meas.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
          (Eventually.of_forall fun y => by rw [norm_norm]; exact hpt y)) hdom_y hpt
        rw [integral_const_mul, integral_sub_right_eq_self (fun y => ‖u y / (1 + ‖y‖ ^ α)‖) z] at h1
        have h1' : ∫ y : Space n, ‖F (y, z)‖ ≤ K * mK n hδ z * ∫ y : Space n, ‖u y / (1 + ‖y‖ ^ α)‖ := h1
        linarith
      · push Not at hz
        have h0 : ∫ y : Space n, ‖F (y, z)‖ = 0 :=
          integral_eq_zero_of_ae (Eventually.of_forall fun y => by simp [F, mollKernel_eq_zero_of_gt hδ hz])
        rw [h0]
        exact mul_nonneg (mul_nonneg hK.le (integral_nonneg fun _ => norm_nonneg _)) (mollKernel_nonneg hδ z)
  refine hF_int.integral_prod_left.congr (Eventually.of_forall fun y => ?_)
  simp only [F, integral_div, ← mollify_eq_integral hδ u y]; rfl
lemma tendsto_integral_norm_sub_right {n : ℕ} {g : Space n → ℝ}
    (hg : Integrable g volume) :
    ∀ ε > 0, ∃ η > 0, ∀ z : Space n, ‖z‖ < η →
      ∫ y : Space n, ‖g (y - z) - g y‖ ≤ ε := by
  intro ε hε
  obtain ⟨φ, hφ_supp, hφ_close, hφ_cont, hφ_int⟩ :=
    hg.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 3)
  have hφ_uc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  obtain ⟨R0, hR0⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : Space n)
  set R := max R0 1 + 1
  have hR_pos : 0 < R := by positivity
  set V := (volume : Measure (Space n)).real (closedBall (0 : Space n) R)
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨η₀, hη₀, huc⟩ := Metric.uniformContinuous_iff.mp hφ_uc (ε / (3 * (V + 1))) (by positivity)
  refine ⟨min η₀ 1, lt_min hη₀ one_pos, fun z hz => ?_⟩
  have hz_η : ‖z‖ < η₀ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_right _ _)
  have hφ_shift : ∫ y : Space n, ‖φ (y - z) - φ y‖ ≤ ε / 3 := by
    have hsupp_sub : ∀ y : Space n, y ∉ closedBall (0 : Space n) R → φ (y - z) - φ y = 0 := by
      intro y hy
      rw [mem_closedBall_zero_iff, not_le] at hy
      have h1 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have := hR0 hm; rw [mem_closedBall_zero_iff] at this
        have : R0 ≤ max R0 1 := le_max_left _ _; simp only [R] at hy; linarith
      have h2 : φ (y - z) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have := hR0 hm; rw [mem_closedBall_zero_iff] at this
        have htri := norm_sub_norm_le y z
        have : R0 ≤ max R0 1 := le_max_left _ _; simp only [R] at hy; linarith
      rw [h1, h2, sub_self]
    have hset : ∫ y : Space n, ‖φ (y - z) - φ y‖ = ∫ y in closedBall (0 : Space n) R, ‖φ (y - z) - φ y‖ := by
      rw [← integral_indicator measurableSet_closedBall]
      congr 1; ext y
      by_cases hy : y ∈ closedBall (0 : Space n) R
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, hsupp_sub y hy, norm_zero]
    rw [hset]
    have hφ_sub_int : Integrable (fun y : Space n => ‖φ (y - z) - φ y‖) volume :=
      ((hφ_int.comp_sub_right z).sub hφ_int).norm
    have hmono := setIntegral_mono_on (s := closedBall (0 : Space n) R) hφ_sub_int.integrableOn
      (integrableOn_const (C := ε / (3 * (V + 1))) (hs := measure_closedBall_lt_top.ne))
      measurableSet_closedBall fun y _ => by
        have hd : dist (y - z) y < η₀ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz_η
        have hlt : |φ (y - z) - φ y| < ε / (3 * (V + 1)) := by simpa [Real.dist_eq] using huc hd
        rw [Real.norm_eq_abs]; exact hlt.le
    rw [setIntegral_const, smul_eq_mul] at hmono
    refine hmono.trans ?_
    calc V * (ε / (3 * (V + 1))) ≤ (V + 1) * (ε / (3 * (V + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 3 := by field_simp [(by linarith : V + 1 ≠ 0)]
  have hi1 : Integrable (fun y : Space n => ‖g (y - z) - φ (y - z)‖) volume :=
    ((hg.sub hφ_int).norm).comp_sub_right z
  have hi2 : Integrable (fun y : Space n => ‖φ (y - z) - φ y‖) volume :=
    ((hφ_int.comp_sub_right z).sub hφ_int).norm
  have hi3 : Integrable (fun y : Space n => ‖φ y - g y‖) volume := (hφ_int.sub hg).norm
  have htri : ∀ y : Space n, ‖g (y - z) - g y‖ ≤
      ‖g (y - z) - φ (y - z)‖ + ‖φ (y - z) - φ y‖ + ‖φ y - g y‖ := fun y => by
    have h1 := norm_add_le (g (y - z) - φ (y - z)) (φ (y - z) - φ y)
    have h2 := norm_add_le (g (y - z) - φ y) (φ y - g y)
    rw [show (g (y - z) - φ (y - z)) + (φ (y - z) - φ y) = g (y - z) - φ y by ring] at h1
    rw [show (g (y - z) - φ y) + (φ y - g y) = g (y - z) - g y by ring] at h2
    linarith
  have hi12 : Integrable (fun y : Space n => ‖g (y - z) - φ (y - z)‖ + ‖φ (y - z) - φ y‖) volume := hi1.add hi2
  have hi123 : Integrable (fun y : Space n => (‖g (y - z) - φ (y - z)‖ + ‖φ (y - z) - φ y‖) + ‖φ y - g y‖) volume :=
    hi12.add hi3
  have hlhs : Integrable (fun y : Space n => ‖g (y - z) - g y‖) volume := ((hg.comp_sub_right z).sub hg).norm
  have hle := integral_mono hlhs hi123 htri
  rw [integral_add hi12 hi3, integral_add hi1 hi2] at hle
  have h1_eq : ∫ y : Space n, ‖g (y - z) - φ (y - z)‖ = ∫ y : Space n, ‖g y - φ y‖ :=
    integral_sub_right_eq_self (fun y => ‖g y - φ y‖) z
  have h3_eq : ∫ y : Space n, ‖φ y - g y‖ = ∫ y : Space n, ‖g y - φ y‖ := by
    congr 1; ext y; exact norm_sub_rev _ _
  rw [h1_eq, h3_eq] at hle
  linarith
lemma tendsto_hasL1Weight_mollify {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) {u : Space n → ℝ}
    (hu_meas : Measurable u) (hu : L1Wt n s u) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ δ (hδ : 0 < δ), δ < δ₀ →
      ∫ y : Space n, |mollify hδ u y - u y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)) ≤ ε := by
  intro ε hε
  set α := (n : ℝ) + 2 * s
  have hα : (1 : ℝ) ≤ α := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let g : Space n → ℝ := fun y => u y / (1 + ‖y‖ ^ α)
  set G := ∫ y : Space n, |g y|
  have hG_nn : 0 ≤ G := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨η₁, hη₁, htr_g⟩ := tendsto_integral_norm_sub_right hu (ε / 2) (half_pos hε)
  set δ₀ := min (min η₁ 1) (ε / (2 * (α * 2 ^ α * (G + 1))))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hη₁ one_pos) (by positivity)
  refine ⟨δ₀, hδ₀, fun δ hδ hδ_lt => ?_⟩
  have hδ1 : δ ≤ 1 := le_trans hδ_lt.le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ_η₁ : δ < η₁ := lt_of_lt_of_le hδ_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_rat : α * 2 ^ α * δ * G ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * (α * 2 ^ α * (G + 1))) := le_trans hδ_lt.le (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ α * 2 ^ α * (G + 1))
    have hsimp : α * 2 ^ α * (G + 1) * (ε / (2 * (α * 2 ^ α * (G + 1)))) = ε / 2 := by
      field_simp [(by positivity : α * 2 ^ α * (G + 1) ≠ 0)]
    rw [hsimp] at hmul
    have hpos : 0 < α * 2 ^ α := by positivity
    have hG_le : α * 2 ^ α * δ * G ≤ α * 2 ^ α * (G + 1) * δ := by nlinarith
    linarith
  let H : Space n × Space n → ℝ := fun p =>
    mK n hδ p.2 * (|u (p.1 - p.2) - u p.1| / (1 + ‖p.1‖ ^ α))
  have hH_meas : Measurable H := by
    unfold H
    have h1 : Measurable (fun p : Space n × Space n => mK n hδ p.2) :=
      (sBump n hδ).continuous_normed.measurable.comp measurable_snd
    have h2 : Measurable (fun p : Space n × Space n => u (p.1 - p.2)) :=
      hu_meas.comp (measurable_fst.sub measurable_snd)
    have h3 : Measurable (fun p : Space n × Space n => u p.1) := hu_meas.comp measurable_fst
    have h4 : Measurable (fun p : Space n × Space n => 1 + ‖p.1‖ ^ α) := by fun_prop
    exact h1.mul (((h2.sub h3).abs).div h4)
  have hshift_bd : ∀ z : Space n, ‖z‖ ≤ δ →
      Integrable (fun y : Space n => |u (y - z) - u y| / (1 + ‖y‖ ^ α)) volume ∧
      ∫ y : Space n, |u (y - z) - u y| / (1 + ‖y‖ ^ α) ≤ ε := by
    intro z hz
    have hpt : ∀ y : Space n, |u (y - z) - u y| / (1 + ‖y‖ ^ α) ≤
        ‖g (y - z) - g y‖ + (α * 2 ^ α * δ) * |g (y - z)| := fun y => by
      have hd1 : 0 < 1 + ‖y‖ ^ α := by have := Real.rpow_nonneg (norm_nonneg y) α; linarith
      have hd2 : 0 < 1 + ‖y - z‖ ^ α := by have := Real.rpow_nonneg (norm_nonneg (y - z)) α; linarith
      have hdecomp : (u (y - z) - u y) / (1 + ‖y‖ ^ α) =
          (g (y - z) - g y) + g (y - z) * ((1 + ‖y - z‖ ^ α) / (1 + ‖y‖ ^ α) - 1) := by
        simp only [g]; field_simp [hd1.ne', hd2.ne']; ring
      rw [← abs_of_pos hd1, ← abs_div, hdecomp]
      calc |(g (y - z) - g y) + g (y - z) * ((1 + ‖y - z‖ ^ α) / (1 + ‖y‖ ^ α) - 1)|
          ≤ |g (y - z) - g y| + |g (y - z) * ((1 + ‖y - z‖ ^ α) / (1 + ‖y‖ ^ α) - 1)| := abs_add_le _ _
        _ = ‖g (y - z) - g y‖ + |g (y - z)| * |(1 + ‖y - z‖ ^ α) / (1 + ‖y‖ ^ α) - 1| := by
            rw [Real.norm_eq_abs, abs_mul]
        _ ≤ ‖g (y - z) - g y‖ + |g (y - z)| * (α * 2 ^ α * ‖z‖) := by
            gcongr; exact weight_ratio_sub_le hα (le_trans hz hδ1)
        _ ≤ ‖g (y - z) - g y‖ + (α * 2 ^ α * δ) * |g (y - z)| := by
            have : |g (y - z)| * (α * 2 ^ α * ‖z‖) ≤ |g (y - z)| * (α * 2 ^ α * δ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity)) (abs_nonneg _)
            linarith
    have hdom1 : Integrable (fun y : Space n => ‖g (y - z) - g y‖) volume :=
      ((hu.comp_sub_right z).sub hu).norm
    have hdom2 : Integrable (fun y : Space n => (α * 2 ^ α * δ) * |g (y - z)|) volume :=
      (hu.abs.comp_sub_right z).const_mul _
    have hdom : Integrable (fun y : Space n => ‖g (y - z) - g y‖ + (α * 2 ^ α * δ) * |g (y - z)|) volume :=
      hdom1.add hdom2
    have hm : Measurable (fun y : Space n => |u (y - z) - u y| / (1 + ‖y‖ ^ α)) :=
      ((hu_meas.comp (measurable_id.sub measurable_const)).sub hu_meas).abs.div (by fun_prop)
    have hint : Integrable (fun y : Space n => |u (y - z) - u y| / (1 + ‖y‖ ^ α)) volume := by
      refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      have hd1 : 0 < 1 + ‖y‖ ^ α := by have := Real.rpow_nonneg (norm_nonneg y) α; linarith
      rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hd1.le)]
      exact hpt y
    refine ⟨hint, ?_⟩
    have hmono := integral_mono hint hdom hpt
    rw [integral_add hdom1 hdom2, integral_const_mul, integral_sub_right_eq_self (fun y => |g y|) z] at hmono
    have h1 := htr_g z (lt_of_le_of_lt hz hδ_η₁)
    linarith
  have hH_int : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff' hH_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
    · by_cases hz : ‖z‖ ≤ δ
      · exact (hshift_bd z hz).1.const_mul (mK n hδ z)
      · push Not at hz
        exact (integrable_zero _ _ _).congr (Eventually.of_forall fun y => by
          simp [H, mollKernel_eq_zero_of_gt hδ hz])
    · refine ((sBump n hδ).integrable_normed.const_mul ε).mono'
        hH_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      have hnn : 0 ≤ ∫ y : Space n, ‖H (y, z)‖ := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      by_cases hz : ‖z‖ ≤ δ
      · have hnorm_eq : ∫ y : Space n, ‖H (y, z)‖ =
            mK n hδ z * ∫ y : Space n, |u (y - z) - u y| / (1 + ‖y‖ ^ α) := by
          rw [← integral_const_mul]
          congr 1; ext y; simp only [H]
          have hd1 : 0 < 1 + ‖y‖ ^ α := by have := Real.rpow_nonneg (norm_nonneg y) α; linarith
          rw [Real.norm_of_nonneg (mul_nonneg (mollKernel_nonneg hδ z) (div_nonneg (abs_nonneg _) hd1.le))]
        rw [hnorm_eq, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hshift_bd z hz).2 (mollKernel_nonneg hδ z)
      · push Not at hz
        have h0 : ∫ y : Space n, ‖H (y, z)‖ = 0 :=
          integral_eq_zero_of_ae (Eventually.of_forall fun y => by simp [H, mollKernel_eq_zero_of_gt hδ hz])
        rw [h0]; exact mul_nonneg hε.le (mollKernel_nonneg hδ z)
  have hlhs_int : Integrable (fun y : Space n => |mollify hδ u y - u y| / (1 + ‖y‖ ^ α)) volume := by
    have h1 := ((hasL1Weight_mollify hn hs0 hδ hδ1 hu_meas hu).sub hu).abs
    refine h1.congr (Eventually.of_forall fun y => ?_)
    have hd1 : 0 < 1 + ‖y‖ ^ α := by have := Real.rpow_nonneg (norm_nonneg y) α; linarith
    dsimp only [Pi.sub_apply]
    rw [← sub_div, abs_div, abs_of_pos hd1]
  have hpt_y : ∀ y : Space n, |mollify hδ u y - u y| / (1 + ‖y‖ ^ α) ≤ ∫ z : Space n, H (y, z) := by
    intro y
    have hd1 : 0 < 1 + ‖y‖ ^ α := by have := Real.rpow_nonneg (norm_nonneg y) α; linarith
    have hint_u : Integrable (fun z : Space n => mK n hδ z * u (y - z)) volume := by
      have h1 := ((sBump n hδ).hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) ((sBump n hδ).continuous_normed (μ := volume))
        (locallyIntegrable_of_hasL1Weight hs0 hu) y
      simpa [ConvolutionExistsAt, mK, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h1
    have hint_c : Integrable (fun z : Space n => mK n hδ z * u y) volume :=
      (sBump n hδ).integrable_normed.mul_const (u y)
    have hdiff : mollify hδ u y - u y = ∫ z : Space n, mK n hδ z * (u (y - z) - u y) := by
      have huy : u y = ∫ z : Space n, mK n hδ z * u y := by
        rw [integral_mul_const, mollKernel_integral hδ, one_mul]
      conv_lhs => rw [mollify_eq_integral hδ u y, huy]
      rw [← integral_sub hint_u hint_c]
      congr 1; ext z; ring
    have hle_z : |mollify hδ u y - u y| ≤ ∫ z : Space n, mK n hδ z * |u (y - z) - u y| := by
      rw [hdiff, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; ext z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollKernel_nonneg hδ z)]
    calc |mollify hδ u y - u y| / (1 + ‖y‖ ^ α)
        ≤ (∫ z : Space n, mK n hδ z * |u (y - z) - u y|) / (1 + ‖y‖ ^ α) :=
          div_le_div_of_nonneg_right hle_z hd1.le
      _ = ∫ z : Space n, H (y, z) := by
          rw [← integral_div]; congr 1; ext z; simp only [H]; ring
  calc ∫ y : Space n, |mollify hδ u y - u y| / (1 + ‖y‖ ^ α)
      ≤ ∫ y : Space n, ∫ z : Space n, H (y, z) := integral_mono hlhs_int hH_int.integral_prod_left hpt_y
    _ = ∫ z : Space n, ∫ y : Space n, H (y, z) := integral_integral_swap (f := fun y z => H (y, z)) hH_int
    _ ≤ ∫ z : Space n, mK n hδ z * ε := by
        refine integral_mono hH_int.integral_prod_right ((sBump n hδ).integrable_normed.mul_const ε) fun z => ?_
        by_cases hz : ‖z‖ ≤ δ
        · simp only [H, integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hshift_bd z hz).2 (mollKernel_nonneg hδ z)
        · push Not at hz
          have h0 : ∫ y : Space n, H (y, z) = 0 :=
            integral_eq_zero_of_ae (Eventually.of_forall fun y => by simp [H, mollKernel_eq_zero_of_gt hδ hz])
          rw [h0]; exact mul_nonneg (mollKernel_nonneg hδ z) hε.le
    _ = ε := by rw [integral_mul_const, mollKernel_integral hδ, one_mul]
lemma contDiff_second_diff_bound {n : ℕ} {φ : Space n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ B > 0, ∀ y ζ : Space n, ‖ζ‖ ≤ 1 →
      |2 * φ y - φ (y + ζ) - φ (y - ζ)| ≤ B * ‖ζ‖ ^ 2 := by
  have hcont2 : Continuous (iteratedFDeriv ℝ 2 φ) :=
    (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv le_rfl
  obtain ⟨R0, hR0⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Space n)
  set R := max R0 1 + 2
  obtain ⟨B0, hB0⟩ := (isCompact_closedBall (0 : Space n) R).exists_bound_of_continuousOn hcont2.continuousOn
  set B := max B0 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨B, hB, fun y ζ hζ => ?_⟩
  have h2_all : ∀ z : Space n, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ B := fun z => by
    by_cases hz : z ∈ closedBall (0 : Space n) R
    · exact le_trans (hB0 z hz) (le_max_left _ _)
    · have hnot : z ∉ tsupport φ := fun hm => by
        apply hz; rw [mem_closedBall_zero_iff]
        have := hR0 hm; rw [mem_closedBall_zero_iff] at this
        have : R0 ≤ max R0 1 := le_max_left _ _; simp only [R]; linarith
      have hev : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have h0 : iteratedFDeriv ℝ 2 φ z = 0 := by
        rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev 2).self_of_nhds]; simp
      rw [h0, norm_zero]; exact hB.le
  let f : ℝ → ℝ := fun τ => φ (y + τ • ζ) + φ (y - τ • ζ) - 2 * φ y
  let f' : ℝ → ℝ := fun τ => fderiv ℝ φ (y + τ • ζ) ζ - fderiv ℝ φ (y - τ • ζ) ζ
  have hf1 : ∀ τ : ℝ, HasDerivAt f (f' τ) τ := fun τ => by
    have hlp : HasDerivAt (fun t : ℝ => y + t • ζ) ζ τ := by
      simpa [Pi.add_def] using (hasDerivAt_const τ y).add ((hasDerivAt_id τ).smul_const ζ)
    have hlm : HasDerivAt (fun t : ℝ => y - t • ζ) (-ζ) τ := by
      simpa [Pi.sub_def] using (hasDerivAt_const τ y).sub ((hasDerivAt_id τ).smul_const ζ)
    have hd1 : HasDerivAt (fun t : ℝ => φ (y + t • ζ)) (fderiv ℝ φ (y + τ • ζ) ζ) τ :=
      (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ hlp
    have hd2 : HasDerivAt (fun t : ℝ => φ (y - t • ζ)) (-(fderiv ℝ φ (y - τ • ζ) ζ)) τ := by
      have h2 := (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ hlm
      rw [map_neg] at h2; exact h2
    exact ((hd1.add hd2).sub_const (2 * φ y)).congr_deriv (by simp only [f']; ring)
  have hf2 : ∀ τ : ℝ, HasDerivAt f'
      (fderiv ℝ (fderiv ℝ φ) (y + τ • ζ) ζ ζ + fderiv ℝ (fderiv ℝ φ) (y - τ • ζ) ζ ζ) τ := fun τ => by
    have hlp : HasDerivAt (fun t : ℝ => y + t • ζ) ζ τ := by
      simpa [Pi.add_def] using (hasDerivAt_const τ y).add ((hasDerivAt_id τ).smul_const ζ)
    have hlm : HasDerivAt (fun t : ℝ => y - t • ζ) (-ζ) τ := by
      simpa [Pi.sub_def] using (hasDerivAt_const τ y).sub ((hasDerivAt_id τ).smul_const ζ)
    have hfd : Differentiable ℝ (fderiv ℝ φ) :=
      (hφ.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero
    have hl1 := (hfd (y + τ • ζ)).hasFDerivAt.comp_hasDerivAt τ hlp
    have hl2 : HasDerivAt (fun t : ℝ => fderiv ℝ φ (y - t • ζ)) (-(fderiv ℝ (fderiv ℝ φ) (y - τ • ζ) ζ)) τ := by
      have h2 := (hfd (y - τ • ζ)).hasFDerivAt.comp_hasDerivAt τ hlm
      rw [map_neg] at h2; exact h2
    have hev1 := (ContinuousLinearMap.apply ℝ ℝ ζ).hasFDerivAt.comp_hasDerivAt τ hl1
    have hev2 : HasDerivAt (fun t : ℝ => fderiv ℝ φ (y - t • ζ) ζ)
        (-(fderiv ℝ (fderiv ℝ φ) (y - τ • ζ) ζ ζ)) τ := by
      have h2 := (ContinuousLinearMap.apply ℝ ℝ ζ).hasFDerivAt.comp_hasDerivAt τ hl2
      rw [map_neg] at h2; exact h2
    exact (hev1.sub hev2).congr_deriv (by simp only [ContinuousLinearMap.apply_apply]; ring)
  have hf'_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖f' τ‖ ≤ 2 * B * ‖ζ‖ ^ 2 * τ := fun τ hτ => by
    have hf'0 : f' 0 = 0 := by simp [f']
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (s := Icc 0 τ)
      (C := 2 * B * ‖ζ‖ ^ 2)
      (fun t _ => (hf2 t).hasDerivWithinAt)
      (fun t _ => by
        have hpt : ∀ z : Space n, ‖fderiv ℝ (fderiv ℝ φ) z ζ ζ‖ ≤ B * ‖ζ‖ ^ 2 := fun z => by
          calc ‖fderiv ℝ (fderiv ℝ φ) z ζ ζ‖
              ≤ ‖fderiv ℝ (fderiv ℝ φ) z ζ‖ * ‖ζ‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖ζ‖ * ‖ζ‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg ζ)
            _ = ‖iteratedFDeriv ℝ 2 φ z‖ * ‖ζ‖ ^ 2 := by
                rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]; ring
            _ ≤ B * ‖ζ‖ ^ 2 := mul_le_mul_of_nonneg_right (h2_all z) (sq_nonneg _)
        calc ‖fderiv ℝ (fderiv ℝ φ) (y + t • ζ) ζ ζ + fderiv ℝ (fderiv ℝ φ) (y - t • ζ) ζ ζ‖
            ≤ ‖fderiv ℝ (fderiv ℝ φ) (y + t • ζ) ζ ζ‖ + ‖fderiv ℝ (fderiv ℝ φ) (y - t • ζ) ζ ζ‖ := norm_add_le _ _
          _ ≤ B * ‖ζ‖ ^ 2 + B * ‖ζ‖ ^ 2 := add_le_add (hpt _) (hpt _)
          _ = 2 * B * ‖ζ‖ ^ 2 := by ring)
      (convex_Icc 0 τ) (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
    simpa [hf'0, Real.norm_of_nonneg hτ.1] using hmvt
  have hf1_bd : |f 1| ≤ B * ‖ζ‖ ^ 2 := by
    have hf'_cont : Continuous f' := continuous_iff_continuousAt.mpr fun t => (hf2 t).continuousAt
    have hftc : f 1 - f 0 = ∫ τ in (0 : ℝ)..1, f' τ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hf1 τ) (hf'_cont.intervalIntegrable 0 1)).symm
    have hf0 : f 0 = 0 := by simp [f]; ring
    rw [← Real.norm_eq_abs, ← sub_zero (f 1), ← hf0, hftc]
    calc ‖∫ τ in (0 : ℝ)..1, f' τ‖
        ≤ ∫ τ in (0 : ℝ)..1, ‖f' τ‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ τ in (0 : ℝ)..1, (2 * B * ‖ζ‖ ^ 2 * τ) :=
          intervalIntegral.integral_mono_on zero_le_one (hf'_cont.norm.intervalIntegrable 0 1)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 1) (fun τ hτ => hf'_bd τ hτ)
      _ = B * ‖ζ‖ ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring
  have heq : 2 * φ y - φ (y + ζ) - φ (y - ζ) = -f 1 := by simp [f]; ring
  rw [heq, abs_neg]; exact hf1_bd
private lemma mollify_testKernel_prod_small {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u φ : Space n → ℝ}
    (hu_meas : Measurable u) (hu_wt : L1Wt n s u)
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ ball (0 : Space n) 1)
    (hΨ_meas : Measurable (fun p : Space n × Space n => u p.1 * testKernel s φ p.1 p.2)) :
    Integrable (fun p : Space n × Space n => u p.1 * testKernel s φ p.1 p.2)
      (volume.prod (volume.restrict (ball (0 : Space n) 1))) := by
  haveI : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  obtain ⟨B, hB, h2diff⟩ := contDiff_second_diff_bound hφ_cd hφ_supp
  have hu2 : Integrable ((ball (0 : Space n) 2).indicator (fun y => B * |u y|)) volume := by
    have hloc := integrableOn_isCompact_of_hasL1Weight hs0 hu_wt (isCompact_closedBall (0 : Space n) 2)
    exact IntegrableOn.integrable_indicator ((hloc.mono_set ball_subset_closedBall).abs.const_mul B) measurableSet_ball
  have hrad : IntegrableOn (fun ζ : Space n => ‖ζ‖ ^ (2 - ((n : ℝ) + 2 * s))) (ball (0 : Space n) 1) := by
    refine (integrableOn_fun_norm_addHaar (E := Space n) (μ := volume)
      (f := fun t : ℝ => t ^ (2 - ((n : ℝ) + 2 * s))) (r := 1)).mpr ?_
    rw [hdim, ← integrableOn_Ioc_iff_integrableOn_Ioo]
    have hi : IntegrableOn (fun t : ℝ => t ^ (1 - 2 * s)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * s)).1
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [smul_eq_mul, ← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht.1]
    congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  refine (hu2.mul_prod hrad).mono' hΨ_meas.aestronglyMeasurable ?_
  have hae : ∀ᵐ p : Space n × Space n ∂(volume.prod (volume.restrict (ball (0 : Space n) 1))),
      p.2 ∈ ball (0 : Space n) 1 := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (Space n))), Measure.prod_restrict]
    exact (ae_restrict_mem ((MeasurableSet.univ : MeasurableSet (univ : Set (Space n))).prod
      measurableSet_ball)).mono fun _ h => h.2
  filter_upwards [hae] with ⟨y, ζ⟩ hζ
  rw [mem_ball_zero_iff] at hζ
  by_cases hζ0 : ζ = 0
  · subst hζ0
    simp only [testKernel, norm_zero,
      Real.zero_rpow (by positivity : ((n : ℝ) + 2 * s) ≠ 0), div_zero, mul_zero, norm_zero]
    exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) y) (Real.rpow_nonneg le_rfl _)
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  by_cases hy2 : y ∈ ball (0 : Space n) 2
  · rw [indicator_of_mem hy2]
    simp only [testKernel]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hζn _)]
    calc |u y| * (|2 * φ y - φ (y + ζ) - φ (y - ζ)| / ‖ζ‖ ^ ((n : ℝ) + 2 * s))
        ≤ |u y| * ((B * ‖ζ‖ ^ 2) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)) := by
          gcongr; exact h2diff y ζ hζ.le
      _ = (B * |u y|) * (‖ζ‖ ^ 2 / ‖ζ‖ ^ ((n : ℝ) + 2 * s)) := by ring
      _ = (B * |u y|) * ‖ζ‖ ^ (2 - ((n : ℝ) + 2 * s)) := by
          rw [← Real.rpow_natCast ‖ζ‖ 2, ← Real.rpow_sub hζn]; congr 2
  · rw [indicator_of_notMem hy2, zero_mul]
    rw [mem_ball_zero_iff, not_lt] at hy2
    have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have := hφ_sub hm; rw [mem_ball_zero_iff] at this; linarith
    have h1 : φ (y + ζ) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have := hφ_sub hm; rw [mem_ball_zero_iff] at this
      have := norm_sub_norm_le y (-ζ); rw [sub_neg_eq_add, norm_neg] at this; linarith
    have h2 : φ (y - ζ) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have := hφ_sub hm; rw [mem_ball_zero_iff] at this
      have := norm_sub_norm_le y ζ; linarith
    simp [testKernel, h0, h1, h2]
private lemma mollify_testKernel_prod_large_shift {n : ℕ} {s : ℝ}
    (hs0 : 0 < s) {u φ : Space n → ℝ}
    (hu_meas : Measurable u) (hu_wt : L1Wt n s u)
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_int : Integrable φ volume) (hφ_one : ∫ y, φ y = 1)
    (hφ_sub : tsupport φ ⊆ ball (0 : Space n) 1)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    Integrable (fun p : Space n × Space n => u p.1 * φ (p.1 + sign • p.2) / ‖p.2‖ ^ ((n : ℝ) + 2 * s))
      (volume.prod (volume.restrict (ball (0 : Space n) 1)ᶜ)) := by
  have hcont_add : Continuous (fun p : Space n × Space n => p.1 + sign • p.2) := by
    rcases hsign with rfl | rfl
    · have h : (fun p : Space n × Space n => p.1 + (1 : ℝ) • p.2) = fun p => p.1 + p.2 := by ext p; simp
      rw [h]; exact continuous_fst.add continuous_snd
    · have h : (fun p : Space n × Space n => p.1 + (-1 : ℝ) • p.2) = fun p => p.1 - p.2 := by
        ext p; simp [sub_eq_add_neg]
      rw [h]; exact continuous_fst.sub continuous_snd
  have hm_b : Measurable (fun p : Space n × Space n =>
      u p.1 * φ (p.1 + sign • p.2) / ‖p.2‖ ^ ((n : ℝ) + 2 * s)) :=
    ((hu_meas.comp measurable_fst).mul (hφ_cd.continuous.comp hcont_add).measurable).div
      ((continuous_norm.comp continuous_snd).measurable.pow_const _)
  have hm_slice : ∀ y : Space n, Measurable (fun ζ : Space n =>
      u y * φ (y + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)) := fun y => by
    have hcs : Continuous (fun ζ : Space n => y + sign • ζ) := by
      rcases hsign with rfl | rfl
      · have h : (fun ζ : Space n => y + (1 : ℝ) • ζ) = fun ζ => y + ζ := by ext ζ; simp
        rw [h]; exact continuous_const.add continuous_id
      · have h : (fun ζ : Space n => y + (-1 : ℝ) • ζ) = fun ζ => y - ζ := by
          ext ζ; simp [sub_eq_add_neg]
        rw [h]; exact continuous_const.sub continuous_id
    exact (measurable_const.mul (hφ_cd.continuous.comp hcs).measurable).div
      (continuous_norm.measurable.pow_const _)
  rw [integrable_prod_iff hm_b.aestronglyMeasurable]
  have hφ_tr : ∀ y : Space n, Integrable (fun ζ : Space n => φ (y + sign • ζ)) volume := fun y => by
    rcases hsign with rfl | rfl
    · simpa only [one_smul] using hφ_int.comp_add_left y
    · exact (hφ_int.comp_add_left y).comp_neg.congr
        (Eventually.of_forall fun ζ => by simp [neg_smul])
  have hφ_tr_int : ∀ y : Space n, ∫ ζ : Space n, φ (y + sign • ζ) = 1 := fun y => by
    rcases hsign with rfl | rfl
    · simpa only [one_smul] using (integral_add_left_eq_self φ y).trans hφ_one
    · rw [show (fun ζ => φ (y + (-1 : ℝ) • ζ)) = fun ζ => φ (y + (-ζ)) by ext ζ; simp [neg_smul],
        integral_neg_eq_self (fun ζ => φ (y + ζ)), integral_add_left_eq_self φ y, hφ_one]
  have hkey_bd : ∀ (y ζ : Space n), 1 ≤ ‖ζ‖ →
      |u y * φ (y + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)| ≤
        (1 + 2 ^ ((n : ℝ) + 2 * s)) * (|u y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) * φ (y + sign • ζ) := by
    intro y ζ hζ1
    have hζ0 : 0 < ‖ζ‖ := lt_of_lt_of_le one_pos hζ1
    by_cases hmem : y + sign • ζ ∈ ball (0 : Space n) 1
    · rw [mem_ball_zero_iff] at hmem
      have hsn : ‖sign • ζ‖ = ‖ζ‖ := by
        rcases hsign with rfl | rfl <;> simp
      have hy_le : ‖y‖ ≤ 2 * ‖ζ‖ := by
        have h1 := norm_add_le (y + sign • ζ) (-(sign • ζ))
        rw [add_neg_cancel_right, norm_neg, hsn] at h1
        linarith
      have hden_le : 1 + ‖y‖ ^ ((n : ℝ) + 2 * s) ≤ (1 + 2 ^ ((n : ℝ) + 2 * s)) * ‖ζ‖ ^ ((n : ℝ) + 2 * s) := by
        have h1 : (1 : ℝ) ≤ ‖ζ‖ ^ ((n : ℝ) + 2 * s) := Real.one_le_rpow hζ1 (by positivity)
        have h2 : ‖y‖ ^ ((n : ℝ) + 2 * s) ≤ 2 ^ ((n : ℝ) + 2 * s) * ‖ζ‖ ^ ((n : ℝ) + 2 * s) := by
          rw [← Real.mul_rpow zero_le_two hζ0.le]
          exact Real.rpow_le_rpow (norm_nonneg y) hy_le (by positivity)
        linarith
      have hdiv_le : 1 / ‖ζ‖ ^ ((n : ℝ) + 2 * s) ≤
          (1 + 2 ^ ((n : ℝ) + 2 * s)) / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hζ0 _) (by
          have := Real.rpow_nonneg (norm_nonneg y) ((n : ℝ) + 2 * s); linarith)]
        linarith
      rw [abs_div, abs_mul, abs_of_nonneg (hφ_nn _), abs_of_pos (Real.rpow_pos_of_pos hζ0 _)]
      calc |u y| * φ (y + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)
          = |u y| * φ (y + sign • ζ) * (1 / ‖ζ‖ ^ ((n : ℝ) + 2 * s)) := by ring
        _ ≤ |u y| * φ (y + sign • ζ) * ((1 + 2 ^ ((n : ℝ) + 2 * s)) / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) :=
            mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (abs_nonneg _) (hφ_nn _))
        _ = (1 + 2 ^ ((n : ℝ) + 2 * s)) * (|u y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) * φ (y + sign • ζ) := by ring
    · have h0 : φ (y + sign • ζ) = 0 := image_eq_zero_of_notMem_tsupport fun hm => hmem (hφ_sub hm)
      simp [h0]
  refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · refine ((hφ_tr y).const_mul ((1 + 2 ^ ((n : ℝ) + 2 * s)) * (|u y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))))).integrableOn.mono'
      (hm_slice y).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with ζ hζ
    rw [Real.norm_eq_abs]
    exact hkey_bd y ζ (by simpa [mem_ball_zero_iff] using hζ)
  · have hdom_y : Integrable (fun y : Space n =>
        (1 + 2 ^ ((n : ℝ) + 2 * s)) * ‖u y / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))‖) volume :=
      hu_wt.norm.const_mul _
    refine hdom_y.mono' hm_b.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with y
    have hnn : 0 ≤ ∫ ζ in (ball (0 : Space n) 1)ᶜ, ‖u y * φ (y + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)‖ :=
      setIntegral_nonneg measurableSet_ball.compl fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    set C_y := (1 + 2 ^ ((n : ℝ) + 2 * s)) * (|u y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)))
    have h1 : ∫ ζ in (ball (0 : Space n) 1)ᶜ, ‖u y * φ (y + sign • ζ) / ‖ζ‖ ^ ((n : ℝ) + 2 * s)‖ ≤
        ∫ ζ in (ball (0 : Space n) 1)ᶜ, C_y * φ (y + sign • ζ) :=
      setIntegral_mono_on
        (((hφ_tr y).const_mul C_y).integrableOn.mono'
          (hm_slice y).norm.aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_ball.compl] with ζ hζ
              rw [norm_norm, Real.norm_eq_abs]; exact hkey_bd y ζ (by simpa [mem_ball_zero_iff] using hζ)))
        ((hφ_tr y).const_mul C_y).integrableOn measurableSet_ball.compl
        fun ζ hζ => by rw [Real.norm_eq_abs]; exact hkey_bd y ζ (by simpa [mem_ball_zero_iff] using hζ)
    have h2 : ∫ ζ in (ball (0 : Space n) 1)ᶜ, C_y * φ (y + sign • ζ) ≤ C_y := by
      calc ∫ ζ in (ball (0 : Space n) 1)ᶜ, C_y * φ (y + sign • ζ)
          ≤ ∫ ζ : Space n, C_y * φ (y + sign • ζ) :=
            setIntegral_le_integral ((hφ_tr y).const_mul C_y)
              (Eventually.of_forall fun ζ => mul_nonneg (by
                have := Real.rpow_nonneg (norm_nonneg y) ((n : ℝ) + 2 * s); positivity) (hφ_nn _))
        _ = C_y * ∫ ζ : Space n, φ (y + sign • ζ) := integral_const_mul _ _
        _ = C_y := by rw [hφ_tr_int y, mul_one]
    refine (h1.trans h2).trans_eq ?_
    have hd : 0 < 1 + ‖y‖ ^ ((n : ℝ) + 2 * s) := by
      have := Real.rpow_nonneg (norm_nonneg y) ((n : ℝ) + 2 * s); linarith
    simp only [C_y, Real.norm_eq_abs, abs_div, abs_of_pos hd]
private lemma mollify_testKernel_prod_large {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) {u φ : Space n → ℝ}
    (hu_meas : Measurable u) (hu_wt : L1Wt n s u)
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ volume) (hφ_one : ∫ y, φ y = 1)
    (hφ_sub : tsupport φ ⊆ ball (0 : Space n) 1) :
    Integrable (fun p : Space n × Space n => u p.1 * testKernel s φ p.1 p.2)
      (volume.prod (volume.restrict (ball (0 : Space n) 1)ᶜ)) := by
  haveI : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hrad_far : IntegrableOn (fun ζ : Space n => ‖ζ‖ ^ (-((n : ℝ) + 2 * s))) (ball (0 : Space n) 1)ᶜ := by
    rw [← integrable_indicator_iff measurableSet_ball.compl]
    have h1 := (integrable_fun_norm_addHaar (E := Space n) (μ := volume)
      (f := fun t : ℝ => if 1 ≤ t then t ^ (-((n : ℝ) + 2 * s)) else 0)).mpr ?_
    · refine h1.congr (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ζ ∈ (ball (0 : Space n) 1)ᶜ
      · rw [indicator_of_mem hζ]; dsimp only; rw [if_pos (by simpa [mem_ball_zero_iff] using hζ)]
      · rw [indicator_of_notMem hζ]; dsimp only; rw [if_neg (not_le.mpr (by simpa [mem_ball_zero_iff] using hζ))]
    · rw [hdim, ← Ioo_union_Ici_eq_Ioi one_pos]
      refine IntegrableOn.union
        (integrableOn_zero.congr_fun (fun t ht => by simp [not_le.mpr ht.2]) measurableSet_Ioo) ?_
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      have hi := integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (c := 1) (by linarith) one_pos
      refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [if_pos ht.le, smul_eq_mul, ← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht0]
      congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have ha : Integrable (fun p : Space n × Space n => (2 * (u p.1 * φ p.1)) * ‖p.2‖ ^ (-((n : ℝ) + 2 * s)))
      (volume.prod (volume.restrict (ball (0 : Space n) 1)ᶜ)) := by
    have huφ : Integrable (fun y : Space n => 2 * (u y * φ y)) volume := by
      have hloc := integrableOn_isCompact_of_hasL1Weight hs0 hu_wt (isCompact_closedBall (0 : Space n) 1)
      obtain ⟨M, hM⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
      set M' := max M 1
      have hdom : Integrable ((ball (0 : Space n) 1).indicator (fun y => 2 * M' * |u y|)) volume :=
        IntegrableOn.integrable_indicator ((hloc.mono_set ball_subset_closedBall).abs.const_mul (2 * M')) measurableSet_ball
      refine hdom.mono' (hu_meas.mul hφ_cd.continuous.measurable |>.const_mul 2).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ ball (0 : Space n) 1
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have hφb : |φ y| ≤ M' := by
          by_cases hm : y ∈ tsupport φ
          · exact le_trans (by simpa [Real.norm_eq_abs] using hM y hm) (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hm, abs_zero]; exact le_trans zero_le_one (le_max_right _ _)
        have : 0 ≤ M' := le_trans zero_le_one (le_max_right _ _)
        calc 2 * (|u y| * |φ y|) ≤ 2 * (|u y| * M') := by gcongr
          _ = 2 * M' * |u y| := by ring
      · rw [indicator_of_notMem hy]
        have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hφ_sub hm)
        simp [h0]
    exact huφ.mul_prod hrad_far
  have hb1 := mollify_testKernel_prod_large_shift hs0 hu_meas hu_wt hφ_cd hφ_nn hφ_int hφ_one hφ_sub 1 (Or.inl rfl)
  have hb2 := mollify_testKernel_prod_large_shift hs0 hu_meas hu_wt hφ_cd hφ_nn hφ_int hφ_one hφ_sub (-1) (Or.inr rfl)
  have hcomb := (ha.sub hb1).sub hb2
  refine hcomb.congr ?_
  have hae : ∀ᵐ p : Space n × Space n ∂(volume.prod (volume.restrict (ball (0 : Space n) 1)ᶜ)),
      p.2 ∈ (ball (0 : Space n) 1)ᶜ := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (Space n))), Measure.prod_restrict]
    exact (ae_restrict_mem ((MeasurableSet.univ : MeasurableSet (univ : Set (Space n))).prod
      measurableSet_ball.compl)).mono fun _ h => h.2
  filter_upwards [hae] with ⟨y, ζ⟩ hζ
  have hζ0 : 0 < ‖ζ‖ := lt_of_lt_of_le one_pos (by simpa [mem_ball_zero_iff] using hζ)
  dsimp only [Pi.sub_apply]
  have hinv : ‖ζ‖ ^ (-((n : ℝ) + 2 * s)) = 1 / ‖ζ‖ ^ ((n : ℝ) + 2 * s) := by
    rw [Real.rpow_neg hζ0.le, one_div]
  simp only [testKernel, one_smul, neg_smul, ← sub_eq_add_neg, hinv]
  ring
theorem mollify_testKernel_eq_zero {n : ℕ} (hn : 0 < n) {s δ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) (hδ1 : δ < 1) {u : Space n → ℝ}
    (hu_meas : Measurable u) (hu_wt : L1Wt n s u)
    (hu_weak : ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : Space n) 1 →
      (∫ x, u x * testFractionalLaplacian s φ x) = 0)
    {x : Space n} (hx : ‖x‖ < 1 - δ) :
    Integrable (testKernel s (mollify hδ u) x) volume ∧
      ∫ ζ, testKernel s (mollify hδ u) x ζ = 0 := by
  let φ : Space n → ℝ := fun y => mK n hδ (x - y)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (sBump n hδ).contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport φ :=
    (sBump n hδ).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  have hφ_sub : tsupport φ ⊆ ball (0 : Space n) 1 := by
    intro y hy
    have hpre : y ∈ (Homeomorph.subLeft x) ⁻¹' tsupport (mK n hδ) := by
      rwa [← tsupport_comp_eq_preimage (mK n hδ) (Homeomorph.subLeft x)]
    change x - y ∈ tsupport (mK n hδ) at hpre
    rw [mK, (sBump n hδ).tsupport_normed_eq, mem_closedBall_zero_iff] at hpre
    change ‖x - y‖ ≤ δ at hpre
    rw [mem_ball_zero_iff]
    have htri := norm_add_le x (y - x)
    rw [add_sub_cancel, norm_sub_rev] at htri
    linarith
  have hφ_nn : ∀ y, 0 ≤ φ y := fun y => mollKernel_nonneg hδ (x - y)
  have hφ_int : Integrable φ volume :=
    ((sBump n hδ).integrable_normed.comp_sub_left x)
  have hφ_one : ∫ y, φ y = 1 := by
    change ∫ y, mK n hδ (x - y) = 1
    rw [integral_sub_left_eq_self (mK n hδ) volume x, mollKernel_integral hδ]
  let Ψ : Space n × Space n → ℝ := fun p => u p.1 * testKernel s φ p.1 p.2
  have hΨ_meas : Measurable Ψ := by
    unfold Ψ testKernel
    exact (hu_meas.comp measurable_fst).mul
      ((((measurable_const.mul (hφ_cd.continuous.comp continuous_fst).measurable).sub
        (hφ_cd.continuous.comp (continuous_fst.add continuous_snd)).measurable).sub
        (hφ_cd.continuous.comp (continuous_fst.sub continuous_snd)).measurable).div
        ((continuous_norm.comp continuous_snd).measurable.pow_const _))
  have hΨ_small : Integrable Ψ (volume.prod (volume.restrict (ball (0 : Space n) 1))) :=
    mollify_testKernel_prod_small hn hs0 hs1 hu_meas hu_wt hφ_cd hφ_supp hφ_sub hΨ_meas
  have hΨ_large : Integrable Ψ (volume.prod (volume.restrict (ball (0 : Space n) 1)ᶜ)) :=
    mollify_testKernel_prod_large hn hs0 hu_meas hu_wt hφ_cd hφ_supp hφ_nn hφ_int hφ_one hφ_sub
  have hΨ_int : Integrable Ψ (volume.prod volume) := by
    have huniv : (univ : Set (Space n × Space n)) =
        univ ×ˢ ball (0 : Space n) 1 ∪ univ ×ˢ (ball (0 : Space n) 1)ᶜ := by
      rw [← prod_union, union_compl_self, univ_prod_univ]
    rw [← integrableOn_univ, huniv]
    refine IntegrableOn.union ?_ ?_
    · rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
      exact hΨ_small
    · rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
      exact hΨ_large
  have hmarg : ∀ ζ : Space n, ζ ≠ 0 →
      (∫ y : Space n, Ψ (y, ζ)) = testKernel s (mollify hδ u) x ζ := by
    intro ζ _
    have hconv_int : ∀ z : Space n, Integrable (fun y : Space n => mK n hδ (z - y) * u y) volume := fun z => by
      have h1 := ((sBump n hδ).hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) ((sBump n hδ).continuous_normed (μ := volume))
        (locallyIntegrable_of_hasL1Weight hs0 hu_wt) z
      simpa [ConvolutionExistsAt, mK, ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using
        h1.comp_sub_left z
    have h0 : Integrable (fun y : Space n => 2 * (u y * φ y)) volume :=
      ((hconv_int x).congr (Eventually.of_forall fun y => by simp [φ, mul_comm])).const_mul 2
    have h1 : Integrable (fun y : Space n => u y * φ (y + ζ)) volume :=
      (hconv_int (x - ζ)).congr (Eventually.of_forall fun y => by
        simp only [φ, mul_comm, show x - ζ - y = x - (y + ζ) by abel])
    have h2 : Integrable (fun y : Space n => u y * φ (y - ζ)) volume :=
      (hconv_int (x + ζ)).congr (Eventually.of_forall fun y => by
        simp only [φ, mul_comm, show x + ζ - y = x - (y - ζ) by abel])
    have h01 : Integrable (fun y : Space n => 2 * (u y * φ y) - u y * φ (y + ζ)) volume := h0.sub h1
    have heq_y : (fun y : Space n => Ψ (y, ζ)) =
        fun y => (2 * (u y * φ y) - u y * φ (y + ζ) - u y * φ (y - ζ)) / ‖ζ‖ ^ ((n : ℝ) + 2 * s) := by
      ext y; simp only [Ψ, testKernel]; ring
    rw [heq_y, integral_div, integral_sub h01 h2, integral_sub h0 h1, integral_const_mul]
    have hm0 : ∫ y : Space n, u y * φ y = mollify hδ u x := by
      rw [mollify_eq_swap]; congr 1; ext y; simp [φ, mul_comm]
    have hm1 : ∫ y : Space n, u y * φ (y + ζ) = mollify hδ u (x - ζ) := by
      rw [mollify_eq_swap]; congr 1; ext y; simp only [φ, mul_comm, show x - ζ - y = x - (y + ζ) by abel]
    have hm2 : ∫ y : Space n, u y * φ (y - ζ) = mollify hδ u (x + ζ) := by
      rw [mollify_eq_swap]; congr 1; ext y; simp only [φ, mul_comm, show x + ζ - y = x - (y - ζ) by abel]
    rw [hm0, hm1, hm2]; unfold testKernel; ring
  have hae_marg : (fun ζ : Space n => ∫ y : Space n, Ψ (y, ζ)) =ᵐ[volume]
      testKernel s (mollify hδ u) x := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_singleton_space hn 0)] with ζ hζ
    exact hmarg ζ hζ
  refine ⟨hΨ_int.integral_prod_right.congr hae_marg, ?_⟩
  rw [← integral_congr_ae hae_marg, ← integral_integral_swap (f := fun y ζ => Ψ (y, ζ)) hΨ_int]
  have hy_marg : (fun y : Space n => ∫ ζ : Space n, Ψ (y, ζ)) =
      fun y => u y * testFractionalLaplacian s φ y := by
    ext y; simp only [Ψ, integral_const_mul, testFractionalLaplacian]
  rw [hy_marg]
  exact hu_weak φ hφ_cd hφ_supp hφ_sub
noncomputable def avgPK (n : ℕ) (s r₁ r₂ : ℝ) (x y : Space n) : ℝ :=
  (1 / (r₂ - r₁)) * ∫ r in Ioo r₁ r₂, if r < ‖y‖ then pK n s r x y else 0
noncomputable def avgPR (n : ℕ) (s r₁ r₂ : ℝ) (u : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ y : Space n, avgPK n s r₁ r₂ x y * u y
theorem avgPoissonKernel_bound {n : ℕ} (hn : 0 < n) {s r₀ r₁ r₂ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr₀ : 0 < r₀) (h01 : r₀ < r₁) (h12 : r₁ < r₂) :
    ∃ C > 0, ∀ x y : Space n, ‖x‖ ≤ r₀ →
      0 ≤ avgPK n s r₁ r₂ x y ∧
      avgPK n s r₁ r₂ x y ≤ C / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)) := by
  have hc := cns_pos hn hs0 hs1
  have hr₁ : 0 < r₁ := lt_trans hr₀ h01
  have hr₂ : 0 < r₂ := lt_trans hr₁ h12
  set δ := r₁ - r₀
  have hδ : 0 < δ := sub_pos.mpr h01
  set C_near := (1 / (r₂ - r₁)) * cns n s * r₂ ^ (2 * s) / (δ ^ n * r₁ ^ s) *
    ((2 * r₂) ^ (1 - s) / (1 - s)) * (1 + (2 * r₂) ^ ((n : ℝ) + 2 * s))
  set C_far := cns n s * r₂ ^ (2 * s) * (4 / 3) ^ s * 2 ^ n * (1 + (2 * r₂) ^ (-((n : ℝ) + 2 * s)))
  set C := max C_near C_far + 1
  refine ⟨C, by positivity, fun x y hx => ?_⟩
  have hnn : 0 ≤ avgPK n s r₁ r₂ x y := by
    unfold avgPK
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun r hr => ?_)
    split_ifs with hry
    · unfold pK
      have h1 : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hr.1]
      have h2 : 0 ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y, hr.1]
      positivity
    · exact le_rfl
  refine ⟨hnn, ?_⟩
  by_cases hy1 : ‖y‖ ≤ r₁
  · have h0 : avgPK n s r₁ r₂ x y = 0 := by
      unfold avgPK
      rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => if_neg (not_lt.mpr (le_trans hy1 hr.1.le)),
        mul_zero]
    rw [h0]
    have : 0 ≤ ‖y‖ ^ ((n : ℝ) + 2 * s) := Real.rpow_nonneg (norm_nonneg y) _
    positivity
  push Not at hy1
  by_cases hy2 : ‖y‖ ≤ 2 * r₂
  ·
    set M_x := cns n s * r₂ ^ (2 * s) / (δ ^ n * r₁ ^ s)
    have hM_x : 0 < M_x := by positivity
    have hpt_r : ∀ r ∈ Ioo r₁ r₂,
        (if r < ‖y‖ then pK n s r x y else 0) ≤
          if r < ‖y‖ then M_x * (‖y‖ - r) ^ (-s) else 0 := fun r hr => by
      split_ifs with hry
      · unfold pK
        have hr0 : 0 < r := lt_trans hr₁ hr.1
        have hxy : δ ≤ ‖x - y‖ := by
          have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; simp only [δ]; linarith
        have hdy : r₁ * (‖y‖ - r) ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith
        have hdx : r ^ 2 - ‖x‖ ^ 2 ≤ r₂ ^ 2 := by nlinarith [norm_nonneg x, hr.2]
        have hdy_pos : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith
        rw [Real.div_rpow (by nlinarith [norm_nonneg x, hr.1]) hdy_pos.le]
        have h1 : (r ^ 2 - ‖x‖ ^ 2) ^ s ≤ r₂ ^ (2 * s) := by
          calc (r ^ 2 - ‖x‖ ^ 2) ^ s ≤ (r₂ ^ 2) ^ s :=
                Real.rpow_le_rpow (by nlinarith [norm_nonneg x, hr.1]) hdx hs0.le
            _ = r₂ ^ (2 * s) := by rw [← Real.rpow_natCast r₂ 2, ← Real.rpow_mul hr₂.le]; norm_cast
        have h2 : r₁ ^ s * (‖y‖ - r) ^ s ≤ (‖y‖ ^ 2 - r ^ 2) ^ s := by
          rw [← Real.mul_rpow hr₁.le (sub_pos.mpr hry).le]
          exact Real.rpow_le_rpow (by positivity) hdy hs0.le
        have h3 : δ ^ n ≤ ‖x - y‖ ^ n := pow_le_pow_left₀ hδ.le hxy n
        calc cns n s * ((r ^ 2 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) / ‖x - y‖ ^ n
            ≤ cns n s * (r₂ ^ (2 * s) / (r₁ ^ s * (‖y‖ - r) ^ s)) / δ ^ n := by
              refine div_le_div₀ (by positivity) ?_ (pow_pos hδ n) h3
              exact mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) h1 (by positivity) h2) hc.le
          _ = M_x * (‖y‖ - r) ^ (-s) := by
              simp only [M_x]; rw [Real.rpow_neg (sub_pos.mpr hry).le]; ring
      · exact le_rfl
    have hdom_r : IntegrableOn (fun r : ℝ => if r < ‖y‖ then M_x * (‖y‖ - r) ^ (-s) else 0) (Ioo r₁ r₂) := by
      have hsub_int : IntegrableOn (fun r : ℝ => (‖y‖ - r) ^ (-s)) (Ioo r₁ (min r₂ ‖y‖)) := by
        have h0 : IntegrableOn (fun u : ℝ => u ^ (-s)) (Ioc 0 (‖y‖ - r₁)) :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)).1
        have h0' : IntegrableOn (fun u : ℝ => u ^ (-s)) (Ioo 0 (‖y‖ - r₁)) :=
          h0.mono_set Ioo_subset_Ioc_self
        have htr : IntegrableOn (fun r : ℝ => (‖y‖ - r) ^ (-s)) (Ioo r₁ ‖y‖) := by
          rw [← integrable_indicator_iff measurableSet_Ioo] at h0' ⊢
          refine (h0'.comp_sub_left ‖y‖).congr (Eventually.of_forall fun r => ?_)
          by_cases hr : r ∈ Ioo r₁ ‖y‖
          · have hr' : ‖y‖ - r ∈ Ioo 0 (‖y‖ - r₁) := ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩
            dsimp only; rw [indicator_of_mem hr', indicator_of_mem hr]
          · have hr' : ‖y‖ - r ∉ Ioo 0 (‖y‖ - r₁) := fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩
            dsimp only; rw [indicator_of_notMem hr', indicator_of_notMem hr]
        exact htr.mono_set (Ioo_subset_Ioo_right (min_le_right _ _))
      have hmeas_d : Measurable (fun r : ℝ => if r < ‖y‖ then M_x * (‖y‖ - r) ^ (-s) else 0) :=
        Measurable.ite (isOpen_lt continuous_id continuous_const).measurableSet (by fun_prop) measurable_const
      by_cases hmin : r₂ ≤ ‖y‖
      · rw [min_eq_left hmin] at hsub_int
        exact IntegrableOn.congr_fun (hsub_int.const_mul M_x)
          (fun r hr => (if_pos (lt_of_lt_of_le hr.2 hmin)).symm) measurableSet_Ioo
      · push Not at hmin
        rw [min_eq_right hmin.le] at hsub_int
        have hdecomp : Ioo r₁ r₂ = Ioo r₁ ‖y‖ ∪ Ico ‖y‖ r₂ := (Ioo_union_Ico_eq_Ioo hy1 hmin.le).symm
        rw [hdecomp]
        refine IntegrableOn.union
          (IntegrableOn.congr_fun (hsub_int.const_mul M_x) (fun r hr => (if_pos hr.2).symm) measurableSet_Ioo)
          (IntegrableOn.congr_fun integrableOn_zero (fun r hr => (if_neg (not_lt.mpr hr.1)).symm) measurableSet_Ico)
    have hmeas_l : Measurable (fun r : ℝ => if r < ‖y‖ then pK n s r x y else 0) := by
      have hm : Measurable (fun r : ℝ => pK n s r x y) := by unfold pK; fun_prop
      exact hm.ite (isOpen_lt continuous_id continuous_const).measurableSet measurable_const
    have hint_l : IntegrableOn (fun r : ℝ => if r < ‖y‖ then pK n s r x y else 0) (Ioo r₁ r₂) := by
      refine hdom_r.mono' hmeas_l.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hnn_r : 0 ≤ (if r < ‖y‖ then pK n s r x y else 0) := by
        split_ifs with hry
        · unfold pK
          have : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hr.1]
          have : 0 ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y, hr.1]
          positivity
        · exact le_rfl
      rw [Real.norm_of_nonneg hnn_r]; exact hpt_r r hr
    have hmono := setIntegral_mono_on hint_l hdom_r measurableSet_Ioo hpt_r
    have hdom_eval : ∫ r in Ioo r₁ r₂, (if r < ‖y‖ then M_x * (‖y‖ - r) ^ (-s) else 0) ≤
        M_x * ((2 * r₂) ^ (1 - s) / (1 - s)) := by
      have hle_full : ∫ r in Ioo r₁ r₂, (if r < ‖y‖ then M_x * (‖y‖ - r) ^ (-s) else 0) ≤
          ∫ r in Ioo r₁ ‖y‖, M_x * (‖y‖ - r) ^ (-s) := by
        have h0 : IntegrableOn (fun u : ℝ => u ^ (-s)) (Ioo 0 (‖y‖ - r₁)) :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)).1.mono_set Ioo_subset_Ioc_self
        have htr : IntegrableOn (fun r : ℝ => M_x * (‖y‖ - r) ^ (-s)) (Ioo r₁ ‖y‖) := by
          have h1 : IntegrableOn (fun r : ℝ => (‖y‖ - r) ^ (-s)) (Ioo r₁ ‖y‖) := by
            rw [← integrable_indicator_iff measurableSet_Ioo] at h0 ⊢
            refine (h0.comp_sub_left ‖y‖).congr (Eventually.of_forall fun r => ?_)
            by_cases hr : r ∈ Ioo r₁ ‖y‖
            · dsimp only
              rw [indicator_of_mem (show ‖y‖ - r ∈ Ioo 0 (‖y‖ - r₁) from ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩),
                indicator_of_mem hr]
            · dsimp only; rw [indicator_of_notMem (fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩), indicator_of_notMem hr]
          exact h1.const_mul M_x
        by_cases hmin : r₂ ≤ ‖y‖
        · rw [setIntegral_congr_fun measurableSet_Ioo (fun r hr => if_pos (lt_of_lt_of_le hr.2 hmin))]
          exact setIntegral_mono_set htr
            ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
              mul_nonneg hM_x.le (Real.rpow_nonneg (sub_pos.mpr hr.2).le _))
            (Ioo_subset_Ioo_right hmin).eventuallyLE
        · push Not at hmin
          have hdecomp : Ioo r₁ r₂ = Ioo r₁ ‖y‖ ∪ Ico ‖y‖ r₂ := (Ioo_union_Ico_eq_Ioo hy1 hmin.le).symm
          have hzero2 : ∫ r in Ico ‖y‖ r₂, (if r < ‖y‖ then M_x * (‖y‖ - r) ^ (-s) else 0) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun r hr => if_neg (not_lt.mpr hr.1)
          rw [hdecomp, setIntegral_union
            (show Disjoint (Ioo r₁ ‖y‖) (Ico ‖y‖ r₂) from Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1.2 h2.1)
            measurableSet_Ico
            (IntegrableOn.congr_fun htr (fun r hr => (if_pos hr.2).symm) measurableSet_Ioo)
            (IntegrableOn.congr_fun integrableOn_zero (fun r hr => (if_neg (not_lt.mpr hr.1)).symm) measurableSet_Ico),
            hzero2, add_zero, setIntegral_congr_fun measurableSet_Ioo (fun r hr => if_pos hr.2)]
      have heval : ∫ r in Ioo r₁ ‖y‖, M_x * (‖y‖ - r) ^ (-s) = M_x * ((‖y‖ - r₁) ^ (1 - s) / (1 - s)) := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hy1.le,
          intervalIntegral.integral_comp_sub_left (fun u => u ^ (-s)) ‖y‖, sub_self,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -s)),
          Real.zero_rpow (by linarith : -s + 1 ≠ 0), sub_zero]
        congr 2 <;> ring
      refine hle_full.trans (heval.le.trans ?_)
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by linarith)) hM_x.le
      exact Real.rpow_le_rpow (sub_pos.mpr hy1).le (by linarith) (by linarith)
    unfold avgPK
    have hbd1 : (1 / (r₂ - r₁)) * ∫ r in Ioo r₁ r₂, (if r < ‖y‖ then pK n s r x y else 0) ≤
        (1 / (r₂ - r₁)) * (M_x * ((2 * r₂) ^ (1 - s) / (1 - s))) :=
      mul_le_mul_of_nonneg_left (hmono.trans hdom_eval) (by positivity)
    refine hbd1.trans ?_
    have hden_le : 1 + ‖y‖ ^ ((n : ℝ) + 2 * s) ≤ 1 + (2 * r₂) ^ ((n : ℝ) + 2 * s) := by gcongr
    rw [le_div_iff₀ (by have := Real.rpow_nonneg (norm_nonneg y) ((n : ℝ) + 2 * s); linarith)]
    calc (1 / (r₂ - r₁)) * (M_x * ((2 * r₂) ^ (1 - s) / (1 - s))) * (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))
        ≤ (1 / (r₂ - r₁)) * (M_x * ((2 * r₂) ^ (1 - s) / (1 - s))) * (1 + (2 * r₂) ^ ((n : ℝ) + 2 * s)) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = C_near := by simp only [C_near, M_x]; ring
      _ ≤ C := by simp only [C]; linarith [le_max_left C_near C_far]
  ·
    push Not at hy2
    have hy0 : 0 < ‖y‖ := lt_trans (by positivity) hy2
    set M_y := C_far / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))
    have hpt_far : ∀ r ∈ Ioo r₁ r₂, (if r < ‖y‖ then pK n s r x y else 0) ≤ M_y := fun r hr => by
      rw [if_pos (lt_trans hr.2 (by linarith))]
      unfold pK
      have hr0 : 0 < r := lt_trans hr₁ hr.1
      have hry2 : 2 * r < ‖y‖ := by linarith [hr.2]
      have hdx : r ^ 2 - ‖x‖ ^ 2 ≤ r₂ ^ 2 := by nlinarith [norm_nonneg x, hr.2]
      have hdy : (3 / 4 : ℝ) * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith
      have hdy_pos : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith
      have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
      rw [Real.div_rpow (by nlinarith [norm_nonneg x, hr.1]) hdy_pos.le]
      have h1 : (r ^ 2 - ‖x‖ ^ 2) ^ s ≤ r₂ ^ (2 * s) := by
        calc (r ^ 2 - ‖x‖ ^ 2) ^ s ≤ (r₂ ^ 2) ^ s :=
              Real.rpow_le_rpow (by nlinarith [norm_nonneg x, hr.1]) hdx hs0.le
          _ = r₂ ^ (2 * s) := by rw [← Real.rpow_natCast r₂ 2, ← Real.rpow_mul hr₂.le]; norm_cast
      have h2 : (3 / 4 : ℝ) ^ s * ‖y‖ ^ (2 * s) ≤ (‖y‖ ^ 2 - r ^ 2) ^ s := by
        have h2a : (3 / 4 : ℝ) ^ s * (‖y‖ ^ 2) ^ s = ((3 / 4 : ℝ) * ‖y‖ ^ 2) ^ s :=
          (Real.mul_rpow (by positivity) (sq_nonneg _)).symm
        rw [show (‖y‖ ^ 2) ^ s = ‖y‖ ^ (2 * s) by
          rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy0.le]; norm_cast] at h2a
        rw [h2a]; exact Real.rpow_le_rpow (by positivity) hdy hs0.le
      have h3 : (‖y‖ / 2) ^ n ≤ ‖x - y‖ ^ n := pow_le_pow_left₀ (by positivity) hxy n
      have h1y : (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)) / ‖y‖ ^ ((n : ℝ) + 2 * s) ≤
          1 + (2 * r₂) ^ (-((n : ℝ) + 2 * s)) := by
        rw [add_div, div_self (Real.rpow_pos_of_pos hy0 _).ne', one_div, Real.rpow_neg (by positivity)]
        have hpow : (2 * r₂) ^ ((n : ℝ) + 2 * s) ≤ ‖y‖ ^ ((n : ℝ) + 2 * s) :=
          Real.rpow_le_rpow (by positivity) hy2.le (by positivity)
        have hinv : (‖y‖ ^ ((n : ℝ) + 2 * s))⁻¹ ≤ ((2 * r₂) ^ ((n : ℝ) + 2 * s))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow
        linarith
      calc cns n s * ((r ^ 2 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) / ‖x - y‖ ^ n
          ≤ cns n s * (r₂ ^ (2 * s) / ((3 / 4 : ℝ) ^ s * ‖y‖ ^ (2 * s))) / (‖y‖ / 2) ^ n := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) h3
            exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h1 (by positivity) h2) hc.le
        _ = cns n s * r₂ ^ (2 * s) * (4 / 3 : ℝ) ^ s * 2 ^ n / ‖y‖ ^ ((n : ℝ) + 2 * s) := by
            rw [Real.rpow_add hy0, Real.rpow_natCast, div_pow,
              show (4 / 3 : ℝ) ^ s = ((3 / 4 : ℝ) ^ s)⁻¹ by rw [← Real.inv_rpow (by positivity)]; norm_num]
            field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 3 / 4) s).ne',
              (Real.rpow_pos_of_pos hy0 (2 * s)).ne', (pow_pos hy0 n).ne']
        _ ≤ C_far / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)) := by
            simp only [C_far]
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hy0 _) (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left h1y
              (by positivity : 0 ≤ cns n s * r₂ ^ (2 * s) * (4 / 3 : ℝ) ^ s * 2 ^ n)
            rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos hy0 _)] at hmul
            linarith
    have hmeas_l : Measurable (fun r : ℝ => if r < ‖y‖ then pK n s r x y else 0) := by
      have hm : Measurable (fun r : ℝ => pK n s r x y) := by unfold pK; fun_prop
      exact hm.ite (isOpen_lt continuous_id continuous_const).measurableSet measurable_const
    have hint_l : IntegrableOn (fun r : ℝ => if r < ‖y‖ then pK n s r x y else 0) (Ioo r₁ r₂) := by
      refine (integrableOn_const (C := M_y) (hs := measure_Ioo_lt_top.ne)).mono' hmeas_l.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hnn_r : 0 ≤ (if r < ‖y‖ then pK n s r x y else 0) := by
        split_ifs with hry
        · unfold pK
          have : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hr.1]
          have : 0 ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y, hr.1]
          positivity
        · exact le_rfl
      rw [Real.norm_of_nonneg hnn_r]; exact hpt_far r hr
    have hmono := setIntegral_mono_on hint_l (integrableOn_const (C := M_y) (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo hpt_far
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr h12).le] at hmono
    unfold avgPK
    calc (1 / (r₂ - r₁)) * ∫ r in Ioo r₁ r₂, (if r < ‖y‖ then pK n s r x y else 0)
        ≤ (1 / (r₂ - r₁)) * ((r₂ - r₁) * M_y) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = M_y := by field_simp [(sub_pos.mpr h12).ne']
      _ ≤ C / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          simp only [C]; linarith [le_max_right C_near C_far]
lemma continuous_avgPoissonRep_eq {n : ℕ} (hn : 0 < n) {s r₁ r₂ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr₁ : 0 < r₁) (h12 : r₁ < r₂) {w : Space n → ℝ}
    (hw_cont : Continuous w) (hw_wt : L1Wt n s w)
    (hw_rep : ∀ r ∈ Ioo r₁ r₂, ∀ x : Space n, ‖x‖ < r →
      w x = ∫ y in {y : Space n | r < ‖y‖}, pK n s r x y * w y)
    {x : Space n} (hx : ‖x‖ < r₁) :
    w x = avgPR n s r₁ r₂ w x := by
  set r₀ := max ‖x‖ (r₁ / 2)
  have hr₀ : 0 < r₀ := lt_of_lt_of_le (half_pos hr₁) (le_max_right _ _)
  have h01 : r₀ < r₁ := max_lt hx (half_lt_self hr₁)
  have hxr₀ : ‖x‖ ≤ r₀ := le_max_left _ _
  obtain ⟨C, hC, hbd⟩ := avgPoissonKernel_bound hn hs0 hs1 hr₀ h01 h12
  let Φ : ℝ × Space n → ℝ := fun p => (if p.1 < ‖p.2‖ then pK n s p.1 x p.2 else 0) * w p.2
  have hΦ_meas : Measurable Φ := by
    have hm1 : Measurable (fun p : ℝ × Space n => pK n s p.1 x p.2) := by
      unfold pK; fun_prop
    have hset : MeasurableSet {p : ℝ × Space n | p.1 < ‖p.2‖} :=
      (isOpen_lt continuous_fst (continuous_norm.comp continuous_snd)).measurableSet
    exact (hm1.ite hset measurable_const).mul (hw_cont.measurable.comp measurable_snd)
  have hΦ_int : Integrable Φ ((volume.restrict (Ioo r₁ r₂)).prod volume) := by
    rw [integrable_prod_iff' hΦ_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · have hmeas_r : Measurable (fun r : ℝ => if r < ‖y‖ then pK n s r x y else 0) := by
        have : Measurable (fun r : ℝ => pK n s r x y) := by unfold pK; fun_prop
        exact this.ite (isOpen_lt continuous_id continuous_const).measurableSet measurable_const
      have hker_int : IntegrableOn (fun r : ℝ => if r < ‖y‖ then pK n s r x y else 0) (Ioo r₁ r₂) := by
        by_cases hy1 : ‖y‖ ≤ r₁
        · exact integrableOn_zero.congr_fun (fun r hr => (if_neg (not_lt.mpr (le_trans hy1 hr.1.le))).symm) measurableSet_Ioo
        push Not at hy1
        set δ := r₁ - r₀
        have hδ : 0 < δ := sub_pos.mpr h01
        set M := cns n s * r₂ ^ (2 * s) / (δ ^ n * r₁ ^ s)
        have hsub : IntegrableOn (fun r : ℝ => if r < ‖y‖ then M * (‖y‖ - r) ^ (-s) else 0) (Ioo r₁ r₂) := by
          have h0 : IntegrableOn (fun u : ℝ => u ^ (-s)) (Ioo 0 (‖y‖ - r₁)) :=
            (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)).1.mono_set Ioo_subset_Ioc_self
          have htr : IntegrableOn (fun r : ℝ => (‖y‖ - r) ^ (-s)) (Ioo r₁ ‖y‖) := by
            rw [← integrable_indicator_iff measurableSet_Ioo] at h0 ⊢
            refine (h0.comp_sub_left ‖y‖).congr (Eventually.of_forall fun r => ?_)
            by_cases hr : r ∈ Ioo r₁ ‖y‖
            · dsimp only
              rw [indicator_of_mem (show ‖y‖ - r ∈ Ioo 0 (‖y‖ - r₁) from ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩),
                indicator_of_mem hr]
            · dsimp only; rw [indicator_of_notMem (fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩), indicator_of_notMem hr]
          by_cases hmin : r₂ ≤ ‖y‖
          · exact IntegrableOn.congr_fun ((htr.mono_set (Ioo_subset_Ioo_right hmin)).const_mul M)
              (fun r hr => (if_pos (lt_of_lt_of_le hr.2 hmin)).symm) measurableSet_Ioo
          · push Not at hmin
            rw [← Ioo_union_Ico_eq_Ioo hy1 hmin.le]
            exact (IntegrableOn.congr_fun (htr.const_mul M) (fun r hr => (if_pos hr.2).symm) measurableSet_Ioo).union
              (IntegrableOn.congr_fun integrableOn_zero (fun r hr => (if_neg (not_lt.mpr hr.1)).symm) measurableSet_Ico)
        refine hsub.mono' hmeas_r.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        split_ifs with hry
        · unfold pK
          have hc := cns_pos hn hs0 hs1
          have hr₂ : 0 < r₂ := lt_trans hr₁ h12
          have hr0 : 0 < r := lt_trans hr₁ hr.1
          have hdx_nn : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hr.1]
          have hdy_pos : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [hr0, hry]
          rw [Real.norm_of_nonneg (by positivity), Real.div_rpow hdx_nn hdy_pos.le]
          have h1 : (r ^ 2 - ‖x‖ ^ 2) ^ s ≤ r₂ ^ (2 * s) := by
            calc (r ^ 2 - ‖x‖ ^ 2) ^ s ≤ (r₂ ^ 2) ^ s :=
                  Real.rpow_le_rpow hdx_nn (by nlinarith [norm_nonneg x, hr.2]) hs0.le
              _ = r₂ ^ (2 * s) := by rw [← Real.rpow_natCast r₂ 2, ← Real.rpow_mul hr₂.le]; norm_cast
          have h2 : r₁ ^ s * (‖y‖ - r) ^ s ≤ (‖y‖ ^ 2 - r ^ 2) ^ s := by
            rw [← Real.mul_rpow hr₁.le (sub_pos.mpr hry).le]
            exact Real.rpow_le_rpow (by positivity) (by nlinarith [hr.1, hry, hr₁]) hs0.le
          have hxy : δ ≤ ‖x - y‖ := by
            have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; simp only [δ]; linarith
          calc cns n s * ((r ^ 2 - ‖x‖ ^ 2) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) / ‖x - y‖ ^ n
              ≤ cns n s * (r₂ ^ (2 * s) / (r₁ ^ s * (‖y‖ - r) ^ s)) / δ ^ n := by
                refine div_le_div₀ (by positivity) ?_ (pow_pos hδ n) (pow_le_pow_left₀ hδ.le hxy n)
                exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h1 (by positivity) h2) hc.le
            _ = M * (‖y‖ - r) ^ (-s) := by
                simp only [M]; rw [Real.rpow_neg (sub_pos.mpr hry).le]; ring
        · simp
      exact hker_int.mul_const (w y)
    · have hdom : Integrable (fun y : Space n => ((r₂ - r₁) * C) * ‖w y / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))‖) volume :=
        hw_wt.norm.const_mul _
      refine hdom.mono' hΦ_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      have hnn : 0 ≤ ∫ r in Ioo r₁ r₂, ‖Φ (r, y)‖ := setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hnorm_eq : ∫ r in Ioo r₁ r₂, ‖Φ (r, y)‖ = (r₂ - r₁) * (avgPK n s r₁ r₂ x y * |w y|) := by
        have h1 : ∀ r ∈ Ioo r₁ r₂, ‖Φ (r, y)‖ = (if r < ‖y‖ then pK n s r x y else 0) * |w y| := fun r hr => by
          simp only [Φ, Real.norm_eq_abs, abs_mul]
          congr 1; apply abs_of_nonneg
          split_ifs with hry
          · unfold pK
            have := cns_pos hn hs0 hs1
            have : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, hr.1]
            have : 0 ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y, hr.1]
            positivity
          · exact le_rfl
        rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_mul_const]
        unfold avgPK; field_simp [(sub_pos.mpr h12).ne']
      rw [hnorm_eq]
      have hd : 0 < 1 + ‖y‖ ^ ((n : ℝ) + 2 * s) := by
        have := Real.rpow_nonneg (norm_nonneg y) ((n : ℝ) + 2 * s); linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hd]
      have hle := (hbd x y hxr₀).2
      calc (r₂ - r₁) * (avgPK n s r₁ r₂ x y * |w y|)
          ≤ (r₂ - r₁) * ((C / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) * |w y|) := by gcongr
        _ = (r₂ - r₁) * C * (|w y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) := by ring
  have havg : w x = (1 / (r₂ - r₁)) * ∫ r in Ioo r₁ r₂, w x := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr h12).le]
    field_simp [(sub_pos.mpr h12).ne']
  rw [havg]
  have hcongr : ∫ r in Ioo r₁ r₂, w x = ∫ r in Ioo r₁ r₂, ∫ y : Space n, Φ (r, y) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [hw_rep r hr x (lt_trans hx hr.1),
      ← integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
    congr 1; ext y
    by_cases hy : r < ‖y‖
    · rw [indicator_of_mem (show y ∈ {y : Space n | r < ‖y‖} from hy)]; simp [Φ, if_pos hy]
    · rw [indicator_of_notMem (show y ∉ {y : Space n | r < ‖y‖} from hy)]; simp [Φ, if_neg hy]
  rw [hcongr, integral_integral_swap (f := fun r y => Φ (r, y)) hΦ_int, ← integral_const_mul]
  unfold avgPR avgPK
  congr 1; ext y
  simp only [Φ, integral_mul_const]; ring
theorem ae_eq_avgPoissonRep_on_ball {n : ℕ} (hn : 0 < n) {s r₀ r₁ r₂ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr₀ : 0 < r₀) (h01 : r₀ < r₁) (h12 : r₁ < r₂) (hr₂ : r₂ < 1)
    {u : Space n → ℝ} (hu_wt : L1Wt n s u)
    (hu_weak : ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : Space n) 1 →
      (∫ x, u x * testFractionalLaplacian s φ x) = 0) :
    ContinuousOn (avgPR n s r₁ r₂ u) (closedBall (0 : Space n) r₀) ∧
      u =ᵐ[volume.restrict (ball (0 : Space n) r₀)] avgPR n s r₁ r₂ u := by
  have hu_aem : AEStronglyMeasurable u volume := hasL1Weight_aestronglyMeasurable hu_wt
  let u_m : Space n → ℝ := hu_aem.mk u
  have hum_meas : Measurable u_m := hu_aem.stronglyMeasurable_mk.measurable
  have hu_eq_m : u =ᵐ[volume] u_m := hu_aem.ae_eq_mk
  have hum_wt : L1Wt n s u_m :=
    hu_wt.congr (hu_eq_m.mono fun y hy => by dsimp only; rw [hy])
  have hum_weak : ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : Space n) 1 →
      (∫ x, u_m x * testFractionalLaplacian s φ x) = 0 := fun φ h1 h2 h3 => by
    rw [← hu_weak φ h1 h2 h3]
    exact integral_congr_ae (hu_eq_m.mono fun y hy => by dsimp only; rw [hy])
  have hrep_eq : avgPR n s r₁ r₂ u = avgPR n s r₁ r₂ u_m := by
    ext x; unfold avgPR
    exact integral_congr_ae (hu_eq_m.mono fun y hy => by dsimp only; rw [hy])
  rw [hrep_eq]
  obtain ⟨C, hC, hbd⟩ := avgPoissonKernel_bound hn hs0 hs1 hr₀ h01 h12
  have hker_meas : ∀ x : Space n, Measurable (fun y : Space n => avgPK n s r₁ r₂ x y) := by
    intro x
    unfold avgPK
    have hm : Measurable (fun p : ℝ × Space n => if p.1 < ‖p.2‖ then pK n s p.1 x p.2 else 0) := by
      have h1 : Measurable (fun p : ℝ × Space n => pK n s p.1 x p.2) := by
        unfold pK; fun_prop
      exact h1.ite (isOpen_lt continuous_fst (continuous_norm.comp continuous_snd)).measurableSet measurable_const
    exact measurable_const.mul hm.stronglyMeasurable.integral_prod_left'.measurable
  have hrep_int : ∀ x : Space n, ‖x‖ ≤ r₀ → ∀ w : Space n → ℝ, Measurable w → L1Wt n s w →
      Integrable (fun y : Space n => avgPK n s r₁ r₂ x y * w y) volume := by
    intro x hx w hw_m hw_wt
    refine (hw_wt.norm.const_mul C).mono' ((hker_meas x).mul hw_m).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have hd : 0 < 1 + ‖y‖ ^ ((n : ℝ) + 2 * s) := by
      have := Real.rpow_nonneg (norm_nonneg y) ((n : ℝ) + 2 * s); linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbd x y hx).1, Real.norm_eq_abs, abs_div, abs_of_pos hd]
    calc avgPK n s r₁ r₂ x y * |w y|
        ≤ (C / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) * |w y| := mul_le_mul_of_nonneg_right (hbd x y hx).2 (abs_nonneg _)
      _ = C * (|w y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) := by ring
  let δ : ℕ → ℝ := fun k => (1 - r₂) / ((k : ℝ) + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k => by simp only [δ]; positivity
  have hδ_lt : ∀ k, δ k < 1 - r₂ := fun k => by
    simp only [δ]; rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hδ_lt1 : ∀ k, δ k < 1 := fun k => by linarith [hδ_lt k, lt_trans (lt_trans hr₀ h01) h12]
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa [δ, div_eq_mul_inv] using h1.const_mul (1 - r₂)
  have hmoll_rep : ∀ k : ℕ, ∀ x : Space n, ‖x‖ < r₁ →
      mollify (hδ_pos k) u_m x = avgPR n s r₁ r₂ (mollify (hδ_pos k) u_m) x := by
    intro k x hx
    have hcd := contDiff_mollify hs0 (hδ_pos k) hum_wt
    have hwt := hasL1Weight_mollify hn hs0 (hδ_pos k) (hδ_lt1 k).le hum_meas hum_wt
    refine continuous_avgPoissonRep_eq hn hs0 hs1 (lt_trans hr₀ h01) h12 hcd.continuous hwt ?_ hx
    intro r hr z hz
    have hr_pos : 0 < r := lt_trans (lt_trans hr₀ h01) hr.1
    refine smooth_poisson_representation hn hs0 hs1 hr_pos hcd.continuous hwt (fun w hw => ?_) z hz
    have hw_lt : ‖w‖ < 1 - δ k := by linarith [hr.2, hδ_lt k]
    exact mollify_testKernel_eq_zero hn hs0 hs1 (hδ_pos k) (hδ_lt1 k) hum_meas hum_wt hum_weak hw_lt
  have hunif : TendstoUniformlyOn (fun k => mollify (hδ_pos k) u_m) (avgPR n s r₁ r₂ u_m)
      atTop (closedBall (0 : Space n) r₀) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hL1⟩ := tendsto_hasL1Weight_mollify hn hs0 hum_meas hum_wt (ε / (2 * C)) (by positivity)
    filter_upwards [hδ_lim.eventually (Iio_mem_nhds hδ₀)] with k hk x hx
    rw [mem_closedBall_zero_iff] at hx
    have hx_r₁ : ‖x‖ < r₁ := lt_of_le_of_lt hx h01
    rw [dist_comm, Real.dist_eq, hmoll_rep k x hx_r₁]
    unfold avgPR
    have hcd := contDiff_mollify hs0 (hδ_pos k) hum_wt
    have hwt := hasL1Weight_mollify hn hs0 (hδ_pos k) (hδ_lt1 k).le hum_meas hum_wt
    rw [← integral_sub (hrep_int x hx _ hcd.continuous.measurable hwt) (hrep_int x hx _ hum_meas hum_wt)]
    have hdiff_le : |∫ y : Space n, (avgPK n s r₁ r₂ x y * mollify (hδ_pos k) u_m y -
          avgPK n s r₁ r₂ x y * u_m y)| ≤
        C * ∫ y : Space n, |mollify (hδ_pos k) u_m y - u_m y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)) := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hi_rhs : Integrable (fun y : Space n =>
          C * (|mollify (hδ_pos k) u_m y - u_m y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)))) volume := by
        refine ((hwt.sub hum_wt).abs.const_mul C).congr (Eventually.of_forall fun y => ?_)
        have hd : 0 < 1 + ‖y‖ ^ ((n : ℝ) + 2 * s) := by
          have := Real.rpow_nonneg (norm_nonneg y) ((n : ℝ) + 2 * s); linarith
        dsimp only [Pi.sub_apply]
        rw [← sub_div, abs_div, abs_of_pos hd]
      refine integral_mono
        ((hrep_int x hx _ hcd.continuous.measurable hwt).sub (hrep_int x hx _ hum_meas hum_wt)).norm
        hi_rhs fun y => ?_
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbd x y hx).1]
      calc avgPK n s r₁ r₂ x y * |mollify (hδ_pos k) u_m y - u_m y|
          ≤ (C / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) * |mollify (hδ_pos k) u_m y - u_m y| :=
            mul_le_mul_of_nonneg_right (hbd x y hx).2 (abs_nonneg _)
        _ = C * (|mollify (hδ_pos k) u_m y - u_m y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) := by ring
    have h1 := hL1 (δ k) (hδ_pos k) hk
    calc |∫ y : Space n, (avgPK n s r₁ r₂ x y * mollify (hδ_pos k) u_m y -
            avgPK n s r₁ r₂ x y * u_m y)|
        ≤ C * ∫ y : Space n, |mollify (hδ_pos k) u_m y - u_m y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)) := hdiff_le
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = ε / 2 := by field_simp [hC.ne']
      _ < ε := half_lt_self hε
  have hcont_v : ContinuousOn (avgPR n s r₁ r₂ u_m) (closedBall (0 : Space n) r₀) :=
    hunif.continuousOn (Eventually.of_forall fun k =>
      (contDiff_mollify hs0 (hδ_pos k) hum_wt).continuous.continuousOn).frequently
  refine ⟨hcont_v, ?_⟩
  have hint_u0 : IntegrableOn u_m (ball (0 : Space n) r₀) :=
    (integrableOn_isCompact_of_hasL1Weight hs0 hum_wt (isCompact_closedBall (0 : Space n) r₀)).mono_set
      ball_subset_closedBall
  have hint_v0 : IntegrableOn (avgPR n s r₁ r₂ u_m) (ball (0 : Space n) r₀) :=
    (hcont_v.integrableOn_compact (isCompact_closedBall (0 : Space n) r₀)).mono_set ball_subset_closedBall
  have hint_diff : IntegrableOn (fun x : Space n => |u_m x - avgPR n s r₁ r₂ u_m x|)
      (ball (0 : Space n) r₀) := (hint_u0.sub hint_v0).abs
  have hzero_int : ∫ x in ball (0 : Space n) r₀, |u_m x - avgPR n s r₁ r₂ u_m x| = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    set V := (volume : Measure (Space n)).real (ball (0 : Space n) r₀)
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    obtain ⟨δ₀, hδ₀, hL1⟩ := tendsto_hasL1Weight_mollify hn hs0 hum_meas hum_wt
      (ε / (2 * (1 + r₀ ^ ((n : ℝ) + 2 * s)))) (by positivity)
    have hev1 : ∀ᶠ k in atTop, δ k < δ₀ := hδ_lim.eventually (Iio_mem_nhds hδ₀)
    have hev2 : ∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : Space n) r₀,
        dist (avgPR n s r₁ r₂ u_m x) (mollify (hδ_pos k) u_m x) < ε / (2 * (V + 1)) :=
      (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (2 * (V + 1))) (by positivity)
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have hcd := contDiff_mollify hs0 (hδ_pos k) hum_wt
    have hint_mk : IntegrableOn (mollify (hδ_pos k) u_m) (ball (0 : Space n) r₀) :=
      (hcd.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space n) r₀)).mono_set
        ball_subset_closedBall
    have htri : ∀ x ∈ ball (0 : Space n) r₀, |u_m x - avgPR n s r₁ r₂ u_m x| ≤
        |u_m x - mollify (hδ_pos k) u_m x| + |mollify (hδ_pos k) u_m x - avgPR n s r₁ r₂ u_m x| :=
      fun x _ => by
        calc |u_m x - avgPR n s r₁ r₂ u_m x|
            = |(u_m x - mollify (hδ_pos k) u_m x) + (mollify (hδ_pos k) u_m x - avgPR n s r₁ r₂ u_m x)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
    have hi1 : IntegrableOn (fun x : Space n => |u_m x - mollify (hδ_pos k) u_m x|) (ball (0 : Space n) r₀) :=
      (hint_u0.sub hint_mk).abs
    have hi2 : IntegrableOn (fun x : Space n => |mollify (hδ_pos k) u_m x - avgPR n s r₁ r₂ u_m x|)
        (ball (0 : Space n) r₀) := (hint_mk.sub hint_v0).abs
    have hi12 : IntegrableOn (fun x : Space n =>
        |u_m x - mollify (hδ_pos k) u_m x| + |mollify (hδ_pos k) u_m x - avgPR n s r₁ r₂ u_m x|)
        (ball (0 : Space n) r₀) := hi1.add hi2
    have hmono := setIntegral_mono_on hint_diff hi12 measurableSet_ball htri
    rw [integral_add hi1 hi2] at hmono
    have hpart1 : ∫ x in ball (0 : Space n) r₀, |u_m x - mollify (hδ_pos k) u_m x| ≤ ε / 2 := by
      have hwt_mk := hasL1Weight_mollify hn hs0 (hδ_pos k) (hδ_lt1 k).le hum_meas hum_wt
      have hdom_all : Integrable (fun y : Space n => (1 + r₀ ^ ((n : ℝ) + 2 * s)) *
          (|mollify (hδ_pos k) u_m y - u_m y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)))) volume := by
        refine ((hwt_mk.sub hum_wt).abs.const_mul (1 + r₀ ^ ((n : ℝ) + 2 * s))).congr (Eventually.of_forall fun y => ?_)
        have hd : 0 < 1 + ‖y‖ ^ ((n : ℝ) + 2 * s) := by
          have := Real.rpow_nonneg (norm_nonneg y) ((n : ℝ) + 2 * s); linarith
        dsimp only [Pi.sub_apply]
        rw [← sub_div, abs_div, abs_of_pos hd]
      have h1 : ∫ x in ball (0 : Space n) r₀, |u_m x - mollify (hδ_pos k) u_m x| ≤
          ∫ x in ball (0 : Space n) r₀, (1 + r₀ ^ ((n : ℝ) + 2 * s)) *
            (|mollify (hδ_pos k) u_m x - u_m x| / (1 + ‖x‖ ^ ((n : ℝ) + 2 * s))) := by
        refine setIntegral_mono_on (hint_u0.sub hint_mk).abs hdom_all.integrableOn measurableSet_ball fun x hx => ?_
        rw [mem_ball_zero_iff] at hx
        have hd : 0 < 1 + ‖x‖ ^ ((n : ℝ) + 2 * s) := by
          have := Real.rpow_nonneg (norm_nonneg x) ((n : ℝ) + 2 * s); linarith
        have hdle : 1 + ‖x‖ ^ ((n : ℝ) + 2 * s) ≤ 1 + r₀ ^ ((n : ℝ) + 2 * s) := by gcongr
        rw [abs_sub_comm]
        calc |mollify (hδ_pos k) u_m x - u_m x|
            = (1 + ‖x‖ ^ ((n : ℝ) + 2 * s)) * (|mollify (hδ_pos k) u_m x - u_m x| / (1 + ‖x‖ ^ ((n : ℝ) + 2 * s))) := by
              field_simp [hd.ne']
          _ ≤ (1 + r₀ ^ ((n : ℝ) + 2 * s)) * (|mollify (hδ_pos k) u_m x - u_m x| / (1 + ‖x‖ ^ ((n : ℝ) + 2 * s))) :=
              mul_le_mul_of_nonneg_right hdle (by positivity)
      have h2 := setIntegral_le_integral (s := ball (0 : Space n) r₀) hdom_all (Eventually.of_forall fun y => by
        have := Real.rpow_nonneg (norm_nonneg y) ((n : ℝ) + 2 * s); positivity)
      conv_rhs at h2 => rw [integral_const_mul]
      have h3 := hL1 (δ k) (hδ_pos k) hk1
      calc ∫ x in ball (0 : Space n) r₀, |u_m x - mollify (hδ_pos k) u_m x|
          ≤ (1 + r₀ ^ ((n : ℝ) + 2 * s)) *
              ∫ y : Space n, |mollify (hδ_pos k) u_m y - u_m y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s)) := h1.trans h2
        _ ≤ (1 + r₀ ^ ((n : ℝ) + 2 * s)) * (ε / (2 * (1 + r₀ ^ ((n : ℝ) + 2 * s)))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : 1 + r₀ ^ ((n : ℝ) + 2 * s) ≠ 0)]
    have hpart2 : ∫ x in ball (0 : Space n) r₀, |mollify (hδ_pos k) u_m x - avgPR n s r₁ r₂ u_m x| ≤ ε / 2 := by
      have hle := setIntegral_mono_on (hint_mk.sub hint_v0).abs
        (integrableOn_const (C := ε / (2 * (V + 1))) (hs := measure_ball_lt_top.ne))
        measurableSet_ball fun x hx => by
          have := hk2 x (ball_subset_closedBall hx)
          rw [dist_comm, Real.dist_eq] at this; exact this.le
      rw [setIntegral_const, smul_eq_mul] at hle
      refine hle.trans ?_
      calc V * (ε / (2 * (V + 1))) ≤ (V + 1) * (ε / (2 * (V + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [(by linarith : V + 1 ≠ 0)]
    linarith
  have hum_ae : u_m =ᵐ[volume.restrict (ball (0 : Space n) r₀)] avgPR n s r₁ r₂ u_m := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => abs_nonneg _) hint_diff).mp hzero_int
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  exact Filter.EventuallyEq.trans (ae_restrict_of_ae hu_eq_m) hum_ae
end Mod4

section Mod5
open Set Filter MeasureTheory Metric Topology ContinuousLinearMap
open scoped Topology ContDiff ENNReal RealInnerProductSpace
lemma ring_choose_abs_le (a : ℝ) :
    ∃ C > 0, ∀ k : ℕ, |Ring.choose a k| ≤ C * 2 ^ k := by
  have hrad : (1 : ℝ≥0∞) ≤ (binomialSeries ℝ a).radius := binomialSeries_radius_ge_one
  have hr_lt : ((1 / 2 : NNReal) : ℝ≥0∞) < (binomialSeries ℝ a).radius := by
    refine lt_of_lt_of_le ?_ hrad
    exact_mod_cast (by norm_num : (1 / 2 : NNReal) < 1)
  have hsum : Summable (fun k : ℕ => ‖binomialSeries ℝ a k‖ * ((1 / 2 : NNReal) : ℝ) ^ k) :=
    (binomialSeries ℝ a).summable_norm_mul_pow hr_lt
  set S := ∑' k : ℕ, ‖binomialSeries ℝ a k‖ * ((1 / 2 : NNReal) : ℝ) ^ k
  have hS_nn : 0 ≤ S := tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (by positivity)
  refine ⟨S + 1, by linarith, fun k => ?_⟩
  have hle : ‖binomialSeries ℝ a k‖ * ((1 / 2 : NNReal) : ℝ) ^ k ≤ S :=
    hsum.le_tsum k fun j _ => mul_nonneg (norm_nonneg _) (by positivity)
  have hcoeff : |Ring.choose a k| ≤ ‖binomialSeries ℝ a k‖ := by
    have h1 := (binomialSeries ℝ a k).le_opNorm (fun _ : Fin k => (1 : ℝ))
    simp only [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const_one, mul_one,
      norm_one, Real.norm_eq_abs] at h1
    exact h1
  have hhalf : ((1 / 2 : NNReal) : ℝ) ^ k = (2 ^ k : ℝ)⁻¹ := by
    push_cast; rw [one_div, inv_pow]
  rw [hhalf] at hle
  have h2pos : (0 : ℝ) < 2 ^ k := by positivity
  calc |Ring.choose a k| = |Ring.choose a k| * (2 ^ k)⁻¹ * 2 ^ k := by field_simp [h2pos.ne']
    _ ≤ (‖binomialSeries ℝ a k‖ * (2 ^ k)⁻¹) * 2 ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) h2pos.le
    _ ≤ S * 2 ^ k := mul_le_mul_of_nonneg_right hle h2pos.le
    _ ≤ (S + 1) * 2 ^ k := mul_le_mul_of_nonneg_right (by linarith) h2pos.le
def monoIndexEquiv (m j : ℕ) (hj : 2 * j ≤ m) :
    Fin (m - 2 * j) ⊕ (Fin j ⊕ Fin j) ≃ Fin m where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨m - 2 * j + 2 * i.1, by omega⟩
    | Sum.inr (Sum.inr i) => ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩
  invFun k :=
    if h1 : k.1 < m - 2 * j then
      Sum.inl ⟨k.1, h1⟩
    else if h2 : (k.1 - (m - 2 * j)) % 2 = 0 then
      Sum.inr (Sum.inl ⟨(k.1 - (m - 2 * j)) / 2, by omega⟩)
    else
      Sum.inr (Sum.inr ⟨(k.1 - (m - 2 * j)) / 2, by omega⟩)
  left_inv x := by
    rcases x with i | (i | i)
    · simp [i.2]
    · have h1 : ¬ (m - 2 * j + 2 * i.1 < m - 2 * j) := by omega
      have h2 : (m - 2 * j + 2 * i.1 - (m - 2 * j)) % 2 = 0 := by omega
      simp only [h1, dite_false, h2, dite_true]
      congr 2; ext; dsimp; have := i.2; omega
    · have h1 : ¬ (m - 2 * j + 2 * i.1 + 1 < m - 2 * j) := by omega
      have h2 : ¬ ((m - 2 * j + 2 * i.1 + 1 - (m - 2 * j)) % 2 = 0) := by omega
      simp only [h1, dite_false, h2]
      congr 2; ext; dsimp; have := i.2; omega
  right_inv k := by
    by_cases h1 : k.1 < m - 2 * j
    · simp [h1]
    · by_cases h2 : (k.1 - (m - 2 * j)) % 2 = 0
      · simp only [h1, dite_false, h2, dite_true]; ext; dsimp; have := k.2; omega
      · simp only [h1, dite_false, h2]; ext; dsimp; have := k.2; omega
noncomputable def monoLQ {n : ℕ} (m j : ℕ) (hj : 2 * j ≤ m)
    (L : Space n →L[ℝ] ℝ) (Q : Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => Space n) ℝ :=
  MultilinearMap.mkContinuous
    { toFun := fun v =>
        (∏ i : Fin (m - 2 * j), L (v ⟨i.1, by omega⟩)) *
          (∏ i : Fin j, Q (v ⟨m - 2 * j + 2 * i.1, by omega⟩)
            (v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩))
      map_update_add' := fun v k x y => by
        classical
        by_cases hk : k.1 < m - 2 * j
        · have hQ_eq : ∀ z : Space n,
              (∏ i : Fin j, Q ((Function.update v k z) ⟨m - 2 * j + 2 * i.1, by omega⟩)
                ((Function.update v k z) ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)) =
              (∏ i : Fin j, Q (v ⟨m - 2 * j + 2 * i.1, by omega⟩)
                (v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)) := fun z =>
            Finset.prod_congr rfl fun i _ => by
              have hne1 : (⟨m - 2 * j + 2 * i.1, by omega⟩ : Fin m) ≠ k := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : (⟨m - 2 * j + 2 * i.1 + 1, by omega⟩ : Fin m) ≠ k := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [Function.update_of_ne hne1, Function.update_of_ne hne2]
          rw [hQ_eq, hQ_eq, hQ_eq, ← add_mul]
          congr 1
          let k₀ : Fin (m - 2 * j) := ⟨k.1, hk⟩
          have hL_split : ∀ z : Space n,
              (∏ i : Fin (m - 2 * j), L ((Function.update v k z) ⟨i.1, by omega⟩)) =
                L z * ∏ i ∈ Finset.univ.erase k₀, L (v ⟨i.1, by omega⟩) := fun z => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
            congr 1
            · have heq : (⟨k₀.1, by omega⟩ : Fin m) = k := Fin.ext rfl
              rw [heq, Function.update_self]
            · refine Finset.prod_congr rfl fun i hi => ?_
              have hne : (⟨i.1, by omega⟩ : Fin m) ≠ k := fun h =>
                (Finset.mem_erase.mp hi).1 (Fin.ext (by simpa [k₀] using congrArg Fin.val h))
              rw [Function.update_of_ne hne]
          rw [hL_split, hL_split, hL_split, map_add, add_mul]
        · have hL_eq : ∀ z : Space n,
              (∏ i : Fin (m - 2 * j), L ((Function.update v k z) ⟨i.1, by omega⟩)) =
              (∏ i : Fin (m - 2 * j), L (v ⟨i.1, by omega⟩)) := fun z =>
            Finset.prod_congr rfl fun i _ => by
              have hne : (⟨i.1, by omega⟩ : Fin m) ≠ k := fun h => by
                have := congrArg Fin.val h; dsimp at this; have := i.2; omega
              rw [Function.update_of_ne hne]
          rw [hL_eq, hL_eq, hL_eq, ← mul_add]
          congr 1
          let i₀ : Fin j := ⟨(k.1 - (m - 2 * j)) / 2, by omega⟩
          have hrest : ∀ z : Space n,
              (∏ i ∈ Finset.univ.erase i₀,
                Q ((Function.update v k z) ⟨m - 2 * j + 2 * i.1, by omega⟩)
                  ((Function.update v k z) ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)) =
              (∏ i ∈ Finset.univ.erase i₀,
                Q (v ⟨m - 2 * j + 2 * i.1, by omega⟩)
                  (v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)) := fun z =>
            Finset.prod_congr rfl fun i hi => by
              have hne_i : i.1 ≠ i₀.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hne1 : (⟨m - 2 * j + 2 * i.1, by omega⟩ : Fin m) ≠ k := fun h => by
                have := congrArg Fin.val h; dsimp at this; dsimp [i₀] at hne_i; omega
              have hne2 : (⟨m - 2 * j + 2 * i.1 + 1, by omega⟩ : Fin m) ≠ k := fun h => by
                have := congrArg Fin.val h; dsimp at this; dsimp [i₀] at hne_i; omega
              simp [Function.update_of_ne hne1, Function.update_of_ne hne2]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            hrest, hrest, hrest, ← add_mul]
          congr 1
          by_cases hpar : (k.1 - (m - 2 * j)) % 2 = 0
          · have heq1 : (⟨m - 2 * j + 2 * i₀.1, by omega⟩ : Fin m) = k := Fin.ext (by simp [i₀]; omega)
            have hne2 : (⟨m - 2 * j + 2 * i₀.1 + 1, by omega⟩ : Fin m) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp [i₀] at this; omega
            rw [heq1, Function.update_self, Function.update_self, Function.update_self,
              Function.update_of_ne hne2, Function.update_of_ne hne2, Function.update_of_ne hne2,
              map_add, ContinuousLinearMap.add_apply]
          · have hne1 : (⟨m - 2 * j + 2 * i₀.1, by omega⟩ : Fin m) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp [i₀] at this; omega
            have heq2 : (⟨m - 2 * j + 2 * i₀.1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by simp [i₀]; omega)
            rw [heq2, Function.update_self, Function.update_self, Function.update_self,
              Function.update_of_ne hne1, Function.update_of_ne hne1, Function.update_of_ne hne1,
              map_add]
      map_update_smul' := fun v k c x => by
        classical
        simp only [smul_eq_mul]
        by_cases hk : k.1 < m - 2 * j
        · have hQ_eq : ∀ z : Space n,
              (∏ i : Fin j, Q ((Function.update v k z) ⟨m - 2 * j + 2 * i.1, by omega⟩)
                ((Function.update v k z) ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)) =
              (∏ i : Fin j, Q (v ⟨m - 2 * j + 2 * i.1, by omega⟩)
                (v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)) := fun z =>
            Finset.prod_congr rfl fun i _ => by
              have hne1 : (⟨m - 2 * j + 2 * i.1, by omega⟩ : Fin m) ≠ k := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : (⟨m - 2 * j + 2 * i.1 + 1, by omega⟩ : Fin m) ≠ k := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [Function.update_of_ne hne1, Function.update_of_ne hne2]
          rw [hQ_eq, hQ_eq, ← mul_assoc]
          congr 1
          let k₀ : Fin (m - 2 * j) := ⟨k.1, hk⟩
          have hL_split : ∀ z : Space n,
              (∏ i : Fin (m - 2 * j), L ((Function.update v k z) ⟨i.1, by omega⟩)) =
                L z * ∏ i ∈ Finset.univ.erase k₀, L (v ⟨i.1, by omega⟩) := fun z => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
            congr 1
            · have heq : (⟨k₀.1, by omega⟩ : Fin m) = k := Fin.ext rfl
              rw [heq, Function.update_self]
            · refine Finset.prod_congr rfl fun i hi => ?_
              have hne : (⟨i.1, by omega⟩ : Fin m) ≠ k := fun h =>
                (Finset.mem_erase.mp hi).1 (Fin.ext (by simpa [k₀] using congrArg Fin.val h))
              rw [Function.update_of_ne hne]
          rw [hL_split, hL_split, map_smul, smul_eq_mul, mul_assoc]
        · have hL_eq : ∀ z : Space n,
              (∏ i : Fin (m - 2 * j), L ((Function.update v k z) ⟨i.1, by omega⟩)) =
              (∏ i : Fin (m - 2 * j), L (v ⟨i.1, by omega⟩)) := fun z =>
            Finset.prod_congr rfl fun i _ => by
              have hne : (⟨i.1, by omega⟩ : Fin m) ≠ k := fun h => by
                have := congrArg Fin.val h; dsimp at this; have := i.2; omega
              rw [Function.update_of_ne hne]
          rw [hL_eq, hL_eq]
          let i₀ : Fin j := ⟨(k.1 - (m - 2 * j)) / 2, by omega⟩
          have hrest : ∀ z : Space n,
              (∏ i ∈ Finset.univ.erase i₀,
                Q ((Function.update v k z) ⟨m - 2 * j + 2 * i.1, by omega⟩)
                  ((Function.update v k z) ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)) =
              (∏ i ∈ Finset.univ.erase i₀,
                Q (v ⟨m - 2 * j + 2 * i.1, by omega⟩)
                  (v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)) := fun z =>
            Finset.prod_congr rfl fun i hi => by
              have hne_i : i.1 ≠ i₀.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hne1 : (⟨m - 2 * j + 2 * i.1, by omega⟩ : Fin m) ≠ k := fun h => by
                have := congrArg Fin.val h; dsimp at this; dsimp [i₀] at hne_i; omega
              have hne2 : (⟨m - 2 * j + 2 * i.1 + 1, by omega⟩ : Fin m) ≠ k := fun h => by
                have := congrArg Fin.val h; dsimp at this; dsimp [i₀] at hne_i; omega
              simp [Function.update_of_ne hne1, Function.update_of_ne hne2]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            hrest, hrest]
          by_cases hpar : (k.1 - (m - 2 * j)) % 2 = 0
          · have heq1 : (⟨m - 2 * j + 2 * i₀.1, by omega⟩ : Fin m) = k := Fin.ext (by simp [i₀]; omega)
            have hne2 : (⟨m - 2 * j + 2 * i₀.1 + 1, by omega⟩ : Fin m) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp [i₀] at this; omega
            rw [heq1, Function.update_self, Function.update_self,
              Function.update_of_ne hne2, Function.update_of_ne hne2,
              map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
          · have hne1 : (⟨m - 2 * j + 2 * i₀.1, by omega⟩ : Fin m) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp [i₀] at this; omega
            have heq2 : (⟨m - 2 * j + 2 * i₀.1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by simp [i₀]; omega)
            rw [heq2, Function.update_self, Function.update_self,
              Function.update_of_ne hne1, Function.update_of_ne hne1,
              map_smul, smul_eq_mul]; ring }
    (‖L‖ ^ (m - 2 * j) * ‖Q‖ ^ j)
    (fun v => by
      have hprod_norm : (∏ i : Fin (m - 2 * j), ‖v ⟨i.1, by omega⟩‖) *
          ((∏ i : Fin j, ‖v ⟨m - 2 * j + 2 * i.1, by omega⟩‖) *
            (∏ i : Fin j, ‖v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩‖)) = ∏ k : Fin m, ‖v k‖ := by
        rw [← Fintype.prod_equiv (monoIndexEquiv m j hj)
          (fun x => ‖v (monoIndexEquiv m j hj x)‖) (fun k => ‖v k‖) (fun _ => rfl)]
        simp [Fintype.prod_sum_type, monoIndexEquiv]
      dsimp only [MultilinearMap.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod]
      have h1 : (∏ i : Fin (m - 2 * j), |L (v ⟨i.1, by omega⟩)|) ≤
          ‖L‖ ^ (m - 2 * j) * ∏ i : Fin (m - 2 * j), ‖v ⟨i.1, by omega⟩‖ := by
        calc (∏ i : Fin (m - 2 * j), |L (v ⟨i.1, by omega⟩)|)
            ≤ ∏ i : Fin (m - 2 * j), (‖L‖ * ‖v ⟨i.1, by omega⟩‖) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => L.le_opNorm _)
          _ = ‖L‖ ^ (m - 2 * j) * ∏ i : Fin (m - 2 * j), ‖v ⟨i.1, by omega⟩‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h2 : (∏ i : Fin j, |Q (v ⟨m - 2 * j + 2 * i.1, by omega⟩) (v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)|) ≤
          ‖Q‖ ^ j * ((∏ i : Fin j, ‖v ⟨m - 2 * j + 2 * i.1, by omega⟩‖) *
            (∏ i : Fin j, ‖v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩‖)) := by
        calc (∏ i : Fin j, |Q (v ⟨m - 2 * j + 2 * i.1, by omega⟩) (v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)|)
            ≤ ∏ i : Fin j, (‖Q‖ * ‖v ⟨m - 2 * j + 2 * i.1, by omega⟩‖ * ‖v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩‖) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => by
                calc |Q (v _) (v _)| = ‖(Q (v _)) (v _)‖ := (Real.norm_eq_abs _).symm
                  _ ≤ ‖Q (v _)‖ * ‖v _‖ := (Q (v _)).le_opNorm _
                  _ ≤ ‖Q‖ * ‖v _‖ * ‖v _‖ := mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg _))
          _ = ‖Q‖ ^ j * ((∏ i : Fin j, ‖v ⟨m - 2 * j + 2 * i.1, by omega⟩‖) *
              (∏ i : Fin j, ‖v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩‖)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin, mul_assoc]
      calc (∏ i : Fin (m - 2 * j), |L (v ⟨i.1, by omega⟩)|) *
            (∏ i : Fin j, |Q (v ⟨m - 2 * j + 2 * i.1, by omega⟩) (v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩)|)
          ≤ (‖L‖ ^ (m - 2 * j) * ∏ i : Fin (m - 2 * j), ‖v ⟨i.1, by omega⟩‖) *
            (‖Q‖ ^ j * ((∏ i : Fin j, ‖v ⟨m - 2 * j + 2 * i.1, by omega⟩‖) *
              (∏ i : Fin j, ‖v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩‖))) :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = (‖L‖ ^ (m - 2 * j) * ‖Q‖ ^ j) *
            ((∏ i : Fin (m - 2 * j), ‖v ⟨i.1, by omega⟩‖) *
              ((∏ i : Fin j, ‖v ⟨m - 2 * j + 2 * i.1, by omega⟩‖) *
                (∏ i : Fin j, ‖v ⟨m - 2 * j + 2 * i.1 + 1, by omega⟩‖))) := by ring
        _ = (‖L‖ ^ (m - 2 * j) * ‖Q‖ ^ j) * ∏ k : Fin m, ‖v k‖ := by rw [hprod_norm])
lemma monoLQ_apply_diag {n : ℕ} (m j : ℕ) (hj : 2 * j ≤ m)
    (L : Space n →L[ℝ] ℝ) (Q : Space n →L[ℝ] Space n →L[ℝ] ℝ) (h : Space n) :
    monoLQ m j hj L Q (fun _ => h) = L h ^ (m - 2 * j) * Q h h ^ j := by
  simp [monoLQ, Finset.prod_const]
lemma monoLQ_norm_le {n : ℕ} (m j : ℕ) (hj : 2 * j ≤ m)
    (L : Space n →L[ℝ] ℝ) (Q : Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    ‖monoLQ m j hj L Q‖ ≤ ‖L‖ ^ (m - 2 * j) * ‖Q‖ ^ j :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _
noncomputable def pqMLM {n : ℕ} (a : ℝ) (m : ℕ)
    (L : Space n →L[ℝ] ℝ) (Q : Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => Space n) ℝ :=
  ∑ j : Fin (m / 2 + 1),
    (Ring.choose a (m - j.1) * (Nat.choose (m - j.1) j.1 : ℝ)) •
      monoLQ m j.1 (by omega) L Q
lemma powQuadMLM_norm_le {n : ℕ} (a : ℝ) {C_a M : ℝ} (hCa : 0 ≤ C_a) (hM : 0 ≤ M)
    (hch : ∀ k : ℕ, |Ring.choose a k| ≤ C_a * 2 ^ k)
    {L : Space n →L[ℝ] ℝ} {Q : Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hL : ‖L‖ ≤ M) (hQ : ‖Q‖ ≤ M ^ 2) (m : ℕ) :
    ‖pqMLM a m L Q‖ ≤ C_a * (8 * M) ^ m := by
  unfold pqMLM
  calc ‖∑ j : Fin (m / 2 + 1),
          (Ring.choose a (m - j.1) * (Nat.choose (m - j.1) j.1 : ℝ)) • monoLQ m j.1 (by omega) L Q‖
      ≤ ∑ j : Fin (m / 2 + 1),
          ‖(Ring.choose a (m - j.1) * (Nat.choose (m - j.1) j.1 : ℝ)) • monoLQ m j.1 (by omega) L Q‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin (m / 2 + 1), (C_a * (4 * M) ^ m) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (a := (Nat.choose (m - j.1) j.1 : ℝ)) (Nat.cast_nonneg _)]
        have h1 : |Ring.choose a (m - j.1)| ≤ C_a * 2 ^ m :=
          (hch (m - j.1)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ one_le_two (Nat.sub_le m j.1)) hCa)
        have h2 : (Nat.choose (m - j.1) j.1 : ℝ) ≤ 2 ^ m := by
          have : Nat.choose (m - j.1) j.1 ≤ 2 ^ (m - j.1) := by
            calc Nat.choose (m - j.1) j.1 ≤ ∑ i ∈ Finset.range (m - j.1 + 1), Nat.choose (m - j.1) i := by
                  refine Finset.single_le_sum (fun _ _ => Nat.zero_le _) ?_
                  rw [Finset.mem_range]; omega
              _ = 2 ^ (m - j.1) := Nat.sum_range_choose (m - j.1)
          have hpow : (2 : ℝ) ^ (m - j.1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two (Nat.sub_le m j.1)
          exact le_trans (by exact_mod_cast this) hpow
        have h3 : ‖monoLQ m j.1 (by omega) L Q‖ ≤ M ^ m := by
          refine (monoLQ_norm_le m j.1 (by omega) L Q).trans ?_
          calc ‖L‖ ^ (m - 2 * j.1) * ‖Q‖ ^ j.1
              ≤ M ^ (m - 2 * j.1) * (M ^ 2) ^ j.1 :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg L) hL _)
                  (pow_le_pow_left₀ (norm_nonneg Q) hQ _) (by positivity) (by positivity)
            _ = M ^ (m - 2 * j.1 + 2 * j.1) := by rw [← pow_mul, ← pow_add]
            _ = M ^ m := by congr 1; omega
        calc |Ring.choose a (m - j.1)| * (Nat.choose (m - j.1) j.1 : ℝ) * ‖monoLQ m j.1 (by omega) L Q‖
            ≤ (C_a * 2 ^ m) * 2 ^ m * M ^ m :=
              mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
          _ = C_a * (4 * M) ^ m := by rw [mul_pow, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]; ring
    _ = ((m / 2 + 1 : ℕ) : ℝ) * (C_a * (4 * M) ^ m) := by simp [Finset.sum_const]
    _ ≤ (2 : ℝ) ^ m * (C_a * (4 * M) ^ m) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hnat : m / 2 + 1 ≤ 2 ^ m := by
          have : m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt Nat.lt_two_pow_self
          omega
        exact_mod_cast hnat
    _ = C_a * (8 * M) ^ m := by
        rw [mul_pow, mul_pow, show (8 : ℝ) ^ m = 2 ^ m * 4 ^ m by rw [← mul_pow]; norm_num]; ring
private def powQuadReindexEquiv : (Σ m : ℕ, Fin (m / 2 + 1)) ≃ (Σ k : ℕ, Fin (k + 1)) where
  toFun p := ⟨p.1 - p.2.1, ⟨p.2.1, by have := p.2.2; omega⟩⟩
  invFun q := ⟨q.1 + q.2.1, ⟨q.2.1, by have := q.2.2; omega⟩⟩
  left_inv := fun ⟨m, ⟨j, hj⟩⟩ => by
    refine Sigma.ext (by dsimp only; omega) ?_
    rw [Fin.heq_ext_iff (by dsimp only; omega)]
  right_inv := fun ⟨k, ⟨j, hj⟩⟩ => by
    refine Sigma.ext (by dsimp only; omega) ?_
    rw [Fin.heq_ext_iff (by dsimp only; omega)]
lemma powQuadMLM_hasSum {n : ℕ} (a : ℝ) {M : ℝ} (hM : 0 < M)
    {L : Space n →L[ℝ] ℝ} {Q : Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hL : ‖L‖ ≤ M) (hQ : ‖Q‖ ≤ M ^ 2) {h : Space n} (hh : ‖h‖ < 1 / (16 * M)) :
    HasSum (fun m : ℕ => pqMLM a m L Q (fun _ => h)) ((1 + L h + Q h h) ^ a) := by
  obtain ⟨C_a, hCa, hch⟩ := ring_choose_abs_le a
  set x := L h
  set y := Q h h
  have hx : |x| ≤ 1 / 16 := by
    calc |L h| ≤ ‖L‖ * ‖h‖ := L.le_opNorm h
      _ ≤ M * (1 / (16 * M)) := mul_le_mul hL hh.le (norm_nonneg h) hM.le
      _ = 1 / 16 := by field_simp [hM.ne']
  have hy : |y| ≤ 1 / 256 := by
    calc |Q h h| = ‖(Q h) h‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Q h‖ * ‖h‖ := (Q h).le_opNorm h
      _ ≤ (‖Q‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (Q.le_opNorm h) (norm_nonneg h)
      _ ≤ (M ^ 2 * (1 / (16 * M))) * (1 / (16 * M)) := by
          refine mul_le_mul (mul_le_mul hQ hh.le (norm_nonneg h) (by positivity)) hh.le (norm_nonneg h) (by positivity)
      _ = 1 / 256 := by field_simp [hM.ne']; ring
  have hxy_lt : |x| + |y| < 1 / 4 := by linarith
  have hxy_abs : |x + y| < 1 := lt_of_le_of_lt (abs_add_le x y) (by linarith)
  have h1d : HasSum (fun k : ℕ => Ring.choose a k * (x + y) ^ k) ((1 + (x + y)) ^ a) := by
    have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (y := x + y) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm, Real.norm_eq_abs]
      exact ENNReal.ofReal_lt_one.mpr hxy_abs)
    rw [zero_add] at hs
    refine hs.congr_fun fun k => ?_
    simp only [FormalMultilinearSeries.coeff, binomialSeries_apply, smul_eq_mul,
      List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let T : (Σ k : ℕ, Fin (k + 1)) → ℝ := fun p =>
    Ring.choose a p.1 * (Nat.choose p.1 p.2.1 : ℝ) * x ^ (p.1 - p.2.1) * y ^ p.2.1
  have hT_abs_sum : Summable (fun p : Σ k : ℕ, Fin (k + 1) => ‖T p‖) := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    have hgeom : Summable (fun k : ℕ => C_a * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left C_a
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) hgeom
    rw [tsum_fintype]
    calc ∑ j : Fin (k + 1), ‖T ⟨k, j⟩‖
        = ∑ j : Fin (k + 1), |Ring.choose a k| * ((Nat.choose k j.1 : ℝ) * |x| ^ (k - j.1) * |y| ^ j.1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [T, Real.norm_eq_abs, abs_mul, abs_pow]
          rw [abs_of_nonneg (a := (Nat.choose k j.1 : ℝ)) (Nat.cast_nonneg _)]
          ring
      _ = |Ring.choose a k| * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * |x| ^ (k - j) * |y| ^ j := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => (Nat.choose k j : ℝ) * |x| ^ (k - j) * |y| ^ j)]
      _ = |Ring.choose a k| * (|x| + |y|) ^ k := by
          congr 1; rw [add_comm |x| |y|, add_pow]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (C_a * 2 ^ k) * (1 / 4 : ℝ) ^ k :=
          mul_le_mul (hch k) (pow_le_pow_left₀ (by positivity) hxy_lt.le k) (by positivity) (by positivity)
      _ = C_a * (1 / 2 : ℝ) ^ k := by
          rw [mul_assoc, ← mul_pow]; norm_num
  have hT_sum : Summable T := hT_abs_sum.of_norm
  have hT_hasSum : HasSum T ((1 + L h + Q h h) ^ a) := by
    have hval : ∑' p : Σ k : ℕ, Fin (k + 1), T p = (1 + L h + Q h h) ^ a := by
      rw [hT_sum.tsum_sigma]
      have hinner : ∀ k : ℕ, ∑' j : Fin (k + 1), T ⟨k, j⟩ = Ring.choose a k * (x + y) ^ k := fun k => by
        rw [tsum_fintype]
        calc ∑ j : Fin (k + 1), T ⟨k, j⟩
            = Ring.choose a k * ∑ j : Fin (k + 1), (Nat.choose k j.1 : ℝ) * x ^ (k - j.1) * y ^ j.1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [T]; ring
          _ = Ring.choose a k * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * x ^ (k - j) * y ^ j := by
              rw [Fin.sum_univ_eq_sum_range (fun j => (Nat.choose k j : ℝ) * x ^ (k - j) * y ^ j)]
          _ = Ring.choose a k * (x + y) ^ k := by
              congr 1; rw [add_comm x y, add_pow]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner]
      rw [add_assoc]; exact h1d.tsum_eq
    rw [← hval]; exact hT_sum.hasSum
  have hTe : HasSum (fun p : Σ m : ℕ, Fin (m / 2 + 1) => T (powQuadReindexEquiv p)) ((1 + L h + Q h h) ^ a) :=
    powQuadReindexEquiv.hasSum_iff.mpr hT_hasSum
  have hTe_sigma := HasSum.sigma
    (f := fun p : Σ m : ℕ, Fin (m / 2 + 1) => T (powQuadReindexEquiv p))
    hTe (fun m => hasSum_fintype (fun j : Fin (m / 2 + 1) => T (powQuadReindexEquiv ⟨m, j⟩)))
  refine hTe_sigma.congr_fun fun m => ?_
  unfold pqMLM
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul,
    monoLQ_apply_diag, powQuadReindexEquiv, Equiv.coe_fn_mk, T]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : m - j.1 - j.1 = m - 2 * j.1 := by omega
  rw [hsub]; ring
noncomputable def tensorMLM {n p q : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin p => Space n) ℝ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin q => Space n) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (p + q) => Space n) ℝ :=
  MultilinearMap.mkContinuous
    { toFun := fun v =>
        A (fun i : Fin p => v ⟨i.1, by omega⟩) * B (fun j : Fin q => v ⟨p + j.1, by omega⟩)
      map_update_add' := fun v k x y => by
        by_cases hk : k.1 < p
        · have hB : ∀ z : Space n,
              (fun j : Fin q => Function.update v k z ⟨p + j.1, by omega⟩) =
              (fun j : Fin q => v ⟨p + j.1, by omega⟩) := fun z => by
            funext j
            have hne : (⟨p + j.1, by omega⟩ : Fin (p + q)) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            exact Function.update_of_ne hne z v
          have hA : ∀ z : Space n,
              (fun i : Fin p => Function.update v k z ⟨i.1, by omega⟩) =
              Function.update (fun i : Fin p => v ⟨i.1, by omega⟩) ⟨k.1, hk⟩ z := fun z => by
            funext i
            by_cases hi : i.1 = k.1
            · have heq1 : (⟨i.1, by omega⟩ : Fin (p + q)) = k := Fin.ext hi
              have heq2 : i = ⟨k.1, hk⟩ := Fin.ext hi
              rw [heq1, heq2, Function.update_self, Function.update_self]
            · have hne1 : (⟨i.1, by omega⟩ : Fin (p + q)) ≠ k := fun h => hi (congrArg Fin.val h)
              have hne2 : i ≠ ⟨k.1, hk⟩ := fun h => hi (congrArg Fin.val h)
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          rw [hB, hB, hB, hA, hA, hA, A.map_update_add, add_mul]
        · have hA : ∀ z : Space n,
              (fun i : Fin p => Function.update v k z ⟨i.1, by omega⟩) =
              (fun i : Fin p => v ⟨i.1, by omega⟩) := fun z => by
            funext i
            have hne : (⟨i.1, by omega⟩ : Fin (p + q)) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp at this; have := i.2; omega
            exact Function.update_of_ne hne z v
          have hB : ∀ z : Space n,
              (fun j : Fin q => Function.update v k z ⟨p + j.1, by omega⟩) =
              Function.update (fun j : Fin q => v ⟨p + j.1, by omega⟩) ⟨k.1 - p, by have := k.2; omega⟩ z := fun z => by
            funext j
            by_cases hj : p + j.1 = k.1
            · have heq1 : (⟨p + j.1, by omega⟩ : Fin (p + q)) = k := Fin.ext hj
              have heq2 : j = ⟨k.1 - p, by have := k.2; omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq1, heq2, Function.update_self, Function.update_self]
            · have hne1 : (⟨p + j.1, by omega⟩ : Fin (p + q)) ≠ k := fun h => hj (congrArg Fin.val h)
              have hne2 : j ≠ ⟨k.1 - p, by have := k.2; omega⟩ := fun h => hj (by have := congrArg Fin.val h; dsimp at this; omega)
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          rw [hA, hA, hA, hB, hB, hB, B.map_update_add, mul_add]
      map_update_smul' := fun v k c x => by
        simp only [smul_eq_mul]
        by_cases hk : k.1 < p
        · have hB : ∀ z : Space n,
              (fun j : Fin q => Function.update v k z ⟨p + j.1, by omega⟩) =
              (fun j : Fin q => v ⟨p + j.1, by omega⟩) := fun z => by
            funext j
            have hne : (⟨p + j.1, by omega⟩ : Fin (p + q)) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            exact Function.update_of_ne hne z v
          have hA : ∀ z : Space n,
              (fun i : Fin p => Function.update v k z ⟨i.1, by omega⟩) =
              Function.update (fun i : Fin p => v ⟨i.1, by omega⟩) ⟨k.1, hk⟩ z := fun z => by
            funext i
            by_cases hi : i.1 = k.1
            · rw [show (⟨i.1, by omega⟩ : Fin (p + q)) = k from Fin.ext hi,
                show i = ⟨k.1, hk⟩ from Fin.ext hi, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (fun h => hi (congrArg Fin.val h)),
                Function.update_of_ne (fun h => hi (congrArg Fin.val h))]
          rw [hB, hB, hA, hA, A.map_update_smul, smul_eq_mul, mul_assoc]
        · have hA : ∀ z : Space n,
              (fun i : Fin p => Function.update v k z ⟨i.1, by omega⟩) =
              (fun i : Fin p => v ⟨i.1, by omega⟩) := fun z => by
            funext i
            have hne : (⟨i.1, by omega⟩ : Fin (p + q)) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp at this; have := i.2; omega
            exact Function.update_of_ne hne z v
          have hB : ∀ z : Space n,
              (fun j : Fin q => Function.update v k z ⟨p + j.1, by omega⟩) =
              Function.update (fun j : Fin q => v ⟨p + j.1, by omega⟩) ⟨k.1 - p, by have := k.2; omega⟩ z := fun z => by
            funext j
            by_cases hj : p + j.1 = k.1
            · rw [show (⟨p + j.1, by omega⟩ : Fin (p + q)) = k from Fin.ext hj,
                show j = ⟨k.1 - p, by have := k.2; omega⟩ from Fin.ext (by dsimp; omega),
                Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (fun h => hj (congrArg Fin.val h)),
                Function.update_of_ne (fun h => hj (by have := congrArg Fin.val h; dsimp at this; omega))]
          rw [hA, hA, hB, hB, B.map_update_smul, smul_eq_mul]; ring }
    (‖A‖ * ‖B‖)
    (fun v => by
      have hprod : (∏ i : Fin p, ‖v ⟨i.1, by omega⟩‖) * (∏ j : Fin q, ‖v ⟨p + j.1, by omega⟩‖) =
          ∏ k : Fin (p + q), ‖v k‖ :=
        (Fin.prod_univ_add (fun k : Fin (p + q) => ‖v k‖)).symm
      dsimp only [MultilinearMap.coe_mk]
      rw [Real.norm_eq_abs, abs_mul]
      calc |A _| * |B _|
          ≤ (‖A‖ * ∏ i : Fin p, ‖v ⟨i.1, by omega⟩‖) * (‖B‖ * ∏ j : Fin q, ‖v ⟨p + j.1, by omega⟩‖) :=
            mul_le_mul (A.le_opNorm _) (B.le_opNorm _) (abs_nonneg _) (by positivity)
        _ = (‖A‖ * ‖B‖) * ((∏ i : Fin p, ‖v ⟨i.1, by omega⟩‖) * (∏ j : Fin q, ‖v ⟨p + j.1, by omega⟩‖)) := by ring
        _ = (‖A‖ * ‖B‖) * ∏ k : Fin (p + q), ‖v k‖ := by rw [hprod])
lemma tensorMLM_norm_le {n p q : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin p => Space n) ℝ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin q => Space n) ℝ) :
    ‖tensorMLM A B‖ ≤ ‖A‖ * ‖B‖ :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _
noncomputable def reindexMLM {n m p : ℕ} (hp : p ≤ m)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + (m - p)) => Space n) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => Space n) ℝ :=
  T.domDomCongr (finCongr (Nat.add_sub_of_le hp))
noncomputable def pTMLM (n : ℕ) (s : ℝ) (x₀ : Space n) (m : ℕ) (r : ℝ) (y : Space n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => Space n) ℝ :=
  let a := r ^ 2 - ‖x₀‖ ^ 2
  let b := ‖x₀ - y‖ ^ 2
  let L₁ : Space n →L[ℝ] ℝ := (-2 / a) • innerSL ℝ x₀
  let Q₁ : Space n →L[ℝ] Space n →L[ℝ] ℝ := (-1 / a) • innerSL ℝ
  let L₂ : Space n →L[ℝ] ℝ := (2 / b) • innerSL ℝ (x₀ - y)
  let Q₂ : Space n →L[ℝ] Space n →L[ℝ] ℝ := (1 / b) • innerSL ℝ
  pK n s r x₀ y •
    ∑ p : Fin (m + 1),
      reindexMLM (Nat.le_of_lt_succ p.2)
        (tensorMLM (pqMLM s p.1 L₁ Q₁) (pqMLM (-(n : ℝ) / 2) (m - p.1) L₂ Q₂))
lemma poissonTermMLM_measurable_apply {n : ℕ} (s : ℝ) (x₀ : Space n) (m : ℕ) (v : Fin m → Space n) :
    Measurable (fun q : ℝ × Space n => pTMLM n s x₀ m q.1 q.2 v) := by
  have hm_pk : Measurable (fun q : ℝ × Space n => pK n s q.1 x₀ q.2) := by
    unfold pK; fun_prop
  have hm_a : Measurable (fun q : ℝ × Space n => q.1 ^ 2 - ‖x₀‖ ^ 2) := by fun_prop
  have hm_b : Measurable (fun q : ℝ × Space n => ‖x₀ - q.2‖ ^ 2) := by fun_prop
  have hm_L1 : ∀ z : Space n, Measurable (fun q : ℝ × Space n => ((-2 / (q.1 ^ 2 - ‖x₀‖ ^ 2)) • innerSL ℝ x₀) z) := fun z => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]; fun_prop
  have hm_Q1 : ∀ z₁ z₂ : Space n, Measurable (fun q : ℝ × Space n => ((-1 / (q.1 ^ 2 - ‖x₀‖ ^ 2)) • innerSL ℝ) z₁ z₂) := fun z₁ z₂ => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]; fun_prop
  have hm_L2 : ∀ z : Space n, Measurable (fun q : ℝ × Space n => ((2 / ‖x₀ - q.2‖ ^ 2) • innerSL ℝ (x₀ - q.2)) z) := fun z => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]
    exact (measurable_const.div hm_b).mul
      (((continuous_const.sub continuous_snd).inner continuous_const).measurable)
  have hm_Q2 : ∀ z₁ z₂ : Space n, Measurable (fun q : ℝ × Space n => ((1 / ‖x₀ - q.2‖ ^ 2) • innerSL ℝ) z₁ z₂) := fun z₁ z₂ => by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]; fun_prop
  unfold pTMLM
  simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, ContinuousMultilinearMap.sum_apply,
    reindexMLM, ContinuousMultilinearMap.domDomCongr_apply]
  refine hm_pk.mul (Finset.measurable_sum Finset.univ fun p _ => ?_)
  simp only [tensorMLM, MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk]
  refine Measurable.mul ?_ ?_
  · unfold pqMLM
    simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul,
      monoLQ, MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk]
    refine Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul ((Finset.measurable_prod Finset.univ fun i _ => hm_L1 _).mul
        (Finset.measurable_prod Finset.univ fun i _ => hm_Q1 _ _))
  · unfold pqMLM
    simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul,
      monoLQ, MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk]
    refine Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul ((Finset.measurable_prod Finset.univ fun i _ => hm_L2 _).mul
        (Finset.measurable_prod Finset.univ fun i _ => hm_Q2 _ _))
lemma poissonTermMLM_bound_and_hasSum {n : ℕ} (hn : 0 < n) {s r₁ r₂ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {x₀ : Space n} (hx₀ : ‖x₀‖ < r₁) :
    ∃ (C_K M_K : ℝ), 0 < C_K ∧ 0 < M_K ∧
      (∀ (m : ℕ) (r : ℝ) (y : Space n), r ∈ Ioo r₁ r₂ → r < ‖y‖ →
        ‖pTMLM n s x₀ m r y‖ ≤ C_K * M_K ^ m * pK n s r x₀ y) ∧
      (∀ (r : ℝ) (y : Space n), r ∈ Ioo r₁ r₂ → r < ‖y‖ →
        ∀ h : Space n, ‖h‖ < 1 / (2 * M_K) →
          HasSum (fun m : ℕ => pTMLM n s x₀ m r y (fun _ => h))
            (pK n s r (x₀ + h) y)) := by
  obtain ⟨C₁, hC₁, hch₁⟩ := ring_choose_abs_le s
  obtain ⟨C₂, hC₂, hch₂⟩ := ring_choose_abs_le (-(n : ℝ) / 2)
  set δ := r₁ - ‖x₀‖
  have hδ : 0 < δ := sub_pos.mpr hx₀
  set M := max (2 / δ) (max (1 / Real.sqrt (δ * r₁)) (1 / δ)) + 1
  have hM : 0 < M := by positivity
  set C_K := C₁ * C₂
  set M_K := 16 * M
  have hCK : 0 < C_K := mul_pos hC₁ hC₂
  have hMK : 0 < M_K := by positivity
  have hLQ_bd : ∀ (r : ℝ) (y : Space n), r ∈ Ioo r₁ r₂ → r < ‖y‖ →
      let a := r ^ 2 - ‖x₀‖ ^ 2
      let b := ‖x₀ - y‖ ^ 2
      0 < a ∧ 0 < b ∧
      ‖((-2 / a) • innerSL ℝ x₀ : Space n →L[ℝ] ℝ)‖ ≤ M ∧
      ‖((-1 / a) • innerSL ℝ : Space n →L[ℝ] Space n →L[ℝ] ℝ)‖ ≤ M ^ 2 ∧
      ‖((2 / b) • innerSL ℝ (x₀ - y) : Space n →L[ℝ] ℝ)‖ ≤ M ∧
      ‖((1 / b) • innerSL ℝ : Space n →L[ℝ] Space n →L[ℝ] ℝ)‖ ≤ M ^ 2 := by
    intro r y hr hy
    have ha_ge : δ * r₁ ≤ r ^ 2 - ‖x₀‖ ^ 2 := by
      have h1 : δ ≤ r - ‖x₀‖ := by simp only [δ]; linarith [hr.1]
      have h2 : r₁ ≤ r + ‖x₀‖ := by linarith [hr.1, norm_nonneg x₀]
      have : (r - ‖x₀‖) * (r + ‖x₀‖) = r ^ 2 - ‖x₀‖ ^ 2 := by ring
      nlinarith
    have ha : 0 < r ^ 2 - ‖x₀‖ ^ 2 := lt_of_lt_of_le (mul_pos hδ hr₁) ha_ge
    have hxy_ge : δ ≤ ‖x₀ - y‖ := by
      have := norm_sub_norm_le y x₀; rw [norm_sub_rev] at this; simp only [δ]; linarith [hr.1]
    have hxy : 0 < ‖x₀ - y‖ := lt_of_lt_of_le hδ hxy_ge
    have hb : 0 < ‖x₀ - y‖ ^ 2 := sq_pos_of_pos hxy
    have hM1 : 2 / δ ≤ M := by simp only [M]; linarith [le_max_left (2 / δ) (max (1 / Real.sqrt (δ * r₁)) (1 / δ))]
    have hM2 : 1 / Real.sqrt (δ * r₁) ≤ M := by
      simp only [M]
      linarith [le_trans (le_max_left (1 / Real.sqrt (δ * r₁)) (1 / δ))
        (le_max_right (2 / δ) (max (1 / Real.sqrt (δ * r₁)) (1 / δ)))]
    have hM3 : 1 / δ ≤ M := by
      simp only [M]
      linarith [le_trans (le_max_right (1 / Real.sqrt (δ * r₁)) (1 / δ))
        (le_max_right (2 / δ) (max (1 / Real.sqrt (δ * r₁)) (1 / δ)))]
    refine ⟨ha, hb, ?_, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos ha, innerSL_apply_norm]
      calc 2 / (r ^ 2 - ‖x₀‖ ^ 2) * ‖x₀‖ ≤ 2 / (δ * r₁) * r₁ := by
            gcongr
        _ = 2 / δ := by field_simp [hδ.ne', hr₁.ne']
        _ ≤ M := hM1
    · have hsq : 1 / (δ * r₁) ≤ M ^ 2 := by
        have h1 : (1 / Real.sqrt (δ * r₁)) ^ 2 = 1 / (δ * r₁) := by
          rw [div_pow, one_pow, Real.sq_sqrt (mul_pos hδ hr₁).le]
        rw [← h1]; exact pow_le_pow_left₀ (by positivity) hM2 2
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
        Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos ha]
      calc 1 / (r ^ 2 - ‖x₀‖ ^ 2) * |⟪u, v⟫|
          ≤ 1 / (δ * r₁) * (‖u‖ * ‖v‖) :=
            mul_le_mul (one_div_le_one_div_of_le (mul_pos hδ hr₁) ha_ge)
              (abs_real_inner_le_norm u v) (abs_nonneg _) (by positivity)
        _ ≤ M ^ 2 * ‖u‖ * ‖v‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (norm_nonneg u)) (norm_nonneg v)
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos hb, innerSL_apply_norm]
      calc 2 / ‖x₀ - y‖ ^ 2 * ‖x₀ - y‖ = 2 / ‖x₀ - y‖ := by field_simp [hxy.ne']
        _ ≤ 2 / δ := div_le_div_of_nonneg_left zero_le_two hδ hxy_ge
        _ ≤ M := hM1
    · have hsq : 1 / δ ^ 2 ≤ M ^ 2 := by
        rw [show 1 / δ ^ 2 = (1 / δ) ^ 2 by rw [div_pow, one_pow]]
        exact pow_le_pow_left₀ (by positivity) hM3 2
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
        Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_of_pos hb]
      calc 1 / ‖x₀ - y‖ ^ 2 * |⟪u, v⟫|
          ≤ 1 / δ ^ 2 * (‖u‖ * ‖v‖) :=
            mul_le_mul (one_div_le_one_div_of_le (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hxy_ge 2))
              (abs_real_inner_le_norm u v) (abs_nonneg _) (by positivity)
        _ ≤ M ^ 2 * ‖u‖ * ‖v‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (norm_nonneg u)) (norm_nonneg v)
  refine ⟨C_K, M_K, hCK, hMK, ?_, ?_⟩
  · intro m r y hr hy
    obtain ⟨ha, hb, hL1, hQ1, hL2, hQ2⟩ := hLQ_bd r y hr hy
    have hpk_nn : 0 ≤ pK n s r x₀ y := by
      unfold pK; have := cns_pos hn hs0 hs1
      have : 0 ≤ ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y, hr.1]
      positivity
    unfold pTMLM
    rw [norm_smul, Real.norm_of_nonneg hpk_nn, mul_comm (pK n s r x₀ y)]
    refine mul_le_mul_of_nonneg_right ?_ hpk_nn
    calc ‖∑ p : Fin (m + 1), reindexMLM (Nat.le_of_lt_succ p.2)
            (tensorMLM (pqMLM s p.1 _ _) (pqMLM (-(n : ℝ) / 2) (m - p.1) _ _))‖
        ≤ ∑ p : Fin (m + 1), ‖reindexMLM (Nat.le_of_lt_succ p.2)
            (tensorMLM (pqMLM s p.1 _ _) (pqMLM (-(n : ℝ) / 2) (m - p.1) _ _))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p : Fin (m + 1), (C_K * (8 * M) ^ m) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [reindexMLM, ContinuousMultilinearMap.norm_domDomCongr]
          refine (tensorMLM_norm_le _ _).trans ?_
          have hp1 := powQuadMLM_norm_le s hC₁.le hM.le hch₁ hL1 hQ1 p.1
          have hp2 := powQuadMLM_norm_le (-(n : ℝ) / 2) hC₂.le hM.le hch₂ hL2 hQ2 (m - p.1)
          calc ‖pqMLM s p.1 _ _‖ * ‖pqMLM (-(n : ℝ) / 2) (m - p.1) _ _‖
              ≤ (C₁ * (8 * M) ^ p.1) * (C₂ * (8 * M) ^ (m - p.1)) :=
                mul_le_mul hp1 hp2 (norm_nonneg _) (by positivity)
            _ = (C₁ * C₂) * ((8 * M) ^ p.1 * (8 * M) ^ (m - p.1)) := by ring
            _ = C_K * (8 * M) ^ m := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)]
      _ = ((m + 1 : ℕ) : ℝ) * (C_K * (8 * M) ^ m) := by simp [Finset.sum_const]
      _ ≤ (2 : ℝ) ^ m * (C_K * (8 * M) ^ m) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Nat.succ_le_of_lt Nat.lt_two_pow_self : m + 1 ≤ 2 ^ m)
      _ = C_K * M_K ^ m := by
          simp only [M_K]; rw [mul_pow, mul_pow, show (16 : ℝ) ^ m = 2 ^ m * 8 ^ m by rw [← mul_pow]; norm_num]; ring
  · intro r y hr hy h hh
    obtain ⟨ha, hb, hL1, hQ1, hL2, hQ2⟩ := hLQ_bd r y hr hy
    have hh16 : ‖h‖ < 1 / (16 * M) := by
      have h1 : 1 / (2 * M_K) ≤ 1 / (16 * M) := by
        simp only [M_K]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact lt_of_lt_of_le hh h1
    let a := r ^ 2 - ‖x₀‖ ^ 2
    let b := ‖x₀ - y‖ ^ 2
    let L₁ : Space n →L[ℝ] ℝ := (-2 / a) • innerSL ℝ x₀
    let Q₁ : Space n →L[ℝ] Space n →L[ℝ] ℝ := (-1 / a) • innerSL ℝ
    let L₂ : Space n →L[ℝ] ℝ := (2 / b) • innerSL ℝ (x₀ - y)
    let Q₂ : Space n →L[ℝ] Space n →L[ℝ] ℝ := (1 / b) • innerSL ℝ
    have hS1 := powQuadMLM_hasSum s hM hL1 hQ1 hh16
    have hS2 := powQuadMLM_hasSum (-(n : ℝ) / 2) hM hL2 hQ2 hh16
    have hnorm1 : Summable (fun p : ℕ => ‖pqMLM s p L₁ Q₁ (fun _ => h)‖) := by
      have hgeom : Summable (fun p : ℕ => C₁ * (1 / 2 : ℝ) ^ p) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left C₁
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hgeom
      calc ‖pqMLM s p L₁ Q₁ (fun _ => h)‖
          ≤ ‖pqMLM s p L₁ Q₁‖ * ∏ _i : Fin p, ‖h‖ := (pqMLM s p L₁ Q₁).le_opNorm _
        _ ≤ (C₁ * (8 * M) ^ p) * (1 / (16 * M)) ^ p := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact mul_le_mul (powQuadMLM_norm_le s hC₁.le hM.le hch₁ hL1 hQ1 p)
              (pow_le_pow_left₀ (norm_nonneg h) hh16.le p) (by positivity) (by positivity)
        _ = C₁ * (1 / 2 : ℝ) ^ p := by
            rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hM.ne']; ring
    have hnorm2 : Summable (fun q : ℕ => ‖pqMLM (-(n : ℝ) / 2) q L₂ Q₂ (fun _ => h)‖) := by
      have hgeom : Summable (fun q : ℕ => C₂ * (1 / 2 : ℝ) ^ q) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left C₂
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hgeom
      calc ‖pqMLM (-(n : ℝ) / 2) q L₂ Q₂ (fun _ => h)‖
          ≤ ‖pqMLM (-(n : ℝ) / 2) q L₂ Q₂‖ * ∏ _i : Fin q, ‖h‖ := (pqMLM _ q L₂ Q₂).le_opNorm _
        _ ≤ (C₂ * (8 * M) ^ q) * (1 / (16 * M)) ^ q := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact mul_le_mul (powQuadMLM_norm_le (-(n : ℝ) / 2) hC₂.le hM.le hch₂ hL2 hQ2 q)
              (pow_le_pow_left₀ (norm_nonneg h) hh16.le q) (by positivity) (by positivity)
        _ = C₂ * (1 / 2 : ℝ) ^ q := by
            rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hM.ne']; ring
    have hcauchy_tsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm1 hnorm2
    have hcauchy := (summable_norm_sum_mul_antidiagonal_of_summable_norm hnorm1 hnorm2).of_norm.hasSum
    rw [← hcauchy_tsum, hS1.tsum_eq, hS2.tsum_eq] at hcauchy
    have hhh : ((innerSL ℝ : Space n →L[ℝ] Space n →L[ℝ] ℝ) h) h = ‖h‖ ^ 2 := by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    have hfac1 : 1 + L₁ h + Q₁ h h = (r ^ 2 - ‖x₀ + h‖ ^ 2) / a := by
      simp only [L₁, Q₁, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, a]
      rw [hhh, norm_add_sq_real]
      field_simp [ha.ne']; ring
    have hfac2 : 1 + L₂ h + Q₂ h h = ‖x₀ + h - y‖ ^ 2 / b := by
      simp only [L₂, Q₂, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, b]
      rw [hhh, show x₀ + h - y = (x₀ - y) + h by abel, norm_add_sq_real, eq_div_iff hb.ne']
      calc (1 + 2 / ‖x₀ - y‖ ^ 2 * ⟪x₀ - y, h⟫ + 1 / ‖x₀ - y‖ ^ 2 * ‖h‖ ^ 2) * ‖x₀ - y‖ ^ 2
          = ‖x₀ - y‖ ^ 2 + 2 * ⟪x₀ - y, h⟫ * (‖x₀ - y‖ ^ 2 / ‖x₀ - y‖ ^ 2) +
              ‖h‖ ^ 2 * (‖x₀ - y‖ ^ 2 / ‖x₀ - y‖ ^ 2) := by ring
        _ = ‖x₀ - y‖ ^ 2 + 2 * ⟪x₀ - y, h⟫ + ‖h‖ ^ 2 := by rw [div_self hb.ne']; ring
    have hfac1_pos : 0 < 1 + L₁ h + Q₁ h h := by
      have h1 : |L₁ h| ≤ 1 / 16 := (L₁.le_opNorm h).trans
        ((mul_le_mul hL1 hh16.le (norm_nonneg h) hM.le).trans_eq (by field_simp [hM.ne']))
      have h2 : |Q₁ h h| ≤ 1 / 256 := ((Q₁ h).le_opNorm h).trans
        ((mul_le_mul_of_nonneg_right (Q₁.le_opNorm h) (norm_nonneg h)).trans
          ((mul_le_mul (mul_le_mul hQ1 hh16.le (norm_nonneg h) (by positivity)) hh16.le (norm_nonneg h) (by positivity)).trans_eq
            (by field_simp [hM.ne']; ring)))
      linarith [neg_abs_le (L₁ h), neg_abs_le (Q₁ h h)]
    have hfac2_pos : 0 < 1 + L₂ h + Q₂ h h := by
      have h1 : |L₂ h| ≤ 1 / 16 := (L₂.le_opNorm h).trans
        ((mul_le_mul hL2 hh16.le (norm_nonneg h) hM.le).trans_eq (by field_simp [hM.ne']))
      have h2 : |Q₂ h h| ≤ 1 / 256 := ((Q₂ h).le_opNorm h).trans
        ((mul_le_mul_of_nonneg_right (Q₂.le_opNorm h) (norm_nonneg h)).trans
          ((mul_le_mul (mul_le_mul hQ2 hh16.le (norm_nonneg h) (by positivity)) hh16.le (norm_nonneg h) (by positivity)).trans_eq
            (by field_simp [hM.ne']; ring)))
      linarith [neg_abs_le (L₂ h), neg_abs_le (Q₂ h h)]
    have hprod_id : pK n s r x₀ y *
        ((1 + L₁ h + Q₁ h h) ^ s * (1 + L₂ h + Q₂ h h) ^ (-(n : ℝ) / 2)) =
        pK n s r (x₀ + h) y := by
      have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [norm_nonneg y, hr.1]
      have hdx_h : 0 < r ^ 2 - ‖x₀ + h‖ ^ 2 := by
        have := (div_pos_iff_of_pos_right ha).mp (hfac1 ▸ hfac1_pos); exact this
      have hxy_h : 0 < ‖x₀ + h - y‖ := by
        have hsq : 0 < ‖x₀ + h - y‖ ^ 2 := (div_pos_iff_of_pos_right hb).mp (hfac2 ▸ hfac2_pos)
        exact lt_of_le_of_ne (norm_nonneg _) (fun heq => by rw [← heq] at hsq; norm_num at hsq)
      have hxy0 : 0 < ‖x₀ - y‖ := lt_of_le_of_ne (norm_nonneg _) (fun heq => by rw [← heq] at hb; norm_num at hb)
      rw [hfac1, hfac2, Real.div_rpow hdx_h.le ha.le, Real.div_rpow (sq_nonneg _) hb.le]
      have hpow_b : ∀ z : Space n, 0 < ‖z‖ → (‖z‖ ^ 2) ^ (-(n : ℝ) / 2) = (‖z‖ ^ n)⁻¹ := fun z hz => by
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz.le, Nat.cast_ofNat,
          show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring, Real.rpow_neg hz.le, Real.rpow_natCast]
      rw [hpow_b _ hxy_h, show b ^ (-(n : ℝ) / 2) = (‖x₀ - y‖ ^ n)⁻¹ from hpow_b _ hxy0]
      unfold pK
      rw [Real.div_rpow ha.le hdy.le, Real.div_rpow hdx_h.le hdy.le]
      field_simp [(Real.rpow_pos_of_pos ha s).ne', (Real.rpow_pos_of_pos hdy s).ne',
        (pow_pos hxy0 n).ne', (pow_pos hxy_h n).ne']
    have hmul := hcauchy.mul_left (pK n s r x₀ y)
    rw [hprod_id] at hmul
    refine hmul.congr_fun fun m => ?_
    unfold pTMLM
    simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, ContinuousMultilinearMap.sum_apply,
      reindexMLM, ContinuousMultilinearMap.domDomCongr_apply, tensorMLM,
      MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk]
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q =>
      pqMLM s p L₁ Q₁ (fun _ => h) * pqMLM (-(n : ℝ) / 2) q L₂ Q₂ (fun _ => h)),
      ← Fin.sum_univ_eq_sum_range]
theorem analyticOnNhd_avgPoissonRep {n : ℕ} (hn : 0 < n) {s r₁ r₂ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {u : Space n → ℝ} (hu_wt : L1Wt n s u) :
    AnalyticOnNhd ℝ (avgPR n s r₁ r₂ u) (ball (0 : Space n) r₁) := by
  have hu_aem : AEStronglyMeasurable u volume := hasL1Weight_aestronglyMeasurable hu_wt
  let u_m : Space n → ℝ := hu_aem.mk u
  have hum_meas : Measurable u_m := hu_aem.stronglyMeasurable_mk.measurable
  have hu_eq_m : u =ᵐ[volume] u_m := hu_aem.ae_eq_mk
  have hum_wt : L1Wt n s u_m := hu_wt.congr (hu_eq_m.mono fun y hy => by dsimp only; rw [hy])
  have hrep_eq : avgPR n s r₁ r₂ u = avgPR n s r₁ r₂ u_m := by
    ext x; unfold avgPR; exact integral_congr_ae (hu_eq_m.mono fun y hy => by dsimp only; rw [hy])
  rw [hrep_eq]
  intro x₀ hx₀
  rw [mem_ball_zero_iff] at hx₀
  obtain ⟨C_K, M_K, hCK, hMK, hnorm_K, hsum_K⟩ := poissonTermMLM_bound_and_hasSum hn hs0 hs1 hr₁ h12 hx₀
  set r₀ := (‖x₀‖ + r₁) / 2
  have hr₀ : 0 < r₀ := by simp only [r₀]; linarith [norm_nonneg x₀]
  have h01 : r₀ < r₁ := by simp only [r₀]; linarith
  have hx₀_le : ‖x₀‖ ≤ r₀ := by simp only [r₀]; linarith
  obtain ⟨C_P, hCP, hbd_P⟩ := avgPoissonKernel_bound hn hs0 hs1 hr₀ h01 h12
  let μ : Measure (ℝ × Space n) := (volume.restrict (Ioo r₁ r₂)).prod volume
  let W : ℝ × Space n → ℝ := fun q =>
    if q.1 < ‖q.2‖ then pK n s q.1 x₀ q.2 * |u_m q.2| else 0
  have hW_meas : Measurable W := by
    have h1 : Measurable (fun q : ℝ × Space n => pK n s q.1 x₀ q.2) := by
      unfold pK; fun_prop
    exact (h1.mul (hum_meas.abs.comp measurable_snd)).ite
      (isOpen_lt continuous_fst (continuous_norm.comp continuous_snd)).measurableSet measurable_const
  have hW_nn : ∀ q : ℝ × Space n, q.1 ∈ Ioo r₁ r₂ → 0 ≤ W q := fun q hq => by
    unfold W; split_ifs with hry
    · unfold pK; have := cns_pos hn hs0 hs1
      have : 0 ≤ q.1 ^ 2 - ‖x₀‖ ^ 2 := by nlinarith [norm_nonneg x₀, hq.1]
      have : 0 ≤ ‖q.2‖ ^ 2 - q.1 ^ 2 := by nlinarith [norm_nonneg q.2, hq.1]
      positivity
    · exact le_rfl
  have hW_int : Integrable W μ := by
    rw [integrable_prod_iff' hW_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · by_cases hy1 : ‖y‖ ≤ r₁
      · exact integrableOn_zero.congr_fun
          (fun r hr => by simp [W, not_lt.mpr (le_trans hy1 hr.1.le)]) measurableSet_Ioo
      push Not at hy1
      set δ := r₁ - r₀
      have hδ : 0 < δ := sub_pos.mpr h01
      set M_y := cns n s * r₂ ^ (2 * s) / (δ ^ n * r₁ ^ s) * |u_m y|
      have hsub : IntegrableOn (fun r : ℝ => if r < ‖y‖ then M_y * (‖y‖ - r) ^ (-s) else 0) (Ioo r₁ r₂) := by
        have h0 : IntegrableOn (fun t : ℝ => t ^ (-s)) (Ioo 0 (‖y‖ - r₁)) :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)).1.mono_set Ioo_subset_Ioc_self
        have htr : IntegrableOn (fun r : ℝ => (‖y‖ - r) ^ (-s)) (Ioo r₁ ‖y‖) := by
          rw [← integrable_indicator_iff measurableSet_Ioo] at h0 ⊢
          refine (h0.comp_sub_left ‖y‖).congr (Eventually.of_forall fun r => ?_)
          by_cases hr : r ∈ Ioo r₁ ‖y‖
          · dsimp only
            rw [indicator_of_mem (show ‖y‖ - r ∈ Ioo 0 (‖y‖ - r₁) from ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩),
              indicator_of_mem hr]
          · dsimp only; rw [indicator_of_notMem (fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩), indicator_of_notMem hr]
        by_cases hmin : r₂ ≤ ‖y‖
        · exact IntegrableOn.congr_fun ((htr.mono_set (Ioo_subset_Ioo_right hmin)).const_mul M_y)
            (fun r hr => (if_pos (lt_of_lt_of_le hr.2 hmin)).symm) measurableSet_Ioo
        · push Not at hmin
          rw [← Ioo_union_Ico_eq_Ioo hy1 hmin.le]
          exact (IntegrableOn.congr_fun (htr.const_mul M_y) (fun r hr => (if_pos hr.2).symm) measurableSet_Ioo).union
            (IntegrableOn.congr_fun integrableOn_zero (fun r hr => (if_neg (not_lt.mpr hr.1)).symm) measurableSet_Ico)
      refine hsub.mono' (hW_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      simp only [W]
      split_ifs with hry
      · unfold pK; have hc := cns_pos hn hs0 hs1
        have hr₂ : 0 < r₂ := lt_trans hr₁ h12
        have hr0 : 0 < r := lt_trans hr₁ hr.1
        have hdx : 0 ≤ r ^ 2 - ‖x₀‖ ^ 2 := by nlinarith [norm_nonneg x₀, hr.1]
        have hdy : 0 < ‖y‖ ^ 2 - r ^ 2 := by nlinarith [hr0, hry]
        rw [Real.norm_of_nonneg (by positivity), Real.div_rpow hdx hdy.le]
        have h1 : (r ^ 2 - ‖x₀‖ ^ 2) ^ s ≤ r₂ ^ (2 * s) := by
          calc (r ^ 2 - ‖x₀‖ ^ 2) ^ s ≤ (r₂ ^ 2) ^ s :=
                Real.rpow_le_rpow hdx (by nlinarith [norm_nonneg x₀, hr.2]) hs0.le
            _ = r₂ ^ (2 * s) := by rw [← Real.rpow_natCast r₂ 2, ← Real.rpow_mul hr₂.le]; norm_cast
        have h2 : r₁ ^ s * (‖y‖ - r) ^ s ≤ (‖y‖ ^ 2 - r ^ 2) ^ s := by
          rw [← Real.mul_rpow hr₁.le (sub_pos.mpr hry).le]
          exact Real.rpow_le_rpow (by positivity) (by nlinarith [hr.1, hry, hr₁]) hs0.le
        have hxy : δ ≤ ‖x₀ - y‖ := by
          have := norm_sub_norm_le y x₀; rw [norm_sub_rev] at this; simp only [δ]; linarith
        calc cns n s * ((r ^ 2 - ‖x₀‖ ^ 2) ^ s / (‖y‖ ^ 2 - r ^ 2) ^ s) / ‖x₀ - y‖ ^ n * |u_m y|
            ≤ cns n s * (r₂ ^ (2 * s) / (r₁ ^ s * (‖y‖ - r) ^ s)) / δ ^ n * |u_m y| := by
              refine mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) ?_ (pow_pos hδ n)
                (pow_le_pow_left₀ hδ.le hxy n)) (abs_nonneg _)
              exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) h1 (by positivity) h2) hc.le
          _ = M_y * (‖y‖ - r) ^ (-s) := by
              simp only [M_y]; rw [Real.rpow_neg (sub_pos.mpr hry).le]; ring
      · simp
    · refine (hum_wt.norm.const_mul ((r₂ - r₁) * C_P)).mono'
        hW_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      have hnn : 0 ≤ ∫ r in Ioo r₁ r₂, ‖W (r, y)‖ := setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have heq : ∫ r in Ioo r₁ r₂, ‖W (r, y)‖ = (r₂ - r₁) * (avgPK n s r₁ r₂ x₀ y * |u_m y|) := by
        have h1 : ∀ r ∈ Ioo r₁ r₂, ‖W (r, y)‖ = (if r < ‖y‖ then pK n s r x₀ y else 0) * |u_m y| := fun r hr => by
          rw [Real.norm_of_nonneg (hW_nn (r, y) hr)]; unfold W; split_ifs <;> simp
        rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_mul_const]
        unfold avgPK; field_simp [(sub_pos.mpr h12).ne']
      rw [heq]
      have hd : 0 < 1 + ‖y‖ ^ ((n : ℝ) + 2 * s) := by
        have := Real.rpow_nonneg (norm_nonneg y) ((n : ℝ) + 2 * s); linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hd]
      calc (r₂ - r₁) * (avgPK n s r₁ r₂ x₀ y * |u_m y|)
          ≤ (r₂ - r₁) * ((C_P / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) * |u_m y|) := by
            gcongr; exact (hbd_P x₀ y hx₀_le).2
        _ = (r₂ - r₁) * C_P * (|u_m y| / (1 + ‖y‖ ^ ((n : ℝ) + 2 * s))) := by ring
  set I₀ := (1 / (r₂ - r₁)) * ∫ q, W q ∂μ
  have hI₀_nn : 0 ≤ I₀ := mul_nonneg (by positivity) (integral_nonneg_of_ae (by
    have hae : ∀ᵐ q ∂μ, q.1 ∈ Ioo r₁ r₂ := by
      rw [show μ = Measure.restrict (volume.prod volume) (Ioo r₁ r₂ ×ˢ univ) by
        rw [← Measure.prod_restrict, Measure.restrict_univ]]
      exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ h => h.1
    exact hae.mono fun q hq => hW_nn q hq))
  let F : (m : ℕ) → (Fin m → Space n) → (ℝ × Space n) → ℝ := fun m v q =>
    if q.1 < ‖q.2‖ then u_m q.2 * pTMLM n s x₀ m q.1 q.2 v else 0
  have hF_int : ∀ (m : ℕ) (v : Fin m → Space n), Integrable (F m v) μ := fun m v => by
    have hm : Measurable (F m v) :=
      ((hum_meas.comp measurable_snd).mul (poissonTermMLM_measurable_apply s x₀ m v)).ite
        (isOpen_lt continuous_fst (continuous_norm.comp continuous_snd)).measurableSet measurable_const
    refine (hW_int.const_mul (C_K * M_K ^ m * ∏ i : Fin m, ‖v i‖)).mono' hm.aestronglyMeasurable ?_
    have hae : ∀ᵐ q ∂μ, q.1 ∈ Ioo r₁ r₂ := by
      rw [show μ = Measure.restrict (volume.prod volume) (Ioo r₁ r₂ ×ˢ univ) by
        rw [← Measure.prod_restrict, Measure.restrict_univ]]
      exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ h => h.1
    filter_upwards [hae] with q hq
    simp only [F, W]
    split_ifs with hry
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 := (pTMLM n s x₀ m q.1 q.2).le_opNorm v
      have h2 := hnorm_K m q.1 q.2 hq hry
      calc |u_m q.2| * |pTMLM n s x₀ m q.1 q.2 v|
          ≤ |u_m q.2| * ((C_K * M_K ^ m * pK n s q.1 x₀ q.2) * ∏ i : Fin m, ‖v i‖) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
              (abs_nonneg _)
        _ = C_K * M_K ^ m * (∏ i : Fin m, ‖v i‖) * (pK n s q.1 x₀ q.2 * |u_m q.2|) := by ring
    · simp
  let P : FormalMultilinearSeries ℝ (Space n) ℝ := fun m =>
    MultilinearMap.mkContinuous
      { toFun := fun v => (1 / (r₂ - r₁)) * ∫ q, F m v q ∂μ
        map_update_add' := fun v k a b => by
          rw [← mul_add, ← integral_add (hF_int m _) (hF_int m _)]
          congr 2; ext q; simp only [F]
          split_ifs
          · rw [ContinuousMultilinearMap.map_update_add, mul_add]
          · simp
        map_update_smul' := fun v k c a => by
          simp only [smul_eq_mul]
          conv_rhs => rw [← mul_assoc, mul_comm c, mul_assoc, ← integral_const_mul]
          congr 2; ext q; simp only [F]
          split_ifs
          · rw [ContinuousMultilinearMap.map_update_smul, smul_eq_mul]; ring
          · simp }
      (C_K * I₀ * M_K ^ m)
      (fun v => by
        dsimp only [MultilinearMap.coe_mk]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (r₂ - r₁))]
        have hdom_int : Integrable (fun q => (C_K * M_K ^ m * ∏ i : Fin m, ‖v i‖) * W q) μ :=
          hW_int.const_mul _
        have hae : ∀ᵐ q ∂μ, ‖F m v q‖ ≤ (C_K * M_K ^ m * ∏ i : Fin m, ‖v i‖) * W q := by
          have hae1 : ∀ᵐ q ∂μ, q.1 ∈ Ioo r₁ r₂ := by
            rw [show μ = Measure.restrict (volume.prod volume) (Ioo r₁ r₂ ×ˢ univ) by
              rw [← Measure.prod_restrict, Measure.restrict_univ]]
            exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ h => h.1
          filter_upwards [hae1] with q hq
          simp only [F, W]; split_ifs with hry
          · rw [Real.norm_eq_abs, abs_mul]
            have h1 := (pTMLM n s x₀ m q.1 q.2).le_opNorm v
            have h2 := hnorm_K m q.1 q.2 hq hry
            calc |u_m q.2| * |pTMLM n s x₀ m q.1 q.2 v|
                ≤ |u_m q.2| * ((C_K * M_K ^ m * pK n s q.1 x₀ q.2) * ∏ i : Fin m, ‖v i‖) :=
                  mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
                    (abs_nonneg _)
              _ = C_K * M_K ^ m * (∏ i : Fin m, ‖v i‖) * (pK n s q.1 x₀ q.2 * |u_m q.2|) := by ring
          · simp
        have hle := (norm_integral_le_integral_norm _).trans (integral_mono_ae (hF_int m v).norm hdom_int hae)
        rw [integral_const_mul] at hle
        rw [← Real.norm_eq_abs]
        calc (1 / (r₂ - r₁)) * ‖∫ q, F m v q ∂μ‖
            ≤ (1 / (r₂ - r₁)) * ((C_K * M_K ^ m * ∏ i : Fin m, ‖v i‖) * ∫ q, W q ∂μ) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = C_K * I₀ * M_K ^ m * ∏ i : Fin m, ‖v i‖ := by simp only [I₀]; ring)
  set ρ : NNReal := ⟨min (1 / (2 * M_K)) (r₀ - ‖x₀‖), le_min (by positivity) (by linarith)⟩
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by
    change 0 < min (1 / (2 * M_K)) (r₀ - ‖x₀‖)
    exact lt_min (by positivity) (by simp only [r₀]; linarith)
  have hρ_enn_pos : (0 : ℝ≥0∞) < (ρ : ℝ≥0∞) := by exact_mod_cast hρ_pos
  have hP_norm : ∀ m : ℕ, ‖P m‖ ≤ C_K * I₀ * M_K ^ m := fun m =>
    MultilinearMap.mkContinuous_norm_le _ (by positivity) _
  have hrad_le : (ρ : ℝ≥0∞) ≤ P.radius := by
    refine P.le_radius_of_bound (C_K * I₀) fun m => ?_
    have hρM : (ρ : ℝ) * M_K ≤ 1 := by
      have hle : (ρ : ℝ) ≤ 1 / (2 * M_K) := min_le_left _ _
      calc (ρ : ℝ) * M_K ≤ (1 / (2 * M_K)) * M_K := mul_le_mul_of_nonneg_right hle hMK.le
        _ = 1 / 2 := by field_simp [hMK.ne']
        _ ≤ 1 := by norm_num
    calc ‖P m‖ * (ρ : ℝ) ^ m ≤ (C_K * I₀ * M_K ^ m) * (ρ : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (hP_norm m) (by positivity)
      _ = C_K * I₀ * ((ρ : ℝ) * M_K) ^ m := by rw [mul_pow]; ring
      _ ≤ C_K * I₀ * 1 ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρM m) (by positivity)
      _ = C_K * I₀ := by rw [one_pow, mul_one]
  have hfps : HasFPowerSeriesOnBall (avgPR n s r₁ r₂ u_m) P x₀ (ρ : ℝ≥0∞) :=
    { r_le := hrad_le
      r_pos := hρ_enn_pos
      hasSum := fun {h} hh => by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hh
        have hh_lt : ‖h‖ < (ρ : ℝ) := by exact_mod_cast hh
        have hh_MK : ‖h‖ < 1 / (2 * M_K) := lt_of_lt_of_le hh_lt (min_le_left _ _)
        have hh_r₀ : ‖x₀ + h‖ ≤ r₀ := by
          have h1 : ‖h‖ < r₀ - ‖x₀‖ := lt_of_lt_of_le hh_lt (min_le_right _ _)
          calc ‖x₀ + h‖ ≤ ‖x₀‖ + ‖h‖ := norm_add_le _ _
            _ ≤ r₀ := by linarith
        have hsum_norm : Summable (fun m : ℕ => ∫ q, ‖F m (fun _ => h) q‖ ∂μ) := by
          have hgeom : Summable (fun m : ℕ => (C_K * ∫ q, W q ∂μ) * (1 / 2 : ℝ) ^ m) :=
            (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
          refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_) hgeom
          have hdom_m : Integrable (fun q => (C_K * (1 / 2 : ℝ) ^ m) * W q) μ := hW_int.const_mul _
          have hae_m : ∀ᵐ q ∂μ, ‖F m (fun _ => h) q‖ ≤ (C_K * (1 / 2 : ℝ) ^ m) * W q := by
            have hae1 : ∀ᵐ q ∂μ, q.1 ∈ Ioo r₁ r₂ := by
              rw [show μ = Measure.restrict (volume.prod volume) (Ioo r₁ r₂ ×ˢ univ) by
                rw [← Measure.prod_restrict, Measure.restrict_univ]]
              exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ h => h.1
            filter_upwards [hae1] with q hq
            simp only [F, W]; split_ifs with hry
            · rw [Real.norm_eq_abs, abs_mul]
              have h1 := (pTMLM n s x₀ m q.1 q.2).le_opNorm (fun _ : Fin m => h)
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
              have h2 := hnorm_K m q.1 q.2 hq hry
              have hMK_h : M_K * ‖h‖ ≤ 1 / 2 := by
                calc M_K * ‖h‖ ≤ M_K * (1 / (2 * M_K)) := mul_le_mul_of_nonneg_left hh_MK.le hMK.le
                  _ = 1 / 2 := by field_simp [hMK.ne']
              calc |u_m q.2| * |pTMLM n s x₀ m q.1 q.2 (fun _ => h)|
                  ≤ |u_m q.2| * ((C_K * M_K ^ m * pK n s q.1 x₀ q.2) * ‖h‖ ^ m) :=
                    mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (abs_nonneg _)
                _ = C_K * (M_K * ‖h‖) ^ m * (pK n s q.1 x₀ q.2 * |u_m q.2|) := by rw [mul_pow]; ring
                _ ≤ C_K * (1 / 2 : ℝ) ^ m * (pK n s q.1 x₀ q.2 * |u_m q.2|) := by
                    gcongr
                    exact hW_nn q hq |>.trans_eq (by simp [W, if_pos hry])
            · simp
          refine (integral_mono_ae (hF_int m _).norm hdom_m hae_m).trans_eq ?_
          rw [integral_const_mul]; ring
        have htsum_int := (hasSum_integral_of_summable_integral_norm
          (fun m => hF_int m (fun _ => h)) hsum_norm).mul_left (1 / (r₂ - r₁))
        have hae_tsum : (fun q : ℝ × Space n => ∑' m : ℕ, F m (fun _ => h) q) =ᵐ[μ]
            fun q => (if q.1 < ‖q.2‖ then pK n s q.1 (x₀ + h) q.2 else 0) * u_m q.2 := by
          have hae1 : ∀ᵐ q ∂μ, q.1 ∈ Ioo r₁ r₂ := by
            rw [show μ = Measure.restrict (volume.prod volume) (Ioo r₁ r₂ ×ˢ univ) by
              rw [← Measure.prod_restrict, Measure.restrict_univ]]
            exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ h => h.1
          filter_upwards [hae1] with q hq
          by_cases hry : q.1 < ‖q.2‖
          · simp only [F, if_pos hry]
            rw [((hsum_K q.1 q.2 hq hry h hh_MK).mul_left (u_m q.2)).tsum_eq, mul_comm]
          · simp [F, if_neg hry]
        have hG_int : Integrable (fun q : ℝ × Space n =>
            (if q.1 < ‖q.2‖ then pK n s q.1 (x₀ + h) q.2 else 0) * u_m q.2) μ := by
          have hmeas_G : Measurable (fun q : ℝ × Space n =>
              (if q.1 < ‖q.2‖ then pK n s q.1 (x₀ + h) q.2 else 0) * u_m q.2) := by
            have h1 : Measurable (fun q : ℝ × Space n => pK n s q.1 (x₀ + h) q.2) := by
              unfold pK; fun_prop
            exact (h1.ite (isOpen_lt continuous_fst (continuous_norm.comp continuous_snd)).measurableSet
              measurable_const).mul (hum_meas.comp measurable_snd)
          refine (hW_int.const_mul (2 * C_K)).mono' hmeas_G.aestronglyMeasurable ?_
          filter_upwards [hae_tsum, show ∀ᵐ q ∂μ, q.1 ∈ Ioo r₁ r₂ by
            rw [show μ = Measure.restrict (volume.prod volume) (Ioo r₁ r₂ ×ˢ univ) by
              rw [← Measure.prod_restrict, Measure.restrict_univ]]
            exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ h => h.1] with q hq_eq hq_r
          rw [← hq_eq]
          by_cases hry : q.1 < ‖q.2‖
          · have hterm : ∀ m : ℕ, ‖F m (fun _ => h) q‖ ≤ C_K * W q * (1 / 2 : ℝ) ^ m := fun m => by
              simp only [F, W, if_pos hry, Real.norm_eq_abs, abs_mul]
              have h1 := (pTMLM n s x₀ m q.1 q.2).le_opNorm (fun _ : Fin m => h)
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
              have h2 := hnorm_K m q.1 q.2 hq_r hry
              have hMK_h : M_K * ‖h‖ ≤ 1 / 2 := by
                calc M_K * ‖h‖ ≤ M_K * (1 / (2 * M_K)) := mul_le_mul_of_nonneg_left hh_MK.le hMK.le
                  _ = 1 / 2 := by field_simp [hMK.ne']
              calc |u_m q.2| * |pTMLM n s x₀ m q.1 q.2 (fun _ => h)|
                  ≤ |u_m q.2| * ((C_K * M_K ^ m * pK n s q.1 x₀ q.2) * ‖h‖ ^ m) :=
                    mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (abs_nonneg _)
                _ = C_K * (pK n s q.1 x₀ q.2 * |u_m q.2|) * (M_K * ‖h‖) ^ m := by rw [mul_pow]; ring
                _ ≤ C_K * (pK n s q.1 x₀ q.2 * |u_m q.2|) * (1 / 2 : ℝ) ^ m := by
                    have hW_pos : 0 ≤ pK n s q.1 x₀ q.2 * |u_m q.2| := by
                      have h := hW_nn q hq_r; simp only [W, if_pos hry] at h; exact h
                    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMK_h m)
                      (mul_nonneg hCK.le hW_pos)
            have hsum_q : Summable (fun m : ℕ => ‖F m (fun _ => h) q‖) :=
              Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
                ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)
            calc ‖∑' m : ℕ, F m (fun _ => h) q‖
                ≤ ∑' m : ℕ, ‖F m (fun _ => h) q‖ := norm_tsum_le_tsum_norm hsum_q
              _ ≤ ∑' m : ℕ, (C_K * W q * (1 / 2 : ℝ) ^ m) :=
                  Summable.tsum_le_tsum hterm hsum_q
                    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)
              _ = (C_K * W q) * (1 - 1 / 2 : ℝ)⁻¹ := by
                  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
              _ = 2 * C_K * W q := by norm_num; ring
          · simp [F, W, if_neg hry]
        have hval_eq : (1 / (r₂ - r₁)) * ∫ q, (∑' m : ℕ, F m (fun _ => h) q) ∂μ =
            avgPR n s r₁ r₂ u_m (x₀ + h) := by
          rw [integral_congr_ae hae_tsum, integral_prod_symm _ hG_int, ← integral_const_mul]
          unfold avgPR avgPK
          congr 1; ext y
          dsimp only
          rw [integral_mul_const]; ring
        rw [hval_eq] at htsum_int
        exact htsum_int }
  exact hfps.analyticAt
lemma eqOn_open_of_continuousOn_ae_eq {n : ℕ} {f g : Space n → ℝ} {U : Set (Space n)}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[volume.restrict U] g) : EqOn f g U := by
  intro x hx
  by_contra hne
  let V := U ∩ {y : Space n | f y ≠ g y}
  have hV_open : IsOpen V := by
    have hcont : ContinuousOn (fun y => f y - g y) U := hf.sub hg
    have hpre : V = U ∩ (fun y => f y - g y) ⁻¹' {t : ℝ | t ≠ 0} := by
      ext y; simp [V, sub_ne_zero]
    rw [hpre]
    exact hcont.isOpen_inter_preimage hU isOpen_ne
  have hxV : x ∈ V := ⟨hx, hne⟩
  have hpos : 0 < volume V := hV_open.measure_pos volume ⟨x, hxV⟩
  have hzero : volume V = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet, ae_iff] at hae
    have hset : V = {a | ¬(a ∈ U → f a = g a)} := by ext y; simp [V, Classical.not_imp]
    rw [hset]; exact hae
  exact hpos.ne' hzero
theorem analytic_of_weak_fractional_harmonic {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : Space n → ℝ}
    (hu_wt : L1Wt n s u)
    (hu_weak : ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : Space n) 1 →
      (∫ x, u x * testFractionalLaplacian s φ x) = 0) :
    ∃ v : Space n → ℝ, AnalyticOnNhd ℝ v (Metric.ball (0 : Space n) 1) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : Space n) 1)] v := by
  let r₀ : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  let r₁ : ℕ → ℝ := fun k => 1 - 1 / (2 * ((k : ℝ) + 2))
  let r₂ : ℕ → ℝ := fun k => 1 - 1 / (4 * ((k : ℝ) + 2))
  have hr₀_pos : ∀ k, 0 < r₀ k := fun k => by
    simp only [r₀]; rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h01 : ∀ k, r₀ k < r₁ k := fun k => by
    simp only [r₀, r₁]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h12 : ∀ k, r₁ k < r₂ k := fun k => by
    simp only [r₁, r₂]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr₂_lt : ∀ k, r₂ k < 1 := fun k => by
    simp only [r₂]; linarith [show (0 : ℝ) < 1 / (4 * ((k : ℝ) + 2)) by positivity]
  have hr₀_mono : Monotone r₀ := fun j k hjk => by
    simp only [r₀]; gcongr
  let vk : ℕ → Space n → ℝ := fun k => avgPR n s (r₁ k) (r₂ k) u
  have hvk_ana : ∀ k, AnalyticOnNhd ℝ (vk k) (ball (0 : Space n) (r₁ k)) := fun k =>
    analyticOnNhd_avgPoissonRep hn hs0 hs1 (lt_trans (hr₀_pos k) (h01 k)) (h12 k) hu_wt
  have hvk_ae : ∀ k, u =ᵐ[volume.restrict (ball (0 : Space n) (r₀ k))] vk k := fun k =>
    (ae_eq_avgPoissonRep_on_ball hn hs0 hs1 (hr₀_pos k) (h01 k) (h12 k) (hr₂_lt k) hu_wt hu_weak).2
  have hvk_agree : ∀ j k : ℕ, ∀ x ∈ ball (0 : Space n) (r₀ (min j k)), vk j x = vk k x := by
    intro j k x hx
    have hsub_j : ball (0 : Space n) (r₀ (min j k)) ⊆ ball (0 : Space n) (r₀ j) :=
      ball_subset_ball (hr₀_mono (min_le_left j k))
    have hsub_k : ball (0 : Space n) (r₀ (min j k)) ⊆ ball (0 : Space n) (r₀ k) :=
      ball_subset_ball (hr₀_mono (min_le_right j k))
    have hae_j : u =ᵐ[volume.restrict (ball (0 : Space n) (r₀ (min j k)))] vk j :=
      ae_restrict_of_ae_restrict_of_subset hsub_j (hvk_ae j)
    have hae_k : u =ᵐ[volume.restrict (ball (0 : Space n) (r₀ (min j k)))] vk k :=
      ae_restrict_of_ae_restrict_of_subset hsub_k (hvk_ae k)
    have hcont_j : ContinuousOn (vk j) (ball (0 : Space n) (r₀ (min j k))) :=
      (hvk_ana j).continuousOn.mono (hsub_j.trans (ball_subset_ball (h01 j).le))
    have hcont_k : ContinuousOn (vk k) (ball (0 : Space n) (r₀ (min j k))) :=
      (hvk_ana k).continuousOn.mono (hsub_k.trans (ball_subset_ball (h01 k).le))
    exact eqOn_open_of_continuousOn_ae_eq isOpen_ball hcont_j hcont_k (hae_j.symm.trans hae_k) hx
  let v : Space n → ℝ := fun x =>
    if ‖x‖ < 1 then vk (Nat.ceil (1 / (1 - ‖x‖))) x else 0
  have hv_eq_vk : ∀ k : ℕ, ∀ x ∈ ball (0 : Space n) (r₀ k), v x = vk k x := by
    intro k x hx
    rw [mem_ball_zero_iff] at hx
    have hx1 : ‖x‖ < 1 := lt_trans hx (lt_trans (h01 k) (lt_trans (h12 k) (hr₂_lt k)))
    simp only [v, if_pos hx1]
    set kx := Nat.ceil (1 / (1 - ‖x‖))
    have hkx : ‖x‖ < r₀ kx := by
      simp only [r₀]
      have h1 : 1 / (1 - ‖x‖) ≤ (kx : ℝ) := Nat.le_ceil _
      have h2 : 1 / (1 - ‖x‖) < (kx : ℝ) + 2 := by linarith
      have h3 : 1 / ((kx : ℝ) + 2) < 1 - ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (sub_pos.mpr hx1)).mp h2
        linarith
      linarith
    have hmem_min : x ∈ ball (0 : Space n) (r₀ (min kx k)) := by
      rw [mem_ball_zero_iff]
      rcases le_total kx k with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    exact hvk_agree kx k x hmem_min
  refine ⟨v, ?_, ?_⟩
  ·
    intro x hx
    rw [mem_ball_zero_iff] at hx
    set k := Nat.ceil (1 / (1 - ‖x‖))
    have hxk : x ∈ ball (0 : Space n) (r₀ k) := by
      rw [mem_ball_zero_iff]; simp only [r₀]
      have h1 : 1 / (1 - ‖x‖) < (k : ℝ) + 2 := by linarith [Nat.le_ceil (1 / (1 - ‖x‖))]
      have h2 : 1 / ((k : ℝ) + 2) < 1 - ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (sub_pos.mpr hx)).mp h1]
      linarith
    have ha : AnalyticAt ℝ (vk k) x := hvk_ana k x (ball_subset_ball (h01 k).le hxk)
    refine ha.congr ?_
    filter_upwards [isOpen_ball.mem_nhds hxk] with y hy
    exact (hv_eq_vk k y hy).symm
  ·
    have hcov : ball (0 : Space n) 1 ⊆ ⋃ k : ℕ, ball (0 : Space n) (r₀ k) := by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      refine mem_iUnion.mpr ⟨Nat.ceil (1 / (1 - ‖x‖)), ?_⟩
      rw [mem_ball_zero_iff]; simp only [r₀]
      have h1 : 1 / (1 - ‖x‖) < ((Nat.ceil (1 / (1 - ‖x‖)) : ℕ) : ℝ) + 2 := by
        linarith [Nat.le_ceil (1 / (1 - ‖x‖))]
      have h2 : 1 / (((Nat.ceil (1 / (1 - ‖x‖)) : ℕ) : ℝ) + 2) < 1 - ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (sub_pos.mpr hx)).mp h1]
      linarith
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff]
    refine measure_mono_null (t := ⋃ k : ℕ, {x ∈ ball (0 : Space n) (r₀ k) | u x ≠ v x}) ?_ ?_
    · intro x hx
      simp only [mem_setOf_eq, Classical.not_imp] at hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hx.1)
      exact mem_iUnion.mpr ⟨k, hk, hx.2⟩
    · refine measure_iUnion_null fun k => ?_
      have hae_k : u =ᵐ[volume.restrict (ball (0 : Space n) (r₀ k))] v :=
        (hvk_ae k).trans ((ae_restrict_mem measurableSet_ball).mono fun x hx => (hv_eq_vk k x hx).symm)
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball, ae_iff] at hae_k
      have hset : {x ∈ ball (0 : Space n) (r₀ k) | u x ≠ v x} =
          {a | ¬(a ∈ ball (0 : Space n) (r₀ k) → u a = v a)} := by ext x; simp [Classical.not_imp]
      rw [hset]; exact hae_k
end Mod5

end OMA.Mo500179

theorem OMA.solution : type_of% @OMA.S_mo_500179.main := by
  intro n hn s hs0 hs1 u hu_wt hu_weak
  exact OMA.Mo500179.analytic_of_weak_fractional_harmonic hn hs0 hs1 hu_wt
    (fun φ h1 h2 h3 => (hu_weak φ h1 h2 h3).2.2)
