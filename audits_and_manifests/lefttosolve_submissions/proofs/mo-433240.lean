import OMAStatements.S_mo_433240

/-!
# Smoothness of `C¹` Pseudo-Riemannian Isometries (`mo-433240`)

Author: Stylianos Iordanis, National Technical University of Athens (NTUA),
ORCID 0000-0002-1217-5591, stjordanis@mail.ntua.gr.

We prove that every `C¹` diffeomorphism preserving a smooth pseudo-Riemannian metric
of arbitrary signature on a smooth manifold without boundary is `C^∞`:
1. Compactly supported `C^∞` mollifiers, weak partial derivatives, and Nirenberg
   characterization of `W^{1,2}` and `C¹`.
2. Local orthonormalization and partial graph swap transforming a `C¹` pseudo-Riemannian
   isometry into a `C¹` Riemannian isometry `H` satisfying `div(cof(DH - S)) = 0`.
3. Nirenberg difference-quotient `W^{2,2}` regularity for `H`, smooth mollified transfer
   back to `f ∈ C¹ ∩ W^{2,2}`, weak Koszul formula expressing `∂_k ∂_j f^γ` continuously
   in terms of `Df`, and inductive `C^{m+1} → C^{m+2}` bootstrap to `C^∞`.
4. Local chart pullback and manifold assembly.
-/

namespace OMA.P_mo_433240

section Mod1
open Filter Topology Set Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology Convolution ENNReal RealInnerProductSpace
abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def eVec {n : ℕ} (i : Fin n) : Coord n :=
  EuclideanSpace.single i (1 : ℝ)
@[simp] lemma eVec_apply {n : ℕ} (i j : Fin n) :
    eVec i j = if j = i then (1 : ℝ) else 0 := by
  simp [eVec]
@[simp] lemma norm_eVec {n : ℕ} (i : Fin n) : ‖eVec i‖ = 1 := by
  simp [eVec]
lemma coord_eq_sum_eVec {n : ℕ} (v : Coord n) :
    v = ∑ i : Fin n, v i • eVec i := by
  ext j
  simp [eVec, Pi.single_apply]
lemma abs_coord_le_norm {n : ℕ} (x : Coord n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
noncomputable instance instNACGLin (d : ℕ) : NormedAddCommGroup (Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable instance instNSLin (d : ℕ) : NormedSpace ℝ (Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable instance instNACGBilin (d : ℕ) :
    NormedAddCommGroup (Coord d →L[ℝ] Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable instance instNSBilin (d : ℕ) :
    NormedSpace ℝ (Coord d →L[ℝ] Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable instance instNACGTrilin (d : ℕ) :
    NormedAddCommGroup (Coord d →L[ℝ] Coord d →L[ℝ] Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable instance instNSTrilin (d : ℕ) :
    NormedSpace ℝ (Coord d →L[ℝ] Coord d →L[ℝ] Coord d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
section PartialDerivs
variable {n : ℕ}
noncomputable def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin n) (u : Coord n → E) (x : Coord n) : E :=
  fderiv ℝ u x (eVec i)
noncomputable def diffQuot (i : Fin n) (t : ℝ) (u : Coord n → ℝ) (x : Coord n) : ℝ :=
  (u (x + t • eVec i) - u x) / t
lemma partialDeriv_eq_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Coord n → E} {L : Coord n →L[ℝ] E} {x : Coord n}
    (hu : HasFDerivAt u L x) (i : Fin n) :
    partialDeriv i u x = L (eVec i) := by
  simp [partialDeriv, hu.fderiv]
lemma hasDerivAt_along_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Coord n → E} {x : Coord n} (hu : DifferentiableAt ℝ u x) (i : Fin n) :
    HasDerivAt (fun t : ℝ => u (x + t • eVec i)) (partialDeriv i u x) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • eVec i) (eVec i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec i)).const_add x
  have h0 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • eVec i) := by
    simpa using hu.hasFDerivAt
  exact h0.comp_hasDerivAt 0 hline
lemma tendsto_diffQuot_partialDeriv {u : Coord n → ℝ} {x : Coord n}
    (hu : DifferentiableAt ℝ u x) (i : Fin n) :
    Tendsto (fun t : ℝ => diffQuot i t u x) (𝓝[≠] 0) (𝓝 (partialDeriv i u x)) := by
  have hd := (hasDerivAt_along_axis hu i).tendsto_slope_zero
  refine hd.congr' (Eventually.of_forall fun t => ?_)
  simp [diffQuot, div_eq_inv_mul]
lemma partialDeriv_add {u v : Coord n → ℝ} {x : Coord n}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin n) :
    partialDeriv i (fun y => u y + v y) x = partialDeriv i u x + partialDeriv i v x := by
  change partialDeriv i (u + v) x = partialDeriv i u x + partialDeriv i v x
  rw [partialDeriv_eq_of_hasFDerivAt (hu.hasFDerivAt.add hv.hasFDerivAt) i]
  rfl
lemma partialDeriv_sub {u v : Coord n → ℝ} {x : Coord n}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin n) :
    partialDeriv i (fun y => u y - v y) x = partialDeriv i u x - partialDeriv i v x := by
  change partialDeriv i (u - v) x = partialDeriv i u x - partialDeriv i v x
  rw [partialDeriv_eq_of_hasFDerivAt (hu.hasFDerivAt.sub hv.hasFDerivAt) i]
  rfl
lemma partialDeriv_mul {u v : Coord n → ℝ} {x : Coord n}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin n) :
    partialDeriv i (fun y => u y * v y) x =
      partialDeriv i u x * v x + u x * partialDeriv i v x := by
  change partialDeriv i (u * v) x = partialDeriv i u x * v x + u x * partialDeriv i v x
  rw [partialDeriv_eq_of_hasFDerivAt (hu.hasFDerivAt.mul hv.hasFDerivAt) i]
  simp only [partialDeriv, add_apply, smul_apply, smul_eq_mul]
  ring
lemma partialDeriv_const_mul {u : Coord n → ℝ} {x : Coord n} (c : ℝ)
    (hu : DifferentiableAt ℝ u x) (i : Fin n) :
    partialDeriv i (fun y => c * u y) x = c * partialDeriv i u x := by
  rw [partialDeriv_eq_of_hasFDerivAt (hu.hasFDerivAt.const_mul c) i]
  rfl
lemma partialDeriv_congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Coord n → E} {x : Coord n} (h : u =ᶠ[𝓝 x] v) (i : Fin n) :
    partialDeriv i u x = partialDeriv i v x := by
  simp [partialDeriv, h.fderiv_eq]
lemma partialDeriv_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Coord n → E} {s : Set (Coord n)} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 1 u s) (i : Fin n) :
    ContinuousOn (partialDeriv i u) s := by
  have hfd : ContinuousOn (fderiv ℝ u) s := by
    have h1 := hu.continuousOn_fderivWithin hs.uniqueDiffOn le_rfl
    exact h1.congr fun x hx => (fderivWithin_of_isOpen hs hx).symm
  exact hfd.clm_apply continuousOn_const
lemma partialDeriv_symm {u : Coord n → ℝ} {s : Set (Coord n)} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) {x : Coord n} (hx : x ∈ s) (i j : Fin n) :
    partialDeriv i (partialDeriv j u) x = partialDeriv j (partialDeriv i u) x := by
  have h2 : ContDiffAt ℝ 2 u x := hu.contDiffAt (hs.mem_nhds hx)
  have hsymm := h2.isSymmSndFDerivAt (by norm_num)
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ u) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := h2.fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by simp)
  have hstep : ∀ k : Fin n, HasFDerivAt (partialDeriv k u)
      ((ContinuousLinearMap.apply ℝ ℝ (eVec k)).comp (fderiv ℝ (fderiv ℝ u) x)) x := fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (eVec k)).hasFDerivAt.comp x hdiff_fd.hasFDerivAt
  rw [partialDeriv_eq_of_hasFDerivAt (hstep j) i, partialDeriv_eq_of_hasFDerivAt (hstep i) j]
  exact hsymm.eq (eVec i) (eVec j)
lemma sub_eq_integral_partialDeriv {u : Coord n → ℝ} {s : Set (Coord n)} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 1 u s) {x : Coord n} {i : Fin n} {t : ℝ}
    (hseg : ∀ τ ∈ uIcc (0 : ℝ) t, x + τ • eVec i ∈ s) :
    u (x + t • eVec i) - u x = ∫ τ in (0 : ℝ)..t, partialDeriv i u (x + τ • eVec i) := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ => u (x + r • eVec i)) (partialDeriv i u (x + τ • eVec i)) τ := by
    intro τ hτ
    have hmem : x + τ • eVec i ∈ s := hseg τ hτ
    have hdu : DifferentiableAt ℝ u (x + τ • eVec i) :=
      (hu.differentiableOn one_ne_zero _ hmem).differentiableAt (hs.mem_nhds hmem)
    have hline : HasDerivAt (fun r : ℝ => x + r • eVec i) (eVec i) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (eVec i)).const_add x
    exact hdu.hasFDerivAt.comp_hasDerivAt τ hline
  have hcont : ContinuousOn (fun τ : ℝ => partialDeriv i u (x + τ • eVec i)) (uIcc 0 t) := by
    refine (partialDeriv_continuousOn hs hu i).comp ?_ hseg
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  simpa using hftc.symm
lemma hasFDerivAt_of_axis_integral {u : Coord n → ℝ} {ψ : Fin n → Coord n → ℝ}
    {x₀ : Coord n} {δ : ℝ} (hδ : 0 < δ)
    (hψ_cont : ∀ i, ContinuousOn (ψ i) (ball x₀ δ))
    (haxis : ∀ x ∈ ball x₀ δ, ∀ (i : Fin n) (t : ℝ),
      (∀ τ ∈ uIcc (0 : ℝ) t, x + τ • eVec i ∈ ball x₀ δ) →
      u (x + t • eVec i) - u x = ∫ τ in (0 : ℝ)..t, ψ i (x + τ • eVec i)) :
    HasFDerivAt u (∑ i : Fin n, ψ i x₀ • (EuclideanSpace.proj i : Coord n →L[ℝ] ℝ)) x₀ := by
  let L : Coord n →L[ℝ] ℝ := ∑ i : Fin n, ψ i x₀ • (EuclideanSpace.proj i : Coord n →L[ℝ] ℝ)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hn : n = 0
  · subst hn
    filter_upwards with h
    have hh0 : h = 0 := Subsingleton.elim h 0
    subst hh0
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hε_pos : 0 < c / (n : ℝ) := div_pos hc hn_pos
  have hψ_at : ∀ i, ContinuousAt (ψ i) x₀ := fun i =>
    (hψ_cont i).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hη_ex : ∀ i : Fin n, ∃ η : ℝ, 0 < η ∧
      ∀ y ∈ ball x₀ η, |ψ i y - ψ i x₀| ≤ c / (n : ℝ) := by
    intro i
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp (hψ_at i) (c / n) hε_pos
    exact ⟨η, hη, fun y hy => (hball hy).le⟩
  choose η hη_pos hη_bd using hη_ex
  let r : ℝ := min (δ / 2) ((Finset.univ : Finset (Fin n)).inf' Finset.univ_nonempty η)
  have hr_pos : 0 < r := by
    refine lt_min (half_pos hδ) ?_
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hη_pos i
  have hr_le_δ : r ≤ δ / 2 := min_le_left _ _
  have hr_le_η : ∀ i : Fin n, r ≤ η i := fun i =>
    le_trans (min_le_right _ _) (Finset.inf'_le η (Finset.mem_univ i))
  have hrad_pos : 0 < r / ((n : ℝ) + 1) := div_pos hr_pos (by positivity)
  filter_upwards [ball_mem_nhds (0 : Coord n) hrad_pos] with h hh
  rw [mem_ball, dist_zero_right] at hh
  let p : ℕ → Coord n := fun k =>
    x₀ + ∑ j : Fin n, if j.val < k then h j • eVec j else 0
  have hp0 : p 0 = x₀ := by simp [p]
  have hpn : p n = x₀ + h := by
    simp only [p]
    congr 1
    calc ∑ j : Fin n, (if j.val < n then h j • eVec j else 0)
        = ∑ j : Fin n, h j • eVec j := Finset.sum_congr rfl fun j _ => if_pos j.isLt
      _ = h := (coord_eq_sum_eVec h).symm
  have hp_step : ∀ k (hk : k < n), p (k + 1) = p k + h ⟨k, hk⟩ • eVec ⟨k, hk⟩ := by
    intro k hk
    simp only [p, add_assoc]
    congr 1
    have hsingle : h ⟨k, hk⟩ • eVec ⟨k, hk⟩ =
        ∑ j : Fin n, if j = ⟨k, hk⟩ then h j • eVec j else 0 := by simp
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j.val < k
    · have hne : j ≠ ⟨k, hk⟩ := fun heq => by subst heq; exact lt_irrefl _ hjk
      simp [hjk, Nat.lt_succ_of_lt hjk, hne]
    · by_cases hjeq : j = ⟨k, hk⟩
      · subst hjeq; simp
      · have hnot : ¬ j.val < k + 1 := fun hlt =>
          hjeq (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hlt) (not_lt.mp hjk)))
        simp [hjk, hjeq, hnot]
  have hp_dist : ∀ k : ℕ, ∀ (i : Fin n) (τ : ℝ), |τ| ≤ |h i| →
      dist (p k + τ • eVec i) x₀ < r := by
    intro k i τ hτ
    rw [dist_eq_norm, show p k + τ • eVec i - x₀ =
      (∑ j : Fin n, if j.val < k then h j • eVec j else 0) + τ • eVec i by simp [p, add_assoc]]
    have hsum_le : ‖∑ j : Fin n, if j.val < k then h j • eVec j else 0‖ ≤ (n : ℝ) * ‖h‖ := by
      calc ‖∑ j : Fin n, if j.val < k then h j • eVec j else 0‖
          ≤ ∑ j : Fin n, ‖if j.val < k then h j • eVec j else 0‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, ‖h‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]; exact abs_coord_le_norm h j
            · simp
        _ = (n : ℝ) * ‖h‖ := by simp
    have hτ_le : ‖τ • eVec i‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
      exact hτ.trans (abs_coord_le_norm h i)
    have htot := (norm_add_le _ _).trans (add_le_add hsum_le hτ_le)
    have hlt_r : ((n : ℝ) + 1) * ‖h‖ < r := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hh
      linarith
    linarith
  have hseg_of : ∀ k : ℕ, ∀ (i : Fin n), ∀ τ ∈ uIcc (0 : ℝ) (h i),
      dist (p k + τ • eVec i) x₀ < r := by
    intro k i τ hτ
    refine hp_dist k i τ ?_
    rcases le_total 0 (h i) with h0 | h0
    · rw [uIcc_of_le h0] at hτ
      rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
    · rw [uIcc_of_ge h0] at hτ
      rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1]
  have htele : ∀ k ≤ n, u (p k) - u x₀ =
      ∑ j : Fin n, if j.val < k then
        ∫ τ in (0 : ℝ)..(h j), ψ j (p j.val + τ • eVec j)
      else 0 := by
    intro k hk
    induction k with
    | zero => simp [hp0]
    | succ k ih =>
      have hk_lt : k < n := hk
      have ih' := ih (Nat.le_of_lt hk_lt)
      have hseg : ∀ τ ∈ uIcc (0 : ℝ) (h ⟨k, hk_lt⟩), p k + τ • eVec ⟨k, hk_lt⟩ ∈ ball x₀ δ := by
        intro τ hτ
        have hd_lt := hseg_of k ⟨k, hk_lt⟩ τ hτ
        rw [mem_ball]; linarith [hr_le_δ]
      have hpk_mem : p k ∈ ball x₀ δ := by
        have := hseg 0 Set.left_mem_uIcc; simpa using this
      have hstep := haxis (p k) hpk_mem ⟨k, hk_lt⟩ (h ⟨k, hk_lt⟩) hseg
      rw [← hp_step k hk_lt] at hstep
      have hdiff : u (p (k + 1)) - u x₀ = (u (p (k + 1)) - u (p k)) + (u (p k) - u x₀) := by ring
      rw [hdiff, hstep, ih']
      have hsingle : (∫ τ in (0 : ℝ)..(h ⟨k, hk_lt⟩), ψ ⟨k, hk_lt⟩ (p k + τ • eVec ⟨k, hk_lt⟩)) =
          ∑ j : Fin n, if j = ⟨k, hk_lt⟩ then
            ∫ τ in (0 : ℝ)..(h j), ψ j (p j.val + τ • eVec j) else 0 := by simp
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjk : j.val < k
      · have hne : j ≠ ⟨k, hk_lt⟩ := fun heq => by subst heq; exact lt_irrefl _ hjk
        simp [hjk, Nat.lt_succ_of_lt hjk, hne]
      · by_cases hjeq : j = ⟨k, hk_lt⟩
        · subst hjeq; simp
        · have hnot : ¬ j.val < k + 1 := fun hlt =>
            hjeq (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hlt) (not_lt.mp hjk)))
          simp [hjk, hjeq, hnot]
  have hfull : u (x₀ + h) - u x₀ =
      ∑ j : Fin n, ∫ τ in (0 : ℝ)..(h j), ψ j (p j.val + τ • eVec j) := by
    have h1 := htele n le_rfl
    rw [hpn] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun j _ => if_pos j.isLt
  have hL : L h = ∑ j : Fin n, ∫ _τ in (0 : ℝ)..(h j), ψ j x₀ := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      PiLp.proj_apply, intervalIntegral.integral_const, sub_zero, mul_comm]
  have hrem : u (x₀ + h) - u x₀ - L h =
      ∑ j : Fin n, ∫ τ in (0 : ℝ)..(h j), (ψ j (p j.val + τ • eVec j) - ψ j x₀) := by
    rw [hfull, hL, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hseg_j : ∀ τ ∈ uIcc (0 : ℝ) (h j), p j.val + τ • eVec j ∈ ball x₀ δ := by
      intro τ hτ
      have := hseg_of j.val j τ hτ
      rw [mem_ball]; linarith [hr_le_δ]
    have hint1 : IntervalIntegrable (fun τ : ℝ => ψ j (p j.val + τ • eVec j)) volume 0 (h j) :=
      ((hψ_cont j).comp (by fun_prop) hseg_j).intervalIntegrable
    exact (intervalIntegral.integral_sub hint1 intervalIntegrable_const).symm
  rw [hrem]
  calc ‖∑ j : Fin n, ∫ τ in (0 : ℝ)..(h j), (ψ j (p j.val + τ • eVec j) - ψ j x₀)‖
      ≤ ∑ j : Fin n, ‖∫ τ in (0 : ℝ)..(h j), (ψ j (p j.val + τ • eVec j) - ψ j x₀)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin n, (c / (n : ℝ)) * |h j - 0| := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
        have hτ' : τ ∈ uIcc (0 : ℝ) (h j) := Set.uIoc_subset_uIcc hτ
        have hd_lt := hseg_of j.val j τ hτ'
        have hmem_η : p j.val + τ • eVec j ∈ ball x₀ (η j) := by
          rw [mem_ball]; exact lt_of_lt_of_le hd_lt (hr_le_η j)
        simpa [Real.norm_eq_abs] using hη_bd j _ hmem_η
    _ ≤ ∑ _j : Fin n, (c / (n : ℝ)) * ‖h‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (abs_coord_le_norm h j) hε_pos.le
    _ = c * ‖h‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
lemma contDiffOn_one_of_axis_integral {u : Coord n → ℝ} {ψ : Fin n → Coord n → ℝ}
    {s : Set (Coord n)} (hs : IsOpen s)
    (hψ_cont : ∀ i, ContinuousOn (ψ i) s)
    (haxis : ∀ x ∈ s, ∀ (i : Fin n) (t : ℝ),
      (∀ τ ∈ uIcc (0 : ℝ) t, x + τ • eVec i ∈ s) →
      u (x + t • eVec i) - u x = ∫ τ in (0 : ℝ)..t, ψ i (x + τ • eVec i)) :
    ContDiffOn ℝ 1 u s ∧ ∀ i, ∀ x ∈ s, partialDeriv i u x = ψ i x := by
  let Lfun : Coord n → (Coord n →L[ℝ] ℝ) :=
    fun x => ∑ i : Fin n, ψ i x • (EuclideanSpace.proj i : Coord n →L[ℝ] ℝ)
  have hfd : ∀ x ∈ s, HasFDerivAt u (Lfun x) x := by
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs x hx
    exact hasFDerivAt_of_axis_integral hδ (fun i => (hψ_cont i).mono hball)
      (fun y hy i t hseg => haxis y (hball hy) i t (fun τ hτ => hball (hseg τ hτ)))
  have hL_cont : ContinuousOn Lfun s := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    exact (hψ_cont i).smul continuousOn_const
  have hcd : ContDiffOn ℝ 1 u s := by
    have h01 : (1 : WithTop ℕ∞) = (0 : ℕ) + 1 := by norm_num
    rw [h01, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    change ContDiffOn ℝ 0 (fderiv ℝ u) s
    rw [contDiffOn_zero]
    exact hL_cont.congr fun x hx => (hfd x hx).fderiv
  refine ⟨hcd, fun i x hx => ?_⟩
  rw [partialDeriv_eq_of_hasFDerivAt (hfd x hx) i]
  simp [Lfun, eVec]
end PartialDerivs
section IntegrationByParts
variable {n : ℕ}
lemma integral_diffQuot_eq_zero {u : Coord n → ℝ} (hu : Integrable u volume)
    (i : Fin n) {t : ℝ} (_ht : t ≠ 0) :
    ∫ x : Coord n, diffQuot i t u x = 0 := by
  have hu_shift : Integrable (fun x : Coord n => u (x + t • eVec i)) volume :=
    hu.comp_add_right (t • eVec i)
  simp only [diffQuot]
  rw [integral_div, integral_sub hu_shift hu, integral_add_right_eq_self, sub_self, zero_div]
lemma integral_diffQuot_mul_eq_neg {u v : Coord n → ℝ} (i : Fin n) {t : ℝ} (ht : t ≠ 0)
    (huv : Integrable (fun x : Coord n => u x * v x) volume)
    (hshift : Integrable (fun x : Coord n => u (x + t • eVec i) * v x) volume) :
    ∫ x : Coord n, diffQuot i t u x * v x = - ∫ x : Coord n, u x * diffQuot i (-t) v x := by
  have h1 : (fun x : Coord n => diffQuot i t u x * v x) =
      fun x => (u (x + t • eVec i) * v x - u x * v x) / t := by
    ext x; simp only [diffQuot]; ring
  have h2 : (fun x : Coord n => u x * diffQuot i (-t) v x) =
      fun x => (u x * v x - u x * v (x + (-t) • eVec i)) / t := by
    ext x; simp only [diffQuot]; field_simp [ht]; ring
  have hshift2 : Integrable (fun x : Coord n => u x * v (x + (-t) • eVec i)) volume := by
    have := hshift.comp_add_right ((-t) • eVec i)
    simpa [add_assoc, neg_smul] using this
  have hshift_eq : ∫ x : Coord n, u (x + t • eVec i) * v x =
      ∫ x : Coord n, u x * v (x + (-t) • eVec i) := by
    rw [← integral_add_right_eq_self (fun x : Coord n => u (x + t • eVec i) * v x)
      ((-t) • eVec i)]
    simp [add_assoc, neg_smul]
  rw [h1, h2, integral_div, integral_div, integral_sub hshift huv,
    integral_sub huv hshift2, hshift_eq]
  ring
lemma exists_bound_diffQuot_of_contDiff_compactSupport {φ : Coord n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) (i : Fin n) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧
      (∀ x : Coord n, ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 → |diffQuot i t φ x| ≤ M) ∧
      (∀ x : Coord n, ∀ t : ℝ, |t| ≤ 1 → x ∉ closedBall (0 : Coord n) R →
        diffQuot i t φ x = 0) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : Coord n)
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  have htsupp : tsupport φ ⊆ closedBall (0 : Coord n) (max R₀ 1) :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hpd_cont' : Continuous (partialDeriv i φ) := by
    rw [← continuousOn_univ]; exact partialDeriv_continuousOn isOpen_univ hφ.contDiffOn i
  obtain ⟨M, hM⟩ := isCompact_closedBall (0 : Coord n) R |>.exists_bound_of_continuousOn
    hpd_cont'.continuousOn
  refine ⟨max M 0, R, le_max_right _ _, hR_pos, ?_, ?_⟩
  · intro x t ht ht1
    by_cases hx : x ∈ closedBall (0 : Coord n) R
    · have hsub := sub_eq_integral_partialDeriv isOpen_univ hφ.contDiffOn (x := x) (i := i)
        (t := t) (fun _ _ => trivial)
      have hnorm : ∀ τ ∈ uIcc (0 : ℝ) t, ‖partialDeriv i φ (x + τ • eVec i)‖ ≤ max M 0 := by
        intro τ hτ
        by_cases hmem : x + τ • eVec i ∈ closedBall (0 : Coord n) R
        · exact (hM _ hmem).trans (le_max_left _ _)
        · have hnot : x + τ • eVec i ∉ tsupport φ := fun hm =>
            hmem ((htsupp hm) |> fun h => closedBall_subset_closedBall (by linarith) h)
          have hev : φ =ᶠ[𝓝 (x + τ • eVec i)] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          have hpd0 : partialDeriv i φ (x + τ • eVec i) = 0 := by
            rw [partialDeriv_congr_of_eventuallyEq hev i]
            simp [partialDeriv]
          simp [hpd0]
      have hint_le : ‖∫ τ in (0 : ℝ)..t, partialDeriv i φ (x + τ • eVec i)‖ ≤
          max M 0 * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ =>
          hnorm τ (Set.uIoc_subset_uIcc hτ)
      rw [diffQuot, abs_div, ← Real.norm_eq_abs, hsub]
      rw [div_le_iff₀ (abs_pos.mpr ht)]
      simpa [sub_zero] using hint_le
    · have hx_gt : max R₀ 1 + 1 < ‖x‖ := by
        simpa [mem_closedBall, dist_zero_right, not_le, R] using hx
      have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have := htsupp hm; rw [mem_closedBall, dist_zero_right] at this; linarith
      have h2 : φ (x + t • eVec i) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have hle := htsupp hm
        rw [mem_closedBall, dist_zero_right] at hle
        have htri : ‖x‖ ≤ ‖x + t • eVec i‖ + ‖t • eVec i‖ := by
          simpa using norm_sub_le (x + t • eVec i) (t • eVec i)
        rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one] at htri
        linarith
      simp [diffQuot, h1, h2]
  · intro x t ht1 hx
    have hx_gt : max R₀ 1 + 1 < ‖x‖ := by
      simpa [mem_closedBall, dist_zero_right, not_le, R] using hx
    have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have := htsupp hm; rw [mem_closedBall, dist_zero_right] at this; linarith
    have h2 : φ (x + t • eVec i) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have hle := htsupp hm
      rw [mem_closedBall, dist_zero_right] at hle
      have htri : ‖x‖ ≤ ‖x + t • eVec i‖ + ‖t • eVec i‖ := by
        simpa using norm_sub_le (x + t • eVec i) (t • eVec i)
      rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one] at htri
      linarith
    simp [diffQuot, h1, h2]
lemma integral_partialDeriv_eq_zero {φ : Coord n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) (i : Fin n) :
    ∫ x : Coord n, partialDeriv i φ x = 0 := by
  obtain ⟨M, R, hM0, _, hMbd, hMzero⟩ :=
    exists_bound_diffQuot_of_contDiff_compactSupport hφ hsupp i
  let seq : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  have hseq_pos : ∀ m : ℕ, 0 < seq m := fun m => by positivity
  have hseq_le1 : ∀ m : ℕ, |seq m| ≤ 1 := fun m => by
    rw [abs_of_pos (hseq_pos m)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hseq_lim : Tendsto seq atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun m => by simp [seq]),
      Eventually.of_forall fun m => (hseq_pos m).ne'⟩
  let bound : Coord n → ℝ := (closedBall (0 : Coord n) R).indicator (fun _ => M)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have h_meas : ∀ m : ℕ, AEStronglyMeasurable (diffQuot i (seq m) φ) volume := fun m => by
    have hc : Continuous (diffQuot i (seq m) φ) := by
      unfold diffQuot
      exact ((hφ.continuous.comp (continuous_id.add continuous_const)).sub
        hφ.continuous).div_const _
    exact hc.aestronglyMeasurable
  have h_dom : ∀ m : ℕ, ∀ᵐ x : Coord n, ‖diffQuot i (seq m) φ x‖ ≤ bound x := fun m => by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ closedBall (0 : Coord n) R
    · simp only [bound, indicator_of_mem hx, Real.norm_eq_abs]
      exact hMbd x (seq m) (hseq_pos m).ne' (hseq_le1 m)
    · simp only [bound, indicator_of_notMem hx, hMzero x (seq m) (hseq_le1 m) hx, norm_zero,
        le_rfl]
  have h_pt : ∀ᵐ x : Coord n, Tendsto (fun m => diffQuot i (seq m) φ x) atTop
      (𝓝 (partialDeriv i φ x)) :=
    Eventually.of_forall fun x =>
      (tendsto_diffQuot_partialDeriv (hφ.differentiable one_ne_zero x) i).comp hseq_lim
  have h_lim := tendsto_integral_of_dominated_convergence bound h_meas hbound_int h_dom h_pt
  have h_int_φ : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hsupp
  have h_zero : (fun m => ∫ x : Coord n, diffQuot i (seq m) φ x) = fun _ => 0 := by
    ext m; exact integral_diffQuot_eq_zero h_int_φ i (hseq_pos m).ne'
  rw [h_zero] at h_lim
  exact tendsto_nhds_unique h_lim tendsto_const_nhds
lemma integral_mul_partialDeriv_eq_neg {u φ : Coord n → ℝ} {s : Set (Coord n)}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s)
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ s) (i : Fin n) :
    ∫ x : Coord n, u x * partialDeriv i φ x = - ∫ x : Coord n, partialDeriv i u x * φ x := by
  let w : Coord n → ℝ := fun x => u x * φ x
  have hw_cd : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ s
    · exact (hu.contDiffAt (hs.mem_nhds hx)).mul hφ.contDiffAt
    · have hnot : x ∉ tsupport φ := fun hm => hx (hsub hm)
      have hev : w =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        simp [w, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw_supp : HasCompactSupport w := hsupp.mul_left
  have h0 : ∫ x : Coord n, partialDeriv i w x = 0 :=
    integral_partialDeriv_eq_zero hw_cd hw_supp i
  have hpoint : ∀ x : Coord n,
      partialDeriv i w x = partialDeriv i u x * φ x + u x * partialDeriv i φ x := by
    intro x
    by_cases hx : x ∈ s
    · exact partialDeriv_mul
        ((hu.differentiableOn one_ne_zero x hx).differentiableAt (hs.mem_nhds hx))
        (hφ.differentiable one_ne_zero x) i
    · have hnot : x ∉ tsupport φ := fun hm => hx (hsub hm)
      have hφ_ev : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hw_ev : w =ᶠ[𝓝 x] 0 := by
        filter_upwards [hφ_ev] with y hy
        simp [w, hy]
      have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hpdφ : partialDeriv i φ x = 0 := by
        rw [partialDeriv_congr_of_eventuallyEq hφ_ev i]; simp [partialDeriv]
      have hpdw : partialDeriv i w x = 0 := by
        rw [partialDeriv_congr_of_eventuallyEq hw_ev i]; simp [partialDeriv]
      simp [hpdw, hφx, hpdφ]
  have hint1 : Integrable (fun x : Coord n => partialDeriv i u x * φ x) volume := by
    have hc : Continuous (fun x : Coord n => partialDeriv i u x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ s
      · exact ((partialDeriv_continuousOn hs hu i).continuousAt (hs.mem_nhds hx)).mul
          hφ.continuous.continuousAt
      · have hnot : x ∉ tsupport φ := fun hm => hx (hsub hm)
        have hev : (fun y => partialDeriv i u y * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact hc.integrable_of_hasCompactSupport hsupp.mul_left
  have hint2 : Integrable (fun x : Coord n => u x * partialDeriv i φ x) volume := by
    have hpd_supp : HasCompactSupport (partialDeriv i φ) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => ?_
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h0' : partialDeriv i φ x = 0 := by
        rw [partialDeriv_congr_of_eventuallyEq hev i]; simp [partialDeriv]
      exact hx h0'
    have hc : Continuous (fun x : Coord n => u x * partialDeriv i φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ s
      · exact (hu.continuousOn.continuousAt (hs.mem_nhds hx)).mul
          ((partialDeriv_continuousOn isOpen_univ hφ.contDiffOn i).continuousAt
            (isOpen_univ.mem_nhds trivial))
      · have hnot : x ∉ tsupport φ := fun hm => hx (hsub hm)
        have hev : (fun y => u y * partialDeriv i φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          have hφ_ev : φ =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have hpd0 : partialDeriv i φ y = 0 := by
            rw [partialDeriv_congr_of_eventuallyEq hφ_ev i]; simp [partialDeriv]
          simp [hpd0]
        exact continuousAt_const.congr hev.symm
    exact hc.integrable_of_hasCompactSupport hpd_supp.mul_left
  simp_rw [hpoint] at h0
  rw [integral_add hint1 hint2] at h0
  linarith
lemma sq_integral_Ioc_le_integral_sq {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    (∫ s in Ioc (0 : ℝ) 1, g s) ^ 2 ≤ ∫ s in Ioc (0 : ℝ) 1, (g s) ^ 2 := by
  let c : ℝ := ∫ s in Ioc (0 : ℝ) 1, g s
  have hg_int : IntegrableOn g (Ioc 0 1) volume :=
    (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hg2_int : IntegrableOn (fun s => (g s) ^ 2) (Ioc 0 1) volume :=
    ((hg.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hc_int : IntegrableOn (fun _ : ℝ => c ^ 2) (Ioc 0 1) volume :=
    integrableOn_const (by simp)
  have h2cg_int : IntegrableOn (fun s : ℝ => 2 * c * g s) (Ioc 0 1) volume :=
    hg_int.const_mul (2 * c)
  have hnn : 0 ≤ ∫ s in Ioc (0 : ℝ) 1, (g s - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun s _ => sq_nonneg _
  have hexp : ∀ s : ℝ, (g s - c) ^ 2 = (g s) ^ 2 - 2 * c * g s + c ^ 2 := fun s => by ring
  simp_rw [hexp] at hnn
  have hsub_int : IntegrableOn (fun s => (g s) ^ 2 - 2 * c * g s) (Ioc 0 1) volume :=
    hg2_int.sub h2cg_int
  rw [integral_add hsub_int hc_int, integral_sub hg2_int h2cg_int,
    integral_const_mul, setIntegral_const] at hnn
  have hvol : (volume (Ioc (0 : ℝ) 1)).toReal = 1 := by simp [Real.volume_Ioc]
  rw [Measure.real_def, hvol, smul_eq_mul, one_mul] at hnn
  dsimp only [c] at hnn
  nlinarith
lemma integral_diffQuot_sq_le_integral_partialDeriv_sq {u : Coord n → ℝ}
    (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (k : Fin n) {t : ℝ} (ht : t ≠ 0) :
    ∫ x : Coord n, (diffQuot k t u x) ^ 2 ≤ ∫ x : Coord n, (partialDeriv k u x) ^ 2 := by
  have hpd_cont : Continuous (partialDeriv k u) := by
    rw [← continuousOn_univ]; exact partialDeriv_continuousOn isOpen_univ hu.contDiffOn k
  have hpd_supp : HasCompactSupport (partialDeriv k u) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => ?_
    by_contra hnot
    have hev : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : partialDeriv k u x = 0 := by
      rw [partialDeriv_congr_of_eventuallyEq hev k]; simp [partialDeriv]
    exact hx h0
  have hrep : ∀ x : Coord n, diffQuot k t u x =
      ∫ s in Ioc (0 : ℝ) 1, partialDeriv k u (x + (s * t) • eVec k) := by
    intro x
    have hsub := sub_eq_integral_partialDeriv isOpen_univ hu.contDiffOn (x := x) (i := k)
      (t := t) (fun _ _ => trivial)
    rw [diffQuot, hsub]
    have hchg := intervalIntegral.integral_comp_mul_right
      (fun τ : ℝ => partialDeriv k u (x + τ • eVec k)) (a := (0 : ℝ)) (b := 1) ht
    simp only [zero_mul, one_mul, smul_eq_mul] at hchg
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have : ∫ s in (0 : ℝ)..1, partialDeriv k u (x + (s * t) • eVec k) =
        t⁻¹ * ∫ τ in (0 : ℝ)..t, partialDeriv k u (x + τ • eVec k) := hchg
    rw [this, div_eq_inv_mul]
  have hpt_le : ∀ x : Coord n, (diffQuot k t u x) ^ 2 ≤
      ∫ s in Ioc (0 : ℝ) 1, (partialDeriv k u (x + (s * t) • eVec k)) ^ 2 := by
    intro x
    rw [hrep x]
    exact sq_integral_Ioc_le_integral_sq
      (hpd_cont.comp (by fun_prop)).continuousOn
  let F : Coord n × ℝ → ℝ := fun p => (partialDeriv k u (p.1 + (p.2 * t) • eVec k)) ^ 2
  have hF_cont : Continuous F := (hpd_cont.comp (by fun_prop)).pow 2
  obtain ⟨R₀, hR₀⟩ := hpd_supp.isBounded.subset_closedBall (0 : Coord n)
  let R : ℝ := max R₀ 0 + |t| + 1
  have hF_zero : ∀ p : Coord n × ℝ, p.2 ∈ Ioc (0 : ℝ) 1 →
      p.1 ∉ closedBall (0 : Coord n) R → F p = 0 := by
    intro ⟨x, s⟩ hs hx
    have hnot : x + (s * t) • eVec k ∉ tsupport (partialDeriv k u) := by
      intro hm
      have hle := hR₀ hm
      rw [mem_closedBall, dist_zero_right] at hle
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      have htri : ‖x‖ ≤ ‖x + (s * t) • eVec k‖ + ‖(s * t) • eVec k‖ := by
        simpa using norm_sub_le (x + (s * t) • eVec k) ((s * t) • eVec k)
      rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one, abs_mul,
        abs_of_pos hs.1] at htri
      have hst : s * |t| ≤ |t| := mul_le_of_le_one_left (abs_nonneg t) hs.2
      have : R₀ ≤ max R₀ 0 := le_max_left _ _
      linarith
    simp [F, image_eq_zero_of_notMem_tsupport hnot]
  have hF_int : Integrable F (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Coord n) R).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hF_cont.continuousOn
    let g : Coord n × ℝ → ℝ := fun p =>
      (closedBall (0 : Coord n) R).indicator (fun _ => max M 0) p.1
    have hg_int : Integrable g (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      have h1 : Integrable ((closedBall (0 : Coord n) R).indicator (fun _ : Coord n => max M 0))
          volume :=
        (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
        integrableOn_const (by simp)
      simpa [g] using h1.mul_prod h2
    refine hg_int.mono' hF_cont.aestronglyMeasurable ?_
    rw [← Measure.restrict_univ (μ := (volume : Measure (Coord n))), Measure.prod_restrict,
      ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)]
    filter_upwards with ⟨x, s⟩ ⟨_, hs⟩
    by_cases hx : x ∈ closedBall (0 : Coord n) R
    · simp only [g, indicator_of_mem hx]
      exact (hM (x, s) ⟨hx, Ioc_subset_Icc_self hs⟩).trans (le_max_left _ _)
    · simp only [g, indicator_of_notMem hx, hF_zero (x, s) hs hx, norm_zero, le_rfl]
  have hdq_int : Integrable (fun x : Coord n => (diffQuot k t u x) ^ 2) volume := by
    have hc : Continuous (fun x : Coord n => (diffQuot k t u x) ^ 2) := by
      unfold diffQuot
      exact (((hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous).div_const
        t).pow 2
    have hcs : HasCompactSupport (fun x : Coord n => (diffQuot k t u x) ^ 2) := by
      have hshift : HasCompactSupport (fun x : Coord n => u (x + t • eVec k)) :=
        hsupp.comp_homeomorph (Homeomorph.addRight (t • eVec k))
      have hsub : HasCompactSupport (fun x : Coord n => u (x + t • eVec k) - u x) :=
        hshift.sub hsupp
      exact hsub.comp_left (g := fun r : ℝ => (r / t) ^ 2) (by simp)
    exact hc.integrable_of_hasCompactSupport hcs
  have hrhs_int : Integrable (fun x : Coord n =>
      ∫ s in Ioc (0 : ℝ) 1, (partialDeriv k u (x + (s * t) • eVec k)) ^ 2) volume :=
    hF_int.integral_prod_left
  calc ∫ x : Coord n, (diffQuot k t u x) ^ 2
      ≤ ∫ x : Coord n, ∫ s in Ioc (0 : ℝ) 1, (partialDeriv k u (x + (s * t) • eVec k)) ^ 2 :=
        integral_mono hdq_int hrhs_int hpt_le
    _ = ∫ s in Ioc (0 : ℝ) 1, ∫ x : Coord n, (partialDeriv k u (x + (s * t) • eVec k)) ^ 2 :=
        integral_integral_swap hF_int
    _ = ∫ _s in Ioc (0 : ℝ) 1, ∫ x : Coord n, (partialDeriv k u x) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
        exact integral_add_right_eq_self (fun x => (partialDeriv k u x) ^ 2) ((s * t) • eVec k)
    _ = ∫ x : Coord n, (partialDeriv k u x) ^ 2 := by
        rw [setIntegral_const, Measure.real_def]
        simp [Real.volume_Ioc]
lemma tendsto_integral_mul_diffQuot {u φ : Coord n → ℝ} {s : Set (Coord n)}
    (hs : IsOpen s) (hu : LocallyIntegrableOn u s volume)
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ s) (k : Fin n) :
    Tendsto (fun t : ℝ => ∫ x : Coord n, u x * diffQuot k t φ x) (𝓝[≠] 0)
      (𝓝 (∫ x : Coord n, u x * partialDeriv k φ x)) := by
  have hcomp : IsCompact (tsupport φ) := hsupp
  obtain ⟨δ₀, hδ₀, hct_sub⟩ := hcomp.exists_cthickening_subset_open hs hsub
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
  let K : Set (Coord n) := cthickening δ (tsupport φ)
  have hK_comp : IsCompact K := hcomp.cthickening
  have hK_sub : K ⊆ s := (Metric.cthickening_mono (min_le_left _ _) _).trans hct_sub
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  obtain ⟨M, _, _, _, hMbd, _⟩ :=
    exists_bound_diffQuot_of_contDiff_compactSupport hφ hsupp k
  let bound : Coord n → ℝ := K.indicator (fun x => ‖u x‖ * M)
  have hbound_int : Integrable bound volume := by
    have huK : IntegrableOn u K volume := hu.integrableOn_compact_subset hK_sub hK_comp
    exact IntegrableOn.integrable_indicator (huK.norm.mul_const M) hK_meas
  have hsupp_dq : ∀ t : ℝ, |t| ≤ δ → ∀ x : Coord n, x ∉ K → diffQuot k t φ x = 0 := by
    intro t ht x hx
    have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      hx (Metric.self_subset_cthickening _ hm)
    have h2 : φ (x + t • eVec k) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      apply hx
      refine Metric.mem_cthickening_of_dist_le x (x + t • eVec k) δ (tsupport φ) hm ?_
      rw [dist_eq_norm, show x - (x + t • eVec k) = -(t • eVec k) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
      exact ht
    simp [diffQuot, h1, h2]
  have h_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ δ ∧ t ≠ 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht hne
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact ⟨ht.le, hne⟩
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [h_ev] with t ⟨ht, _⟩
    have h1 : AEStronglyMeasurable (K.indicator u) volume :=
      (IntegrableOn.integrable_indicator
        (hu.integrableOn_compact_subset hK_sub hK_comp) hK_meas).aestronglyMeasurable
    have h2 : Continuous (diffQuot k t φ) := by
      unfold diffQuot
      exact ((hφ.continuous.comp (continuous_id.add continuous_const)).sub
        hφ.continuous).div_const t
    have heq : (fun x => u x * diffQuot k t φ x) =
        fun x => K.indicator u x * diffQuot k t φ x := by
      ext x
      by_cases hx : x ∈ K
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, hsupp_dq t ht x hx]
    rw [heq]
    exact h1.mul h2.aestronglyMeasurable
  · filter_upwards [h_ev] with t ⟨ht, hne⟩
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · simp only [bound, indicator_of_mem hx, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (hMbd x t hne (ht.trans (min_le_right _ _))) (abs_nonneg _)
    · simp only [bound, indicator_of_notMem hx, hsupp_dq t ht x hx, mul_zero, norm_zero,
        le_rfl]
  · refine Eventually.of_forall fun x => ?_
    exact tendsto_const_nhds.mul (tendsto_diffQuot_partialDeriv (hφ.differentiable one_ne_zero x) k)
end IntegrationByParts
section Mollifiers
variable {n : ℕ}
noncomputable def stdBump (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : Coord n) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε
noncomputable def mollify {ε : ℝ} (hε : 0 < ε) (u : Coord n → ℝ) : Coord n → ℝ :=
  (stdBump n hε).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
lemma mollify_def {ε : ℝ} (hε : 0 < ε) (u : Coord n → ℝ) (x : Coord n) :
    mollify hε u x = ∫ y : Coord n, (stdBump n hε).normed volume y * u (x - y) := by
  simp [mollify, convolution_def]
lemma mollify_def_swap {ε : ℝ} (hε : 0 < ε) (u : Coord n → ℝ) (x : Coord n) :
    mollify hε u x = ∫ y : Coord n, (stdBump n hε).normed volume (x - y) * u y := by
  simp [mollify, convolution_eq_swap]
lemma mollify_contDiff {ε : ℝ} (hε : 0 < ε) {u : Coord n → ℝ}
    (hu : LocallyIntegrable u volume) :
    ContDiff ℝ ∞ (mollify hε u) :=
  (stdBump n hε).hasCompactSupport_normed.contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (stdBump n hε).contDiff_normed hu
lemma mollify_eq_of_eqOn {ε : ℝ} (hε : 0 < ε) {u v : Coord n → ℝ} {x : Coord n}
    (h : EqOn u v (ball x ε)) :
    mollify hε u x = mollify hε v x := by
  simp only [mollify_def_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ ball x ε
  · rw [h hy]
  · have hnot : x - y ∉ Function.support ((stdBump n hε).normed volume) := by
      rw [(stdBump n hε).support_normed_eq, mem_ball, dist_zero_right]
      dsimp only [stdBump]
      simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have h0 : (stdBump n hε).normed volume (x - y) = 0 :=
      Function.notMem_support.mp hnot
    simp [h0]
lemma dist_mollify_le {ε : ℝ} (hε : 0 < ε) {u : Coord n → ℝ} {x₀ : Coord n} {δ : ℝ}
    (hmu : AEStronglyMeasurable u volume)
    (hu : ∀ x ∈ ball x₀ ε, dist (u x) (u x₀) ≤ δ) :
    dist (mollify hε u x₀) (u x₀) ≤ δ :=
  (stdBump n hε).dist_normed_convolution_le hmu hu
lemma partialDeriv_mollify_eq {ε : ℝ} (hε : 0 < ε) {u : Coord n → ℝ}
    (hu : LocallyIntegrable u volume) (i : Fin n) (x : Coord n) :
    partialDeriv i (mollify hε u) x =
      ∫ y : Coord n, partialDeriv i ((stdBump n hε).normed volume) (x - y) * u y := by
  let η : Coord n → ℝ := (stdBump n hε).normed volume
  have hfd := (stdBump n hε).hasCompactSupport_normed (μ := volume) |>.hasFDerivAt_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) ((stdBump n hε).contDiff_normed (n := 1)) hu x
  change partialDeriv i ((stdBump n hε).normed volume ⋆[lsmul ℝ ℝ, volume] u) x = _
  rw [partialDeriv_eq_of_hasFDerivAt hfd i]
  change (fderiv ℝ η ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (Coord n), volume] u) x (eVec i) = _
  rw [convolution_eq_swap]
  have hint : Integrable (fun y : Coord n =>
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Coord n)) (fderiv ℝ η (x - y)) (u y)) volume := by
    have hcomp : HasCompactSupport (fderiv ℝ η) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((stdBump n hε).hasCompactSupport_normed (μ := volume)) fun y hy => ?_
      by_contra hnot
      have hev : η =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have h0 : fderiv ℝ η y = 0 := by rw [hev.fderiv_eq]; simp
      exact hy h0
    have hc : Continuous (fderiv ℝ η) :=
      ((stdBump n hε).contDiff_normed (n := 1)).continuous_fderiv one_ne_zero
    have h1 := hcomp.convolutionExists_left
      (L := (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Coord n)) hc hu x
    simpa [sub_sub_cancel] using h1.comp_sub_left x
  rw [ContinuousLinearMap.integral_apply hint (eVec i)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  rfl
lemma mollify_sq_le {ε : ℝ} (hε : 0 < ε) {u : Coord n → ℝ}
    (hu2 : LocallyIntegrable (fun y : Coord n => (u y) ^ 2) volume)
    (hu : LocallyIntegrable u volume) (x : Coord n) :
    (mollify hε u x) ^ 2 ≤ mollify hε (fun y => (u y) ^ 2) x := by
  let η : Coord n → ℝ := (stdBump n hε).normed volume
  let c : ℝ := mollify hε u x
  have hη_supp : HasCompactSupport η := (stdBump n hε).hasCompactSupport_normed
  have hη_cont : Continuous η := (stdBump n hε).continuous_normed
  have hη_nn : ∀ y, 0 ≤ η y := (stdBump n hε).nonneg_normed
  have hη_int : ∫ y : Coord n, η y = 1 := (stdBump n hε).integral_normed
  have hint_u2 : Integrable (fun y : Coord n => η y * (u (x - y)) ^ 2) volume := by
    have h := (hη_supp.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hη_cont hu2 x)
    exact h
  have hint_u : Integrable (fun y : Coord n => η y * u (x - y)) volume := by
    have h := (hη_supp.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hη_cont hu x)
    exact h
  have hint_c : Integrable (fun y : Coord n => η y * c ^ 2) volume :=
    (stdBump n hε).integrable_normed.mul_const (c ^ 2)
  have hint_2cu : Integrable (fun y : Coord n => (2 * c) * (η y * u (x - y))) volume :=
    hint_u.const_mul (2 * c)
  have hnn : 0 ≤ ∫ y : Coord n, η y * (u (x - y) - c) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hη_nn y) (sq_nonneg _)
  have hexp : ∀ y : Coord n, η y * (u (x - y) - c) ^ 2 =
      η y * (u (x - y)) ^ 2 - (2 * c) * (η y * u (x - y)) + η y * c ^ 2 := fun y => by ring
  simp_rw [hexp] at hnn
  have hsub_int : Integrable (fun y : Coord n =>
      η y * (u (x - y)) ^ 2 - (2 * c) * (η y * u (x - y))) volume :=
    hint_u2.sub hint_2cu
  rw [integral_add hsub_int hint_c, integral_sub hint_u2 hint_2cu,
    integral_const_mul, integral_mul_const, hη_int, one_mul] at hnn
  have hc_eq : ∫ y : Coord n, η y * u (x - y) = c := (mollify_def hε u x).symm
  rw [hc_eq] at hnn
  rw [mollify_def hε (fun y => (u y) ^ 2) x]
  change c ^ 2 ≤ ∫ y : Coord n, η y * (u (x - y)) ^ 2
  nlinarith
lemma setIntegral_mollify_sq_le {ε r : ℝ} (hε : 0 < ε) (_hr : 0 < r) {u : Coord n → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Coord n) (r + ε)))) :
    ∫ x in ball (0 : Coord n) r,
      (mollify hε ((ball (0 : Coord n) (r + ε)).indicator u) x) ^ 2 ≤
      ∫ x in ball (0 : Coord n) (r + ε), (u x) ^ 2 := by
  let B : Set (Coord n) := ball (0 : Coord n) (r + ε)
  let v : Coord n → ℝ := hu.aestronglyMeasurable.mk u
  have hv_meas : Measurable v := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huv_ae : u =ᵐ[volume.restrict B] v := hu.aestronglyMeasurable.ae_eq_mk
  let u₀ : Coord n → ℝ := B.indicator u
  let v₀ : Coord n → ℝ := B.indicator v
  have hv₀_meas : Measurable v₀ := hv_meas.indicator measurableSet_ball
  have huv₀_ae : u₀ =ᵐ[volume] v₀ := by
    have huv_ae' : ∀ᵐ x ∂(volume.restrict (ball (0 : Coord n) (r + ε))), u x = v x := huv_ae
    rw [ae_restrict_iff' measurableSet_ball] at huv_ae'
    filter_upwards [huv_ae'] with x hx
    by_cases hmem : x ∈ B
    · simp [u₀, v₀, indicator_of_mem hmem, hx hmem]
    · simp [u₀, v₀, indicator_of_notMem hmem]
  have hmoll_eq : ∀ x : Coord n, mollify hε u₀ x = mollify hε v₀ x := fun x => by
    simp only [mollify_def_swap]
    refine integral_congr_ae ?_
    filter_upwards [huv₀_ae] with y hy
    rw [hy]
  have hv_mem : MemLp v 2 (volume.restrict B) := hu.ae_eq huv_ae
  have hv2_on : IntegrableOn (fun x => (v x) ^ 2) B volume := hv_mem.integrable_sq
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [B, measure_ball_lt_top]⟩
  have hv1_on : IntegrableOn v B volume := hv_mem.integrable one_le_two
  have hv2_int : Integrable (fun x => (v₀ x) ^ 2) volume := by
    have heq : (fun x => (v₀ x) ^ 2) = B.indicator (fun x => (v x) ^ 2) := by
      ext x; by_cases hx : x ∈ B <;> simp [v₀, hx]
    rw [heq]
    exact hv2_on.integrable_indicator measurableSet_ball
  have hv1_int : Integrable v₀ volume := hv1_on.integrable_indicator measurableSet_ball
  let η : Coord n → ℝ := (stdBump n hε).normed volume
  have hη_nn : ∀ y, 0 ≤ η y := (stdBump n hε).nonneg_normed
  have hη_int : Integrable η volume := (stdBump n hε).integrable_normed
  have hη_one : ∫ y : Coord n, η y = 1 := (stdBump n hε).integral_normed
  let F : Coord n × Coord n → ℝ := fun p => η p.2 * (v₀ (p.1 - p.2)) ^ 2
  have hF_meas : Measurable F :=
    ((stdBump n hε).continuous_normed.measurable.comp measurable_snd).mul
      ((hv₀_meas.comp (measurable_fst.sub measurable_snd)).pow_const 2)
  have hF_int : Integrable F ((volume.restrict (ball (0 : Coord n) r)).prod volume) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact ((hv2_int.comp_sub_right y).const_mul (η y)).restrict
    · have hdom : Integrable (fun y : Coord n => η y * ∫ x : Coord n, (v₀ x) ^ 2) volume :=
        hη_int.mul_const _
      refine hdom.mono' (hF_meas.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun x _ =>
        norm_nonneg _)]
      have h1 : ∫ x in ball (0 : Coord n) r, ‖η y * (v₀ (x - y)) ^ 2‖ ≤
          ∫ x : Coord n, η y * (v₀ (x - y)) ^ 2 := by
        calc ∫ x in ball (0 : Coord n) r, ‖η y * (v₀ (x - y)) ^ 2‖
            = ∫ x in ball (0 : Coord n) r, η y * (v₀ (x - y)) ^ 2 := by
              refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hη_nn y) (sq_nonneg _))]
          _ ≤ ∫ x : Coord n, η y * (v₀ (x - y)) ^ 2 :=
              setIntegral_le_integral ((hv2_int.comp_sub_right y).const_mul (η y))
                (Eventually.of_forall fun x => mul_nonneg (hη_nn y) (sq_nonneg _))
      calc ∫ x in ball (0 : Coord n) r, ‖η y * (v₀ (x - y)) ^ 2‖
          ≤ ∫ x : Coord n, η y * (v₀ (x - y)) ^ 2 := h1
        _ = η y * ∫ x : Coord n, (v₀ (x - y)) ^ 2 := integral_const_mul _ _
        _ = η y * ∫ x : Coord n, (v₀ x) ^ 2 := by
            rw [integral_sub_right_eq_self (fun x => (v₀ x) ^ 2) y]
  have hlhs_int : IntegrableOn (fun x => (mollify hε v₀ x) ^ 2) (ball (0 : Coord n) r) volume := by
    have hc : Continuous (fun x => (mollify hε v₀ x) ^ 2) :=
      (mollify_contDiff hε hv1_int.locallyIntegrable).continuous.pow 2
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Coord n) r)).mono_set
      ball_subset_closedBall
  have hrhs_int : IntegrableOn (fun x => ∫ y : Coord n, η y * (v₀ (x - y)) ^ 2)
      (ball (0 : Coord n) r) volume := hF_int.integral_prod_left
  calc ∫ x in ball (0 : Coord n) r, (mollify hε u₀ x) ^ 2
      = ∫ x in ball (0 : Coord n) r, (mollify hε v₀ x) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_; rw [hmoll_eq x]
    _ ≤ ∫ x in ball (0 : Coord n) r, ∫ y : Coord n, η y * (v₀ (x - y)) ^ 2 := by
        refine integral_mono hlhs_int hrhs_int fun x => ?_
        simpa only [mollify_def] using
          mollify_sq_le hε hv2_int.locallyIntegrable hv1_int.locallyIntegrable x
    _ = ∫ y : Coord n, ∫ x in ball (0 : Coord n) r, η y * (v₀ (x - y)) ^ 2 :=
        integral_integral_swap hF_int
    _ ≤ ∫ y : Coord n, η y * ∫ x : Coord n, (v₀ x) ^ 2 := by
        refine integral_mono hF_int.integral_prod_right (hη_int.mul_const _) fun y => ?_
        calc ∫ x in ball (0 : Coord n) r, η y * (v₀ (x - y)) ^ 2
            ≤ ∫ x : Coord n, η y * (v₀ (x - y)) ^ 2 :=
              setIntegral_le_integral ((hv2_int.comp_sub_right y).const_mul (η y))
                (Eventually.of_forall fun x => mul_nonneg (hη_nn y) (sq_nonneg _))
          _ = η y * ∫ x : Coord n, (v₀ (x - y)) ^ 2 := integral_const_mul _ _
          _ = η y * ∫ x : Coord n, (v₀ x) ^ 2 := by
              rw [integral_sub_right_eq_self (fun x => (v₀ x) ^ 2) y]
    _ = ∫ x : Coord n, (v₀ x) ^ 2 := by rw [integral_mul_const, hη_one, one_mul]
    _ = ∫ x in B, (v x) ^ 2 := by
        have heq : (fun x => (v₀ x) ^ 2) = B.indicator (fun x => (v x) ^ 2) := by
          ext x; by_cases hx : x ∈ B <;> simp [v₀, hx]
        rw [heq, integral_indicator measurableSet_ball]
    _ = ∫ x in B, (u x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [huv_ae] with x hx
        rw [hx]
lemma mollify_tendstoUniformlyOn {u u₀ : Coord n → ℝ} {s K : Set (Coord n)}
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hu : ContinuousOn u s) (heq : EqOn u₀ u s)
    (hmu : AEStronglyMeasurable u₀ volume)
    {ε : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε m) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn (fun m => mollify (hε_pos m) u₀) u atTop K := by
  obtain ⟨δ₀, hδ₀, hct_sub⟩ := hK.exists_cthickening_subset_open hs hKs
  let K' := cthickening δ₀ K
  have hK'_comp : IsCompact K' := hK.cthickening
  have huc : UniformContinuousOn u K' :=
    hK'_comp.uniformContinuousOn_of_continuous (hu.mono hct_sub)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨ρ, hρ, hρ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη)
  have hev : ∀ᶠ m in atTop, ε m < min ρ δ₀ := by
    have hlim := (Metric.tendsto_nhds.mp hε_lim) (min ρ δ₀) (lt_min hρ hδ₀)
    filter_upwards [hlim] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos m)] at hm
    exact hm
  filter_upwards [hev] with m hm x hx
  have hε_lt_ρ : ε m < ρ := lt_of_lt_of_le hm (min_le_left _ _)
  have hε_lt_δ : ε m < δ₀ := lt_of_lt_of_le hm (min_le_right _ _)
  have hball_sub : ball x (ε m) ⊆ K' := fun y hy =>
    Metric.mem_cthickening_of_dist_le y x δ₀ K hx (le_of_lt (lt_trans (mem_ball.mp hy) hε_lt_δ))
  have hx_K' : x ∈ K' := Metric.self_subset_cthickening _ hx
  have hbd : dist (mollify (hε_pos m) u₀ x) (u₀ x) ≤ η / 2 := by
    refine dist_mollify_le (hε_pos m) hmu fun y hy => ?_
    have hy_K' : y ∈ K' := hball_sub hy
    rw [heq (hct_sub hy_K'), heq (hKs hx)]
    exact (hρ_uc y hy_K' x hx_K' (lt_trans (mem_ball.mp hy) hε_lt_ρ)).le
  rw [heq (hKs hx)] at hbd
  rw [dist_comm]
  exact lt_of_le_of_lt hbd (half_lt_self hη)
end Mollifiers
section WeakDerivatives
variable {n : ℕ}
def HasWeakPartial (u g : Coord n → ℝ) (i : Fin n) (s : Set (Coord n)) : Prop :=
  ∀ φ : Coord n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
    ∫ x : Coord n, u x * partialDeriv i φ x = - ∫ x : Coord n, g x * φ x
lemma HasWeakPartial.of_contDiffOn {u : Coord n → ℝ} {s : Set (Coord n)}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) (i : Fin n) :
    HasWeakPartial u (partialDeriv i u) i s := fun φ hφ hsupp hsub =>
  integral_mul_partialDeriv_eq_neg hs hu (hφ.of_le (by simp)) hsupp hsub i
lemma ae_eq_zero_of_forall_test {w : Coord n → ℝ} {s : Set (Coord n)}
    (hs : IsOpen s) (hw : LocallyIntegrableOn w s volume)
    (htest : ∀ φ : Coord n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
      ∫ x : Coord n, w x * φ x = 0) :
    ∀ᵐ x ∂(volume.restrict s), w x = 0 := by
  have hball_ae : ∀ x₀ ∈ s, ∃ r > 0,
      ball x₀ r ⊆ s ∧ ∀ᵐ x ∂(volume.restrict (ball x₀ r)), w x = 0 := by
    intro x₀ hx₀
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
    let r : ℝ := R / 4
    have hr : 0 < r := by positivity
    refine ⟨r, hr, (ball_subset_ball (by dsimp only [r]; linarith)).trans hRsub, ?_⟩
    let B₂ : Set (Coord n) := ball x₀ (2 * r)
    have hB₂_cl : closedBall x₀ (2 * r) ⊆ s :=
      (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hRsub
    let w₁ : Coord n → ℝ := B₂.indicator w
    have hw₁_int : Integrable w₁ volume :=
      (hw.integrableOn_compact_subset hB₂_cl (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall |>.integrable_indicator measurableSet_ball
    let seq : ℕ → ℝ := fun m => r / ((m : ℝ) + 2)
    have hseq_pos : ∀ m, 0 < seq m := fun m => by positivity
    have hseq_lt : ∀ m, seq m < r := fun m => by
      dsimp only [seq]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    let bumps : ℕ → ContDiffBump (0 : Coord n) := fun m => stdBump n (hseq_pos m)
    have h_ae_lim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := bumps) (l := atTop) (K := 2) (μ := volume)
      (by
        change Tendsto (fun m : ℕ => r / ((m : ℝ) + 2)) atTop (𝓝 0)
        have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun m => by
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
              ring_nf
        simpa [div_eq_mul_inv] using h1.const_mul r)
      (Eventually.of_forall fun m => by
        change seq m ≤ 2 * (seq m / 2); linarith)
      hw₁_int.locallyIntegrable
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [h_ae_lim] with x hx hx_mem
    have hconv0 : ∀ m : ℕ, ((bumps m).normed volume ⋆[lsmul ℝ ℝ, volume] w₁) x = 0 := by
      intro m
      change mollify (hseq_pos m) w₁ x = 0
      rw [mollify_def_swap]
      let φ : Coord n → ℝ := fun y => (stdBump n (hseq_pos m)).normed volume (x - y)
      have hφ_cd : ContDiff ℝ ∞ φ :=
        (stdBump n (hseq_pos m)).contDiff_normed.comp (contDiff_const.sub contDiff_id)
      have hφ_supp : HasCompactSupport φ :=
        (stdBump n (hseq_pos m)).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
      have hφ_sub_B₂ : tsupport φ ⊆ B₂ := by
        intro y hy
        have hcl : x - y ∈ tsupport ((stdBump n (hseq_pos m)).normed volume) := by
          have heq_ts :
              tsupport (((stdBump n (hseq_pos m)).normed volume) ∘ (Homeomorph.subLeft x)) =
              (Homeomorph.subLeft x) ⁻¹' tsupport ((stdBump n (hseq_pos m)).normed volume) :=
            tsupport_comp_eq_preimage _ (Homeomorph.subLeft x)
          have hy' :
              y ∈ tsupport (((stdBump n (hseq_pos m)).normed volume) ∘ (Homeomorph.subLeft x)) := hy
          rw [heq_ts] at hy'
          exact hy'
        rw [(stdBump n (hseq_pos m)).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hcl
        rw [mem_ball] at hx_mem ⊢
        have htri : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        have hdyx : dist y x = ‖x - y‖ := by rw [dist_comm, dist_eq_norm]
        have hlt := hseq_lt m
        change ‖x - y‖ ≤ seq m at hcl
        linarith
      have heq : (fun y => (stdBump n (hseq_pos m)).normed volume (x - y) * w₁ y) =
          fun y => w y * φ y := by
        ext y
        by_cases hy : y ∈ B₂
        · simp [w₁, φ, indicator_of_mem hy, mul_comm]
        · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hφ_sub_B₂ hm)
          simp [w₁, φ, indicator_of_notMem hy, hφ0]
      rw [heq]
      exact htest φ hφ_cd hφ_supp (hφ_sub_B₂.trans (ball_subset_closedBall.trans hB₂_cl))
    simp_rw [hconv0] at hx
    have hw₁x : w₁ x = w x := indicator_of_mem (ball_subset_ball (by linarith) hx_mem) w
    rw [← hw₁x]
    exact tendsto_nhds_unique hx tendsto_const_nhds
  choose r hr_pos hr_sub hr_ae using fun p : s => hball_ae p.1 p.2
  have hcov : s ⊆ ⋃ p : s, ball p.1 (r p) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨t, ht_count, ht_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun p : s => ball p.1 (r p))
      (fun _ => isOpen_ball)
  have hs_sub : s ⊆ ⋃ p ∈ t, ball p.1 (r p) := hcov.trans (by rw [← ht_cov])
  have hnull : volume {x ∈ s | w x ≠ 0} = 0 := by
    refine measure_mono_null (t := ⋃ p ∈ t, {x ∈ ball p.1 (r p) | w x ≠ 0}) ?_ ?_
    · intro x ⟨hxs, hne⟩
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs_sub hxs)
      exact mem_iUnion₂.mpr ⟨p, hp, hxp, hne⟩
    · refine measure_biUnion_null_iff ht_count |>.mpr fun p _ => ?_
      have hae := hr_ae p
      rw [ae_restrict_iff' measurableSet_ball] at hae
      rw [ae_iff] at hae
      have hset : {x ∈ ball p.1 (r p) | w x ≠ 0} = {a | ¬(a ∈ ball p.1 (r p) → w a = 0)} := by
        ext x; simp [Classical.not_imp]
      rw [hset]; exact hae
  rw [ae_restrict_iff' hs.measurableSet, ae_iff]
  have hset : {a | ¬(a ∈ s → w a = 0)} = {x ∈ s | w x ≠ 0} := by
    ext x; simp [Classical.not_imp]
  rw [hset]; exact hnull
lemma partialDeriv_mollify_of_hasWeakPartial {ε : ℝ} (hε : 0 < ε)
    {u g : Coord n → ℝ} {i : Fin n} {s : Set (Coord n)}
    (hu : LocallyIntegrable u volume)
    (hw : HasWeakPartial u g i s) {x : Coord n} (hcl : closedBall x ε ⊆ s) :
    partialDeriv i (mollify hε u) x = mollify hε g x := by
  rw [partialDeriv_mollify_eq hε hu i x, mollify_def_swap]
  let η : Coord n → ℝ := (stdBump n hε).normed volume
  let φ : Coord n → ℝ := fun y => η (x - y)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (stdBump n hε).contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport φ :=
    (stdBump n hε).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  have hφ_sub : tsupport φ ⊆ s := by
    intro y hy
    have hmem : x - y ∈ tsupport η := by
      have : tsupport φ = (Homeomorph.subLeft x) ⁻¹' tsupport η :=
        tsupport_comp_eq_preimage η (Homeomorph.subLeft x)
      rw [this] at hy; exact hy
    rw [(stdBump n hε).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hmem
    exact hcl (by rwa [mem_closedBall, dist_eq_norm, norm_sub_rev])
  have hpd_φ : ∀ y : Coord n, partialDeriv i φ y = - partialDeriv i η (x - y) := by
    intro y
    have hη_fd : HasFDerivAt η (fderiv ℝ η (x - y)) (x - y) :=
      ((stdBump n hε).contDiff_normed (n := 1)).differentiable one_ne_zero (x - y) |>.hasFDerivAt
    have hsub_fd : HasFDerivAt (fun z : Coord n => x - z)
        (-ContinuousLinearMap.id ℝ (Coord n)) y := by
      simpa using (hasFDerivAt_id y).const_sub x
    have hcomp : HasFDerivAt φ
        ((fderiv ℝ η (x - y)).comp (-ContinuousLinearMap.id ℝ (Coord n))) y :=
      hη_fd.comp y hsub_fd
    rw [partialDeriv_eq_of_hasFDerivAt hcomp i]
    simp [partialDeriv]
  have hweak := hw φ hφ_cd hφ_supp hφ_sub
  have hlhs : ∫ y : Coord n, partialDeriv i η (x - y) * u y =
      - ∫ y : Coord n, u y * partialDeriv i φ y := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hpd_φ y]; ring
  rw [hlhs, hweak, neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [φ, η]
  ring
lemma contDiffOn_one_of_continuous_hasWeakPartial {u : Coord n → ℝ} {g : Fin n → Coord n → ℝ}
    {s : Set (Coord n)} (hs : IsOpen s)
    (hu : ContinuousOn u s) (hg : ∀ i, ContinuousOn (g i) s)
    (hw : ∀ i, HasWeakPartial u (g i) i s) :
    ContDiffOn ℝ 1 u s ∧ ∀ i, ∀ x ∈ s, partialDeriv i u x = g i x := by
  refine contDiffOn_one_of_axis_integral hs hg ?_
  intro x hx i t hseg
  let γ : ℝ → Coord n := fun τ => x + τ • eVec i
  have hγ_cont : Continuous γ := by fun_prop
  have hseg_comp : IsCompact (γ '' uIcc (0 : ℝ) t) := isCompact_uIcc.image hγ_cont
  have hseg_sub : γ '' uIcc (0 : ℝ) t ⊆ s := by
    rintro _ ⟨τ, hτ, rfl⟩; exact hseg τ hτ
  obtain ⟨δ₀, hδ₀, hthick⟩ := hseg_comp.exists_thickening_subset_open hs hseg_sub
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  let K : Set (Coord n) := cthickening δ (γ '' uIcc (0 : ℝ) t)
  have hK_comp : IsCompact K := hseg_comp.cthickening
  have hK_sub : K ⊆ s :=
    (Metric.cthickening_subset_thickening' hδ₀ (half_lt_self hδ₀) _).trans hthick
  let u₀ : Coord n → ℝ := K.indicator u
  let g₀ : Coord n → ℝ := K.indicator (g i)
  have hu₀_int : Integrable u₀ volume :=
    (hu.mono hK_sub).integrableOn_compact hK_comp |>.integrable_indicator hK_comp.measurableSet
  have hg₀_int : Integrable g₀ volume :=
    ((hg i).mono hK_sub).integrableOn_compact hK_comp |>.integrable_indicator hK_comp.measurableSet
  have hK_int_open : IsOpen (interior K) := isOpen_interior
  have hseg_int : ∀ τ ∈ uIcc (0 : ℝ) t, closedBall (γ τ) (δ / 2) ⊆ interior K := by
    intro τ hτ
    have hopen : ball (γ τ) δ ⊆ K := fun y hy =>
      Metric.mem_cthickening_of_dist_le y (γ τ) δ (γ '' uIcc (0 : ℝ) t) ⟨τ, hτ, rfl⟩
        (mem_ball.mp hy).le
    exact (closedBall_subset_ball (half_lt_self hδ)).trans
      (interior_maximal hopen isOpen_ball)
  have hw₀ : HasWeakPartial u₀ g₀ i (interior K) := by
    intro φ hφ hsupp hsub
    have hsub_s : tsupport φ ⊆ s := hsub.trans (interior_subset.trans hK_sub)
    have h1 : (fun y => u₀ y * partialDeriv i φ y) = fun y => u y * partialDeriv i φ y := by
      ext y
      by_cases hy : y ∈ K
      · simp [u₀, indicator_of_mem hy]
      · have hnot : y ∉ tsupport φ := fun hm => hy (interior_subset (hsub hm))
        have hev : φ =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        have hpd0 : partialDeriv i φ y = 0 := by
          rw [partialDeriv_congr_of_eventuallyEq hev i]; simp [partialDeriv]
        simp [hpd0]
    have h2 : (fun y => g₀ y * φ y) = fun y => g i y * φ y := by
      ext y
      by_cases hy : y ∈ K
      · simp [g₀, indicator_of_mem hy]
      · have hnot : y ∉ tsupport φ := fun hm => hy (interior_subset (hsub hm))
        simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [h1, h2]
    exact hw i φ hφ hsupp hsub_s
  let ε : ℕ → ℝ := fun m => (δ / 4) / ((m : ℝ) + 1)
  have hε_pos : ∀ m, 0 < ε m := fun m => by positivity
  have hε_le : ∀ m, ε m ≤ δ / 2 := fun m => by
    dsimp only [ε]
    have : (δ / 4) / ((m : ℝ) + 1) ≤ δ / 4 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [ε, div_eq_mul_inv] using h1.const_mul (δ / 4)
  have hftc : ∀ m : ℕ,
      mollify (hε_pos m) u₀ (γ t) - mollify (hε_pos m) u₀ (γ 0) =
        ∫ τ in (0 : ℝ)..t, mollify (hε_pos m) g₀ (γ τ) := by
    intro m
    have hcd : ContDiff ℝ 1 (mollify (hε_pos m) u₀) :=
      (mollify_contDiff (hε_pos m) hu₀_int.locallyIntegrable).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have h1 := sub_eq_integral_partialDeriv isOpen_univ hcd.contDiffOn (x := x) (i := i)
      (t := t) (fun _ _ => trivial)
    simp only [γ, zero_smul, add_zero] at h1 ⊢
    rw [h1]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have hcl : closedBall (γ τ) (ε m) ⊆ interior K :=
      (closedBall_subset_closedBall (hε_le m)).trans (hseg_int τ hτ)
    exact partialDeriv_mollify_of_hasWeakPartial (hε_pos m) hu₀_int.locallyIntegrable hw₀ hcl
  have hseg_sub_int : γ '' uIcc (0 : ℝ) t ⊆ interior K := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact hseg_int τ hτ (mem_closedBall_self (by positivity))
  have hu_unif := mollify_tendstoUniformlyOn isOpen_interior hseg_comp hseg_sub_int
    (hu.mono (interior_subset.trans hK_sub))
    (fun y hy => indicator_of_mem (interior_subset hy) u)
    hu₀_int.aestronglyMeasurable hε_pos hε_lim
  have hg_unif := mollify_tendstoUniformlyOn isOpen_interior hseg_comp hseg_sub_int
    ((hg i).mono (interior_subset.trans hK_sub))
    (fun y hy => indicator_of_mem (interior_subset hy) (g i))
    hg₀_int.aestronglyMeasurable hε_pos hε_lim
  have hlhs_lim : Tendsto (fun m => mollify (hε_pos m) u₀ (γ t) - mollify (hε_pos m) u₀ (γ 0))
      atTop (𝓝 (u (γ t) - u (γ 0))) :=
    (hu_unif.tendsto_at ⟨t, Set.right_mem_uIcc, rfl⟩).sub
      (hu_unif.tendsto_at ⟨0, Set.left_mem_uIcc, rfl⟩)
  have hrhs_lim : Tendsto (fun m => ∫ τ in (0 : ℝ)..t, mollify (hε_pos m) g₀ (γ τ))
      atTop (𝓝 (∫ τ in (0 : ℝ)..t, g i (γ τ))) := by
    obtain ⟨M, hM⟩ := hseg_comp.exists_bound_of_continuousOn ((hg i).mono hseg_sub)
    obtain ⟨N, hN⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp hg_unif 1 zero_lt_one).exists_forall_of_atTop
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => max M 0 + 1) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun m =>
        ((mollify_contDiff (hε_pos m) hg₀_int.locallyIntegrable).continuous.comp
          hγ_cont).aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop N] with m hm
      refine Eventually.of_forall fun τ hτ => ?_
      have hmem : γ τ ∈ γ '' uIcc (0 : ℝ) t := ⟨τ, Set.uIoc_subset_uIcc hτ, rfl⟩
      have hd : |mollify (hε_pos m) g₀ (γ τ) - g i (γ τ)| < 1 := by
        simpa [Real.dist_eq, abs_sub_comm] using hN m hm (γ τ) hmem
      have hb : |g i (γ τ)| ≤ max M 0 := (hM (γ τ) hmem).trans (le_max_left _ _)
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (mollify (hε_pos m) g₀ (γ τ)) (g i (γ τ))]
    · exact Eventually.of_forall fun τ hτ =>
        hg_unif.tendsto_at ⟨τ, Set.uIoc_subset_uIcc hτ, rfl⟩
  have heq_lim := tendsto_nhds_unique (hlhs_lim.congr hftc) hrhs_lim
  simpa [γ] using heq_lim
lemma exists_L2_weak_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {s : Set (Coord n)} {C : ℝ} (hC : 0 ≤ C)
    (f : ι → Coord n → ℝ)
    (hf : ∀ᶠ m in l, MemLp (f m) 2 (volume.restrict s) ∧
      ∫ x in s, (f m x) ^ 2 ≤ C ^ 2) :
    ∃ w : Coord n → ℝ, MemLp w 2 (volume.restrict s) ∧
      (∫ x in s, (w x) ^ 2 ≤ C ^ 2) ∧
      ∀ (φ : Coord n → ℝ) (L : ℝ), MemLp φ 2 (volume.restrict s) →
        Tendsto (fun m => ∫ x in s, f m x * φ x) l (𝓝 L) →
        ∫ x in s, w x * φ x = L := by
  classical
  let μ : Measure (Coord n) := volume.restrict s
  let H := Lp ℝ 2 μ
  let F : ι → H := fun m =>
    if h : MemLp (f m) 2 μ then h.toLp (f m) else 0
  let T : ι → WeakDual ℝ H := fun m =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (F m))
  let K : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) C
  have hK_comp : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C
  have hF_norm : ∀ m, MemLp (f m) 2 μ → (∫ x in s, (f m x) ^ 2 ≤ C ^ 2) → ‖F m‖ ≤ C := by
    intro m hm hsq
    have hFm : F m = hm.toLp (f m) := dif_pos hm
    rw [hFm]
    have hnsq : ‖hm.toLp (f m)‖ ^ 2 = ∫ x in s, (f m x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with x hx
      simp [hx, sq]
    nlinarith [norm_nonneg (hm.toLp (f m))]
  have hT_mem : ∀ᶠ m in l, T m ∈ K := by
    filter_upwards [hf] with m ⟨hm, hsq⟩
    simp only [K, mem_preimage, mem_closedBall, dist_zero_right, T]
    change ‖InnerProductSpace.toDual ℝ H (F m)‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    exact hF_norm m hm hsq
  have hle : Filter.map T l ≤ 𝓟 K := Filter.le_principal_iff.mpr hT_mem
  have : (Filter.map T l).NeBot := Filter.map_neBot
  obtain ⟨ℓ, hℓK, hcl⟩ := hK_comp.exists_clusterPt hle
  let wLp : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ℓ)
  let w : Coord n → ℝ := wLp
  have hw_mem : MemLp w 2 μ := Lp.memLp wLp
  have hw_norm : ‖wLp‖ ≤ C := by
    have h1 : ‖WeakDual.toStrongDual ℓ‖ ≤ C := by simpa [K, mem_closedBall] using hℓK
    simpa [wLp, LinearIsometryEquiv.norm_map] using h1
  have hw_sq : ∫ x in s, (w x) ^ 2 ≤ C ^ 2 := by
    have hnsq : ‖wLp‖ ^ 2 = ∫ x in s, (w x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [w, sq]
    rw [← hnsq]
    nlinarith [norm_nonneg wLp]
  refine ⟨w, hw_mem, hw_sq, fun φ L hφ hlim => ?_⟩
  let φLp : H := hφ.toLp φ
  let ev : WeakDual ℝ H → ℝ := fun ψ => ψ φLp
  have hev_cont : Continuous ev := WeakBilin.eval_continuous _ φLp
  have hcl_ev : ClusterPt (ev ℓ) (Filter.map (fun m => ev (T m)) l) := by
    have h1 := hcl.map hev_cont.continuousAt tendsto_map
    rw [Filter.map_map] at h1
    exact h1
  have hev_eq : ∀ᶠ m in l, ev (T m) = ∫ x in s, f m x * φ x := by
    filter_upwards [hf] with m ⟨hm, _⟩
    have hFm : F m = hm.toLp (f m) := dif_pos hm
    have hpair : ev (T m) = ⟪F m, φLp⟫ := rfl
    rw [hpair, hFm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, hφ.coeFn_toLp] with x hxm hxφ
    simp [φLp, hxm, hxφ, mul_comm]
  have hlim_ev : Tendsto (fun m => ev (T m)) l (𝓝 L) := hlim.congr' (hev_eq.mono fun _ h => h.symm)
  have heq_val : ev ℓ = L := by
    have hcl_L : ClusterPt (ev ℓ) (𝓝 L) := hcl_ev.mono hlim_ev
    exact eq_of_nhds_neBot hcl_L
  have hw_pair : ∫ x in s, w x * φ x = ev ℓ := by
    have h1 : ev ℓ = ⟪wLp, φLp⟫ := by
      change (WeakDual.toStrongDual ℓ) φLp = ⟪wLp, φLp⟫
      have h2 : WeakDual.toStrongDual ℓ = InnerProductSpace.toDual ℝ H wLp := by simp [wLp]
      rw [h2]
      rfl
    rw [h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp] with x hxφ
    simp [w, φLp, hxφ, mul_comm]
  rw [hw_pair, heq_val]
lemma exists_weakDeriv_L2_of_diffQuot_bounded {u : Coord n → ℝ} {s : Set (Coord n)}
    (hs : IsOpen s) (hu : LocallyIntegrableOn u s volume)
    (k : Fin n) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hbd : ∀ t : ℝ, t ≠ 0 → |t| < δ →
      MemLp (diffQuot k t u) 2 (volume.restrict s) ∧
      ∫ x in s, (diffQuot k t u x) ^ 2 ≤ C ^ 2) :
    ∃ w : Coord n → ℝ, MemLp w 2 (volume.restrict s) ∧
      (∫ x in s, (w x) ^ 2 ≤ C ^ 2) ∧ HasWeakPartial u w k s := by
  have h_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, MemLp (diffQuot k t u) 2 (volume.restrict s) ∧
      ∫ x in s, (diffQuot k t u x) ^ 2 ≤ C ^ 2 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht hne
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact hbd t hne ht
  obtain ⟨w, hw_mem, hw_sq, hw_lim⟩ :=
    exists_L2_weak_limit (l := 𝓝[≠] (0 : ℝ)) hC (fun t => diffQuot k t u) h_ev
  refine ⟨w, hw_mem, hw_sq, fun φ hφ hsupp hsub => ?_⟩
  have hφ_mem : MemLp φ 2 (volume.restrict s) :=
    (hφ.continuous.memLp_of_hasCompactSupport hsupp).restrict s
  have hlim_rhs : Tendsto (fun t : ℝ => ∫ x in s, diffQuot k t u x * φ x) (𝓝[≠] 0)
      (𝓝 (- ∫ x : Coord n, u x * partialDeriv k φ x)) := by
    have hcomp : IsCompact (tsupport φ) := hsupp
    obtain ⟨δ₁, hδ₁, hK₁_sub⟩ := hcomp.exists_cthickening_subset_open hs hsub
    have hneg : Tendsto (fun t : ℝ => - ∫ x : Coord n, u x * diffQuot k (-t) φ x) (𝓝[≠] 0)
        (𝓝 (- ∫ x : Coord n, u x * partialDeriv k φ x)) := by
      have hneg_map : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht => neg_ne_zero.mpr ht⟩
        have h0 : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa using continuous_neg.tendsto (0 : ℝ)
        exact h0.mono_left nhdsWithin_le_nhds
      exact ((tendsto_integral_mul_diffQuot hs hu (hφ.of_le (by simp)) hsupp hsub k).comp
        hneg_map).neg
    refine hneg.congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₁ hδ)] with t ht hne
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht1 : |t| < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have hset_eq : ∫ x in s, diffQuot k t u x * φ x = ∫ x : Coord n, diffQuot k t u x * φ x := by
      rw [← integral_indicator hs.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ s
      · simp [indicator_of_mem hx]
      · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hsub hm)
        simp [indicator_of_notMem hx, h0]
    rw [hset_eq]
    have huφ_int : Integrable (fun x : Coord n => u x * φ x) volume := by
      have huK : IntegrableOn u (tsupport φ) volume :=
        hu.integrableOn_compact_subset hsub hsupp
      obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuousOn hφ.continuous.continuousOn
      have hdom : Integrable ((tsupport φ).indicator (fun x => ‖u x‖ * max M 0)) volume :=
        IntegrableOn.integrable_indicator (huK.norm.mul_const (max M 0))
          (isClosed_tsupport φ).measurableSet
      refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
      · have heq : (fun x => u x * φ x) = fun x => (tsupport φ).indicator u x * φ x := by
          ext x
          by_cases hx : x ∈ tsupport φ
          · simp [indicator_of_mem hx]
          · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
        rw [heq]
        exact (IntegrableOn.integrable_indicator huK
          (isClosed_tsupport φ).measurableSet).aestronglyMeasurable.mul
          hφ.continuous.aestronglyMeasurable
      · by_cases hx : x ∈ tsupport φ
        · simp only [indicator_of_mem hx, norm_mul]
          exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _)
        · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    have hshift_int : Integrable (fun x : Coord n => u (x + t • eVec k) * φ x) volume := by
      let K := cthickening δ₁ (tsupport φ)
      have hK_comp : IsCompact K := hcomp.cthickening
      have huK : IntegrableOn u K volume := hu.integrableOn_compact_subset hK₁_sub hK_comp
      have huK_shift : Integrable (fun x => K.indicator u (x + t • eVec k)) volume :=
        (IntegrableOn.integrable_indicator huK hK_comp.measurableSet).comp_add_right (t • eVec k)
      obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuousOn hφ.continuous.continuousOn
      have hdom : Integrable (fun x => ‖K.indicator u (x + t • eVec k)‖ * max M 0) volume :=
        huK_shift.norm.mul_const (max M 0)
      have heq : (fun x => u (x + t • eVec k) * φ x) =
          fun x => K.indicator u (x + t • eVec k) * φ x := by
        ext x
        by_cases hx : x ∈ tsupport φ
        · have hmem : x + t • eVec k ∈ K := by
            refine Metric.mem_cthickening_of_dist_le (x + t • eVec k) x δ₁ (tsupport φ) hx ?_
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
            exact ht1.le
          simp [indicator_of_mem hmem]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      rw [heq]
      refine hdom.mono' (huK_shift.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      by_cases hx : x ∈ tsupport φ
      · exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]
        exact mul_nonneg (norm_nonneg _) (le_max_right _ _)
    exact (integral_diffQuot_mul_eq_neg k hne huφ_int hshift_int).symm
  have heq := hw_lim φ (- ∫ x : Coord n, u x * partialDeriv k φ x) hφ_mem hlim_rhs
  have hset_w : ∫ x in s, w x * φ x = ∫ x : Coord n, w x * φ x := by
    rw [← integral_indicator hs.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ s
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm => hx (hsub hm)]
  rw [hset_w] at heq
  linarith
lemma exists_weakDeriv_L2_of_smooth_approx {u : Coord n → ℝ} {s : Set (Coord n)}
    (hs : IsOpen s) (u_seq : ℕ → Coord n → ℝ) (k : Fin n) {C : ℝ} (hC : 0 ≤ C)
    (hcd : ∀ m, ContDiffOn ℝ 1 (u_seq m) s)
    (hunif : ∀ K : Set (Coord n), IsCompact K → K ⊆ s →
      TendstoUniformlyOn u_seq u atTop K)
    (hL2 : ∀ m, MemLp (partialDeriv k (u_seq m)) 2 (volume.restrict s) ∧
      ∫ x in s, (partialDeriv k (u_seq m) x) ^ 2 ≤ C ^ 2) :
    ∃ w : Coord n → ℝ, MemLp w 2 (volume.restrict s) ∧
      (∫ x in s, (w x) ^ 2 ≤ C ^ 2) ∧ HasWeakPartial u w k s := by
  obtain ⟨w, hw_mem, hw_sq, hw_lim⟩ :=
    exists_L2_weak_limit (l := atTop) hC (fun m => partialDeriv k (u_seq m))
      (Eventually.of_forall hL2)
  refine ⟨w, hw_mem, hw_sq, fun φ hφ hsupp hsub => ?_⟩
  have hφ_mem : MemLp φ 2 (volume.restrict s) :=
    (hφ.continuous.memLp_of_hasCompactSupport hsupp).restrict s
  have hpd_supp : HasCompactSupport (partialDeriv k φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => ?_
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : partialDeriv k φ x = 0 := by
      rw [partialDeriv_congr_of_eventuallyEq hev k]; simp [partialDeriv]
    exact hx h0
  have hpd_cont : Continuous (partialDeriv k φ) := by
    rw [← continuousOn_univ]
    exact partialDeriv_continuousOn isOpen_univ (hφ.of_le (by norm_num)).contDiffOn k
  have hlim : Tendsto (fun m => ∫ x in s, partialDeriv k (u_seq m) x * φ x) atTop
      (𝓝 (- ∫ x : Coord n, u x * partialDeriv k φ x)) := by
    have heq_m : ∀ m, ∫ x in s, partialDeriv k (u_seq m) x * φ x =
        - ∫ x in tsupport φ, u_seq m x * partialDeriv k φ x := by
      intro m
      have h1 : ∫ x in s, partialDeriv k (u_seq m) x * φ x =
          ∫ x : Coord n, partialDeriv k (u_seq m) x * φ x := by
        rw [← integral_indicator hs.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ s
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm => hx (hsub hm)]
      have h2 := integral_mul_partialDeriv_eq_neg hs (hcd m) (hφ.of_le (by simp)) hsupp hsub k
      have h3 : ∫ x : Coord n, u_seq m x * partialDeriv k φ x =
          ∫ x in tsupport φ, u_seq m x * partialDeriv k φ x := by
        rw [← integral_indicator (isClosed_tsupport φ).measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ tsupport φ
        · simp [indicator_of_mem hx]
        · have hev : φ =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          have hpd0 : partialDeriv k φ x = 0 := by
            rw [partialDeriv_congr_of_eventuallyEq hev k]; simp [partialDeriv]
          simp [indicator_of_notMem hx, hpd0]
      linarith
    simp_rw [heq_m]
    have htarget : ∫ x : Coord n, u x * partialDeriv k φ x =
        ∫ x in tsupport φ, u x * partialDeriv k φ x := by
      rw [← integral_indicator (isClosed_tsupport φ).measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport φ
      · simp [indicator_of_mem hx]
      · have hev : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hpd0 : partialDeriv k φ x = 0 := by
          rw [partialDeriv_congr_of_eventuallyEq hev k]; simp [partialDeriv]
        simp [indicator_of_notMem hx, hpd0]
    rw [htarget]
    refine Tendsto.neg ?_
    have hunif_K := hunif (tsupport φ) hsupp hsub
    obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuousOn hpd_cont.continuousOn
    obtain ⟨N, hN⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp hunif_K 1 zero_lt_one).exists_forall_of_atTop
    have huc : ContinuousOn u (tsupport φ) :=
      hunif_K.continuousOn (Eventually.of_forall fun m => (hcd m).continuousOn.mono hsub).frequently
    obtain ⟨Mu, hMu⟩ := hsupp.exists_bound_of_continuousOn huc
    let B : Coord n → ℝ := fun _ => (max Mu 0 + 1) * max M 0
    have hB_int : IntegrableOn B (tsupport φ) volume :=
      integrableOn_const hsupp.measure_lt_top.ne
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · exact Eventually.of_forall fun m =>
        (((hcd m).continuousOn.mono hsub).mul hpd_cont.continuousOn).aestronglyMeasurable
          (isClosed_tsupport φ).measurableSet
    · filter_upwards [Filter.eventually_ge_atTop N] with m hm
      rw [ae_restrict_iff' (isClosed_tsupport φ).measurableSet]
      refine Eventually.of_forall fun x hx => ?_
      have hdist : dist (u_seq m x) (u x) < 1 := by
        rw [dist_comm]; exact hN m hm x hx
      rw [Real.dist_eq] at hdist
      have hu_bd : ‖u x‖ ≤ max Mu 0 := (hMu x hx).trans (le_max_left _ _)
      have hum_bd : ‖u_seq m x‖ ≤ max Mu 0 + 1 := by
        rw [Real.norm_eq_abs] at hu_bd ⊢
        linarith [abs_sub_abs_le_abs_sub (u_seq m x) (u x)]
      have hpd_bd : ‖partialDeriv k φ x‖ ≤ max M 0 := (hM x hx).trans (le_max_left _ _)
      rw [norm_mul]
      exact mul_le_mul hum_bd hpd_bd (norm_nonneg _) (by positivity)
    · rw [ae_restrict_iff' (isClosed_tsupport φ).measurableSet]
      refine Eventually.of_forall fun x hx => ?_
      exact (hunif_K.tendsto_at hx).mul tendsto_const_nhds
  have heq := hw_lim φ (- ∫ x : Coord n, u x * partialDeriv k φ x) hφ_mem hlim
  have hset_w : ∫ x in s, w x * φ x = ∫ x : Coord n, w x * φ x := by
    rw [← integral_indicator hs.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ s
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm => hx (hsub hm)]
  rw [hset_w] at heq
  linarith
lemma hasWeakPartial_symm {u w₁ w₂ : Coord n → ℝ} {s : Set (Coord n)}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s)
    (hw₁_loc : LocallyIntegrableOn w₁ s volume) (hw₂_loc : LocallyIntegrableOn w₂ s volume)
    (i j : Fin n)
    (hw₁ : HasWeakPartial (partialDeriv j u) w₁ i s)
    (hw₂ : HasWeakPartial (partialDeriv i u) w₂ j s) :
    ∀ᵐ x ∂(volume.restrict s), w₁ x = w₂ x := by
  have hdiff : ∀ᵐ x ∂(volume.restrict s), w₁ x - w₂ x = 0 := by
    refine ae_eq_zero_of_forall_test hs (hw₁_loc.sub hw₂_loc) fun φ hφ hsupp hsub => ?_
    have hsub_eq : ∫ x : Coord n, (w₁ x - w₂ x) * φ x =
        (∫ x : Coord n, w₁ x * φ x) - ∫ x : Coord n, w₂ x * φ x := by
      have hint : ∀ w : Coord n → ℝ, LocallyIntegrableOn w s volume →
          Integrable (fun x : Coord n => w x * φ x) volume := fun w hw_loc => by
        have hwK := hw_loc.integrableOn_compact_subset hsub hsupp
        obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuousOn hφ.continuous.continuousOn
        have hdom : Integrable ((tsupport φ).indicator (fun x => ‖w x‖ * max M 0)) volume :=
          IntegrableOn.integrable_indicator (hwK.norm.mul_const (max M 0))
            (isClosed_tsupport φ).measurableSet
        refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
        · have heq : (fun x => w x * φ x) = fun x => (tsupport φ).indicator w x * φ x := by
            ext x
            by_cases hx : x ∈ tsupport φ
            · simp [indicator_of_mem hx]
            · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
          rw [heq]
          exact (IntegrableOn.integrable_indicator hwK
            (isClosed_tsupport φ).measurableSet).aestronglyMeasurable.mul
            hφ.continuous.aestronglyMeasurable
        · by_cases hx : x ∈ tsupport φ
          · simp only [indicator_of_mem hx, norm_mul]
            exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _)
          · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      simp_rw [sub_mul]
      exact integral_sub (hint w₁ hw₁_loc) (hint w₂ hw₂_loc)
    rw [hsub_eq]
    have h1 := hw₁ φ hφ hsupp hsub
    have h2 := hw₂ φ hφ hsupp hsub
    have hpd_cd : ∀ k, ContDiff ℝ 1 (partialDeriv k φ) := fun k => by
      have hfd : ContDiff ℝ 1 (fderiv ℝ φ) :=
        hφ.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
      exact (ContinuousLinearMap.apply ℝ ℝ (eVec k)).contDiff.comp hfd
    have hpd_sub_tsupp : ∀ k, tsupport (partialDeriv k φ) ⊆ tsupport φ := fun k =>
      closure_minimal (fun x hx => by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have h0 : partialDeriv k φ x = 0 := by
          rw [partialDeriv_congr_of_eventuallyEq hev k]; simp [partialDeriv]
        exact hx h0) (isClosed_tsupport φ)
    have hpd_supp : ∀ k, HasCompactSupport (partialDeriv k φ) := fun k =>
      HasCompactSupport.of_support_subset_isCompact hsupp
        ((subset_tsupport _).trans (hpd_sub_tsupp k))
    have hpd_sub : ∀ k, tsupport (partialDeriv k φ) ⊆ s := fun k =>
      (hpd_sub_tsupp k).trans hsub
    have hibp1 := integral_mul_partialDeriv_eq_neg hs hu (hpd_cd i) (hpd_supp i) (hpd_sub i) j
    have hibp2 := integral_mul_partialDeriv_eq_neg hs hu (hpd_cd j) (hpd_supp j) (hpd_sub j) i
    have hsymm : ∫ x : Coord n, u x * partialDeriv j (partialDeriv i φ) x =
        ∫ x : Coord n, u x * partialDeriv i (partialDeriv j φ) x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [partialDeriv_symm isOpen_univ
        (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn trivial j i]
    linarith
  filter_upwards [hdiff] with x hx
  linarith
lemma tendsto_integral_diffQuot_mul_of_continuous {u w ψ : Coord n → ℝ} {s : Set (Coord n)}
    (hs : IsOpen s) (hu : LocallyIntegrableOn u s volume)
    (hw_mem : MemLp w 2 (volume.restrict s)) (k : Fin n)
    (hw : HasWeakPartial u w k s)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hbd : ∀ t : ℝ, t ≠ 0 → |t| < δ →
      MemLp (diffQuot k t u) 2 (volume.restrict s) ∧
      ∫ x in s, (diffQuot k t u x) ^ 2 ≤ C ^ 2)
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ s) :
    Tendsto (fun t : ℝ => ∫ x in s, diffQuot k t u x * ψ x) (𝓝[≠] 0)
      (𝓝 (∫ x in s, w x * ψ x)) := by
  let μ := volume.restrict s
  have hCS : ∀ (f g : Coord n → ℝ), MemLp f 2 μ → MemLp g 2 μ →
      |∫ x in s, f x * g x| ≤
        Real.sqrt (∫ x in s, (f x) ^ 2) * Real.sqrt (∫ x in s, (g x) ^ 2) := by
    intro f g hf hg
    have h1 := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
    have hinner : ⟪hf.toLp f, hg.toLp g⟫ = ∫ x in s, f x * g x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hxf hxg
      simp [hxf, hxg, mul_comm]
    have hnf : ‖hf.toLp f‖ = Real.sqrt (∫ x in s, (f x) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hxf
      simp [hxf, sq]
    have hng : ‖hg.toLp g‖ = Real.sqrt (∫ x in s, (g x) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hxg
      simp [hxg, sq]
    rw [hinner, hnf, hng] at h1
    exact h1
  let M : ℝ := C + Real.sqrt (∫ x in s, (w x) ^ 2) + 1
  have hM_pos : 0 < M := by positivity
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := hψ_supp.exists_cthickening_subset_open hs hψ_sub
  let K := cthickening r₀ (tsupport ψ)
  have hK_comp : IsCompact K := hψ_supp.cthickening
  have hvol_pos : 0 < (volume K).toReal + 1 := by positivity
  let α : ℝ := η / (3 * M * Real.sqrt ((volume K).toReal + 1))
  have hα_pos : 0 < α := by positivity
  have huc : UniformContinuous ψ := hψ_supp.uniformContinuous_of_continuous hψ_cont
  obtain ⟨ε₀, hε₀, hε₀_uc⟩ := Metric.uniformContinuous_iff.mp huc α hα_pos
  let ε : ℝ := min (ε₀ / 2) r₀
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) hr₀
  let φ : Coord n → ℝ := mollify hε_pos ψ
  have hφ_cd : ContDiff ℝ ∞ φ := mollify_contDiff hε_pos hψ_cont.locallyIntegrable
  have hφ_supp_sub : tsupport φ ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK_comp.isClosed
    by_contra hnot
    have h0 : φ x = 0 := by
      change mollify hε_pos ψ x = 0
      rw [mollify_def_swap]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ tsupport ψ
      · have hdist : r₀ < dist x y := by
          by_contra hle
          push Not at hle
          exact hnot (Metric.mem_cthickening_of_dist_le x y r₀ (tsupport ψ) hy hle)
        have hnot' : x - y ∉ Function.support ((stdBump n hε_pos).normed volume) := by
          rw [(stdBump n hε_pos).support_normed_eq, mem_ball, dist_zero_right]
          have : ε ≤ r₀ := min_le_right _ _
          rw [dist_eq_norm] at hdist; change ¬ ‖x - y‖ < ε; linarith
        simp [Function.notMem_support.mp hnot']
      · simp [image_eq_zero_of_notMem_tsupport hy]
    exact hx h0
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hK_comp (subset_tsupport φ |>.trans hφ_supp_sub)
  have hφ_sub : tsupport φ ⊆ s := hφ_supp_sub.trans hr₀_sub
  have hdiff_pt : ∀ x : Coord n, |φ x - ψ x| ≤ α := fun x => by
    have := dist_mollify_le hε_pos hψ_cont.aestronglyMeasurable (x₀ := x) (δ := α) fun y hy => by
      rw [mem_ball] at hy
      exact (hε₀_uc (lt_of_lt_of_le hy ((min_le_left _ _).trans (half_lt_self hε₀).le))).le
    simpa [φ, Real.dist_eq] using this
  have hdiff_zero : ∀ x : Coord n, x ∉ K → φ x - ψ x = 0 := fun x hx => by
    have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hφ_supp_sub hm)
    have h2 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      hx (Metric.self_subset_cthickening _ hm)
    simp [h1, h2]
  have hdiff_L2 : Real.sqrt (∫ x in s, (ψ x - φ x) ^ 2) ≤ η / (3 * M) := by
    have hsq_le : ∫ x in s, (ψ x - φ x) ^ 2 ≤ α ^ 2 * (volume K).toReal := by
      calc ∫ x in s, (ψ x - φ x) ^ 2
          ≤ ∫ x in K, (ψ x - φ x) ^ 2 := by
            rw [← integral_indicator hs.measurableSet, ← integral_indicator hK_comp.measurableSet]
            refine integral_mono ?_ ?_ fun x => ?_
            · exact ((hψ_cont.sub hφ_cd.continuous).memLp_of_hasCompactSupport
                (hψ_supp.sub hφ_supp)).integrable_sq.indicator hs.measurableSet
            · exact ((hψ_cont.sub hφ_cd.continuous).memLp_of_hasCompactSupport
                (hψ_supp.sub hφ_supp)).integrable_sq.indicator hK_comp.measurableSet
            · by_cases hx : x ∈ K
              · by_cases hxs : x ∈ s
                · simp [indicator_of_mem hx, indicator_of_mem hxs]
                · exact (hxs (hr₀_sub hx)).elim
              · have h0 : ψ x - φ x = 0 := by linarith [hdiff_zero x hx]
                by_cases hxs : x ∈ s <;> simp [indicator_of_notMem hx, hxs, h0]
        _ ≤ ∫ _x in K, α ^ 2 := by
            refine setIntegral_mono_on ?_ (integrableOn_const hK_comp.measure_lt_top.ne)
              hK_comp.measurableSet fun x _ => ?_
            · exact ((hψ_cont.sub hφ_cd.continuous).pow 2).continuousOn.integrableOn_compact
                hK_comp
            · have : |ψ x - φ x| ≤ α := by rw [abs_sub_comm]; exact hdiff_pt x
              nlinarith [abs_nonneg (ψ x - φ x), sq_abs (ψ x - φ x)]
        _ = α ^ 2 * (volume K).toReal := by
            rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    have hsq_lt : ∫ x in s, (ψ x - φ x) ^ 2 ≤ (η / (3 * M)) ^ 2 := by
      calc ∫ x in s, (ψ x - φ x) ^ 2
          ≤ α ^ 2 * (volume K).toReal := hsq_le
        _ ≤ α ^ 2 * ((volume K).toReal + 1) := by nlinarith [sq_nonneg α]
        _ = (η / (3 * M)) ^ 2 := by
            dsimp only [α]
            rw [div_pow, mul_pow, Real.sq_sqrt hvol_pos.le]
            field_simp [hM_pos.ne', hvol_pos.ne']
    exact (Real.sqrt_le_sqrt hsq_lt).trans_eq (Real.sqrt_sq (by positivity))
  have hlim_φ : Tendsto (fun t : ℝ => ∫ x in s, diffQuot k t u x * φ x) (𝓝[≠] 0)
      (𝓝 (∫ x in s, w x * φ x)) := by
    have hset_w : ∫ x in s, w x * φ x = ∫ x : Coord n, w x * φ x := by
      rw [← integral_indicator hs.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ s
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm => hx (hφ_sub hm)]
    rw [hset_w, show ∫ x : Coord n, w x * φ x = - ∫ x : Coord n, u x * partialDeriv k φ x by
      linarith [hw φ hφ_cd hφ_supp hφ_sub]]
    have hneg_map : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht => neg_ne_zero.mpr ht⟩
      have h0 : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using continuous_neg.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    have hneg := ((tendsto_integral_mul_diffQuot hs hu (hφ_cd.of_le (by simp))
      hφ_supp hφ_sub k).comp hneg_map).neg
    obtain ⟨δ₁, hδ₁, hK₁_sub⟩ := hφ_supp.exists_cthickening_subset_open hs hφ_sub
    refine hneg.congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁] with t ht hne
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hset_eq : ∫ x in s, diffQuot k t u x * φ x = ∫ x : Coord n, diffQuot k t u x * φ x := by
      rw [← integral_indicator hs.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ s
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm => hx (hφ_sub hm)]
    rw [hset_eq]
    have huφ_int : Integrable (fun x : Coord n => u x * φ x) volume := by
      have huK := hu.integrableOn_compact_subset hφ_sub hφ_supp
      obtain ⟨Mφ, hMφ⟩ := hφ_supp.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
      have hdom : Integrable ((tsupport φ).indicator (fun x => ‖u x‖ * max Mφ 0)) volume :=
        IntegrableOn.integrable_indicator (huK.norm.mul_const (max Mφ 0))
          (isClosed_tsupport φ).measurableSet
      refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
      · have heq : (fun x => u x * φ x) = fun x => (tsupport φ).indicator u x * φ x := by
          ext x
          by_cases hx : x ∈ tsupport φ
          · simp [indicator_of_mem hx]
          · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
        rw [heq]
        exact (IntegrableOn.integrable_indicator huK
          (isClosed_tsupport φ).measurableSet).aestronglyMeasurable.mul
          hφ_cd.continuous.aestronglyMeasurable
      · by_cases hx : x ∈ tsupport φ
        · simp only [indicator_of_mem hx, norm_mul]
          exact mul_le_mul_of_nonneg_left ((hMφ x hx).trans (le_max_left _ _)) (norm_nonneg _)
        · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    have hshift_int : Integrable (fun x : Coord n => u (x + t • eVec k) * φ x) volume := by
      let K₁ := cthickening δ₁ (tsupport φ)
      have hK₁_comp : IsCompact K₁ := hφ_supp.cthickening
      have huK₁ := hu.integrableOn_compact_subset hK₁_sub hK₁_comp
      have huK₁_s : Integrable (fun x => K₁.indicator u (x + t • eVec k)) volume :=
        (IntegrableOn.integrable_indicator huK₁ hK₁_comp.measurableSet).comp_add_right (t • eVec k)
      obtain ⟨Mφ, hMφ⟩ := hφ_supp.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
      have hdom : Integrable (fun x => ‖K₁.indicator u (x + t • eVec k)‖ * max Mφ 0) volume :=
        huK₁_s.norm.mul_const (max Mφ 0)
      have heq : (fun x => u (x + t • eVec k) * φ x) =
          fun x => K₁.indicator u (x + t • eVec k) * φ x := by
        ext x
        by_cases hx : x ∈ tsupport φ
        · have hmem : x + t • eVec k ∈ K₁ := by
            refine Metric.mem_cthickening_of_dist_le (x + t • eVec k) x δ₁ (tsupport φ) hx ?_
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
            exact ht.le
          simp [indicator_of_mem hmem]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      rw [heq]
      refine hdom.mono' (huK₁_s.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      by_cases hx : x ∈ tsupport φ
      · exact mul_le_mul_of_nonneg_left ((hMφ x hx).trans (le_max_left _ _)) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]
        exact mul_nonneg (norm_nonneg _) (le_max_right _ _)
    exact (integral_diffQuot_mul_eq_neg k hne huφ_int hshift_int).symm
  have hφ_ev := (Metric.tendsto_nhds.mp hlim_φ) (η / 3) (by positivity)
  have hδ_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| < δ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht hne
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact ⟨hne, ht⟩
  have hψ_mem : MemLp ψ 2 μ := (hψ_cont.memLp_of_hasCompactSupport hψ_supp).restrict s
  have hφ_mem : MemLp φ 2 μ := (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp).restrict s
  have hdiff_mem : MemLp (fun x => ψ x - φ x) 2 μ := hψ_mem.sub hφ_mem
  filter_upwards [hφ_ev, hδ_ev] with t ht_φ ⟨hne, ht_δ⟩
  obtain ⟨hdq_mem, hdq_sq⟩ := hbd t hne ht_δ
  have h1 : |∫ x in s, diffQuot k t u x * (ψ x - φ x)| ≤ η / 3 := by
    have hcs := hCS (diffQuot k t u) (fun x => ψ x - φ x) hdq_mem hdiff_mem
    have hsq1 : Real.sqrt (∫ x in s, (diffQuot k t u x) ^ 2) ≤ C :=
      (Real.sqrt_le_sqrt hdq_sq).trans_eq (Real.sqrt_sq hC)
    have hCM : C ≤ M := by dsimp only [M]; linarith [Real.sqrt_nonneg (∫ x in s, (w x) ^ 2)]
    calc |∫ x in s, diffQuot k t u x * (ψ x - φ x)|
        ≤ Real.sqrt (∫ x in s, (diffQuot k t u x) ^ 2) *
          Real.sqrt (∫ x in s, (ψ x - φ x) ^ 2) := hcs
      _ ≤ M * (η / (3 * M)) :=
          mul_le_mul (hsq1.trans hCM) hdiff_L2 (Real.sqrt_nonneg _) hM_pos.le
      _ = η / 3 := by field_simp [hM_pos.ne']
  have h2 : |∫ x in s, w x * (ψ x - φ x)| ≤ η / 3 := by
    have hcs := hCS w (fun x => ψ x - φ x) hw_mem hdiff_mem
    have hWM : Real.sqrt (∫ x in s, (w x) ^ 2) ≤ M := by dsimp only [M]; linarith
    calc |∫ x in s, w x * (ψ x - φ x)|
        ≤ Real.sqrt (∫ x in s, (w x) ^ 2) * Real.sqrt (∫ x in s, (ψ x - φ x) ^ 2) := hcs
      _ ≤ M * (η / (3 * M)) :=
          mul_le_mul hWM hdiff_L2 (Real.sqrt_nonneg _) hM_pos.le
      _ = η / 3 := by field_simp [hM_pos.ne']
  have hsplit1 : (∫ x in s, diffQuot k t u x * ψ x) - (∫ x in s, diffQuot k t u x * φ x) =
      ∫ x in s, diffQuot k t u x * (ψ x - φ x) := by
    have hmul1 : Integrable (fun x => diffQuot k t u x * ψ x) μ := hdq_mem.integrable_mul hψ_mem
    have hmul2 : Integrable (fun x => diffQuot k t u x * φ x) μ := hdq_mem.integrable_mul hφ_mem
    rw [← integral_sub hmul1 hmul2]
    refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hsplit2 : (∫ x in s, w x * ψ x) - (∫ x in s, w x * φ x) =
      ∫ x in s, w x * (ψ x - φ x) := by
    have hmul1 : Integrable (fun x => w x * ψ x) μ := hw_mem.integrable_mul hψ_mem
    have hmul2 : Integrable (fun x => w x * φ x) μ := hw_mem.integrable_mul hφ_mem
    rw [← integral_sub hmul1 hmul2]
    refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [Real.dist_eq] at ht_φ ⊢
  have htri : (∫ x in s, diffQuot k t u x * ψ x) - (∫ x in s, w x * ψ x) =
      (∫ x in s, diffQuot k t u x * (ψ x - φ x)) +
      ((∫ x in s, diffQuot k t u x * φ x) - (∫ x in s, w x * φ x)) -
      (∫ x in s, w x * (ψ x - φ x)) := by linarith
  rw [htri]
  have habs1 := abs_sub ((∫ x in s, diffQuot k t u x * (ψ x - φ x)) +
      ((∫ x in s, diffQuot k t u x * φ x) - (∫ x in s, w x * φ x)))
    (∫ x in s, w x * (ψ x - φ x))
  have habs2 := abs_add_le (∫ x in s, diffQuot k t u x * (ψ x - φ x))
    ((∫ x in s, diffQuot k t u x * φ x) - (∫ x in s, w x * φ x))
  linarith
end WeakDerivatives
end Mod1

section Mod2
open Filter Topology Set Metric MeasureTheory ContinuousLinearMap Matrix
open scoped ContDiff Topology Matrix
section MatrixCalculus
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def toVec (x : Coord n) : Fin n → ℝ := fun i => x i
def ofVec (v : Fin n → ℝ) : Coord n := WithLp.toLp 2 v
@[simp] lemma toVec_ofVec (v : Fin n → ℝ) : toVec (ofVec v) = v := rfl
@[simp] lemma ofVec_toVec (x : Coord n) : ofVec (toVec x) = x := rfl
@[simp] lemma ofVec_apply (v : Fin n → ℝ) (i : Fin n) : ofVec v i = v i := rfl
lemma abs_perm_sign_cast (σ : Equiv.Perm (Fin n)) :
    |(Equiv.Perm.sign σ : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
noncomputable def matCLM (A : Mat n) : Coord n →L[ℝ] Coord n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ofVec (A *ᵥ toVec x)
      map_add' := fun x y => by
        ext i
        change ∑ j : Fin n, A i j * (x j + y j) =
          (∑ j : Fin n, A i j * x j) + ∑ j : Fin n, A i j * y j
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        change ∑ j : Fin n, A i j * (c * x j) = c * ∑ j : Fin n, A i j * x j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
@[simp] lemma matCLM_apply (A : Mat n) (x : Coord n) (i : Fin n) :
    matCLM A x i = ∑ j : Fin n, A i j * x j := rfl
lemma matCLM_eVec (A : Mat n) (j i : Fin n) : matCLM A (eVec j) i = A i j := by
  simp [matCLM_apply, eVec_apply]
lemma matCLM_one : matCLM (1 : Mat n) = ContinuousLinearMap.id ℝ (Coord n) := by
  ext x i
  simp [matCLM_apply, Matrix.one_apply]
lemma matCLM_zero (x : Coord n) : matCLM (0 : Mat n) x = 0 := by
  ext i
  simp [matCLM_apply]
lemma matCLM_mul (A B : Mat n) : matCLM (A * B) = (matCLM A).comp (matCLM B) := by
  ext x i
  simp only [matCLM_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
lemma matCLM_add (A B : Mat n) (x : Coord n) :
    matCLM (A + B) x = matCLM A x + matCLM B x := by
  ext i
  simp [matCLM_apply, add_mul, Finset.sum_add_distrib]
noncomputable def jacMat (u : Coord n → Coord n) (x : Coord n) : Mat n :=
  fun i j => partialDeriv j (fun y => u y i) x
lemma jacMat_eq_of_hasFDerivAt {u : Coord n → Coord n} {L : Coord n →L[ℝ] Coord n} {x : Coord n}
    (hu : HasFDerivAt u L x) (i j : Fin n) :
    jacMat u x i j = L (eVec j) i := by
  have hproj : HasFDerivAt (fun y => u y i) ((EuclideanSpace.proj i).comp L) x :=
    (EuclideanSpace.proj i : Coord n →L[ℝ] ℝ).hasFDerivAt.comp x hu
  rw [jacMat, partialDeriv_eq_of_hasFDerivAt hproj j]
  rfl
lemma fderiv_eq_matCLM_jacMat {u : Coord n → Coord n} {x : Coord n}
    (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ u x = matCLM (jacMat u x) := by
  ext v i
  have hv : v = ∑ j : Fin n, v j • eVec j := coord_eq_sum_eVec v
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, matCLM_apply, jacMat_eq_of_hasFDerivAt hu.hasFDerivAt]
  simp [Finset.sum_apply, mul_comm]
lemma jacMat_comp {g f : Coord n → Coord n} {x : Coord n}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jacMat (g ∘ f) x = jacMat g (f x) * jacMat f x := by
  have hcomp : HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
    hg.hasFDerivAt.comp x hf.hasFDerivAt
  ext i j
  rw [jacMat_eq_of_hasFDerivAt hcomp i j, fderiv_eq_matCLM_jacMat hg, fderiv_eq_matCLM_jacMat hf,
    ← matCLM_mul, matCLM_eVec]
lemma jacMat_matCLM (A : Mat n) (x : Coord n) : jacMat (fun y => matCLM A y) x = A := by
  ext i j
  rw [jacMat_eq_of_hasFDerivAt (matCLM A).hasFDerivAt i j, matCLM_eVec]
lemma partialDeriv_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → Coord n → ℝ)
    {x : Coord n} (hf : ∀ a ∈ S, DifferentiableAt ℝ (f a) x) (k : Fin n) :
    partialDeriv k (fun y => ∏ a ∈ S, f a y) x =
      ∑ a ∈ S, partialDeriv k (f a) x * ∏ b ∈ S.erase a, f b x := by
  induction S using Finset.induction_on with
  | empty =>
    simp [partialDeriv]
  | insert c S hc ih =>
    have hc_diff : DifferentiableAt ℝ (f c) x := hf c (Finset.mem_insert_self c S)
    have hS_diff : ∀ a ∈ S, DifferentiableAt ℝ (f a) x := fun a ha =>
      hf a (Finset.mem_insert_of_mem ha)
    have hprod_diff : DifferentiableAt ℝ (fun y => ∏ a ∈ S, f a y) x :=
      (HasFDerivAt.finsetProd fun a ha => (hS_diff a ha).hasFDerivAt).differentiableAt
    have heq : (fun y => ∏ a ∈ insert c S, f a y) = fun y => f c y * ∏ a ∈ S, f a y := by
      ext y; exact Finset.prod_insert hc
    rw [heq, partialDeriv_mul hc_diff hprod_diff k, ih hS_diff, Finset.sum_insert hc,
      Finset.erase_insert hc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hac : a ≠ c := fun h => hc (h ▸ ha)
    rw [Finset.erase_insert_of_ne hac.symm, Finset.prod_insert
      (fun h => hc (Finset.mem_of_mem_erase h))]
    ring
def ContDiffMatOn (m : WithTop ℕ∞) (A : Coord n → Mat n) (s : Set (Coord n)) : Prop :=
  ∀ i j : Fin n, ContDiffOn ℝ m (fun x => A x i j) s
def ContinuousMatOn (A : Coord n → Mat n) (s : Set (Coord n)) : Prop :=
  ∀ i j : Fin n, ContinuousOn (fun x => A x i j) s
lemma ContDiffMatOn.continuousMatOn {m : WithTop ℕ∞} {A : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContDiffMatOn m A s) : ContinuousMatOn A s :=
  fun i j => (hA i j).continuousOn
lemma ContDiffMatOn.of_le {m₁ m₂ : WithTop ℕ∞} {A : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContDiffMatOn m₂ A s) (h : m₁ ≤ m₂) : ContDiffMatOn m₁ A s :=
  fun i j => (hA i j).of_le h
lemma ContDiffMatOn.mono {m : WithTop ℕ∞} {A : Coord n → Mat n} {s t : Set (Coord n)}
    (hA : ContDiffMatOn m A s) (hst : t ⊆ s) : ContDiffMatOn m A t :=
  fun i j => (hA i j).mono hst
lemma ContDiffMatOn.const {m : WithTop ℕ∞} (C : Mat n) (s : Set (Coord n)) :
    ContDiffMatOn m (fun _ => C) s :=
  fun _ _ => contDiffOn_const
lemma ContDiffMatOn.add {m : WithTop ℕ∞} {A B : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContDiffMatOn m A s) (hB : ContDiffMatOn m B s) :
    ContDiffMatOn m (fun x => A x + B x) s :=
  fun i j => (hA i j).add (hB i j)
lemma ContDiffMatOn.sub {m : WithTop ℕ∞} {A B : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContDiffMatOn m A s) (hB : ContDiffMatOn m B s) :
    ContDiffMatOn m (fun x => A x - B x) s :=
  fun i j => (hA i j).sub (hB i j)
lemma ContDiffMatOn.transpose {m : WithTop ℕ∞} {A : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContDiffMatOn m A s) : ContDiffMatOn m (fun x => (A x)ᵀ) s :=
  fun i j => hA j i
lemma ContDiffMatOn.mul {m : WithTop ℕ∞} {A B : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContDiffMatOn m A s) (hB : ContDiffMatOn m B s) :
    ContDiffMatOn m (fun x => A x * B x) s := fun i j => by
  simp_rw [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hA i k).mul (hB k j)
lemma ContDiffMatOn.smul {m : WithTop ℕ∞} {c : Coord n → ℝ} {A : Coord n → Mat n}
    {s : Set (Coord n)} (hc : ContDiffOn ℝ m c s) (hA : ContDiffMatOn m A s) :
    ContDiffMatOn m (fun x => c x • A x) s :=
  fun i j => hc.mul (hA i j)
lemma ContDiffMatOn.det {m : WithTop ℕ∞} {A : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContDiffMatOn m A s) : ContDiffOn ℝ m (fun x => (A x).det) s := by
  simp_rw [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
  exact contDiffOn_prod fun i _ => hA (σ i) i
lemma ContDiffMatOn.adjugate {m : WithTop ℕ∞} {A : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContDiffMatOn m A s) : ContDiffMatOn m (fun x => (A x).adjugate) s := by
  intro i j
  simp_rw [Matrix.adjugate_apply]
  refine ContDiffMatOn.det (A := fun x => (A x).updateRow j (Pi.single i 1)) fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne h]
    exact hA a b
lemma ContDiffMatOn.inv {m : WithTop ℕ∞} {A : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContDiffMatOn m A s) (hdet : ∀ x ∈ s, (A x).det ≠ 0) :
    ContDiffMatOn m (fun x => (A x)⁻¹) s := by
  intro i j
  have heq : EqOn (fun x => (A x)⁻¹ i j) (fun x => (A x).det⁻¹ * (A x).adjugate i j) s := by
    intro x _
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  exact ((hA.det.inv hdet).mul (hA.adjugate i j)).congr heq
lemma ContDiffMatOn.comp_map {m : WithTop ℕ∞} {A : Coord n → Mat n} {φ : Coord n → Coord n}
    {s t : Set (Coord n)} (hA : ContDiffMatOn m A t) (hφ : ContDiffOn ℝ m φ s)
    (hmaps : MapsTo φ s t) : ContDiffMatOn m (fun x => A (φ x)) s :=
  fun i j => (hA i j).comp hφ hmaps
lemma ContinuousMatOn.det {A : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContinuousMatOn A s) : ContinuousOn (fun x => (A x).det) s := by
  simp_rw [Matrix.det_apply']
  exact continuousOn_finsetSum Finset.univ fun σ _ =>
    continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun i _ => hA (σ i) i)
lemma ContinuousMatOn.adjugate {A : Coord n → Mat n} {s : Set (Coord n)}
    (hA : ContinuousMatOn A s) : ContinuousMatOn (fun x => (A x).adjugate) s := by
  intro i j
  have hU : ContinuousMatOn (fun x => (A x).updateRow j (Pi.single i 1)) s := fun a b => by
    by_cases h : a = j
    · subst h; simp only [Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne h]; exact hA a b
  exact hU.det.congr fun x _ => Matrix.adjugate_apply _ _ _
lemma ContDiffOn.coord_iff {m : WithTop ℕ∞} {u : Coord n → Coord n} {s : Set (Coord n)} :
    ContDiffOn ℝ m u s ↔ ∀ i : Fin n, ContDiffOn ℝ m (fun x => u x i) s := by
  constructor
  · intro hu i
    exact (EuclideanSpace.proj i : Coord n →L[ℝ] ℝ).contDiff.contDiffOn.comp hu (mapsTo_univ _ _)
  · intro h
    have heq : u = fun x => ∑ i : Fin n, (u x i) • eVec i := by
      ext x j; exact congrArg (fun v : Coord n => v j) (coord_eq_sum_eVec (u x))
    rw [heq]
    exact ContDiffOn.sum fun i _ => (h i).smul contDiffOn_const
lemma exists_ball_posDef_of_eq_one {A : Coord n → Mat n} {x₀ : Coord n} {R : ℝ} (hR : 0 < R)
    (hA : ContinuousMatOn A (ball x₀ R)) (hA0 : A x₀ = 1) :
    ∃ r ∈ Ioo (0 : ℝ) R, ∀ x ∈ ball x₀ r,
      (1 / 2 : ℝ) ≤ (A x).det ∧
      ∀ v : Fin n → ℝ, (1 / 2 : ℝ) * ∑ i : Fin n, (v i) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, A x i j * v i * v j := by
  have hdet_at : ContinuousAt (fun x => (A x).det) x₀ :=
    hA.det.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  obtain ⟨r₁, hr₁, hdet_ball⟩ := Metric.continuousAt_iff.mp hdet_at (1 / 2) (by norm_num)
  have hε : 0 < (1 : ℝ) / (2 * ((n : ℝ) ^ 2 + 1)) := by positivity
  have hentry : ∀ p : Fin n × Fin n, ∃ ρ > 0,
      ∀ x ∈ ball x₀ ρ, |A x p.1 p.2 - (1 : Mat n) p.1 p.2| ≤ 1 / (2 * ((n : ℝ) ^ 2 + 1)) := by
    intro ⟨i, j⟩
    have hc := (hA i j).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
    obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hc _ hε
    refine ⟨ρ, hρ, fun x hx => ?_⟩
    have h1 := (hball hx).le
    simpa [Real.dist_eq, hA0] using h1
  choose ρ hρ_pos hρ_bd using hentry
  let r : ℝ := min (min (R / 2) r₁)
    (if hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty
      then Finset.univ.inf' hne ρ else R / 2)
  have hr_pos : 0 < r := by
    refine lt_min (lt_min (half_pos hR) hr₁) ?_
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro p _; exact hρ_pos p
    · exact half_pos hR
  have hr_lt_R : r < R :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hR)
  refine ⟨r, ⟨hr_pos, hr_lt_R⟩, fun x hx => ⟨?_, ?_⟩⟩
  · have hx₁ : x ∈ ball x₀ r₁ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
    have h1 := hdet_ball hx₁
    rw [Real.dist_eq, hA0, Matrix.det_one] at h1
    linarith [(abs_lt.mp h1).1]
  · intro v
    have hquad_one : ∑ i : Fin n, ∑ j : Fin n, (1 : Mat n) i j * v i * v j =
        ∑ i : Fin n, (v i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.one_apply, sq]
    have hdiff : (∑ i : Fin n, ∑ j : Fin n, A x i j * v i * v j) -
        ∑ i : Fin n, (v i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (A x i j - (1 : Mat n) i j) * (v i * v j) := by
      rw [← hquad_one, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hbound : |∑ i : Fin n, ∑ j : Fin n, (A x i j - (1 : Mat n) i j) * (v i * v j)| ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
      have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty ∨ n = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact Or.inr rfl
        · exact Or.inl ⟨(⟨0, hpos⟩, ⟨0, hpos⟩), Finset.mem_univ _⟩
      rcases hne with hne | rfl
      · have hle_ρ : ∀ p : Fin n × Fin n, r ≤ ρ p := fun p => by
          have : r ≤ if h : (Finset.univ : Finset (Fin n × Fin n)).Nonempty
              then Finset.univ.inf' h ρ else R / 2 := min_le_right _ _
          rw [dif_pos hne] at this
          exact this.trans (Finset.inf'_le ρ (Finset.mem_univ p))
        have hsum_v : ∀ i j : Fin n, |v i * v j| ≤ ∑ k : Fin n, (v k) ^ 2 := fun i j => by
          have h2 : |v i * v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
            rw [abs_mul]
            nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
          have hi : (v i) ^ 2 ≤ ∑ k : Fin n, (v k) ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)
          have hj : (v j) ^ 2 ≤ ∑ k : Fin n, (v k) ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
          linarith
        calc |∑ i : Fin n, ∑ j : Fin n, (A x i j - (1 : Mat n) i j) * (v i * v j)|
            ≤ ∑ i : Fin n, |∑ j : Fin n, (A x i j - (1 : Mat n) i j) * (v i * v j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A x i j - (1 : Mat n) i j| * |v i * v j| := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              exact Finset.sum_le_sum fun j _ => by rw [abs_mul]
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
                (1 / (2 * ((n : ℝ) ^ 2 + 1))) * ∑ k : Fin n, (v k) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have hax := hρ_bd (i, j) x (ball_subset_ball (hle_ρ (i, j)) hx)
              exact mul_le_mul hax (hsum_v i j) (abs_nonneg _) (by positivity)
          _ = ((n : ℝ) ^ 2 / (2 * ((n : ℝ) ^ 2 + 1))) * ∑ k : Fin n, (v k) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
          _ ≤ (1 / 2 : ℝ) * ∑ k : Fin n, (v k) ^ 2 := by
              have hfrac : (n : ℝ) ^ 2 / (2 * ((n : ℝ) ^ 2 + 1)) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith
              exact mul_le_mul_of_nonneg_right hfrac
                (Finset.sum_nonneg fun k _ => sq_nonneg (v k))
      · simp
    linarith [(abs_le.mp hbound).1]
end MatrixCalculus
section SpectralNormalization
variable {n : ℕ}
structure NormalizedLocalIsometry (n : ℕ) where
  R_dom : ℝ
  R_cod : ℝ
  hR_dom : 0 < R_dom
  hR_cod : 0 < R_cod
  P : Fin n → Prop
  decP : DecidablePred P
  g : Coord n → Mat n
  h : Coord n → Mat n
  f : Coord n → Coord n
  hg_cd : ContDiffMatOn ∞ g (ball 0 R_dom)
  hh_cd : ContDiffMatOn ∞ h (ball 0 R_cod)
  hg_symm : ∀ x ∈ ball 0 R_dom, (g x)ᵀ = g x
  hh_symm : ∀ y ∈ ball 0 R_cod, (h y)ᵀ = h y
  hg_det : ∀ x ∈ ball 0 R_dom, (g x).det ≠ 0
  hh_det : ∀ y ∈ ball 0 R_cod, (h y).det ≠ 0
  hf_cd : ContDiffOn ℝ 1 f (ball 0 R_dom)
  hf_maps : MapsTo f (ball 0 R_dom) (ball 0 R_cod)
  hf_zero : f 0 = 0
  hjac_zero : jacMat f 0 = 1
  hg_zero : g 0 = Matrix.diagonal (fun i => @ite ℝ (P i) (decP i) 1 (-1))
  hh_zero : h 0 = Matrix.diagonal (fun i => @ite ℝ (P i) (decP i) 1 (-1))
  hisom : ∀ x ∈ ball 0 R_dom, (jacMat f x)ᵀ * h (f x) * jacMat f x = g x
lemma exists_normalized_local_isometry {R_dom R_cod : ℝ} (hR_dom : 0 < R_dom) (hR_cod : 0 < R_cod)
    {g h : Coord n → Mat n} {f : Coord n → Coord n}
    (hg_cd : ContDiffMatOn ∞ g (ball 0 R_dom)) (hh_cd : ContDiffMatOn ∞ h (ball 0 R_cod))
    (hg_symm : ∀ x ∈ ball 0 R_dom, (g x)ᵀ = g x) (hh_symm : ∀ y ∈ ball 0 R_cod, (h y)ᵀ = h y)
    (hg_det : ∀ x ∈ ball 0 R_dom, (g x).det ≠ 0) (hh_det : ∀ y ∈ ball 0 R_cod, (h y).det ≠ 0)
    (hf_cd : ContDiffOn ℝ 1 f (ball 0 R_dom)) (_hf_maps : MapsTo f (ball 0 R_dom) (ball 0 R_cod))
    (hf_zero : f 0 = 0)
    (hisom : ∀ x ∈ ball 0 R_dom, (jacMat f x)ᵀ * h (f x) * jacMat f x = g x) :
    ∃ (N : NormalizedLocalIsometry n) (L_in L_out : Coord n ≃L[ℝ] Coord n),
      ∀ x : Coord n, N.f x = L_out.symm (f (L_in x)) := by
  classical
  have hg0_herm : (g 0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hg_symm 0 (mem_ball_self hR_dom)
  let U : Mat n := (hg0_herm.eigenvectorUnitary : Mat n)
  let ev : Fin n → ℝ := hg0_herm.eigenvalues
  have hU_mul : Uᵀ * U = 1 := by
    have h1 := Unitary.coe_star_mul_self hg0_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hspec : Uᵀ * g 0 * U = Matrix.diagonal ev := by
    have hst := hg0_herm.spectral_theorem
    have hst' : g 0 = U * Matrix.diagonal ev * Uᵀ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hst
    calc Uᵀ * g 0 * U
        = Uᵀ * (U * Matrix.diagonal ev * Uᵀ) * U := by rw [hst']
      _ = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal ev := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  have hUdet : U.det ≠ 0 := by
    intro h0
    have : (Uᵀ * U).det = 0 := by rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero]
    rw [hU_mul, Matrix.det_one] at this
    exact one_ne_zero this
  have hev_ne : ∀ i : Fin n, ev i ≠ 0 := by
    have hdet_prod : ∏ i : Fin n, ev i = (Uᵀ * g 0 * U).det := by
      rw [hspec, Matrix.det_diagonal]
    have hg0_det : (g 0).det ≠ 0 := hg_det 0 (mem_ball_self hR_dom)
    have hprod_ne : ∏ i : Fin n, ev i ≠ 0 := by
      rw [hdet_prod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hUdet hg0_det) hUdet
    exact fun i => Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
  let D : Mat n := Matrix.diagonal (fun i => (Real.sqrt |ev i|)⁻¹)
  let L : Mat n := U * D
  let P : Fin n → Prop := fun i => 0 < ev i
  have hL_sym : Lᵀ * g 0 * L = Matrix.diagonal (fun i => if P i then (1 : ℝ) else -1) := by
    have hD_t : Dᵀ = D := Matrix.diagonal_transpose _
    calc Lᵀ * g 0 * L
        = Dᵀ * (Uᵀ * g 0 * U) * D := by simp [L, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D * Matrix.diagonal ev * D := by rw [hD_t, hspec]
      _ = Matrix.diagonal (fun i => (Real.sqrt |ev i|)⁻¹ * ev i * (Real.sqrt |ev i|)⁻¹) := by
          simp [D, Matrix.diagonal_mul_diagonal]
      _ = Matrix.diagonal (fun i => if P i then (1 : ℝ) else -1) := by
          congr 1; ext i
          have hpos : 0 < |ev i| := abs_pos.mpr (hev_ne i)
          have hsq : Real.sqrt |ev i| ^ 2 = |ev i| := Real.sq_sqrt hpos.le
          have hrt_ne : Real.sqrt |ev i| ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          by_cases hp : 0 < ev i
          · simp only [P, if_pos hp]
            have habs : |ev i| = ev i := abs_of_pos hp
            field_simp [hrt_ne]
            linarith [hsq, habs]
          · simp only [P, if_neg hp]
            have hneg : ev i < 0 := lt_of_le_of_ne (not_lt.mp hp) (hev_ne i)
            have habs : |ev i| = -ev i := abs_of_neg hneg
            field_simp [hrt_ne]
            linarith [hsq, habs]
  have hL_det : L.det ≠ 0 := by
    have hDdet : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        inv_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr (hev_ne i))).ne'
    rw [Matrix.det_mul]; exact mul_ne_zero hUdet hDdet
  let J0 : Mat n := jacMat f 0
  have hJ0_isom : J0ᵀ * h 0 * J0 = g 0 := by
    have := hisom 0 (mem_ball_self hR_dom); rwa [hf_zero] at this
  have hJ0_det : J0.det ≠ 0 := by
    intro h0
    have : (g 0).det = 0 := by
      rw [← hJ0_isom, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero]
    exact hg_det 0 (mem_ball_self hR_dom) this
  let K : Mat n := J0 * L
  have hK_det : K.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hJ0_det hL_det
  have hK_sym : Kᵀ * h 0 * K = Matrix.diagonal (fun i => if P i then (1 : ℝ) else -1) := by
    calc Kᵀ * h 0 * K
        = Lᵀ * (J0ᵀ * h 0 * J0) * L := by simp [K, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Lᵀ * g 0 * L := by rw [hJ0_isom]
      _ = Matrix.diagonal (fun i => if P i then (1 : ℝ) else -1) := hL_sym
  let mkCLE : ∀ (A : Mat n), A.det ≠ 0 → Coord n ≃L[ℝ] Coord n := fun A hA =>
    { toFun := matCLM A
      invFun := matCLM A⁻¹
      map_add' := (matCLM A).map_add'
      map_smul' := (matCLM A).map_smul'
      left_inv := fun x => by
        have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
        change ((matCLM A⁻¹).comp (matCLM A)) x = x
        rw [← matCLM_mul, h1, matCLM_one]; rfl
      right_inv := fun x => by
        have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
        change ((matCLM A).comp (matCLM A⁻¹)) x = x
        rw [← matCLM_mul, h1, matCLM_one]; rfl
      continuous_toFun := (matCLM A).continuous
      continuous_invFun := (matCLM A⁻¹).continuous }
  let L_in : Coord n ≃L[ℝ] Coord n := mkCLE L hL_det
  let L_out : Coord n ≃L[ℝ] Coord n := mkCLE K hK_det
  let f₁ : Coord n → Coord n := fun x => L_out.symm (f (L_in x))
  let g₁ : Coord n → Mat n := fun x => Lᵀ * g (L_in x) * L
  let h₁ : Coord n → Mat n := fun y => Kᵀ * h (L_out y) * K
  have hLout_cont : ContinuousAt L_out 0 := L_out.continuous.continuousAt
  obtain ⟨R₁_cod, hR₁_cod, hLout_maps⟩ := Metric.continuousAt_iff.mp hLout_cont R_cod hR_cod
  have hLout_ball : MapsTo L_out (ball 0 R₁_cod) (ball 0 R_cod) := fun y hy => by
    have := hLout_maps hy; simpa using this
  have hLin_cont : ContinuousAt L_in 0 := L_in.continuous.continuousAt
  obtain ⟨r_in, hr_in, hLin_maps⟩ := Metric.continuousAt_iff.mp hLin_cont R_dom hR_dom
  have hLin_ball0 : MapsTo L_in (ball 0 r_in) (ball 0 R_dom) := fun x hx => by
    have := hLin_maps hx; simpa using this
  have hf₁_at0 : ContinuousAt f₁ 0 := by
    have hf0 : ContinuousAt f (L_in 0) := by
      rw [map_zero]
      exact hf_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR_dom))
    exact L_out.symm.continuous.continuousAt.comp (hf0.comp hLin_cont)
  obtain ⟨r_f, hr_f, hf₁_maps0⟩ := Metric.continuousAt_iff.mp hf₁_at0 R₁_cod hR₁_cod
  let R₁_dom : ℝ := min r_in r_f
  have hR₁_dom : 0 < R₁_dom := lt_min hr_in hr_f
  have hLin_ball : MapsTo L_in (ball 0 R₁_dom) (ball 0 R_dom) :=
    fun x hx => hLin_ball0 (ball_subset_ball (min_le_left _ _) hx)
  have hf₁_ball : MapsTo f₁ (ball 0 R₁_dom) (ball 0 R₁_cod) := fun x hx => by
    have := hf₁_maps0 (ball_subset_ball (min_le_right _ _) hx)
    simpa [f₁, hf_zero] using this
  have hf₁_cd : ContDiffOn ℝ 1 f₁ (ball 0 R₁_dom) :=
    L_out.symm.contDiff.contDiffOn.comp
      (hf_cd.comp L_in.contDiff.contDiffOn hLin_ball) (mapsTo_univ _ _)
  have hjac_f₁ : ∀ x ∈ ball 0 R₁_dom, jacMat f₁ x = K⁻¹ * jacMat f (L_in x) * L := by
    intro x hx
    have hf_diff : DifferentiableAt ℝ f (L_in x) :=
      (hf_cd.differentiableOn one_ne_zero _ (hLin_ball hx)).differentiableAt
        (isOpen_ball.mem_nhds (hLin_ball hx))
    have h1 : jacMat (L_out.symm ∘ (f ∘ L_in)) x =
        jacMat L_out.symm (f (L_in x)) * jacMat (f ∘ L_in) x :=
      jacMat_comp L_out.symm.differentiableAt (hf_diff.comp x L_in.differentiableAt)
    have h2 : jacMat (f ∘ L_in) x = jacMat f (L_in x) * jacMat L_in x :=
      jacMat_comp hf_diff L_in.differentiableAt
    have hLout_jac : jacMat L_out.symm (f (L_in x)) = K⁻¹ := jacMat_matCLM K⁻¹ _
    have hLin_jac : jacMat L_in x = L := jacMat_matCLM L _
    change jacMat (L_out.symm ∘ (f ∘ L_in)) x = _
    rw [h1, h2, hLout_jac, hLin_jac, Matrix.mul_assoc]
  refine ⟨{
    R_dom := R₁_dom
    R_cod := R₁_cod
    hR_dom := hR₁_dom
    hR_cod := hR₁_cod
    P := P
    decP := Classical.decPred P
    g := g₁
    h := h₁
    f := f₁
    hg_cd := ((ContDiffMatOn.const Lᵀ _).mul
      (hg_cd.comp_map L_in.contDiff.contDiffOn hLin_ball)).mul (ContDiffMatOn.const L _)
    hh_cd := ((ContDiffMatOn.const Kᵀ _).mul
      (hh_cd.comp_map L_out.contDiff.contDiffOn hLout_ball)).mul (ContDiffMatOn.const K _)
    hg_symm := fun x hx => by
      simp only [g₁, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        hg_symm (L_in x) (hLin_ball hx)]
    hh_symm := fun y hy => by
      simp only [h₁, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        hh_symm (L_out y) (hLout_ball hy)]
    hg_det := fun x hx => by
      simp only [g₁, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hL_det (hg_det (L_in x) (hLin_ball hx))) hL_det
    hh_det := fun y hy => by
      simp only [h₁, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hK_det (hh_det (L_out y) (hLout_ball hy))) hK_det
    hf_cd := hf₁_cd
    hf_maps := hf₁_ball
    hf_zero := by simp [f₁, hf_zero]
    hjac_zero := by
      rw [hjac_f₁ 0 (mem_ball_self hR₁_dom), map_zero]
      change K⁻¹ * J0 * L = 1
      rw [Matrix.mul_assoc]
      exact Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK_det)
    hg_zero := by simpa [g₁] using hL_sym
    hh_zero := by simpa [h₁] using hK_sym
    hisom := fun x hx => by
      rw [hjac_f₁ x hx]
      have hKmul : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK_det)
      have hKtmul : (K⁻¹)ᵀ * Kᵀ = 1 := by
        rw [← Matrix.transpose_mul, hKmul, Matrix.transpose_one]
      have hLout_f₁ : L_out (f₁ x) = f (L_in x) := L_out.apply_symm_apply _
      have his := hisom (L_in x) (hLin_ball hx)
      calc (K⁻¹ * jacMat f (L_in x) * L)ᵀ * h₁ (f₁ x) * (K⁻¹ * jacMat f (L_in x) * L)
          = Lᵀ * ((jacMat f (L_in x))ᵀ * (((K⁻¹)ᵀ * Kᵀ) *
              (h (f (L_in x)) * ((K * K⁻¹) * (jacMat f (L_in x) * L))))) := by
            simp only [h₁, hLout_f₁, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Lᵀ * ((jacMat f (L_in x))ᵀ * h (f (L_in x)) * jacMat f (L_in x)) * L := by
            rw [hKtmul, hKmul, Matrix.one_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = g₁ x := by rw [his]
  }, L_in, L_out, fun _ => rfl⟩
end SpectralNormalization
section CofactorIdentities
variable {n : ℕ}
lemma integral_adjugate_mul_partialDeriv_eq {u : Coord n → Coord n} {S : Coord n → Mat n}
    {s : Set (Coord n)} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hS : ContDiffMatOn 1 S s)
    {φ : Coord n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ s)
    (α : Fin n) :
    ∫ z : Coord n, (∑ i : Fin n, (jacMat u z - S z).adjugate i α * partialDeriv i φ z) =
      ∫ z : Coord n, (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ γ ∈ Finset.univ.erase α,
          partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
            ∏ β ∈ (Finset.univ.erase α).erase γ, (jacMat u z - S z) β (σ β)) * φ z := by
  let M : Coord n → Mat n := fun z => jacMat u z - S z
  have hu_coord : ∀ β : Fin n, ContDiffOn ℝ 2 (fun y => u y β) s :=
    ContDiffOn.coord_iff.mp hu
  have hjac_cd : ContDiffMatOn 1 (jacMat u) s := fun β j => by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ (fun y => u y β)) s := by
      have h2 := hu_coord β
      have hsucc : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
      rw [hsucc, contDiffOn_succ_iff_fderiv_of_isOpen hs] at h2
      exact h2.2.2
    exact (ContinuousLinearMap.apply ℝ ℝ (eVec j)).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
  have hM_cd : ContDiffMatOn 1 M s := hjac_cd.sub hS
  have hexp : ∀ z : Coord n,
      (∑ i : Fin n, (M z).adjugate i α * partialDeriv i φ z) =
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ((∏ β ∈ Finset.univ.erase α, M z β (σ β)) * partialDeriv (σ α) φ z) := by
    intro z
    have h_entry : ∀ i : Fin n, (M z).adjugate i α =
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          (if σ α = i then (1 : ℝ) else 0) * ∏ β ∈ Finset.univ.erase α, M z β (σ β) := by
      intro i
      rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)]
      congr 1
      · change ((M z).updateRow α (Pi.single i 1)) α (σ α) = _
        rw [Matrix.updateRow_self]
        simp [Pi.single_apply]
      · refine Finset.prod_congr rfl fun β hβ => ?_
        have hne : β ≠ α := Finset.ne_of_mem_erase hβ
        change ((M z).updateRow α (Pi.single i 1)) β (σ β) = M z β (σ β)
        rw [Matrix.updateRow_ne hne]
    simp_rw [h_entry, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ α)]
    · simp [mul_assoc]
    · intro i _ hi; simp [hi.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hint_prod_test : ∀ (F g : Coord n → ℝ), ContinuousOn F s → Continuous g →
      HasCompactSupport g → tsupport g ⊆ s → Integrable (fun z => F z * g z) volume := by
    intro F g hF hg hgs hgsub
    have hc : Continuous (fun z => F z * g z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ s
      · exact (hF.continuousAt (hs.mem_nhds hz)).mul hg.continuousAt
      · have hnot : z ∉ tsupport g := fun hm => hz (hgsub hm)
        have hev : (fun y => F y * g y) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact hc.integrable_of_hasCompactSupport hgs.mul_left
  have hpdφ_cont : ∀ k : Fin n, Continuous (partialDeriv k φ) := fun k => by
    rw [← continuousOn_univ]
    exact partialDeriv_continuousOn isOpen_univ
      (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn k
  have hpdφ_tsupp : ∀ k : Fin n, tsupport (partialDeriv k φ) ⊆ tsupport φ := fun k =>
    closure_minimal (fun x hx => by
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by rw [partialDeriv_congr_of_eventuallyEq hev k]; simp [partialDeriv]))
      (isClosed_tsupport φ)
  have hpdφ_supp : ∀ k : Fin n, HasCompactSupport (partialDeriv k φ) := fun k =>
    HasCompactSupport.of_support_subset_isCompact hsupp ((subset_tsupport _).trans (hpdφ_tsupp k))
  change ∫ z : Coord n, (∑ i : Fin n, (M z).adjugate i α * partialDeriv i φ z) = _
  simp_rw [hexp]
  rw [integral_finsetSum]
  · have hibp : ∀ σ : Equiv.Perm (Fin n),
        ∫ z : Coord n, (Equiv.Perm.sign σ : ℝ) *
          ((∏ β ∈ Finset.univ.erase α, M z β (σ β)) * partialDeriv (σ α) φ z) =
        ∫ z : Coord n, (-(Equiv.Perm.sign σ : ℝ) *
          (∑ γ ∈ Finset.univ.erase α,
            partialDeriv (σ α) (fun y => M y γ (σ γ)) z *
              ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β))) * φ z := by
      intro σ
      have hprod_cd : ContDiffOn ℝ 1 (fun z => ∏ β ∈ Finset.univ.erase α, M z β (σ β)) s :=
        contDiffOn_prod fun β _ => hM_cd β (σ β)
      rw [integral_const_mul,
        integral_mul_partialDeriv_eq_neg hs hprod_cd
          (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp hsub (σ α),
        mul_neg, ← neg_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : z ∈ s
      · have hdiff : ∀ β ∈ Finset.univ.erase α, DifferentiableAt ℝ (fun y => M y β (σ β)) z :=
          fun β _ => ((hM_cd β (σ β)).differentiableOn one_ne_zero z hz).differentiableAt
            (hs.mem_nhds hz)
        rw [partialDeriv_finset_prod (Finset.univ.erase α) (fun β y => M y β (σ β)) hdiff (σ α)]
        ring
      · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hsub hm)]
    simp_rw [hibp]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : z ∈ s
      · rw [← Finset.sum_mul]
        congr 1
        have hsplit : ∀ σ : Equiv.Perm (Fin n), ∀ γ ∈ Finset.univ.erase α,
            partialDeriv (σ α) (fun y => M y γ (σ γ)) z =
              partialDeriv (σ α) (partialDeriv (σ γ) (fun y => u y γ)) z -
                partialDeriv (σ α) (fun y => S y γ (σ γ)) z := fun σ γ _ =>
          partialDeriv_sub
            ((hjac_cd γ (σ γ)).differentiableOn one_ne_zero z hz |>.differentiableAt (hs.mem_nhds hz))
            ((hS γ (σ γ)).differentiableOn one_ne_zero z hz |>.differentiableAt (hs.mem_nhds hz))
            (σ α)
        have hlhs_rw : (∑ σ : Equiv.Perm (Fin n), -(Equiv.Perm.sign σ : ℝ) *
            ∑ γ ∈ Finset.univ.erase α,
              partialDeriv (σ α) (fun y => M y γ (σ γ)) z *
                ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β)) =
          -(∑ γ ∈ Finset.univ.erase α, ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
              partialDeriv (σ α) (partialDeriv (σ γ) (fun y => u y γ)) z *
                ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β)) +
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∑ γ ∈ Finset.univ.erase α,
              partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
                ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β) := by
          have h1 : ∀ σ : Equiv.Perm (Fin n), -(Equiv.Perm.sign σ : ℝ) *
              ∑ γ ∈ Finset.univ.erase α,
                partialDeriv (σ α) (fun y => M y γ (σ γ)) z *
                  ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β) =
              -(∑ γ ∈ Finset.univ.erase α, (Equiv.Perm.sign σ : ℝ) *
                  partialDeriv (σ α) (partialDeriv (σ γ) (fun y => u y γ)) z *
                    ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β)) +
              (Equiv.Perm.sign σ : ℝ) *
                ∑ γ ∈ Finset.univ.erase α,
                  partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
                    ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β) := by
            intro σ
            have hsub_s : ∑ γ ∈ Finset.univ.erase α,
                partialDeriv (σ α) (fun y => M y γ (σ γ)) z *
                  ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β) =
                (∑ γ ∈ Finset.univ.erase α,
                  partialDeriv (σ α) (partialDeriv (σ γ) (fun y => u y γ)) z *
                    ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β)) -
                ∑ γ ∈ Finset.univ.erase α,
                  partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
                    ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun γ hγ => by rw [hsplit σ γ hγ, sub_mul]
            rw [hsub_s, mul_sub, Finset.mul_sum]
            simp only [mul_assoc, neg_mul, sub_eq_add_neg, neg_neg, Finset.sum_neg_distrib]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
        have hcancel : ∀ γ ∈ Finset.univ.erase α,
            (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
              partialDeriv (σ α) (partialDeriv (σ γ) (fun y => u y γ)) z *
                ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β)) = 0 := by
          intro γ hγ
          have hne : α ≠ γ := (Finset.ne_of_mem_erase hγ).symm
          let F : Equiv.Perm (Fin n) → ℝ := fun σ =>
            (Equiv.Perm.sign σ : ℝ) *
              partialDeriv (σ α) (partialDeriv (σ γ) (fun y => u y γ)) z *
                ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β)
          have hneg : ∀ σ : Equiv.Perm (Fin n), F (σ * Equiv.swap α γ) = - F σ := by
            intro σ
            have hsign : (Equiv.Perm.sign (σ * Equiv.swap α γ) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
              rw [map_mul, Equiv.Perm.sign_swap hne]; simp
            have hα : (σ * Equiv.swap α γ) α = σ γ := by simp
            have hγ' : (σ * Equiv.swap α γ) γ = σ α := by simp
            have hsymm : partialDeriv (σ γ) (partialDeriv (σ α) (fun y => u y γ)) z =
                partialDeriv (σ α) (partialDeriv (σ γ) (fun y => u y γ)) z :=
              partialDeriv_symm hs (hu_coord γ) hz (σ γ) (σ α)
            have hprod : (∏ β ∈ (Finset.univ.erase α).erase γ, M z β ((σ * Equiv.swap α γ) β)) =
                ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β) := by
              refine Finset.prod_congr rfl fun β hβ => ?_
              have hβγ : β ≠ γ := Finset.ne_of_mem_erase hβ
              have hβα : β ≠ α := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hβ)
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hβα hβγ]
            dsimp only [F]; rw [hsign, hα, hγ', hsymm, hprod]; ring
          have hsum_eq : ∑ σ : Equiv.Perm (Fin n), F σ =
              ∑ σ : Equiv.Perm (Fin n), F (σ * Equiv.swap α γ) :=
            (Equiv.sum_comp (Equiv.mulRight (Equiv.swap α γ)) F).symm
          have hsum_neg : ∑ σ : Equiv.Perm (Fin n), F (σ * Equiv.swap α γ) =
              - ∑ σ : Equiv.Perm (Fin n), F σ := by
            simp_rw [hneg, Finset.sum_neg_distrib]
          linarith
        rw [hlhs_rw, Finset.sum_eq_zero hcancel, neg_zero, zero_add]
      · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hsub hm)]
    · intro σ _
      refine hint_prod_test _ φ ?_ hφ.continuous hsupp hsub
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun γ _ => ?_)
      exact (partialDeriv_continuousOn hs (hM_cd γ (σ γ)) (σ α)).mul
        (continuousOn_finsetProd _ fun β _ => (hM_cd β (σ β)).continuousOn)
  · intro σ _
    have hcont_prod : ContinuousOn (fun z => (Equiv.Perm.sign σ : ℝ) *
        ∏ β ∈ Finset.univ.erase α, M z β (σ β)) s :=
      continuousOn_const.mul (continuousOn_finsetProd _ fun β _ => (hM_cd β (σ β)).continuousOn)
    have heq' : (fun z => (Equiv.Perm.sign σ : ℝ) *
        ((∏ β ∈ Finset.univ.erase α, M z β (σ β)) * partialDeriv (σ α) φ z)) =
        fun z => ((Equiv.Perm.sign σ : ℝ) * ∏ β ∈ Finset.univ.erase α, M z β (σ β)) *
          partialDeriv (σ α) φ z := by ext z; ring
    rw [heq']
    exact hint_prod_test _ _ hcont_prod (hpdφ_cont (σ α)) (hpdφ_supp (σ α))
      ((hpdφ_tsupp (σ α)).trans hsub)
lemma weak_cofactor_smooth_test {H : Coord n → Coord n} {S : Coord n → Mat n} {r r₂ : ℝ}
    (_hr : 0 < r) (hr₂ : r < r₂)
    (hH_cd : ContDiffOn ℝ 1 H (ball 0 r₂)) (hS_cd : ContDiffMatOn 1 S (ball 0 r₂))
    {φ : Coord n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ ball 0 r) (α : Fin n) :
    ∫ z : Coord n, (∑ i : Fin n, (jacMat H z - S z).adjugate i α * partialDeriv i φ z) =
      ∫ z : Coord n, (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ γ ∈ Finset.univ.erase α,
          partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
            ∏ β ∈ (Finset.univ.erase α).erase γ, (jacMat H z - S z) β (σ β)) * φ z := by
  let M : Coord n → Mat n := fun z => jacMat H z - S z
  have hM_cont : ContinuousMatOn M (ball 0 r₂) := fun i j =>
    (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp hH_cd i) j).sub
      (hS_cd.continuousMatOn i j)
  obtain ⟨δ₀, hδ₀, hct_sub⟩ := hsupp.exists_cthickening_subset_open isOpen_ball hsub
  let K := cthickening (δ₀ / 2) (tsupport φ)
  have hK_sub : K ⊆ ball 0 r :=
    (Metric.cthickening_mono (half_le_self hδ₀.le) _).trans hct_sub
  let H₀ : Fin n → Coord n → ℝ := fun β => (ball (0 : Coord n) r).indicator (fun z => H z β)
  let dH₀ : Fin n → Fin n → Coord n → ℝ := fun β j =>
    (ball (0 : Coord n) r).indicator (partialDeriv j (fun z => H z β))
  have hH₀_int : ∀ β, Integrable (H₀ β) volume := fun β => by
    have hc := (ContDiffOn.coord_iff.mp hH_cd β).continuousOn.mono (closedBall_subset_ball hr₂)
    exact IntegrableOn.integrable_indicator
      ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      measurableSet_ball
  have hdH₀_int : ∀ β j, Integrable (dH₀ β j) volume := fun β j => by
    have hc := (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp hH_cd β) j).mono
      (closedBall_subset_ball hr₂)
    exact IntegrableOn.integrable_indicator
      ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      measurableSet_ball
  have hH₀_weak : ∀ β j, HasWeakPartial (H₀ β) (dH₀ β j) j (ball 0 r) := by
    intro β j ψ hψ hψ_supp hψ_sub
    have heq1 : (fun z => H₀ β z * partialDeriv j ψ z) = fun z => H z β * partialDeriv j ψ z := by
      ext z
      by_cases hz : z ∈ ball (0 : Coord n) r
      · simp [H₀, indicator_of_mem hz]
      · have hnot : z ∉ tsupport ψ := fun hm => hz (hψ_sub hm)
        have hev : ψ =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hpd0 : partialDeriv j ψ z = 0 := by
          rw [partialDeriv_congr_of_eventuallyEq hev j]; simp [partialDeriv]
        simp [H₀, indicator_of_notMem hz, hpd0]
    have heq2 : (fun z => dH₀ β j z * ψ z) =
        fun z => partialDeriv j (fun y => H y β) z * ψ z := by
      ext z
      by_cases hz : z ∈ ball (0 : Coord n) r
      · simp [dH₀, indicator_of_mem hz]
      · simp [dH₀, indicator_of_notMem hz,
          image_eq_zero_of_notMem_tsupport fun hm => hz (hψ_sub hm)]
    rw [heq1, heq2]
    exact integral_mul_partialDeriv_eq_neg isOpen_ball
      ((ContDiffOn.coord_iff.mp hH_cd β).mono (ball_subset_ball hr₂.le))
      (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) hψ_supp hψ_sub j
  let ε : ℕ → ℝ := fun m => (δ₀ / 4) / ((m : ℝ) + 1)
  have hε_pos : ∀ m, 0 < ε m := fun m => by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, div_eq_mul_inv] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ₀ / 4)
  have hε_le : ∀ m, ε m ≤ δ₀ / 4 := fun m =>
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let Hm : ℕ → Coord n → Coord n := fun m z => ofVec (fun β => mollify (hε_pos m) (H₀ β) z)
  have hHm_cd : ∀ m, ContDiffOn ℝ 2 (Hm m) (ball 0 r) := fun m =>
    ContDiffOn.coord_iff.mpr fun β =>
      ((mollify_contDiff (hε_pos m) (hH₀_int β).locallyIntegrable).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  have hjac_Hm : ∀ m, ∀ z ∈ tsupport φ, ∀ β j,
      jacMat (Hm m) z β j = mollify (hε_pos m) (dH₀ β j) z := by
    intro m z hz β j
    have hcl : closedBall z (ε m) ⊆ ball 0 r := fun y hy => hK_sub <|
      Metric.mem_cthickening_of_dist_le y z (δ₀ / 2) (tsupport φ) hz
        (by linarith [mem_closedBall.mp hy, hε_le m])
    exact partialDeriv_mollify_of_hasWeakPartial (hε_pos m) (hH₀_int β).locallyIntegrable
      (hH₀_weak β j) hcl
  have hjac_unif : ∀ β j, TendstoUniformlyOn (fun m z => jacMat (Hm m) z β j)
      (fun z => jacMat H z β j) atTop (tsupport φ) := fun β j =>
    (mollify_tendstoUniformlyOn isOpen_ball hsupp hsub
      ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp hH_cd β) j).mono
        (ball_subset_ball hr₂.le))
      (fun z hz => indicator_of_mem hz _) (hdH₀_int β j).aestronglyMeasurable hε_pos hε_lim).congr
      (Eventually.of_forall fun m z hz => (hjac_Hm m z hz β j).symm)
  have hstep_m : ∀ m : ℕ,
      ∫ z : Coord n, (∑ i : Fin n, (jacMat (Hm m) z - S z).adjugate i α * partialDeriv i φ z) =
      ∫ z : Coord n, (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ γ ∈ Finset.univ.erase α,
          partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
            ∏ β ∈ (Finset.univ.erase α).erase γ, (jacMat (Hm m) z - S z) β (σ β)) * φ z :=
    fun m => integral_adjugate_mul_partialDeriv_eq isOpen_ball (hHm_cd m)
      (hS_cd.mono (ball_subset_ball hr₂.le)) hφ hsupp hsub α
  have hM_bound_ex : ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ z ∈ tsupport φ, ∀ β j,
      |jacMat (Hm m) z β j - S z β j| ≤ C := by
    have h1 : ∀ p : Fin n × Fin n, ∃ Cp ≥ 0, ∃ Np : ℕ,
        ∀ m ≥ Np, ∀ z ∈ tsupport φ, |jacMat (Hm m) z p.1 p.2 - S z p.1 p.2| ≤ Cp := fun ⟨β, j⟩ => by
      obtain ⟨Np, hNp⟩ :=
        (Metric.tendstoUniformlyOn_iff.mp (hjac_unif β j) 1 zero_lt_one).exists_forall_of_atTop
      obtain ⟨C0, hC0⟩ := hsupp.exists_bound_of_continuousOn
        ((hM_cont β j).mono (hsub.trans (ball_subset_ball hr₂.le)))
      refine ⟨max C0 0 + 1, by positivity, Np, fun m hm z hz => ?_⟩
      have ha : |jacMat (Hm m) z β j - jacMat H z β j| < 1 := by
        simpa [Real.dist_eq, abs_sub_comm] using hNp m hm z hz
      have hb : |jacMat H z β j - S z β j| ≤ max C0 0 := (hC0 z hz).trans (le_max_left _ _)
      have htri : |jacMat (Hm m) z β j - S z β j| ≤
          |jacMat (Hm m) z β j - jacMat H z β j| + |jacMat H z β j - S z β j| := by
        simpa using abs_add_le (jacMat (Hm m) z β j - jacMat H z β j) (jacMat H z β j - S z β j)
      linarith
    choose Cp hCp_nn Np hNp using h1
    exact ⟨Finset.univ.sum Cp, Finset.sum_nonneg fun p _ => hCp_nn p, Finset.univ.sup Np,
      fun m hm z hz β j =>
        (hNp (β, j) m (le_trans (Finset.le_sup (Finset.mem_univ (β, j))) hm) z hz).trans
          (Finset.single_le_sum (fun p _ => hCp_nn p) (Finset.mem_univ (β, j)))⟩
  obtain ⟨C, _, N₀, hC_bd⟩ := hM_bound_ex
  have hpdφ_cont : ∀ i : Fin n, Continuous (partialDeriv i φ) := fun i => by
    rw [← continuousOn_univ]
    exact partialDeriv_continuousOn isOpen_univ
      (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn i
  have hpdφ_zero : ∀ i : Fin n, ∀ z ∉ tsupport φ, partialDeriv i φ z = 0 := fun i z hz => by
    have hev : φ =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [partialDeriv_congr_of_eventuallyEq hev i]; simp [partialDeriv]
  have h_lhs_lim : Tendsto (fun m => ∫ z : Coord n,
      ∑ i : Fin n, (jacMat (Hm m) z - S z).adjugate i α * partialDeriv i φ z) atTop
      (𝓝 (∫ z : Coord n, ∑ i : Fin n, (M z).adjugate i α * partialDeriv i φ z)) := by
    have hB_ex : ∃ B ≥ 0, ∀ i : Fin n, ∀ z ∈ tsupport φ, |partialDeriv i φ z| ≤ B := by
      have h1 : ∀ i : Fin n, ∃ Bi ≥ 0, ∀ z ∈ tsupport φ, |partialDeriv i φ z| ≤ Bi := fun i => by
        obtain ⟨Bi, hBi⟩ := hsupp.exists_bound_of_continuousOn (hpdφ_cont i).continuousOn
        exact ⟨max Bi 0, le_max_right _ _, fun z hz => (hBi z hz).trans (le_max_left _ _)⟩
      choose Bi hBi_nn hBi using h1
      exact ⟨∑ i : Fin n, Bi i, Finset.sum_nonneg fun i _ => hBi_nn i, fun i z hz =>
        (hBi i z hz).trans (Finset.single_le_sum (fun j _ => hBi_nn j) (Finset.mem_univ i))⟩
    obtain ⟨B, _, hB_bd⟩ := hB_ex
    let dom_const : ℝ := (n : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (max C 1) ^ n * B
    let bound : Coord n → ℝ := (tsupport φ).indicator (fun _ => dom_const)
    have hbound_int : Integrable bound volume :=
      IntegrableOn.integrable_indicator (integrableOn_const hsupp.measure_lt_top.ne)
        (isClosed_tsupport φ).measurableSet
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun m => ?_
      have hMm_c : ContinuousMatOn (fun w => jacMat (Hm m) w - S w) (ball 0 r) := fun β j =>
        (partialDeriv_continuousOn isOpen_ball
          ((ContDiffOn.coord_iff.mp (hHm_cd m) β).of_le (by norm_num)) j).sub
          ((hS_cd.continuousMatOn β j).mono (ball_subset_ball hr₂.le))
      have hcont_m : Continuous (fun z => ∑ i : Fin n,
          (jacMat (Hm m) z - S z).adjugate i α * partialDeriv i φ z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball 0 r
        · refine tendsto_finsetSum _ fun i _ => ContinuousAt.mul ?_ (hpdφ_cont i).continuousAt
          exact (hMm_c.adjugate i α).continuousAt (isOpen_ball.mem_nhds hz)
        · have hnot : z ∉ tsupport φ := fun hm => hz (hsub hm)
          have hev : (fun w => ∑ i : Fin n, (jacMat (Hm m) w - S w).adjugate i α *
              partialDeriv i φ w) =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
            simp [hpdφ_zero _ y hy]
          exact continuousAt_const.congr hev.symm
      exact hcont_m.aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop N₀] with m hm
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · simp only [bound, indicator_of_mem hz, Real.norm_eq_abs]
        have hadj_bd : ∀ i : Fin n, |(jacMat (Hm m) z - S z).adjugate i α| ≤
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (max C 1) ^ n := by
          intro i
          rw [Matrix.adjugate_apply, Matrix.det_apply']
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℝ) *
                ∏ j : Fin n, ((jacMat (Hm m) z - S z).updateRow α (Pi.single i 1)) (σ j) j|
              ≤ ∑ _σ : Equiv.Perm (Fin n), (max C 1) ^ n := by
                refine Finset.sum_le_sum fun σ _ => ?_
                rw [abs_mul, abs_perm_sign_cast, one_mul, Finset.abs_prod]
                have hprod_le : ∏ j : Fin n,
                      |((jacMat (Hm m) z - S z).updateRow α (Pi.single i 1)) (σ j) j| ≤
                    ∏ _j : Fin n, max C 1 := by
                  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
                  by_cases hσα : σ j = α
                  · rw [hσα, Matrix.updateRow_self, Pi.single_apply]
                    split_ifs <;> simp
                  · rw [Matrix.updateRow_ne hσα]
                    exact (hC_bd m hm z hz (σ j) j).trans (le_max_left _ _)
                simpa [Finset.prod_const, Fintype.card_fin] using hprod_le
            _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (max C 1) ^ n := by
                simp [Finset.sum_const, nsmul_eq_mul]
        calc |∑ i : Fin n, (jacMat (Hm m) z - S z).adjugate i α * partialDeriv i φ z|
            ≤ ∑ i : Fin n, |(jacMat (Hm m) z - S z).adjugate i α| * |partialDeriv i φ z| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
          _ ≤ ∑ _i : Fin n, ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (max C 1) ^ n) * B :=
              Finset.sum_le_sum fun i _ => mul_le_mul (hadj_bd i) (hB_bd i z hz) (abs_nonneg _)
                (by positivity)
          _ = dom_const := by
              simp only [dom_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]; ring
      · simp [bound, indicator_of_notMem hz, hpdφ_zero _ z hz]
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · refine tendsto_finsetSum _ fun i _ => Tendsto.mul ?_ tendsto_const_nhds
        simp_rw [Matrix.adjugate_apply, Matrix.det_apply']
        refine tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul <|
          tendsto_finsetProd _ fun j _ => ?_
        by_cases hσα : σ j = α
        · simp only [hσα, Matrix.updateRow_self]; exact tendsto_const_nhds
        · simp only [Matrix.updateRow_ne hσα]
          exact ((hjac_unif (σ j) j).tendsto_at hz).sub tendsto_const_nhds
      · simp only [hpdφ_zero _ z hz, mul_zero, Finset.sum_const_zero]
        exact tendsto_const_nhds
  have h_rhs_lim : Tendsto (fun m => ∫ z : Coord n,
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ γ ∈ Finset.univ.erase α,
          partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
            ∏ β ∈ (Finset.univ.erase α).erase γ, (jacMat (Hm m) z - S z) β (σ β)) * φ z)
      atTop (𝓝 (∫ z : Coord n, (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ γ ∈ Finset.univ.erase α,
          partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
            ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β)) * φ z)) := by
    obtain ⟨Bφ, hBφ⟩ := hsupp.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hBS_ex : ∃ BS ≥ 0, ∀ k a b : Fin n, ∀ z ∈ tsupport φ,
        |partialDeriv k (fun y => S y a b) z| ≤ BS := by
      have h1 : ∀ p : Fin n × Fin n × Fin n, ∃ Bp ≥ 0, ∀ z ∈ tsupport φ,
          |partialDeriv p.1 (fun y => S y p.2.1 p.2.2) z| ≤ Bp := fun ⟨k, a, b⟩ => by
        obtain ⟨Bp, hBp⟩ := hsupp.exists_bound_of_continuousOn
          ((partialDeriv_continuousOn isOpen_ball (hS_cd a b) k).mono
            (hsub.trans (ball_subset_ball hr₂.le)))
        exact ⟨max Bp 0, le_max_right _ _, fun z hz => (hBp z hz).trans (le_max_left _ _)⟩
      choose Bp hBp_nn hBp using h1
      exact ⟨Finset.univ.sum Bp, Finset.sum_nonneg fun p _ => hBp_nn p, fun k a b z hz =>
        (hBp (k, a, b) z hz).trans (Finset.single_le_sum (fun p _ => hBp_nn p) (Finset.mem_univ _))⟩
    obtain ⟨BS, hBS_nn, hBS_bd⟩ := hBS_ex
    let dom_c : ℝ :=
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (n : ℝ) * BS * (max C 1) ^ n * max Bφ 0
    let bound : Coord n → ℝ := (tsupport φ).indicator (fun _ => dom_c)
    have hbound_int : Integrable bound volume :=
      IntegrableOn.integrable_indicator (integrableOn_const hsupp.measure_lt_top.ne)
        (isClosed_tsupport φ).measurableSet
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun m => ?_
      have hcont_m : Continuous (fun z => (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∑ γ ∈ Finset.univ.erase α,
            partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
              ∏ β ∈ (Finset.univ.erase α).erase γ, (jacMat (Hm m) z - S z) β (σ β)) * φ z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball 0 r
        · refine ContinuousAt.mul ?_ hφ.continuous.continuousAt
          refine tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul <|
            tendsto_finsetSum _ fun γ _ => ContinuousAt.mul ?_ ?_
          · exact ((partialDeriv_continuousOn isOpen_ball (hS_cd γ (σ γ)) (σ α)).mono
              (ball_subset_ball hr₂.le)).continuousAt (isOpen_ball.mem_nhds hz)
          · refine tendsto_finsetProd _ fun β _ => ContinuousAt.sub ?_ ?_
            · exact (partialDeriv_continuousOn isOpen_ball
                ((ContDiffOn.coord_iff.mp (hHm_cd m) β).of_le (by norm_num)) (σ β)).continuousAt
                (isOpen_ball.mem_nhds hz)
            · exact ((hS_cd β (σ β)).continuousOn.mono (ball_subset_ball hr₂.le)).continuousAt
                (isOpen_ball.mem_nhds hz)
        · have hnot : z ∉ tsupport φ := fun hm => hz (hsub hm)
          have hev : (fun w => (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
              ∑ γ ∈ Finset.univ.erase α,
                partialDeriv (σ α) (fun y => S y γ (σ γ)) w *
                  ∏ β ∈ (Finset.univ.erase α).erase γ, (jacMat (Hm m) w - S w) β (σ β)) * φ w)
              =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      exact hcont_m.aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop N₀] with m hm
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · simp only [bound, indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
        have hφ_bd : |φ z| ≤ max Bφ 0 := (hBφ z hz).trans (le_max_left _ _)
        have hsum_bd : |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∑ γ ∈ Finset.univ.erase α,
              partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
                ∏ β ∈ (Finset.univ.erase α).erase γ, (jacMat (Hm m) z - S z) β (σ β)| ≤
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (n : ℝ) * BS * (max C 1) ^ n := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℝ) *
                ∑ γ ∈ Finset.univ.erase α,
                  partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
                    ∏ β ∈ (Finset.univ.erase α).erase γ, (jacMat (Hm m) z - S z) β (σ β)|
              ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) * BS * (max C 1) ^ n := by
                refine Finset.sum_le_sum fun σ _ => ?_
                rw [abs_mul, abs_perm_sign_cast, one_mul]
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                calc ∑ γ ∈ Finset.univ.erase α, |partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
                      ∏ β ∈ (Finset.univ.erase α).erase γ, (jacMat (Hm m) z - S z) β (σ β)|
                    ≤ ∑ _γ ∈ Finset.univ.erase α, BS * (max C 1) ^ n := by
                      refine Finset.sum_le_sum fun γ _ => ?_
                      rw [abs_mul, Finset.abs_prod]
                      have hprod_le : ∏ β ∈ (Finset.univ.erase α).erase γ,
                            |jacMat (Hm m) z β (σ β) - S z β (σ β)| ≤ (max C 1) ^ n := by
                        calc ∏ β ∈ (Finset.univ.erase α).erase γ,
                              |jacMat (Hm m) z β (σ β) - S z β (σ β)|
                            ≤ ∏ _β ∈ (Finset.univ.erase α).erase γ, max C 1 :=
                              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun β _ =>
                                (hC_bd m hm z hz β (σ β)).trans (le_max_left _ _)
                          _ = (max C 1) ^ ((Finset.univ.erase α).erase γ).card := by
                              rw [Finset.prod_const]
                          _ ≤ (max C 1) ^ n := pow_le_pow_right₀ (le_max_right _ _)
                              ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin n))
                      exact mul_le_mul (hBS_bd (σ α) γ (σ γ) z hz) hprod_le
                        (Finset.prod_nonneg fun _ _ => abs_nonneg _) hBS_nn
                  _ = ((Finset.univ.erase α).card : ℝ) * (BS * (max C 1) ^ n) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (n : ℝ) * (BS * (max C 1) ^ n) := by
                      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                      exact_mod_cast (Finset.card_le_card (Finset.subset_univ _)).trans_eq
                        (Fintype.card_fin n)
                  _ = (n : ℝ) * BS * (max C 1) ^ n := by ring
            _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (n : ℝ) * BS * (max C 1) ^ n := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul hsum_bd hφ_bd (abs_nonneg _) (by positivity)
      · simp [bound, indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz]
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ tsupport φ
      · refine Tendsto.mul ?_ tendsto_const_nhds
        refine tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul <|
          tendsto_finsetSum _ fun γ _ => tendsto_const_nhds.mul <|
            tendsto_finsetProd _ fun β _ => ((hjac_unif β (σ β)).tendsto_at hz).sub tendsto_const_nhds
      · simp [image_eq_zero_of_notMem_tsupport hz]
  exact tendsto_nhds_unique (h_lhs_lim.congr hstep_m) h_rhs_lim
lemma weak_div_upgrade_C1 {A : Fin n → Coord n → ℝ} {F : Coord n → ℝ} {r : ℝ}
    (hA_cont : ∀ i, ContinuousOn (A i) (ball 0 r)) (hF_cont : ContinuousOn F (ball 0 r))
    (hsmooth : ∀ φ : Coord n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
      ∫ z : Coord n, (∑ i : Fin n, A i z * partialDeriv i φ z) = ∫ z : Coord n, F z * φ z)
    {φ : Coord n → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ ball 0 r) :
    ∫ z : Coord n, (∑ i : Fin n, A i z * partialDeriv i φ z) = ∫ z : Coord n, F z * φ z := by
  obtain ⟨δ₀, hδ₀, hct_sub⟩ := hsupp.exists_cthickening_subset_open isOpen_ball hsub
  let K := cthickening (δ₀ / 2) (tsupport φ)
  have hK_comp : IsCompact K := hsupp.cthickening
  have hK_sub : K ⊆ ball 0 r :=
    (Metric.cthickening_mono (half_le_self hδ₀.le) _).trans hct_sub
  let ε : ℕ → ℝ := fun m => (δ₀ / 4) / ((m : ℝ) + 1)
  have hε_pos : ∀ m, 0 < ε m := fun m => by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, div_eq_mul_inv] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ₀ / 4)
  have hε_le : ∀ m, ε m ≤ δ₀ / 4 := fun m =>
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let φm : ℕ → Coord n → ℝ := fun m => mollify (hε_pos m) φ
  have hφm_cd : ∀ m, ContDiff ℝ ∞ (φm m) := fun m =>
    mollify_contDiff (hε_pos m) hφ.continuous.locallyIntegrable
  have hφm_supp_sub : ∀ m, tsupport (φm m) ⊆ K := fun m => by
    refine closure_minimal (fun z hz => ?_) hK_comp.isClosed
    by_contra hnot
    have h0 : φm m z = 0 := by
      change mollify (hε_pos m) φ z = 0
      rw [mollify_def_swap]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ tsupport φ
      · have hdist : δ₀ / 2 < dist z y := by
          by_contra hle; push Not at hle
          exact hnot (Metric.mem_cthickening_of_dist_le z y (δ₀ / 2) (tsupport φ) hy hle)
        have hnot' : z - y ∉ Function.support ((stdBump n (hε_pos m)).normed volume) := by
          rw [(stdBump n (hε_pos m)).support_normed_eq, mem_ball, dist_zero_right]
          rw [dist_eq_norm] at hdist; change ¬ ‖z - y‖ < ε m; linarith [hε_le m]
        simp [Function.notMem_support.mp hnot']
      · simp [image_eq_zero_of_notMem_tsupport hy]
    exact hz h0
  have hφm_supp : ∀ m, HasCompactSupport (φm m) := fun m =>
    HasCompactSupport.of_support_subset_isCompact hK_comp
      ((subset_tsupport _).trans (hφm_supp_sub m))
  have hφm_eq : ∀ m, ∫ z : Coord n, (∑ i : Fin n, A i z * partialDeriv i (φm m) z) =
      ∫ z : Coord n, F z * φm m z := fun m =>
    hsmooth (φm m) (hφm_cd m) (hφm_supp m) ((hφm_supp_sub m).trans hK_sub)
  have hpd_φm : ∀ m i z, partialDeriv i (φm m) z = mollify (hε_pos m) (partialDeriv i φ) z :=
    fun m i z => partialDeriv_mollify_of_hasWeakPartial (hε_pos m) hφ.continuous.locallyIntegrable
      (HasWeakPartial.of_contDiffOn isOpen_univ hφ.contDiffOn i) (subset_univ _)
  have hφm_unif : TendstoUniformlyOn φm φ atTop K :=
    mollify_tendstoUniformlyOn isOpen_univ hK_comp (subset_univ _) hφ.continuous.continuousOn
      (fun _ _ => rfl) hφ.continuous.aestronglyMeasurable hε_pos hε_lim
  have hpd_φm_unif : ∀ i, TendstoUniformlyOn (fun m => partialDeriv i (φm m)) (partialDeriv i φ)
      atTop K := fun i => by
    have hc : Continuous (partialDeriv i φ) := by
      rw [← continuousOn_univ]; exact partialDeriv_continuousOn isOpen_univ hφ.contDiffOn i
    exact (mollify_tendstoUniformlyOn isOpen_univ hK_comp (subset_univ _) hc.continuousOn
      (fun _ _ => rfl) hc.aestronglyMeasurable hε_pos hε_lim).congr
      (Eventually.of_forall fun m z _ => (hpd_φm m i z).symm)
  have hpd_φm_zero : ∀ m i, ∀ z ∉ K, partialDeriv i (φm m) z = 0 := fun m i z hz => by
    have hnot : z ∉ tsupport (φm m) := fun hm => hz (hφm_supp_sub m hm)
    have hev : φm m =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport (φm m)).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [partialDeriv_congr_of_eventuallyEq hev i]; simp [partialDeriv]
  have hpd_φ_zero : ∀ i, ∀ z ∉ K, partialDeriv i φ z = 0 := fun i z hz => by
    have hnot : z ∉ tsupport φ := fun hm => hz (Metric.self_subset_cthickening _ hm)
    have hev : φ =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [partialDeriv_congr_of_eventuallyEq hev i]; simp [partialDeriv]
  have h_lhs : Tendsto (fun m => ∫ z : Coord n, ∑ i : Fin n, A i z * partialDeriv i (φm m) z) atTop
      (𝓝 (∫ z : Coord n, ∑ i : Fin n, A i z * partialDeriv i φ z)) := by
    have hbd_all : ∃ C1 ≥ 0, ∃ N1 : ℕ, ∀ m ≥ N1, ∀ z ∈ K,
        |∑ i : Fin n, A i z * partialDeriv i (φm m) z| ≤ C1 := by
      have h1 : ∀ i : Fin n, ∃ Ci ≥ 0, ∃ Ni : ℕ, ∀ m ≥ Ni, ∀ z ∈ K,
          |A i z * partialDeriv i (φm m) z| ≤ Ci := fun i => by
        obtain ⟨Ni, hNi⟩ :=
          (Metric.tendstoUniformlyOn_iff.mp (hpd_φm_unif i) 1 zero_lt_one).exists_forall_of_atTop
        have hpd_c : Continuous (partialDeriv i φ) := by
          rw [← continuousOn_univ]; exact partialDeriv_continuousOn isOpen_univ hφ.contDiffOn i
        obtain ⟨B1, hB1⟩ := hK_comp.exists_bound_of_continuousOn hpd_c.continuousOn
        obtain ⟨B2, hB2⟩ := hK_comp.exists_bound_of_continuousOn ((hA_cont i).mono hK_sub)
        refine ⟨max B2 0 * (max B1 0 + 1), by positivity, Ni, fun m hm z hz => ?_⟩
        rw [abs_mul]
        have hpd1 : |partialDeriv i (φm m) z| ≤ max B1 0 + 1 := by
          have hd : |partialDeriv i (φm m) z - partialDeriv i φ z| < 1 := by
            simpa [Real.dist_eq, abs_sub_comm] using hNi m hm z hz
          have hb : |partialDeriv i φ z| ≤ max B1 0 := (hB1 z hz).trans (le_max_left _ _)
          linarith [abs_sub_abs_le_abs_sub (partialDeriv i (φm m) z) (partialDeriv i φ z)]
        exact mul_le_mul ((hB2 z hz).trans (le_max_left _ _)) hpd1 (abs_nonneg _) (by positivity)
      choose Ci hCi_nn Ni hNi using h1
      refine ⟨∑ i, Ci i, Finset.sum_nonneg fun i _ => hCi_nn i, Finset.univ.sup Ni,
        fun m hm z hz => (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
          hNi i m (le_trans (Finset.le_sup (Finset.mem_univ i)) hm) z hz⟩
    obtain ⟨C1, _, N1, hC1_bd⟩ := hbd_all
    let bound : Coord n → ℝ := K.indicator (fun _ => C1)
    have hbound_int : Integrable bound volume :=
      IntegrableOn.integrable_indicator (integrableOn_const hK_comp.measure_lt_top.ne)
        hK_comp.measurableSet
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun m => ?_
      have hcont : Continuous (fun z => ∑ i : Fin n, A i z * partialDeriv i (φm m) z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball 0 r
        · exact tendsto_finsetSum _ fun i _ => ContinuousAt.mul
            ((hA_cont i).continuousAt (isOpen_ball.mem_nhds hz))
            ((partialDeriv_continuousOn isOpen_univ
              ((hφm_cd m).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn i).continuousAt
              (isOpen_univ.mem_nhds trivial))
        · have hnot : z ∉ K := fun hm => hz (hK_sub hm)
          have hev : (fun w => ∑ i : Fin n, A i w * partialDeriv i (φm m) w) =ᶠ[𝓝 z] 0 := by
            filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnot] with y hy
            simp [hpd_φm_zero m _ y hy]
          exact continuousAt_const.congr hev.symm
      exact hcont.aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop N1] with m hm
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ K
      · simp only [bound, indicator_of_mem hz, Real.norm_eq_abs]; exact hC1_bd m hm z hz
      · simp [bound, indicator_of_notMem hz, hpd_φm_zero m _ z hz]
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ K
      · exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((hpd_φm_unif i).tendsto_at hz)
      · simp [hpd_φm_zero _ _ z hz, hpd_φ_zero _ z hz]
  have h_rhs : Tendsto (fun m => ∫ z : Coord n, F z * φm m z) atTop
      (𝓝 (∫ z : Coord n, F z * φ z)) := by
    obtain ⟨N2, hN2⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp hφm_unif 1 zero_lt_one).exists_forall_of_atTop
    obtain ⟨BF, hBF⟩ := hK_comp.exists_bound_of_continuousOn (hF_cont.mono hK_sub)
    obtain ⟨Bφ, hBφ⟩ := hK_comp.exists_bound_of_continuousOn hφ.continuous.continuousOn
    let bound : Coord n → ℝ := K.indicator (fun _ => max BF 0 * (max Bφ 0 + 1))
    have hbound_int : Integrable bound volume :=
      IntegrableOn.integrable_indicator (integrableOn_const hK_comp.measure_lt_top.ne)
        hK_comp.measurableSet
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun m => ?_
      have hcont : Continuous (fun z => F z * φm m z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball 0 r
        · exact (hF_cont.continuousAt (isOpen_ball.mem_nhds hz)).mul
            (hφm_cd m).continuous.continuousAt
        · have hnot : z ∉ K := fun hm => hz (hK_sub hm)
          have hev : (fun w => F w * φm m w) =ᶠ[𝓝 z] 0 := by
            filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport fun hm => hy (hφm_supp_sub m hm)]
          exact continuousAt_const.congr hev.symm
      exact hcont.aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop N2] with m hm
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ K
      · simp only [bound, indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
        have h1 : |φm m z| ≤ max Bφ 0 + 1 := by
          have hd : |φm m z - φ z| < 1 := by simpa [Real.dist_eq, abs_sub_comm] using hN2 m hm z hz
          have hb : |φ z| ≤ max Bφ 0 := (hBφ z hz).trans (le_max_left _ _)
          linarith [abs_sub_abs_le_abs_sub (φm m z) (φ z)]
        exact mul_le_mul ((hBF z hz).trans (le_max_left _ _)) h1 (abs_nonneg _) (by positivity)
      · simp [bound, indicator_of_notMem hz,
          image_eq_zero_of_notMem_tsupport fun hm => hz (hφm_supp_sub m hm)]
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ K
      · exact tendsto_const_nhds.mul (hφm_unif.tendsto_at hz)
      · have h1 : ∀ m, φm m z = 0 := fun m =>
          image_eq_zero_of_notMem_tsupport fun hm => hz (hφm_supp_sub m hm)
        have h2 : φ z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hz (Metric.self_subset_cthickening _ hm)
        simp [h1, h2]
  exact tendsto_nhds_unique (h_lhs.congr hφm_eq) h_rhs
lemma decouple_weak_cofactor {H : Coord n → Coord n} {P2 S Q1 : Coord n → Mat n}
    {μ : Coord n → ℝ} {F_cof : Fin n → Coord n → ℝ} {r : ℝ}
    (hH_cd : ContDiffOn ℝ 1 H (ball 0 r))
    (hP2_inv_cd : ContDiffMatOn 1 (fun z => (P2 z)⁻¹) (ball 0 r))
    (hP2_det : ∀ z ∈ ball 0 r, (P2 z).det ≠ 0)
    (hS_cd : ContDiffMatOn 1 S (ball 0 r))
    (hQ1_symm : ∀ z ∈ ball 0 r, (Q1 z)ᵀ = Q1 z)
    (hQ1_inv_cd : ContDiffMatOn 1 (fun z => (Q1 z)⁻¹) (ball 0 r))
    (hμ_cd : ContDiffOn ℝ 1 μ (ball 0 r))
    (hF_cont : ∀ α, ContinuousOn (F_cof α) (ball 0 r))
    (hadj_eq : ∀ z ∈ ball 0 r,
      (jacMat H z - S z).adjugateᵀ = μ z • (P2 z * (jacMat H z - S z) * (Q1 z)⁻¹))
    (hweak_C1 : ∀ (α : Fin n) (φ : Coord n → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 r →
      ∫ z : Coord n, (∑ i : Fin n, (jacMat H z - S z).adjugate i α * partialDeriv i φ z) =
        ∫ z : Coord n, F_cof α z * φ z) :
    ∃ Ψ : Fin n → Coord n → ℝ,
      (∀ γ, ContinuousOn (Ψ γ) (ball 0 r)) ∧
      ∀ γ : Fin n, ∀ ψ : Coord n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball 0 r →
        ∫ z : Coord n, (∑ i : Fin n, ∑ j : Fin n,
            (μ z * (Q1 z)⁻¹ i j) * partialDeriv j (fun y => H y γ) z * partialDeriv i ψ z) =
          ∫ z : Coord n, Ψ γ z * ψ z := by
  let M : Coord n → Mat n := fun z => jacMat H z - S z
  have hM_cont : ContinuousMatOn M (ball 0 r) := fun a b =>
    (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp hH_cd a) b).sub
      (hS_cd.continuousMatOn a b)
  let b_mat : Coord n → Mat n := fun z => μ z • (S z * (Q1 z)⁻¹)
  have hb_mat_cd : ContDiffMatOn 1 b_mat (ball 0 r) :=
    ContDiffMatOn.smul hμ_cd (hS_cd.mul hQ1_inv_cd)
  let Ψ : Fin n → Coord n → ℝ := fun γ z =>
    (∑ α : Fin n, F_cof α z * (P2 z)⁻¹ γ α) -
    (∑ α : Fin n, ∑ i : Fin n, (M z).adjugate i α * partialDeriv i (fun y => (P2 y)⁻¹ γ α) z) -
    (∑ i : Fin n, partialDeriv i (fun y => b_mat y γ i) z)
  have hΨ_cont : ∀ γ : Fin n, ContinuousOn (Ψ γ) (ball 0 r) := fun γ => by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · exact continuousOn_finsetSum _ fun α _ =>
        (hF_cont α).mul (hP2_inv_cd γ α).continuousOn
    · exact continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun i _ =>
        (hM_cont.adjugate i α).mul (partialDeriv_continuousOn isOpen_ball (hP2_inv_cd γ α) i)
    · exact continuousOn_finsetSum _ fun i _ =>
        partialDeriv_continuousOn isOpen_ball (hb_mat_cd γ i) i
  refine ⟨Ψ, hΨ_cont, fun γ ψ hψ hψ_supp hψ_sub => ?_⟩
  have hpdψ_cont : ∀ i, Continuous (partialDeriv i ψ) := fun i => by
    rw [← continuousOn_univ]; exact partialDeriv_continuousOn isOpen_univ hψ.contDiffOn i
  have hpdψ_zero : ∀ i, ∀ z ∉ tsupport ψ, partialDeriv i ψ z = 0 := fun i z hz => by
    have hev : ψ =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [partialDeriv_congr_of_eventuallyEq hev i]; simp [partialDeriv]
  have hpdψ_supp : ∀ i, HasCompactSupport (partialDeriv i ψ) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hψ_supp fun z hz => by
      by_contra hnot; exact hz (hpdψ_zero i z hnot)
  have hpdψ_sub : ∀ i, tsupport (partialDeriv i ψ) ⊆ ball 0 r := fun i =>
    (closure_minimal (fun z hz => by
      by_contra hnot; exact hz (hpdψ_zero i z hnot)) (isClosed_tsupport ψ)).trans hψ_sub
  have hint_fg : ∀ (F g : Coord n → ℝ), ContinuousOn F (ball 0 r) → Continuous g →
      HasCompactSupport g → tsupport g ⊆ ball 0 r → Integrable (fun z => F z * g z) volume := by
    intro F g hF hg hgs hgsub
    have hc : Continuous (fun z => F z * g z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ ball 0 r
      · exact (hF.continuousAt (isOpen_ball.mem_nhds hz)).mul hg.continuousAt
      · have hnot : z ∉ tsupport g := fun hm => hz (hgsub hm)
        have hev : (fun y => F y * g y) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact hc.integrable_of_hasCompactSupport hgs.mul_left
  have htest_α : ∀ α : Fin n,
      ∫ z : Coord n, (∑ i : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z) +
        (∑ i : Fin n, (M z).adjugate i α * partialDeriv i (fun y => (P2 y)⁻¹ γ α) z * ψ z) =
      ∫ z : Coord n, F_cof α z * (P2 z)⁻¹ γ α * ψ z := by
    intro α
    let φ_α : Coord n → ℝ := fun z => (P2 z)⁻¹ γ α * ψ z
    have hφα_cd : ContDiff ℝ 1 φ_α := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ ball 0 r
      · exact ((hP2_inv_cd γ α).contDiffAt (isOpen_ball.mem_nhds hz)).mul hψ.contDiffAt
      · have hnot : z ∉ tsupport ψ := fun hm => hz (hψ_sub hm)
        have hev : φ_α =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
          simp [φ_α, image_eq_zero_of_notMem_tsupport hy]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hφα_supp : HasCompactSupport φ_α := hψ_supp.mul_left
    have hφα_sub : tsupport φ_α ⊆ ball 0 r :=
      (tsupport_mul_subset_right (f := fun z => (P2 z)⁻¹ γ α) (g := ψ)).trans hψ_sub
    have h1 := hweak_C1 α φ_α hφα_cd hφα_supp hφα_sub
    have hlhs : ∫ z : Coord n, (∑ i : Fin n, (M z).adjugate i α * partialDeriv i φ_α z) =
        ∫ z : Coord n, (∑ i : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z) +
          (∑ i : Fin n, (M z).adjugate i α * partialDeriv i (fun y => (P2 y)⁻¹ γ α) z * ψ z) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : z ∈ ball 0 r
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hp_diff : DifferentiableAt ℝ (fun y => (P2 y)⁻¹ γ α) z :=
          ((hP2_inv_cd γ α).differentiableOn one_ne_zero z hz).differentiableAt
            (isOpen_ball.mem_nhds hz)
        rw [partialDeriv_mul hp_diff (hψ.differentiable one_ne_zero z) i]; ring
      · have hnot : z ∉ tsupport ψ := fun hm => hz (hψ_sub hm)
        have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hφα_ev : φ_α =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
          simp [φ_α, image_eq_zero_of_notMem_tsupport hy]
        have hpd0 : ∀ i, partialDeriv i φ_α z = 0 := fun i => by
          rw [partialDeriv_congr_of_eventuallyEq hφα_ev i]; simp [partialDeriv]
        simp [hpd0, hpdψ_zero _ z hnot, hψ0]
    rw [← hlhs, h1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [φ_α]; ring
  have hint1 : ∀ α : Fin n, Integrable (fun z =>
      ∑ i : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z) volume := fun α =>
    integrable_finsetSum _ fun i _ =>
      hint_fg _ _ ((hM_cont.adjugate i α).mul (hP2_inv_cd γ α).continuousOn)
        (hpdψ_cont i) (hpdψ_supp i) (hpdψ_sub i)
  have hint2 : ∀ α : Fin n, Integrable (fun z =>
      ∑ i : Fin n, (M z).adjugate i α * partialDeriv i (fun y => (P2 y)⁻¹ γ α) z * ψ z) volume :=
    fun α => integrable_finsetSum _ fun i _ =>
      hint_fg _ _ ((hM_cont.adjugate i α).mul (partialDeriv_continuousOn isOpen_ball (hP2_inv_cd γ α) i))
        hψ.continuous hψ_supp hψ_sub
  have hint3 : ∀ α : Fin n, Integrable (fun z => F_cof α z * (P2 z)⁻¹ γ α * ψ z) volume := fun α =>
    hint_fg _ _ ((hF_cont α).mul (hP2_inv_cd γ α).continuousOn) hψ.continuous hψ_supp hψ_sub
  have hsum_eq :
      ∫ z : Coord n, (∑ α : Fin n, ∑ i : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z) =
      ∫ z : Coord n, ((∑ α : Fin n, F_cof α z * (P2 z)⁻¹ γ α) -
        ∑ α : Fin n, ∑ i : Fin n, (M z).adjugate i α *
          partialDeriv i (fun y => (P2 y)⁻¹ γ α) z) * ψ z := by
    have h1 : (∑ α : Fin n, ∫ z : Coord n,
        (∑ i : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z) +
        (∑ i : Fin n, (M z).adjugate i α * partialDeriv i (fun y => (P2 y)⁻¹ γ α) z * ψ z)) =
        ∑ α : Fin n, ∫ z : Coord n, F_cof α z * (P2 z)⁻¹ γ α * ψ z :=
      Finset.sum_congr rfl fun α _ => htest_α α
    have hsplit : ∀ α : Fin n,
        ∫ z : Coord n, (∑ i : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z) +
          (∑ i : Fin n, (M z).adjugate i α * partialDeriv i (fun y => (P2 y)⁻¹ γ α) z * ψ z) =
        (∫ z : Coord n, ∑ i : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z) +
        (∫ z : Coord n, ∑ i : Fin n, (M z).adjugate i α * partialDeriv i (fun y => (P2 y)⁻¹ γ α) z * ψ z) :=
      fun α => integral_add (hint1 α) (hint2 α)
    simp_rw [hsplit, Finset.sum_add_distrib, ← integral_finsetSum _ (fun α _ => hint1 α),
      ← integral_finsetSum _ (fun α _ => hint2 α),
      ← integral_finsetSum _ (fun α _ => hint3 α)] at h1
    have hsub := integral_sub (integrable_finsetSum Finset.univ (fun α _ => hint3 α))
      (integrable_finsetSum Finset.univ (fun α _ => hint2 α))
    have heq_sub : ∫ z : Coord n, ((∑ α : Fin n, F_cof α z * (P2 z)⁻¹ γ α * ψ z) -
        ∑ α : Fin n, ∑ i : Fin n, (M z).adjugate i α * partialDeriv i (fun y => (P2 y)⁻¹ γ α) z * ψ z) =
        ∫ z : Coord n, ((∑ α : Fin n, F_cof α z * (P2 z)⁻¹ γ α) -
        ∑ α : Fin n, ∑ i : Fin n, (M z).adjugate i α *
          partialDeriv i (fun y => (P2 y)⁻¹ γ α) z) * ψ z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only; simp only [Finset.sum_mul, sub_mul]
    rw [← heq_sub, hsub]; linarith
  have hlhs_simp : ∀ z ∈ ball 0 r,
      (∑ α : Fin n, ∑ i : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z) =
      (∑ i : Fin n, ∑ j : Fin n, (μ z * (Q1 z)⁻¹ i j) * partialDeriv j (fun y => H y γ) z * partialDeriv i ψ z) -
      ∑ i : Fin n, b_mat z γ i * partialDeriv i ψ z := by
    intro z hz
    have hP2_mul : (P2 z)⁻¹ * P2 z = 1 :=
      Matrix.nonsing_inv_mul (P2 z) (isUnit_iff_ne_zero.mpr (hP2_det z hz))
    have hprod : (P2 z)⁻¹ * (M z).adjugateᵀ = μ z • (M z * (Q1 z)⁻¹) := by
      rw [hadj_eq z hz, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hP2_mul, Matrix.one_mul]
    have hQ1_inv_symm : ((Q1 z)⁻¹)ᵀ = (Q1 z)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hQ1_symm z hz]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoeff : (∑ α : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α) =
        (∑ j : Fin n, (μ z * (Q1 z)⁻¹ i j) * partialDeriv j (fun y => H y γ) z) - b_mat z γ i := by
      have h1 : (∑ α : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α) =
          ((P2 z)⁻¹ * (M z).adjugateᵀ) γ i := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun α _ => by simp [mul_comm]
      rw [h1, hprod]
      simp only [M, b_mat, Matrix.smul_apply, smul_eq_mul, Matrix.sub_mul,
        Matrix.sub_apply, Matrix.mul_apply, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hqsym : (Q1 z)⁻¹ j i = (Q1 z)⁻¹ i j := by
        have := congrFun (congrFun hQ1_inv_symm i) j; simpa using this
      rw [hqsym]
      change μ z * (partialDeriv j (fun y => H y γ) z * (Q1 z)⁻¹ i j) =
        μ z * (Q1 z)⁻¹ i j * partialDeriv j (fun y => H y γ) z
      ring
    calc ∑ α : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z
        = (∑ α : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α) * partialDeriv i ψ z := by rw [Finset.sum_mul]
      _ = ((∑ j : Fin n, (μ z * (Q1 z)⁻¹ i j) * partialDeriv j (fun y => H y γ) z) - b_mat z γ i) *
            partialDeriv i ψ z := by rw [hcoeff]
      _ = (∑ j : Fin n, (μ z * (Q1 z)⁻¹ i j) * partialDeriv j (fun y => H y γ) z * partialDeriv i ψ z) -
            b_mat z γ i * partialDeriv i ψ z := by rw [sub_mul, Finset.sum_mul]
  have hlhs_int_eq :
      ∫ z : Coord n, (∑ α : Fin n, ∑ i : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z) =
      (∫ z : Coord n, ∑ i : Fin n, ∑ j : Fin n,
          (μ z * (Q1 z)⁻¹ i j) * partialDeriv j (fun y => H y γ) z * partialDeriv i ψ z) -
      ∑ i : Fin n, ∫ z : Coord n, b_mat z γ i * partialDeriv i ψ z := by
    have heq_all : ∀ z : Coord n,
        (∑ α : Fin n, ∑ i : Fin n, (M z).adjugate i α * (P2 z)⁻¹ γ α * partialDeriv i ψ z) =
        (∑ i : Fin n, ∑ j : Fin n, (μ z * (Q1 z)⁻¹ i j) * partialDeriv j (fun y => H y γ) z * partialDeriv i ψ z) -
        ∑ i : Fin n, b_mat z γ i * partialDeriv i ψ z := fun z => by
      by_cases hz : z ∈ ball 0 r
      · exact hlhs_simp z hz
      · simp [hpdψ_zero _ z (fun hm => hz (hψ_sub hm))]
    simp_rw [heq_all]
    have hint_a : Integrable (fun z => ∑ i : Fin n, ∑ j : Fin n,
        (μ z * (Q1 z)⁻¹ i j) * partialDeriv j (fun y => H y γ) z * partialDeriv i ψ z) volume :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        hint_fg _ _ ((hμ_cd.continuousOn.mul (hQ1_inv_cd i j).continuousOn).mul
          (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp hH_cd γ) j))
          (hpdψ_cont i) (hpdψ_supp i) (hpdψ_sub i)
    have hint_b : ∀ i : Fin n, Integrable (fun z => b_mat z γ i * partialDeriv i ψ z) volume :=
      fun i => hint_fg _ _ (hb_mat_cd γ i).continuousOn (hpdψ_cont i) (hpdψ_supp i) (hpdψ_sub i)
    rw [integral_sub hint_a (integrable_finsetSum _ fun i _ => hint_b i),
      integral_finsetSum _ fun i _ => hint_b i]
  have hibp_b : (∑ i : Fin n, ∫ z : Coord n, b_mat z γ i * partialDeriv i ψ z) =
      - ∫ z : Coord n, (∑ i : Fin n, partialDeriv i (fun y => b_mat y γ i) z) * ψ z := by
    have h1 : ∀ i : Fin n, ∫ z : Coord n, b_mat z γ i * partialDeriv i ψ z =
        - ∫ z : Coord n, partialDeriv i (fun y => b_mat y γ i) z * ψ z := fun i =>
      integral_mul_partialDeriv_eq_neg isOpen_ball (hb_mat_cd γ i) hψ hψ_supp hψ_sub i
    simp_rw [h1, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ =>
      hint_fg _ _ (partialDeriv_continuousOn isOpen_ball (hb_mat_cd γ i) i)
        hψ.continuous hψ_supp hψ_sub]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; rw [Finset.sum_mul]
  rw [hlhs_int_eq, hibp_b] at hsum_eq
  have hrhs_comb : (∫ z : Coord n, ((∑ α : Fin n, F_cof α z * (P2 z)⁻¹ γ α) -
        ∑ α : Fin n, ∑ i : Fin n, (M z).adjugate i α *
          partialDeriv i (fun y => (P2 y)⁻¹ γ α) z) * ψ z) -
      ∫ z : Coord n, (∑ i : Fin n, partialDeriv i (fun y => b_mat y γ i) z) * ψ z =
      ∫ z : Coord n, Ψ γ z * ψ z := by
    have hr1 : Integrable (fun z => ((∑ α : Fin n, F_cof α z * (P2 z)⁻¹ γ α) -
        ∑ α : Fin n, ∑ i : Fin n, (M z).adjugate i α *
          partialDeriv i (fun y => (P2 y)⁻¹ γ α) z) * ψ z) volume :=
      hint_fg _ _ ((continuousOn_finsetSum _ fun α _ =>
        (hF_cont α).mul (hP2_inv_cd γ α).continuousOn).sub
        (continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun i _ =>
          (hM_cont.adjugate i α).mul (partialDeriv_continuousOn isOpen_ball (hP2_inv_cd γ α) i)))
        hψ.continuous hψ_supp hψ_sub
    have hr2 : Integrable (fun z => (∑ i : Fin n, partialDeriv i (fun y => b_mat y γ i) z) * ψ z)
        volume :=
      hint_fg _ _ (continuousOn_finsetSum _ fun i _ =>
        partialDeriv_continuousOn isOpen_ball (hb_mat_cd γ i) i) hψ.continuous hψ_supp hψ_sub
    rw [← integral_sub hr1 hr2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Ψ]; ring
  linarith
end CofactorIdentities
section PartialGraphSwapAssembly
variable {n : ℕ}
structure PartialGraphSwapData {n : ℕ} (N : NormalizedLocalIsometry n) where
  r : ℝ
  hr : 0 < r
  E_pos : Mat n
  E_neg : Mat n
  hE_pos_def : E_pos = Matrix.diagonal (fun i => @ite ℝ (N.P i) (N.decP i) 1 0)
  hE_neg_def : E_neg = Matrix.diagonal (fun i => @ite ℝ (N.P i) (N.decP i) 0 1)
  Φ : Coord n → Coord n
  Φ_inv : Coord n → Coord n
  H : Coord n → Coord n
  hΦ_def : ∀ x, Φ x = matCLM E_pos (N.f x) + matCLM E_neg x
  hΦ_inv_cd : ContDiffOn ℝ 1 Φ_inv (ball 0 r)
  hΦ_inv_maps : MapsTo Φ_inv (ball 0 r) (ball 0 N.R_dom)
  hΦ_inv_zero : Φ_inv 0 = 0
  hΦ_right_inv : ∀ z ∈ ball 0 r, Φ (Φ_inv z) = z
  hH_def : ∀ z, H z = matCLM E_pos (Φ_inv z) + matCLM E_neg (N.f (Φ_inv z))
  hH_cd : ContDiffOn ℝ 1 H (ball 0 r)
  hH_zero : H 0 = 0
  hH_jac0 : jacMat H 0 = 1
  a : Fin n → Fin n → Coord n → ℝ
  Ψ : Fin n → Coord n → ℝ
  ha_cd : ∀ i j, ContDiffOn ℝ 1 (a i j) (ball 0 r)
  ha_symm : ∀ i j, ∀ z ∈ ball 0 r, a i j z = a j i z
  ha_ellip : ∀ z ∈ ball 0 r, ∀ ξ : Fin n → ℝ,
    (1 / 2 : ℝ) * ∑ i : Fin n, (ξ i) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a i j z * ξ i * ξ j
  hΨ_cont : ∀ γ, ContinuousOn (Ψ γ) (ball 0 r)
  hweak : ∀ γ : Fin n, ∀ ψ : Coord n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ ball 0 r →
    ∫ z : Coord n, (∑ i : Fin n, ∑ j : Fin n,
        a i j z * partialDeriv j (fun y => H y γ) z * partialDeriv i ψ z) =
      ∫ z : Coord n, Ψ γ z * ψ z
theorem exists_partialGraphSwapData (N : NormalizedLocalIsometry n) :
    Nonempty (PartialGraphSwapData N) := by
  let E_pos : Mat n := Matrix.diagonal (fun i => @ite ℝ (N.P i) (N.decP i) 1 0)
  let E_neg : Mat n := Matrix.diagonal (fun i => @ite ℝ (N.P i) (N.decP i) 0 1)
  have hE_sum : E_pos + E_neg = 1 := by
    ext i j
    simp only [E_pos, E_neg, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> norm_num
    · simp [h]
  have hE_sub : E_pos - E_neg = Matrix.diagonal (fun i => @ite ℝ (N.P i) (N.decP i) 1 (-1)) := by
    ext i j
    simp only [E_pos, E_neg, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> norm_num
    · simp [h]
  have hEp_sq : E_pos * E_pos = E_pos := by
    simp only [E_pos, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> norm_num
  have hEn_sq : E_neg * E_neg = E_neg := by
    simp only [E_neg, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> norm_num
  have hEpEn : E_pos * E_neg = 0 := by
    simp only [E_pos, E_neg, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs <;> norm_num
  have hEnEp : E_neg * E_pos = 0 := by
    simp only [E_pos, E_neg, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs <;> norm_num
  have hEp_t : E_posᵀ = E_pos := Matrix.diagonal_transpose _
  have hEn_t : E_negᵀ = E_neg := Matrix.diagonal_transpose _
  let Φ : Coord n → Coord n := fun x => matCLM E_pos (N.f x) + matCLM E_neg x
  have hΦ_cd_on : ContDiffOn ℝ 1 Φ (ball 0 N.R_dom) :=
    ((matCLM E_pos).contDiff.contDiffOn.comp N.hf_cd (mapsTo_univ _ _)).add
      (matCLM E_neg).contDiff.contDiffOn
  have hΦ_cd0 : ContDiffAt ℝ 1 Φ 0 :=
    hΦ_cd_on.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self N.hR_dom))
  have hΦ_zero : Φ 0 = 0 := by simp [Φ, N.hf_zero]
  have hΦ_fd0 : HasFDerivAt Φ
      ((ContinuousLinearEquiv.refl ℝ (Coord n) : Coord n →L[ℝ] Coord n)) 0 := by
    have hf_diff0 : DifferentiableAt ℝ N.f 0 :=
      (N.hf_cd.differentiableOn one_ne_zero 0 (mem_ball_self N.hR_dom)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self N.hR_dom))
    have hf_fd0 : HasFDerivAt N.f (ContinuousLinearMap.id ℝ (Coord n)) 0 := by
      have h := hf_diff0.hasFDerivAt
      rw [fderiv_eq_matCLM_jacMat hf_diff0, N.hjac_zero, matCLM_one] at h; exact h
    have hsum : HasFDerivAt Φ ((matCLM E_pos).comp (ContinuousLinearMap.id ℝ (Coord n)) + matCLM E_neg) 0 :=
      ((matCLM E_pos).hasFDerivAt.comp 0 hf_fd0).fun_add (matCLM E_neg).hasFDerivAt
    have hL : (matCLM E_pos).comp (ContinuousLinearMap.id ℝ (Coord n)) + matCLM E_neg =
        (ContinuousLinearEquiv.refl ℝ (Coord n) : Coord n →L[ℝ] Coord n) := by
      ext v i
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_refl]
      have := congrArg (fun u : Coord n => u i) (matCLM_add E_pos E_neg v)
      rw [hE_sum, matCLM_one] at this; exact this.symm
    rwa [hL] at hsum
  let Φ_inv : Coord n → Coord n := hΦ_cd0.localInverse hΦ_fd0 one_ne_zero
  have hΦ_inv_cd0 : ContDiffAt ℝ 1 Φ_inv 0 := by
    have := hΦ_cd0.to_localInverse hΦ_fd0 one_ne_zero
    rwa [hΦ_zero] at this
  have hΦ_inv_zero : Φ_inv 0 = 0 := by
    have := hΦ_cd0.localInverse_apply_image hΦ_fd0 one_ne_zero
    rwa [hΦ_zero] at this
  have hΦ_strict := hΦ_cd0.hasStrictFDerivAt' hΦ_fd0 one_ne_zero
  have hΦ_right_ev : ∀ᶠ z in 𝓝 (0 : Coord n), Φ (Φ_inv z) = z := by
    have := hΦ_strict.eventually_right_inverse
    rwa [hΦ_zero] at this
  have hΦ_inv_fd0 : HasFDerivAt Φ_inv (ContinuousLinearMap.id ℝ (Coord n)) 0 := by
    have h1 := (hΦ_strict.to_localInverse).hasFDerivAt
    rw [hΦ_zero] at h1
    exact h1
  obtain ⟨u₁, hu₁_nhds, hu₁_cd⟩ := hΦ_inv_cd0.contDiffOn (m := 1) le_rfl (by simp)
  have hmaps_ev : ∀ᶠ z in 𝓝 (0 : Coord n), Φ_inv z ∈ ball 0 N.R_dom := by
    have hc : ContinuousAt Φ_inv 0 := hΦ_inv_cd0.continuousAt
    exact hc.eventually (isOpen_ball.mem_nhds (by rw [hΦ_inv_zero]; exact mem_ball_self N.hR_dom))
  have hall_ev : ∀ᶠ z in 𝓝 (0 : Coord n),
      z ∈ u₁ ∧ Φ_inv z ∈ ball 0 N.R_dom ∧ Φ (Φ_inv z) = z :=
    Filter.inter_mem hu₁_nhds (Filter.inter_mem hmaps_ev hΦ_right_ev)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hall_ev
  have hΦ_inv_cd₁ : ContDiffOn ℝ 1 Φ_inv (ball 0 r₁) :=
    hu₁_cd.mono fun z hz => (hr₁_sub z hz).1
  have hΦ_inv_maps₁ : MapsTo Φ_inv (ball 0 r₁) (ball 0 N.R_dom) :=
    fun z hz => (hr₁_sub z hz).2.1
  have hΦ_right₁ : ∀ z ∈ ball 0 r₁, Φ (Φ_inv z) = z :=
    fun z hz => (hr₁_sub z hz).2.2
  let H : Coord n → Coord n := fun z => matCLM E_pos (Φ_inv z) + matCLM E_neg (N.f (Φ_inv z))
  have hH_cd₁ : ContDiffOn ℝ 1 H (ball 0 r₁) :=
    ((matCLM E_pos).contDiff.contDiffOn.comp hΦ_inv_cd₁ (mapsTo_univ _ _)).add
      ((matCLM E_neg).contDiff.contDiffOn.comp (N.hf_cd.comp hΦ_inv_cd₁ hΦ_inv_maps₁)
        (mapsTo_univ _ _))
  have hH_zero : H 0 = 0 := by simp [H, hΦ_inv_zero, N.hf_zero]
  have hH_jac0 : jacMat H 0 = 1 := by
    have hf_diff0 : DifferentiableAt ℝ N.f 0 :=
      (N.hf_cd.differentiableOn one_ne_zero 0 (mem_ball_self N.hR_dom)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self N.hR_dom))
    have hf_fd0 : HasFDerivAt N.f (ContinuousLinearMap.id ℝ (Coord n)) 0 := by
      have h := hf_diff0.hasFDerivAt
      rw [fderiv_eq_matCLM_jacMat hf_diff0, N.hjac_zero, matCLM_one] at h; exact h
    have hcomp_fd0 : HasFDerivAt (fun z => N.f (Φ_inv z))
        (ContinuousLinearMap.id ℝ (Coord n)) 0 := by
      have hf' : HasFDerivAt N.f (ContinuousLinearMap.id ℝ (Coord n)) (Φ_inv 0) := by
        rwa [hΦ_inv_zero]
      exact hf'.comp 0 hΦ_inv_fd0
    have hH_fd0 : HasFDerivAt H (ContinuousLinearMap.id ℝ (Coord n)) 0 := by
      have hsum : HasFDerivAt H
          ((matCLM E_pos).comp (ContinuousLinearMap.id ℝ (Coord n)) +
            (matCLM E_neg).comp (ContinuousLinearMap.id ℝ (Coord n))) 0 :=
        ((matCLM E_pos).hasFDerivAt.comp 0 hΦ_inv_fd0).fun_add
          ((matCLM E_neg).hasFDerivAt.comp 0 hcomp_fd0)
      have hL : (matCLM E_pos).comp (ContinuousLinearMap.id ℝ (Coord n)) +
          (matCLM E_neg).comp (ContinuousLinearMap.id ℝ (Coord n)) =
          ContinuousLinearMap.id ℝ (Coord n) := by
        ext v i
        simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply]
        have := congrArg (fun u : Coord n => u i) (matCLM_add E_pos E_neg v)
        rw [hE_sum, matCLM_one] at this; exact this.symm
      rwa [hL] at hsum
    ext i j
    rw [jacMat_eq_of_hasFDerivAt hH_fd0 i j]
    simp [Matrix.one_apply, eVec_apply]
  let xOf : Coord n → Coord n → Coord n := fun z w => matCLM E_pos w + matCLM E_neg z
  let yOf : Coord n → Coord n → Coord n := fun z w => matCLM E_pos z + matCLM E_neg w
  have hxOf_H : ∀ z ∈ ball 0 r₁, xOf z (H z) = Φ_inv z := by
    intro z hz
    have hΦz : matCLM E_pos (N.f (Φ_inv z)) + matCLM E_neg (Φ_inv z) = z := hΦ_right₁ z hz
    dsimp only [xOf, H]
    rw [map_add, ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEp_sq,
      ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEpEn, matCLM_zero, add_zero]
    have hEnz : matCLM E_neg z = matCLM E_neg (Φ_inv z) := by
      have h1 := congrArg (matCLM E_neg) hΦz.symm
      rw [map_add, ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEnEp,
        ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEn_sq, matCLM_zero, zero_add] at h1
      exact h1
    simp only [hEnz, ← matCLM_add, hE_sum, matCLM_one, ContinuousLinearMap.id_apply]
  have hyOf_H : ∀ z ∈ ball 0 r₁, yOf z (H z) = N.f (Φ_inv z) := by
    intro z hz
    have hΦz : matCLM E_pos (N.f (Φ_inv z)) + matCLM E_neg (Φ_inv z) = z := hΦ_right₁ z hz
    dsimp only [yOf, H]
    rw [map_add, ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEnEp,
      ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEn_sq, matCLM_zero, zero_add]
    have hEpz : matCLM E_pos z = matCLM E_pos (N.f (Φ_inv z)) := by
      have h1 := congrArg (matCLM E_pos) hΦz.symm
      rw [map_add, ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEp_sq,
        ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEpEn, matCLM_zero, add_zero] at h1
      exact h1
    simp only [hEpz, ← matCLM_add, hE_sum, matCLM_one, ContinuousLinearMap.id_apply]
  let P1 : Coord n → Mat n := fun z =>
    E_pos * N.h (yOf z (H z)) * E_pos - E_neg * N.g (xOf z (H z)) * E_neg
  let P2 : Coord n → Mat n := fun z =>
    E_pos * N.g (xOf z (H z)) * E_pos - E_neg * N.h (yOf z (H z)) * E_neg
  let R : Coord n → Mat n := fun z =>
    E_pos * N.h (yOf z (H z)) * E_neg - E_neg * N.g (xOf z (H z)) * E_pos
  have hP1_0 : P1 0 = 1 := by
    have h1 : xOf 0 (H 0) = 0 := by simp [xOf, hH_zero]
    have h2 : yOf 0 (H 0) = 0 := by simp [yOf, hH_zero]
    ext i j
    simp only [P1, h1, h2, N.hg_zero, N.hh_zero, E_pos, E_neg, Matrix.diagonal_mul_diagonal,
      Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; split_ifs <;> norm_num
    · simp [hij]
  have hP2_0 : P2 0 = 1 := by
    have h1 : xOf 0 (H 0) = 0 := by simp [xOf, hH_zero]
    have h2 : yOf 0 (H 0) = 0 := by simp [yOf, hH_zero]
    ext i j
    simp only [P2, h1, h2, N.hg_zero, N.hh_zero, E_pos, E_neg, Matrix.diagonal_mul_diagonal,
      Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; split_ifs <;> norm_num
    · simp [hij]
  have hR_0 : R 0 = 0 := by
    have h1 : xOf 0 (H 0) = 0 := by simp [xOf, hH_zero]
    have h2 : yOf 0 (H 0) = 0 := by simp [yOf, hH_zero]
    ext i j
    simp only [R, h1, h2, N.hg_zero, N.hh_zero, E_pos, E_neg, Matrix.diagonal_mul_diagonal,
      Matrix.sub_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; split_ifs <;> norm_num
    · simp [hij]
  have hxOf_cd₁ : ContDiffOn ℝ 1 (fun z => xOf z (H z)) (ball 0 r₁) :=
    ((matCLM E_pos).contDiff.contDiffOn.comp hH_cd₁ (mapsTo_univ _ _)).add
      (matCLM E_neg).contDiff.contDiffOn
  have hyOf_cd₁ : ContDiffOn ℝ 1 (fun z => yOf z (H z)) (ball 0 r₁) :=
    (matCLM E_pos).contDiff.contDiffOn.add
      ((matCLM E_neg).contDiff.contDiffOn.comp hH_cd₁ (mapsTo_univ _ _))
  have hxOf_maps₁ : MapsTo (fun z => xOf z (H z)) (ball 0 r₁) (ball 0 N.R_dom) := fun z hz => by
    dsimp only; rw [hxOf_H z hz]; exact hΦ_inv_maps₁ hz
  have hyOf_maps₁ : MapsTo (fun z => yOf z (H z)) (ball 0 r₁) (ball 0 N.R_cod) := fun z hz => by
    dsimp only; rw [hyOf_H z hz]; exact N.hf_maps (hΦ_inv_maps₁ hz)
  have hgH_cd₁ : ContDiffMatOn 1 (fun z => N.g (xOf z (H z))) (ball 0 r₁) :=
    (N.hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp_map hxOf_cd₁ hxOf_maps₁
  have hhH_cd₁ : ContDiffMatOn 1 (fun z => N.h (yOf z (H z))) (ball 0 r₁) :=
    (N.hh_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp_map hyOf_cd₁ hyOf_maps₁
  have hP1_cd₁ : ContDiffMatOn 1 P1 (ball 0 r₁) :=
    (((ContDiffMatOn.const E_pos _).mul hhH_cd₁).mul (ContDiffMatOn.const E_pos _)).sub
      (((ContDiffMatOn.const E_neg _).mul hgH_cd₁).mul (ContDiffMatOn.const E_neg _))
  have hP2_cd₁ : ContDiffMatOn 1 P2 (ball 0 r₁) :=
    (((ContDiffMatOn.const E_pos _).mul hgH_cd₁).mul (ContDiffMatOn.const E_pos _)).sub
      (((ContDiffMatOn.const E_neg _).mul hhH_cd₁).mul (ContDiffMatOn.const E_neg _))
  have hR_cd₁ : ContDiffMatOn 1 R (ball 0 r₁) :=
    (((ContDiffMatOn.const E_pos _).mul hhH_cd₁).mul (ContDiffMatOn.const E_neg _)).sub
      (((ContDiffMatOn.const E_neg _).mul hgH_cd₁).mul (ContDiffMatOn.const E_pos _))
  obtain ⟨r₂, ⟨hr₂, hr₂_lt₁⟩, hr₂_P2⟩ := exists_ball_posDef_of_eq_one hr₁ hP2_cd₁.continuousMatOn hP2_0
  have hP2_det_pos : ∀ z ∈ ball 0 r₂, (1 / 2 : ℝ) ≤ (P2 z).det := fun z hz => (hr₂_P2 z hz).1
  have hP2_det_ne : ∀ z ∈ ball 0 r₂, (P2 z).det ≠ 0 := fun z hz => by linarith [hP2_det_pos z hz]
  let S : Coord n → Mat n := fun z => (P2 z)⁻¹ * (R z)ᵀ
  let Q1 : Coord n → Mat n := fun z => P1 z + R z * (P2 z)⁻¹ * (R z)ᵀ
  let M : Coord n → Mat n := fun z => jacMat H z - S z
  have hH_cd₂ : ContDiffOn ℝ 1 H (ball 0 r₂) := hH_cd₁.mono (ball_subset_ball hr₂_lt₁.le)
  have hP2_inv_cd : ContDiffMatOn 1 (fun z => (P2 z)⁻¹) (ball 0 r₂) :=
    (hP2_cd₁.mono (ball_subset_ball hr₂_lt₁.le)).inv hP2_det_ne
  have hS_cd : ContDiffMatOn 1 S (ball 0 r₂) :=
    hP2_inv_cd.mul (hR_cd₁.mono (ball_subset_ball hr₂_lt₁.le)).transpose
  have hQ1_cd : ContDiffMatOn 1 Q1 (ball 0 r₂) :=
    (hP1_cd₁.mono (ball_subset_ball hr₂_lt₁.le)).add
      (((hR_cd₁.mono (ball_subset_ball hr₂_lt₁.le)).mul hP2_inv_cd).mul
        (hR_cd₁.mono (ball_subset_ball hr₂_lt₁.le)).transpose)
  have hP1_symm : ∀ z ∈ ball 0 r₂, (P1 z)ᵀ = P1 z := fun z hz => by
    have hz₁ := ball_subset_ball hr₂_lt₁.le hz
    simp only [P1, Matrix.transpose_sub, Matrix.transpose_mul, hEp_t, hEn_t,
      N.hg_symm _ (hxOf_maps₁ hz₁), N.hh_symm _ (hyOf_maps₁ hz₁), Matrix.mul_assoc]
  have hP2_symm : ∀ z ∈ ball 0 r₂, (P2 z)ᵀ = P2 z := fun z hz => by
    have hz₁ := ball_subset_ball hr₂_lt₁.le hz
    simp only [P2, Matrix.transpose_sub, Matrix.transpose_mul, hEp_t, hEn_t,
      N.hg_symm _ (hxOf_maps₁ hz₁), N.hh_symm _ (hyOf_maps₁ hz₁), Matrix.mul_assoc]
  have hP2_inv_symm : ∀ z ∈ ball 0 r₂, ((P2 z)⁻¹)ᵀ = (P2 z)⁻¹ := fun z hz => by
    rw [Matrix.transpose_nonsing_inv, hP2_symm z hz]
  have hQ1_symm : ∀ z ∈ ball 0 r₂, (Q1 z)ᵀ = Q1 z := fun z hz => by
    dsimp only [Q1]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP1_symm z hz, hP2_inv_symm z hz, Matrix.mul_assoc]
  have hsquare : ∀ z ∈ ball 0 r₂, (M z)ᵀ * P2 z * M z = Q1 z := by
    intro z hz
    have hz₁ : z ∈ ball 0 r₁ := ball_subset_ball hr₂_lt₁.le hz
    let x := Φ_inv z
    have hx_dom : x ∈ ball 0 N.R_dom := hΦ_inv_maps₁ hz₁
    have hx_eq : xOf z (H z) = x := hxOf_H z hz₁
    have hy_eq : yOf z (H z) = N.f x := hyOf_H z hz₁
    have hH_diff : DifferentiableAt ℝ H z :=
      (hH_cd₂.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hΦinv_diff : DifferentiableAt ℝ Φ_inv z :=
      (hΦ_inv_cd₁.differentiableOn one_ne_zero z hz₁).differentiableAt (isOpen_ball.mem_nhds hz₁)
    have hf_diff : DifferentiableAt ℝ N.f x :=
      (N.hf_cd.differentiableOn one_ne_zero x hx_dom).differentiableAt (isOpen_ball.mem_nhds hx_dom)
    have hdx : jacMat Φ_inv z = E_pos * jacMat H z + E_neg := by
      have hev : (fun w => xOf w (H w)) =ᶠ[𝓝 z] Φ_inv := by
        filter_upwards [isOpen_ball.mem_nhds hz₁] with w hw; exact hxOf_H w hw
      have hfd1 : HasFDerivAt (fun w => xOf w (H w))
          ((matCLM E_pos).comp (fderiv ℝ H z) + matCLM E_neg) z :=
        ((matCLM E_pos).hasFDerivAt.comp z hH_diff.hasFDerivAt).fun_add (matCLM E_neg).hasFDerivAt
      have hfd2 : HasFDerivAt Φ_inv ((matCLM E_pos).comp (fderiv ℝ H z) + matCLM E_neg) z :=
        hfd1.congr_of_eventuallyEq hev.symm
      ext i j
      rw [jacMat_eq_of_hasFDerivAt hfd2 i j, fderiv_eq_matCLM_jacMat hH_diff, ← matCLM_mul]
      simp [Matrix.add_apply]
    have hdy : jacMat N.f x * jacMat Φ_inv z = E_pos + E_neg * jacMat H z := by
      have hev : (fun w => yOf w (H w)) =ᶠ[𝓝 z] (N.f ∘ Φ_inv) := by
        filter_upwards [isOpen_ball.mem_nhds hz₁] with w hw; exact hyOf_H w hw
      have hfd1 : HasFDerivAt (fun w => yOf w (H w))
          (matCLM E_pos + (matCLM E_neg).comp (fderiv ℝ H z)) z :=
        (matCLM E_pos).hasFDerivAt.fun_add ((matCLM E_neg).hasFDerivAt.comp z hH_diff.hasFDerivAt)
      have hfd2 : HasFDerivAt (N.f ∘ Φ_inv)
          (matCLM E_pos + (matCLM E_neg).comp (fderiv ℝ H z)) z :=
        hfd1.congr_of_eventuallyEq hev.symm
      rw [← jacMat_comp hf_diff hΦinv_diff]
      ext i j
      rw [jacMat_eq_of_hasFDerivAt hfd2 i j, fderiv_eq_matCLM_jacMat hH_diff, ← matCLM_mul]
      simp [Matrix.add_apply]
    have hisom_z : (jacMat N.f x * jacMat Φ_inv z)ᵀ * N.h (N.f x) * (jacMat N.f x * jacMat Φ_inv z) =
        (jacMat Φ_inv z)ᵀ * N.g x * jacMat Φ_inv z := by
      calc (jacMat N.f x * jacMat Φ_inv z)ᵀ * N.h (N.f x) * (jacMat N.f x * jacMat Φ_inv z)
          = (jacMat Φ_inv z)ᵀ * ((jacMat N.f x)ᵀ * N.h (N.f x) * jacMat N.f x) * jacMat Φ_inv z := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (jacMat Φ_inv z)ᵀ * N.g x * jacMat Φ_inv z := by rw [N.hisom x hx_dom]
    rw [hdy, hdx] at hisom_z
    let J := jacMat H z
    let G := N.g x
    let Hmat := N.h (N.f x)
    have hP1_eq : P1 z = E_pos * Hmat * E_pos - E_neg * G * E_neg := by
      simp only [P1, hx_eq, hy_eq, G, Hmat]
    have hP2_eq : P2 z = E_pos * G * E_pos - E_neg * Hmat * E_neg := by
      simp only [P2, hx_eq, hy_eq, G, Hmat]
    have hR_eq : R z = E_pos * Hmat * E_neg - E_neg * G * E_pos := by
      simp only [R, hx_eq, hy_eq, G, Hmat]
    have hRt_eq : (R z)ᵀ = E_neg * Hmat * E_pos - E_pos * G * E_neg := by
      rw [hR_eq, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, hEp_t, hEn_t,
        N.hg_symm x hx_dom, N.hh_symm (N.f x) (N.hf_maps hx_dom), Matrix.mul_assoc, Matrix.mul_assoc]
    have hJ_quad : Jᵀ * P2 z * J - R z * J - Jᵀ * (R z)ᵀ = P1 z := by
      change (E_pos + E_neg * J)ᵀ * Hmat * (E_pos + E_neg * J) =
          (E_pos * J + E_neg)ᵀ * G * (E_pos * J + E_neg) at hisom_z
      simp only [Matrix.transpose_add, Matrix.transpose_mul, hEp_t, hEn_t, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_assoc] at hisom_z
      rw [hP1_eq, hP2_eq, hRt_eq, hR_eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      have hdiff0 : (E_pos * Hmat * E_pos + E_pos * Hmat * (E_neg * J) +
          (Jᵀ * (E_neg * Hmat * E_pos) + Jᵀ * (E_neg * Hmat * (E_neg * J)))) -
          (Jᵀ * (E_pos * G * (E_pos * J)) + Jᵀ * (E_pos * G * E_neg) +
          (E_neg * G * (E_pos * J) + E_neg * G * E_neg)) = 0 := by
        have h1 := sub_eq_zero.mpr hisom_z
        simp only [Matrix.mul_assoc] at h1 ⊢
        rw [← h1]; abel
      have hgoal0 : (Jᵀ * (E_pos * G * (E_pos * J)) - Jᵀ * (E_neg * Hmat * (E_neg * J)) -
          (E_pos * Hmat * (E_neg * J) - E_neg * G * (E_pos * J)) -
          (Jᵀ * (E_neg * Hmat * E_pos) - Jᵀ * (E_pos * G * E_neg))) -
          (E_pos * Hmat * E_pos - E_neg * G * E_neg) = 0 := by
        have hneg0 : -((E_pos * Hmat * E_pos + E_pos * Hmat * (E_neg * J) +
            (Jᵀ * (E_neg * Hmat * E_pos) + Jᵀ * (E_neg * Hmat * (E_neg * J)))) -
            (Jᵀ * (E_pos * G * (E_pos * J)) + Jᵀ * (E_pos * G * E_neg) +
            (E_neg * G * (E_pos * J) + E_neg * G * E_neg))) = 0 := by rw [hdiff0, neg_zero]
        rw [← hneg0]; abel
      simpa only [Matrix.mul_assoc] using sub_eq_zero.mp hgoal0
    have hP2_inv_mul : P2 z * (P2 z)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (P2 z) (isUnit_iff_ne_zero.mpr (hP2_det_ne z hz))
    have hSt_P2 : (S z)ᵀ * P2 z = R z := by
      simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, hP2_inv_symm z hz,
        Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul (P2 z) (isUnit_iff_ne_zero.mpr (hP2_det_ne z hz)), Matrix.mul_one]
    have hP2_S : P2 z * S z = (R z)ᵀ := by
      simp only [S, ← Matrix.mul_assoc, hP2_inv_mul, Matrix.one_mul]
    calc (M z)ᵀ * P2 z * M z
        = (J - S z)ᵀ * P2 z * (J - S z) := rfl
      _ = Jᵀ * P2 z * J - Jᵀ * (P2 z * S z) - ((S z)ᵀ * P2 z) * J + ((S z)ᵀ * P2 z) * S z := by
          simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = (Jᵀ * P2 z * J - R z * J - Jᵀ * (R z)ᵀ) + R z * (P2 z)⁻¹ * (R z)ᵀ := by
          rw [hP2_S, hSt_P2]; simp only [S, Matrix.mul_assoc]; abel
      _ = Q1 z := by rw [hJ_quad]
  have hM_cont : ContinuousMatOn M (ball 0 r₂) := fun i j =>
    (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp hH_cd₂ i) j).sub
      (hS_cd.continuousMatOn i j)
  have hM_0 : M 0 = 1 := by simp [M, hH_jac0, S, hR_0]
  have hQ1_0 : Q1 0 = 1 := by simp [Q1, hP1_0, hR_0]
  obtain ⟨r_M, ⟨hr_M_pos, hr_M_lt⟩, hr_M_bd⟩ := exists_ball_posDef_of_eq_one hr₂ hM_cont hM_0
  obtain ⟨r_Q, ⟨hr_Q_pos, hr_Q_lt⟩, hr_Q_bd⟩ :=
    exists_ball_posDef_of_eq_one hr₂ hQ1_cd.continuousMatOn hQ1_0
  let r₃ : ℝ := min r_M r_Q
  have hr₃_pos : 0 < r₃ := lt_min hr_M_pos hr_Q_pos
  have hr₃_lt₂ : r₃ < r₂ := lt_of_le_of_lt (min_le_left _ _) hr_M_lt
  have hQ1_det_pos : ∀ z ∈ ball 0 r₃, (1 / 2 : ℝ) ≤ (Q1 z).det := fun z hz =>
    (hr_Q_bd z (ball_subset_ball (min_le_right _ _) hz)).1
  have hM_det_pos : ∀ z ∈ ball 0 r₃, (1 / 2 : ℝ) ≤ (M z).det := fun z hz =>
    (hr_M_bd z (ball_subset_ball (min_le_left _ _) hz)).1
  let μ : Coord n → ℝ := fun z => Real.sqrt ((Q1 z).det / (P2 z).det)
  have hμ_cd : ContDiffOn ℝ 1 μ (ball 0 r₃) := by
    have hratio : ContDiffOn ℝ 1 (fun z => (Q1 z).det / (P2 z).det) (ball 0 r₃) :=
      (hQ1_cd.mono (ball_subset_ball hr₃_lt₂.le)).det.div
        (hP2_cd₁.mono (ball_subset_ball (hr₃_lt₂.le.trans hr₂_lt₁.le))).det
        (fun z hz => hP2_det_ne z (ball_subset_ball hr₃_lt₂.le hz))
    refine fun z hz =>
      (ContDiffAt.sqrt (hratio.contDiffAt (isOpen_ball.mem_nhds hz)) ?_).contDiffWithinAt
    have hq : 0 < (Q1 z).det := by linarith [hQ1_det_pos z hz]
    have hp : 0 < (P2 z).det := by linarith [hP2_det_pos z (ball_subset_ball hr₃_lt₂.le hz)]
    exact (div_pos hq hp).ne'
  have hQ1_inv_cd : ContDiffMatOn 1 (fun z => (Q1 z)⁻¹) (ball 0 r₃) :=
    (hQ1_cd.mono (ball_subset_ball hr₃_lt₂.le)).inv fun z hz => by linarith [hQ1_det_pos z hz]
  let a_mat : Coord n → Mat n := fun z => μ z • (Q1 z)⁻¹
  have ha_mat_cd : ContDiffMatOn 1 a_mat (ball 0 r₃) := ContDiffMatOn.smul hμ_cd hQ1_inv_cd
  have ha_mat_0 : a_mat 0 = 1 := by simp [a_mat, μ, hQ1_0, hP2_0]
  obtain ⟨r, ⟨hr_pos, hr_lt₃⟩, hr_a_bd⟩ :=
    exists_ball_posDef_of_eq_one hr₃_pos ha_mat_cd.continuousMatOn ha_mat_0
  have hr_lt₂ : r < r₂ := lt_trans hr_lt₃ hr₃_lt₂
  have hr_le₁ : r ≤ r₁ := hr_lt₂.le.trans hr₂_lt₁.le
  have hadj_eq : ∀ z ∈ ball 0 r, (M z).adjugateᵀ = μ z • (P2 z * M z * (Q1 z)⁻¹) := by
    intro z hz
    have hz₂ : z ∈ ball 0 r₂ := ball_subset_ball hr_lt₂.le hz
    have hz₃ : z ∈ ball 0 r₃ := ball_subset_ball hr_lt₃.le hz
    have hM_det_eq : (M z).det = μ z := by
      have hsq := congrArg Matrix.det (hsquare z hz₂)
      simp only [Matrix.det_mul, Matrix.det_transpose] at hsq
      have hp : (P2 z).det ≠ 0 := hP2_det_ne z hz₂
      have hdet_sq : (M z).det ^ 2 = (Q1 z).det / (P2 z).det := by field_simp [hp]; nlinarith
      rw [← Real.sqrt_sq (show 0 ≤ (M z).det by linarith [hM_det_pos z hz₃]), hdet_sq]
    have hQ1_mul : Q1 z * (Q1 z)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (Q1 z) (isUnit_iff_ne_zero.mpr (by linarith [hQ1_det_pos z hz₃]))
    have h1 : (M z)ᵀ * (P2 z * M z * (Q1 z)⁻¹) = 1 := by
      calc (M z)ᵀ * (P2 z * M z * (Q1 z)⁻¹)
          = ((M z)ᵀ * P2 z * M z) * (Q1 z)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Q1 z * (Q1 z)⁻¹ := by rw [hsquare z hz₂]
        _ = 1 := hQ1_mul
    have h2 : (M z).adjugateᵀ * (M z)ᵀ = (M z).det • (1 : Mat n) := by
      rw [← Matrix.transpose_mul, Matrix.mul_adjugate, Matrix.transpose_smul, Matrix.transpose_one]
    calc (M z).adjugateᵀ
        = (M z).adjugateᵀ * ((M z)ᵀ * (P2 z * M z * (Q1 z)⁻¹)) := by rw [h1, Matrix.mul_one]
      _ = ((M z).adjugateᵀ * (M z)ᵀ) * (P2 z * M z * (Q1 z)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (M z).det • (P2 z * M z * (Q1 z)⁻¹) := by rw [h2, Matrix.smul_mul, Matrix.one_mul]
      _ = μ z • (P2 z * M z * (Q1 z)⁻¹) := by rw [hM_det_eq]
  let F_cof : Fin n → Coord n → ℝ := fun α z =>
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
      ∑ γ ∈ Finset.univ.erase α,
        partialDeriv (σ α) (fun y => S y γ (σ γ)) z *
          ∏ β ∈ (Finset.univ.erase α).erase γ, M z β (σ β)
  have hF_cof_cont : ∀ α : Fin n, ContinuousOn (F_cof α) (ball 0 r) := fun α =>
    continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul <|
      continuousOn_finsetSum _ fun γ _ =>
        ((partialDeriv_continuousOn isOpen_ball (hS_cd γ (σ γ)) (σ α)).mono
          (ball_subset_ball hr_lt₂.le)).mul
          (continuousOn_finsetProd _ fun β _ => (hM_cont β (σ β)).mono (ball_subset_ball hr_lt₂.le))
  have hweak_C1 : ∀ (α : Fin n) (φ : Coord n → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 r →
      ∫ z : Coord n, (∑ i : Fin n, (M z).adjugate i α * partialDeriv i φ z) =
        ∫ z : Coord n, F_cof α z * φ z := fun α φ hφ hsupp hsub =>
    weak_div_upgrade_C1
      (fun i => (hM_cont.adjugate i α).mono (ball_subset_ball hr_lt₂.le))
      (hF_cof_cont α)
      (fun ψ hψ hψ_supp hψ_sub =>
        weak_cofactor_smooth_test hr_pos hr_lt₂ hH_cd₂ hS_cd hψ hψ_supp hψ_sub α)
      hφ hsupp hsub
  obtain ⟨Ψ, hΨ_cont, hweak_pde⟩ := decouple_weak_cofactor
    (hH_cd₂.mono (ball_subset_ball hr_lt₂.le))
    (hP2_inv_cd.mono (ball_subset_ball hr_lt₂.le))
    (fun z hz => hP2_det_ne z (ball_subset_ball hr_lt₂.le hz))
    (hS_cd.mono (ball_subset_ball hr_lt₂.le))
    (fun z hz => hQ1_symm z (ball_subset_ball hr_lt₂.le hz))
    (hQ1_inv_cd.mono (ball_subset_ball hr_lt₃.le))
    (hμ_cd.mono (ball_subset_ball hr_lt₃.le))
    hF_cof_cont hadj_eq hweak_C1
  exact ⟨{
    r := r
    hr := hr_pos
    E_pos := E_pos
    E_neg := E_neg
    hE_pos_def := rfl
    hE_neg_def := rfl
    Φ := Φ
    Φ_inv := Φ_inv
    H := H
    hΦ_def := fun _ => rfl
    hΦ_inv_cd := hΦ_inv_cd₁.mono (ball_subset_ball hr_le₁)
    hΦ_inv_maps := fun z hz => hΦ_inv_maps₁ (ball_subset_ball hr_le₁ hz)
    hΦ_inv_zero := hΦ_inv_zero
    hΦ_right_inv := fun z hz => hΦ_right₁ z (ball_subset_ball hr_le₁ hz)
    hH_def := fun _ => rfl
    hH_cd := hH_cd₂.mono (ball_subset_ball hr_lt₂.le)
    hH_zero := hH_zero
    hH_jac0 := hH_jac0
    a := fun i j z => a_mat z i j
    Ψ := Ψ
    ha_cd := fun i j => (ha_mat_cd i j).mono (ball_subset_ball hr_lt₃.le)
    ha_symm := fun i j z hz => by
      have hsym : ((Q1 z)⁻¹)ᵀ = (Q1 z)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hQ1_symm z (ball_subset_ball hr_lt₂.le hz)]
      have h := congrFun (congrFun hsym j) i
      simp only [a_mat, Matrix.smul_apply, smul_eq_mul]
      rw [← h, Matrix.transpose_apply]
    ha_ellip := fun z hz ξ => (hr_a_bd z hz).2 ξ
    hΨ_cont := hΨ_cont
    hweak := fun γ ψ hψ hsupp hsub => by
      simpa only [a_mat, Matrix.smul_apply, smul_eq_mul] using hweak_pde γ ψ hψ hsupp hsub
  }⟩
end PartialGraphSwapAssembly
end Mod2

section Mod3a
open Filter Topology Set Metric MeasureTheory ContinuousLinearMap Matrix
open scoped ContDiff Topology Matrix ENNReal RealInnerProductSpace
section Helpers
variable {n : ℕ}
lemma norm_matCLM_le (A : Mat n) :
    ‖matCLM A‖ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) fun v => ?_
  have h1 : matCLM A v = ∑ i : Fin n, (∑ j : Fin n, A i j * v j) • eVec i := by
    ext k; simp [matCLM_apply, eVec_apply]
  rw [h1]
  calc ‖∑ i : Fin n, (∑ j : Fin n, A i j * v j) • eVec i‖
      ≤ ∑ i : Fin n, ‖(∑ j : Fin n, A i j * v j) • eVec i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |∑ j : Fin n, A i j * v j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_coord_le_norm v j) (abs_nonneg _)
    _ = (∑ i : Fin n, ∑ j : Fin n, |A i j|) * ‖v‖ := by
        simp_rw [← Finset.sum_mul]
lemma det_matCLM (A : Mat n) : (matCLM A).toLinearMap.det = A.det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hb : b j = eVec j := by
    ext k
    simp [b, eVec_apply, EuclideanSpace.basisFun_apply, eq_comm]
  have hr : ∀ v : Coord n, b.repr v i = v i := fun v => by simp [b]
  rw [hr, ContinuousLinearMap.coe_coe, hb, matCLM_eVec]
lemma continuousAt_comp_add_right {f : Coord n → ℝ} {x h : Coord n}
    (hf : ContinuousAt f (x + h)) : ContinuousAt (fun y => f (y + h)) x :=
  ContinuousAt.comp (f := fun y : Coord n => y + h) (g := f) hf
    (continuousAt_id.add continuousAt_const)
lemma differentiableAt_comp_add_right {f : Coord n → ℝ} {x h : Coord n}
    (hf : DifferentiableAt ℝ f (x + h)) : DifferentiableAt ℝ (fun y => f (y + h)) x :=
  hf.comp x (differentiableAt_id.add_const h)
lemma differentiableAt_diffQuot {u : Coord n → ℝ} {x : Coord n} (k : Fin n) (t : ℝ)
    (hu1 : DifferentiableAt ℝ u (x + t • eVec k)) (hu2 : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (diffQuot k t u) x := by
  have heq : diffQuot k t u = fun y => t⁻¹ * (u (y + t • eVec k) - u y) := by
    ext y; simp [diffQuot, div_eq_inv_mul]
  rw [heq]
  exact ((differentiableAt_comp_add_right hu1).sub hu2).const_mul t⁻¹
private lemma young_abs_mul_le (n : ℕ) (α β : ℝ) :
    |α * β| ≤ (1 / (8 * ((n : ℝ) + 1))) * α ^ 2 + 8 * ((n : ℝ) + 1) * β ^ 2 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : 16 * ((n : ℝ) + 1) * |α * β| ≤ α ^ 2 + 64 * ((n : ℝ) + 1) ^ 2 * β ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|α| - 8 * ((n : ℝ) + 1) * |β|), sq_abs α, sq_abs β]
  have hdiv_le : |α * β| ≤ (α ^ 2 + 64 * ((n : ℝ) + 1) ^ 2 * β ^ 2) / (16 * ((n : ℝ) + 1)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hrw : (α ^ 2 + 64 * ((n : ℝ) + 1) ^ 2 * β ^ 2) / (16 * ((n : ℝ) + 1)) =
      (1 / (16 * ((n : ℝ) + 1))) * α ^ 2 + 4 * ((n : ℝ) + 1) * β ^ 2 := by
    field_simp [hn1.ne']; ring
  rw [hrw] at hdiv_le
  have h16 : (1 / (16 * ((n : ℝ) + 1))) * α ^ 2 ≤ (1 / (8 * ((n : ℝ) + 1))) * α ^ 2 :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith))
      (sq_nonneg α)
  nlinarith [sq_nonneg β]
lemma partialDeriv_comp_add_right {u : Coord n → ℝ} {x h : Coord n}
    (hu : DifferentiableAt ℝ u (x + h)) (i : Fin n) :
    partialDeriv i (fun y => u (y + h)) x = partialDeriv i u (x + h) := by
  have htr : HasFDerivAt (fun y : Coord n => y + h) (ContinuousLinearMap.id ℝ (Coord n)) x :=
    (hasFDerivAt_id x).add_const h
  have hcomp := hu.hasFDerivAt.comp x htr
  change partialDeriv i (u ∘ fun y : Coord n => y + h) x = _
  rw [partialDeriv_eq_of_hasFDerivAt hcomp i]
  rfl
lemma partialDeriv_diffQuot {u : Coord n → ℝ} {x : Coord n} (k i : Fin n) (t : ℝ)
    (hu1 : DifferentiableAt ℝ u (x + t • eVec k)) (hu2 : DifferentiableAt ℝ u x) :
    partialDeriv i (diffQuot k t u) x = diffQuot k t (partialDeriv i u) x := by
  have hshift : DifferentiableAt ℝ (fun y => u (y + t • eVec k)) x :=
    differentiableAt_comp_add_right hu1
  have hsub : DifferentiableAt ℝ (fun y => u (y + t • eVec k) - u y) x := hshift.sub hu2
  have heq : diffQuot k t u = fun y => t⁻¹ * (u (y + t • eVec k) - u y) := by
    ext y; simp [diffQuot, div_eq_inv_mul]
  rw [heq, partialDeriv_const_mul t⁻¹ hsub i, partialDeriv_sub hshift hu2 i,
    partialDeriv_comp_add_right hu1 i]
  simp [diffQuot, div_eq_inv_mul]
lemma diffQuot_mul (k : Fin n) (t : ℝ) (u v : Coord n → ℝ) (x : Coord n) :
    diffQuot k t (fun y => u y * v y) x =
      u (x + t • eVec k) * diffQuot k t v x + diffQuot k t u x * v x := by
  simp only [diffQuot]; ring
lemma abs_diffQuot_le_of_partialDeriv_le {u : Coord n → ℝ} {s : Set (Coord n)}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) {x : Coord n} {k : Fin n} {t M : ℝ}
    (ht : t ≠ 0)
    (hseg : ∀ τ ∈ uIcc (0 : ℝ) t, x + τ • eVec k ∈ s)
    (hbd : ∀ τ ∈ uIcc (0 : ℝ) t, |partialDeriv k u (x + τ • eVec k)| ≤ M) :
    |diffQuot k t u x| ≤ M := by
  have hsub := sub_eq_integral_partialDeriv hs hu hseg
  rw [diffQuot, abs_div, ← Real.norm_eq_abs, hsub, div_le_iff₀ (abs_pos.mpr ht)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun τ =>
    partialDeriv k u (x + τ • eVec k)) (a := (0 : ℝ)) (b := t) (C := M)
    fun τ hτ => by simpa [Real.norm_eq_abs] using hbd τ (Set.uIoc_subset_uIcc hτ)
  simpa [sub_zero] using hint
lemma setIntegral_diffQuot_sq_le_of_contDiffOn {u : Coord n → ℝ} {r R t : ℝ}
    (_hr : 0 < r) (ht : t ≠ 0) (hrR : r + |t| < R)
    (hu : ContDiffOn ℝ 1 u (ball 0 R)) (k : Fin n) :
    ∫ x in ball (0 : Coord n) r, (diffQuot k t u x) ^ 2 ≤
      ∫ x in ball (0 : Coord n) (r + |t|), (partialDeriv k u x) ^ 2 := by
  have hseg_in : ∀ x ∈ ball (0 : Coord n) r, ∀ τ ∈ uIcc (0 : ℝ) t,
      x + τ • eVec k ∈ ball (0 : Coord n) (r + |t|) := by
    intro x hx τ hτ
    rw [mem_ball, dist_zero_right] at hx ⊢
    have hτ_le : |τ| ≤ |t| := by
      rcases le_total 0 t with h0 | h0
      · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
      · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1]
    calc ‖x + τ • eVec k‖ ≤ ‖x‖ + ‖τ • eVec k‖ := norm_add_le _ _
      _ = ‖x‖ + |τ| := by rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
      _ < r + |t| := by linarith
  have hrep : ∀ x ∈ ball (0 : Coord n) r, diffQuot k t u x =
      ∫ s in Ioc (0 : ℝ) 1, partialDeriv k u (x + (s * t) • eVec k) := by
    intro x hx
    have hsub := sub_eq_integral_partialDeriv isOpen_ball hu (x := x) (i := k) (t := t)
      fun τ hτ => ball_subset_ball hrR.le (hseg_in x hx τ hτ)
    rw [diffQuot, hsub]
    have hchg := intervalIntegral.integral_comp_mul_right
      (fun τ : ℝ => partialDeriv k u (x + τ • eVec k)) (a := (0 : ℝ)) (b := 1) ht
    simp only [zero_mul, one_mul, smul_eq_mul] at hchg
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), hchg, div_eq_inv_mul]
  have hpd_cont : ContinuousOn (partialDeriv k u) (closedBall 0 (r + |t|)) :=
    (partialDeriv_continuousOn isOpen_ball hu k).mono (closedBall_subset_ball hrR)
  have hpt_le : ∀ x ∈ ball (0 : Coord n) r, (diffQuot k t u x) ^ 2 ≤
      ∫ s in Ioc (0 : ℝ) 1, (partialDeriv k u (x + (s * t) • eVec k)) ^ 2 := by
    intro x hx
    rw [hrep x hx]
    refine sq_integral_Ioc_le_integral_sq ?_
    refine hpd_cont.comp (by fun_prop) fun s hs => ?_
    exact ball_subset_closedBall (hseg_in x hx (s * t) (by
      rcases le_total 0 t with h0 | h0
      · rw [uIcc_of_le h0]; exact ⟨mul_nonneg hs.1 h0, mul_le_of_le_one_left h0 hs.2⟩
      · rw [uIcc_of_ge h0]
        exact ⟨by nlinarith [hs.1, hs.2, h0], mul_nonpos_of_nonneg_of_nonpos hs.1 h0⟩))
  let F : Coord n × ℝ → ℝ := fun p => (partialDeriv k u (p.1 + (p.2 * t) • eVec k)) ^ 2
  have hF_cont : ContinuousOn F (closedBall (0 : Coord n) r ×ˢ Icc (0 : ℝ) 1) := by
    refine (hpd_cont.pow 2).comp (by fun_prop) fun ⟨x, s⟩ ⟨hx, hs⟩ => ?_
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    calc ‖x + (s * t) • eVec k‖ ≤ ‖x‖ + ‖(s * t) • eVec k‖ := norm_add_le _ _
      _ = ‖x‖ + s * |t| := by
          rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one, abs_mul, abs_of_nonneg hs.1]
      _ ≤ r + |t| := by nlinarith [hs.2, abs_nonneg t]
  have hF_int : Integrable F
      ((volume.restrict (ball (0 : Coord n) r)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hF_cont.integrableOn_compact
      ((isCompact_closedBall (0 : Coord n) r).prod isCompact_Icc)).mono_set
      (Set.prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have hlhs_int : IntegrableOn (fun x => (diffQuot k t u x) ^ 2) (ball (0 : Coord n) r) volume := by
    have hc : ContinuousOn (fun x => (diffQuot k t u x) ^ 2) (closedBall (0 : Coord n) r) := by
      have h1 : ContinuousOn (fun x => u (x + t • eVec k)) (closedBall (0 : Coord n) r) := by
        refine hu.continuousOn.comp (by fun_prop) fun x hx => ?_
        rw [mem_closedBall, dist_zero_right] at hx
        rw [mem_ball, dist_zero_right]
        calc ‖x + t • eVec k‖ ≤ ‖x‖ + ‖t • eVec k‖ := norm_add_le _ _
          _ = ‖x‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
          _ < R := by linarith
      have h2 : ContinuousOn u (closedBall (0 : Coord n) r) :=
        hu.continuousOn.mono (closedBall_subset_ball (by linarith [abs_nonneg t]))
      exact ((h1.sub h2).div_const t).pow 2
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  calc ∫ x in ball (0 : Coord n) r, (diffQuot k t u x) ^ 2
      ≤ ∫ x in ball (0 : Coord n) r, ∫ s in Ioc (0 : ℝ) 1,
          (partialDeriv k u (x + (s * t) • eVec k)) ^ 2 :=
        setIntegral_mono_on hlhs_int hF_int.integral_prod_left measurableSet_ball hpt_le
    _ = ∫ s in Ioc (0 : ℝ) 1, ∫ x in ball (0 : Coord n) r,
          (partialDeriv k u (x + (s * t) • eVec k)) ^ 2 :=
        integral_integral_swap hF_int
    _ ≤ ∫ _s in Ioc (0 : ℝ) 1, ∫ x in ball (0 : Coord n) (r + |t|), (partialDeriv k u x) ^ 2 := by
        refine setIntegral_mono_on hF_int.integral_prod_right (integrableOn_const (by simp))
          measurableSet_Ioc fun s hs => ?_
        have htr_sub : (fun x : Coord n => x + (s * t) • eVec k) '' ball 0 r ⊆
            ball 0 (r + |t|) := by
          rintro _ ⟨x, hx, rfl⟩
          exact hseg_in x hx (s * t) (by
            rcases le_total 0 t with h0 | h0
            · rw [uIcc_of_le h0]; exact ⟨mul_nonneg hs.1.le h0, mul_le_of_le_one_left h0 hs.2⟩
            · rw [uIcc_of_ge h0]
              exact ⟨by nlinarith [hs.1, hs.2, h0], mul_nonpos_of_nonneg_of_nonpos hs.1.le h0⟩)
        have hchg : ∫ x in ball (0 : Coord n) r, (partialDeriv k u (x + (s * t) • eVec k)) ^ 2 =
            ∫ y in (fun x : Coord n => x + (s * t) • eVec k) '' ball 0 r,
              (partialDeriv k u y) ^ 2 := by
          have hmp := measurePreserving_add_right (volume : Measure (Coord n)) ((s * t) • eVec k)
          have hemb := (Homeomorph.addRight ((s * t) • eVec k)).measurableEmbedding
          exact (hmp.setIntegral_image_emb hemb (fun y => (partialDeriv k u y) ^ 2) (ball 0 r)).symm
        rw [hchg]
        exact setIntegral_mono_set
          ((hpd_cont.pow 2).integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
            ball_subset_closedBall)
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun _ h => htr_sub h)
    _ = ∫ x in ball (0 : Coord n) (r + |t|), (partialDeriv k u x) ^ 2 := by
        rw [setIntegral_const, Measure.real_def]
        simp [Real.volume_Ioc]
end Helpers
section NirenbergW22
variable {n : ℕ}
private lemma nirenberg_lhs_pointwise {N : NormalizedLocalIsometry n} (D : PartialGraphSwapData N)
    (γ k : Fin n) {χ v : Coord n → ℝ} {Ma Mda Mdu Mχ t : ℝ}
    (hMa_nn : 0 ≤ Ma) (hMda_nn : 0 ≤ Mda) (hMdu_nn : 0 ≤ Mdu) (hMχ_nn : 0 ≤ Mχ)
    (hMa : ∀ i j : Fin n, ∀ z ∈ closedBall (0 : Coord n) (3 * (D.r / 4)), |D.a i j z| ≤ Ma)
    (hMda : ∀ i j : Fin n, ∀ z ∈ closedBall (0 : Coord n) (3 * (D.r / 4)),
      |partialDeriv k (D.a i j) z| ≤ Mda)
    (hMdu : ∀ j : Fin n, ∀ z ∈ closedBall (0 : Coord n) (3 * (D.r / 4)),
      |partialDeriv j (fun y => D.H y γ) z| ≤ Mdu)
    (hMχ : ∀ i : Fin n, ∀ z : Coord n, |partialDeriv i χ z| ≤ Mχ)
    (hχ_tsupp : tsupport χ = closedBall (0 : Coord n) (2 * (D.r / 4)))
    (hχ_nonneg : ∀ z, 0 ≤ χ z) (hχ_le1 : ∀ z, χ z ≤ 1)
    (ht : t ≠ 0) (ht_lt : |t| < (D.r / 4) / 4)
    (hpd_v_supp : ∀ i, tsupport (partialDeriv i v) ⊆ closedBall (0 : Coord n) (2 * (D.r / 4)))
    (hpd_v_formula : ∀ i, ∀ z ∈ closedBall (0 : Coord n) (2 * (D.r / 4)),
      partialDeriv i v z =
        (χ z) ^ 2 * diffQuot k t (partialDeriv i (fun y => D.H y γ)) z +
          2 * χ z * partialDeriv i χ z * diffQuot k t (fun y => D.H y γ) z)
    (z : Coord n) :
    let r₀ : ℝ := D.r / 4
    let K₃ : Set (Coord n) := closedBall (0 : Coord n) (3 * r₀)
    let u : Coord n → ℝ := fun y => D.H y γ
    let E : Coord n → ℝ := fun y => (χ y) ^ 2 * ∑ i : Fin n, (diffQuot k t (partialDeriv i u) y) ^ 2
    let C_lhs : ℝ := (n : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) * (Mχ * Ma * Mdu) ^ 2 +
      8 * ((n : ℝ) + 1) * (Mda * Mdu) ^ 2 + 2 * Mχ * Mda * Mdu ^ 2)
    (1 / 4 : ℝ) * E z - K₃.indicator (fun _ => C_lhs) z ≤
      ∑ i : Fin n, ∑ j : Fin n,
        diffQuot k t (fun y => D.a i j y * partialDeriv j u y) z * partialDeriv i v z := by
  intro r₀ K₃ u E C_lhs
  have hr₀ : 0 < r₀ := div_pos D.hr (by norm_num)
  have hr₀_3 : 3 * r₀ < D.r := by dsimp only [r₀]; linarith [D.hr]
  have ht_lt' : |t| < r₀ / 4 := ht_lt
  have hK₃_sub : K₃ ⊆ ball 0 D.r := closedBall_subset_ball hr₀_3
  have hu_cd : ContDiffOn ℝ 1 u (ball 0 D.r) := ContDiffOn.coord_iff.mp D.hH_cd γ
  have hshift_in_K₃ : ∀ w ∈ closedBall (0 : Coord n) (5 * r₀ / 2),
      ∀ τ : ℝ, |τ| ≤ |t| → w + τ • eVec k ∈ K₃ := by
    intro w hw τ hτ
    rw [mem_closedBall, dist_zero_right] at hw ⊢
    calc ‖w + τ • eVec k‖ ≤ ‖w‖ + ‖τ • eVec k‖ := norm_add_le _ _
      _ = ‖w‖ + |τ| := by rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
      _ ≤ 3 * r₀ := by linarith
  by_cases hz : z ∈ closedBall (0 : Coord n) (2 * r₀)
  · have hz_K₃ : z ∈ K₃ := closedBall_subset_closedBall (by linarith) hz
    have hzt_K₃ : z + t • eVec k ∈ K₃ :=
      hshift_in_K₃ z (closedBall_subset_closedBall (by linarith) hz) t le_rfl
    have hseg_K₃ : ∀ τ ∈ uIcc (0 : ℝ) t, z + τ • eVec k ∈ K₃ := fun τ hτ =>
      hshift_in_K₃ z (closedBall_subset_closedBall (by linarith) hz) τ (by
        rcases le_total 0 t with h0 | h0
        · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
        · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1])
    have hdq_u : |diffQuot k t u z| ≤ Mdu :=
      abs_diffQuot_le_of_partialDeriv_le isOpen_ball hu_cd ht
        (fun τ hτ => hK₃_sub (hseg_K₃ τ hτ)) (fun τ hτ => hMdu k _ (hseg_K₃ τ hτ))
    have hdq_a : ∀ i j, |diffQuot k t (D.a i j) z| ≤ Mda := fun i j =>
      abs_diffQuot_le_of_partialDeriv_le isOpen_ball (D.ha_cd i j) ht
        (fun τ hτ => hK₃_sub (hseg_K₃ τ hτ)) (fun τ hτ => hMda i j _ (hseg_K₃ τ hτ))
    let ξ : Fin n → ℝ := fun i => diffQuot k t (partialDeriv i u) z
    have hcoerc : (1 / 2 : ℝ) * E z ≤ (χ z) ^ 2 *
        ∑ i : Fin n, ∑ j : Fin n, D.a i j (z + t • eVec k) * ξ j * ξ i := by
      have he := D.ha_ellip (z + t • eVec k) (hK₃_sub hzt_K₃) ξ
      have hsym_sum : ∑ i : Fin n, ∑ j : Fin n, D.a i j (z + t • eVec k) * ξ i * ξ j =
          ∑ i : Fin n, ∑ j : Fin n, D.a i j (z + t • eVec k) * ξ j * ξ i := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsym_sum] at he
      dsimp only [E]
      nlinarith only [he, sq_nonneg (χ z)]
    have hexpand : (∑ i : Fin n, ∑ j : Fin n,
        diffQuot k t (fun y => D.a i j y * partialDeriv j u y) z * partialDeriv i v z) =
        ((χ z) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, D.a i j (z + t • eVec k) * ξ j * ξ i) +
        (∑ i : Fin n, ∑ j : Fin n,
          (2 * χ z * partialDeriv i χ z * D.a i j (z + t • eVec k) * diffQuot k t u z * ξ j +
           (χ z) ^ 2 * diffQuot k t (D.a i j) z * partialDeriv j u z * ξ i +
           2 * χ z * partialDeriv i χ z * diffQuot k t (D.a i j) z * partialDeriv j u z *
             diffQuot k t u z)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [diffQuot_mul, hpd_v_formula i z hz]
      dsimp only [ξ]; ring
    have herr : ∀ i j : Fin n,
        -((1 / (8 * ((n : ℝ) + 1))) * (χ z) ^ 2 * (ξ j) ^ 2 +
          (1 / (8 * ((n : ℝ) + 1))) * (χ z) ^ 2 * (ξ i) ^ 2 +
          (32 * ((n : ℝ) + 1) * (Mχ * Ma * Mdu) ^ 2 +
            8 * ((n : ℝ) + 1) * (Mda * Mdu) ^ 2 + 2 * Mχ * Mda * Mdu ^ 2)) ≤
        2 * χ z * partialDeriv i χ z * D.a i j (z + t • eVec k) * diffQuot k t u z * ξ j +
        (χ z) ^ 2 * diffQuot k t (D.a i j) z * partialDeriv j u z * ξ i +
        2 * χ z * partialDeriv i χ z * diffQuot k t (D.a i j) z * partialDeriv j u z *
          diffQuot k t u z := by
      intro i j
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hA1 : |partialDeriv i χ z * D.a i j (z + t • eVec k) * diffQuot k t u z| ≤
          Mχ * Ma * Mdu := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hMχ i z) (hMa i j _ hzt_K₃) (abs_nonneg _) hMχ_nn)
          hdq_u (abs_nonneg _) (mul_nonneg hMχ_nn hMa_nn)
      have hB1 : |2 * χ z * partialDeriv i χ z * D.a i j (z + t • eVec k) *
          diffQuot k t u z * ξ j| ≤
          (1 / (8 * ((n : ℝ) + 1))) * (χ z) ^ 2 * (ξ j) ^ 2 +
            32 * ((n : ℝ) + 1) * (Mχ * Ma * Mdu) ^ 2 := by
        let α := χ z * ξ j
        let β := 2 * (partialDeriv i χ z * D.a i j (z + t • eVec k) * diffQuot k t u z)
        have hprod : 2 * χ z * partialDeriv i χ z * D.a i j (z + t • eVec k) *
            diffQuot k t u z * ξ j = α * β := by dsimp only [α, β]; ring
        rw [hprod]
        have hβ2 : β ^ 2 ≤ 4 * (Mχ * Ma * Mdu) ^ 2 := by
          have hβa : |β| ≤ 2 * (Mχ * Ma * Mdu) := by
            dsimp only [β]; rw [abs_mul, abs_of_pos two_pos]; linarith
          nlinarith only [hβa, sq_abs β, abs_nonneg β]
        have hyoung' := young_abs_mul_le n α β
        have hα2 : α ^ 2 = (χ z) ^ 2 * (ξ j) ^ 2 := by dsimp only [α]; ring
        rw [hα2] at hyoung'
        nlinarith only [hyoung', hβ2, hn1]
      have hB2 : |(χ z) ^ 2 * diffQuot k t (D.a i j) z * partialDeriv j u z * ξ i| ≤
          (1 / (8 * ((n : ℝ) + 1))) * (χ z) ^ 2 * (ξ i) ^ 2 +
            8 * ((n : ℝ) + 1) * (Mda * Mdu) ^ 2 := by
        let α := χ z * ξ i
        let β := χ z * (diffQuot k t (D.a i j) z * partialDeriv j u z)
        have hprod : (χ z) ^ 2 * diffQuot k t (D.a i j) z * partialDeriv j u z * ξ i =
            α * β := by dsimp only [α, β]; ring
        rw [hprod]
        have hβ_abs : |β| ≤ Mda * Mdu := by
          dsimp only [β]
          rw [abs_mul, abs_mul, abs_of_nonneg (hχ_nonneg z)]
          calc χ z * (|diffQuot k t (D.a i j) z| * |partialDeriv j u z|)
              ≤ 1 * (Mda * Mdu) := mul_le_mul (hχ_le1 z)
                (mul_le_mul (hdq_a i j) (hMdu j z hz_K₃) (abs_nonneg _) hMda_nn)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
            _ = Mda * Mdu := one_mul _
        have hβ2 : β ^ 2 ≤ (Mda * Mdu) ^ 2 := by nlinarith only [hβ_abs, sq_abs β, abs_nonneg β]
        have hyoung' := young_abs_mul_le n α β
        have hα2 : α ^ 2 = (χ z) ^ 2 * (ξ i) ^ 2 := by dsimp only [α]; ring
        rw [hα2] at hyoung'
        nlinarith only [hyoung', hβ2, hn1]
      have hB3 : |2 * χ z * partialDeriv i χ z * diffQuot k t (D.a i j) z *
          partialDeriv j u z * diffQuot k t u z| ≤ 2 * Mχ * Mda * Mdu ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_nonneg (hχ_nonneg z)]
        have h1 : 2 * χ z * |partialDeriv i χ z| ≤ 2 * Mχ := by
          have := mul_le_mul (hχ_le1 z) (hMχ i z) (abs_nonneg _) zero_le_one
          linarith
        have h2 : |diffQuot k t (D.a i j) z| * |partialDeriv j u z| ≤ Mda * Mdu :=
          mul_le_mul (hdq_a i j) (hMdu j z hz_K₃) (abs_nonneg _) hMda_nn
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h4 := mul_le_mul h3 hdq_u (abs_nonneg _) (by positivity)
        have h5 : (2 * Mχ) * (Mda * Mdu) * Mdu = 2 * Mχ * Mda * Mdu ^ 2 := by ring
        have h6 : 2 * χ z * |partialDeriv i χ z| *
            (|diffQuot k t (D.a i j) z| * |partialDeriv j u z|) * |diffQuot k t u z| =
            2 * χ z * |partialDeriv i χ z| * |diffQuot k t (D.a i j) z| *
            |partialDeriv j u z| * |diffQuot k t u z| := by ring
        linarith only [h4, h5, h6]
      have h_neg1 := (abs_le.mp hB1).1
      have h_neg2 := (abs_le.mp hB2).1
      have h_neg3 := (abs_le.mp hB3).1
      linarith
    have herr_sum :
        -((1 / 4 : ℝ) * E z + C_lhs) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          (2 * χ z * partialDeriv i χ z * D.a i j (z + t • eVec k) * diffQuot k t u z * ξ j +
           (χ z) ^ 2 * diffQuot k t (D.a i j) z * partialDeriv j u z * ξ i +
           2 * χ z * partialDeriv i χ z * diffQuot k t (D.a i j) z * partialDeriv j u z *
             diffQuot k t u z) := by
      have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        Finset.sum_le_sum (s := Finset.univ) fun j _ => herr i j
      have hsum_neg : (∑ i : Fin n, ∑ j : Fin n,
          -((1 / (8 * ((n : ℝ) + 1))) * (χ z) ^ 2 * (ξ j) ^ 2 +
            (1 / (8 * ((n : ℝ) + 1))) * (χ z) ^ 2 * (ξ i) ^ 2 +
            (32 * ((n : ℝ) + 1) * (Mχ * Ma * Mdu) ^ 2 +
              8 * ((n : ℝ) + 1) * (Mda * Mdu) ^ 2 + 2 * Mχ * Mda * Mdu ^ 2))) =
          -(((n : ℝ) / (4 * ((n : ℝ) + 1))) * E z + C_lhs) := by
        simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, C_lhs, E]
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn1]; ring
      rw [hsum_neg] at hs
      have hfrac : (n : ℝ) / (4 * ((n : ℝ) + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hE_nn : 0 ≤ E z := mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have := mul_le_mul_of_nonneg_right hfrac hE_nn
      linarith
    rw [hexpand, indicator_of_mem hz_K₃]
    linarith
  · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hχ_tsupp])
    have hpd0 : ∀ i, partialDeriv i v z = 0 := fun i =>
      image_eq_zero_of_notMem_tsupport fun hm => hz (hpd_v_supp i hm)
    have hC_nn : 0 ≤ K₃.indicator (fun _ => C_lhs) z := by
      by_cases hmem : z ∈ K₃
      · simp only [indicator_of_mem hmem, C_lhs]; positivity
      · simp [indicator_of_notMem hmem]
    simp only [E, hχ0, hpd0, mul_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    linarith
private lemma nirenberg_energy_for_t {N : NormalizedLocalIsometry n} (D : PartialGraphSwapData N)
    (γ k : Fin n) (χ_bump : ContDiffBump (0 : Coord n))
    (hrIn : χ_bump.rIn = D.r / 4) (hrOut : χ_bump.rOut = 2 * (D.r / 4))
    {Ma Mda Mdu Mχ MΨ : ℝ}
    (hMa_nn : 0 ≤ Ma) (hMda_nn : 0 ≤ Mda) (hMdu_nn : 0 ≤ Mdu) (hMχ_nn : 0 ≤ Mχ)
    (hMΨ_nn : 0 ≤ MΨ)
    (hMa : ∀ i j : Fin n, ∀ z ∈ closedBall (0 : Coord n) (3 * (D.r / 4)), |D.a i j z| ≤ Ma)
    (hMda : ∀ i j : Fin n, ∀ z ∈ closedBall (0 : Coord n) (3 * (D.r / 4)),
      |partialDeriv k (D.a i j) z| ≤ Mda)
    (hMdu : ∀ j : Fin n, ∀ z ∈ closedBall (0 : Coord n) (3 * (D.r / 4)),
      |partialDeriv j (fun y => D.H y γ) z| ≤ Mdu)
    (hMχ : ∀ i : Fin n, ∀ z : Coord n, |partialDeriv i χ_bump z| ≤ Mχ)
    (hMΨ : ∀ z ∈ closedBall (0 : Coord n) (3 * (D.r / 4)), |D.Ψ γ z| ≤ MΨ)
    {t : ℝ} (ht : t ≠ 0) (ht_lt : |t| < (D.r / 4) / 4) (j₀ : Fin n) :
    let r₀ : ℝ := D.r / 4
    let vol3 : ℝ := (volume (closedBall (0 : Coord n) (3 * r₀))).toReal
    let C_pt : ℝ :=
      (n : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) * (Mχ * Ma * Mdu) ^ 2 +
        8 * ((n : ℝ) + 1) * (Mda * Mdu) ^ 2 + 2 * Mχ * Mda * Mdu ^ 2) +
      (Mχ * Mdu) ^ 2 + 4 * MΨ ^ 2
    MemLp (diffQuot k t (partialDeriv j₀ (fun z => D.H z γ))) 2
      (volume.restrict (ball (0 : Coord n) r₀)) ∧
    ∫ z in ball (0 : Coord n) r₀,
      (diffQuot k t (partialDeriv j₀ (fun z => D.H z γ)) z) ^ 2 ≤
      8 * (C_pt * vol3 + 1) := by
  intro r₀ vol3 C_pt
  have hr₀ : 0 < r₀ := div_pos D.hr (by norm_num)
  have hr₀_3 : 3 * r₀ < D.r := by dsimp only [r₀]; linarith [D.hr]
  have ht_lt' : |t| < r₀ / 4 := ht_lt
  let χ : Coord n → ℝ := χ_bump
  have hχ_cd : ContDiff ℝ ∞ χ := χ_bump.contDiff
  have hχ_supp : HasCompactSupport χ := χ_bump.hasCompactSupport
  have hχ_tsupp : tsupport χ = closedBall (0 : Coord n) (2 * r₀) := by
    simpa [r₀, hrOut] using χ_bump.tsupport_eq
  have hχ_nonneg : ∀ z, 0 ≤ χ z := fun _ => χ_bump.nonneg
  have hχ_le1 : ∀ z, χ z ≤ 1 := fun _ => χ_bump.le_one
  have hχ_one : ∀ z ∈ closedBall (0 : Coord n) r₀, χ z = 1 := fun z hz =>
    χ_bump.one_of_mem_closedBall (by simpa [r₀, hrIn] using hz)
  let u : Coord n → ℝ := fun z => D.H z γ
  have hu_cd : ContDiffOn ℝ 1 u (ball 0 D.r) := ContDiffOn.coord_iff.mp D.hH_cd γ
  let K₃ : Set (Coord n) := closedBall (0 : Coord n) (3 * r₀)
  have hK₃_comp : IsCompact K₃ := isCompact_closedBall _ _
  have hK₃_sub : K₃ ⊆ ball 0 D.r := closedBall_subset_ball hr₀_3
  have hvol3_nn : 0 ≤ vol3 := ENNReal.toReal_nonneg
  let v : Coord n → ℝ := fun z => (χ z) ^ 2 * diffQuot k t u z
  let ψ : Coord n → ℝ := fun z => - diffQuot k (-t) v z
  have hχ_supp2 : tsupport χ ⊆ closedBall (0 : Coord n) (2 * r₀) := by rw [hχ_tsupp]
  have hshift_in_K₃ : ∀ z ∈ closedBall (0 : Coord n) (5 * r₀ / 2),
      ∀ τ : ℝ, |τ| ≤ |t| → z + τ • eVec k ∈ K₃ := by
    intro z hz τ hτ
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    calc ‖z + τ • eVec k‖ ≤ ‖z‖ + ‖τ • eVec k‖ := norm_add_le _ _
      _ = ‖z‖ + |τ| := by rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
      _ ≤ 3 * r₀ := by linarith
  have hv_cd : ContDiff ℝ 1 v := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : Coord n) (5 * r₀ / 2)
    · have hz_in : z ∈ ball 0 D.r := ball_subset_ball (by linarith) hz
      have hzt_in : z + t • eVec k ∈ ball 0 D.r :=
        hK₃_sub (hshift_in_K₃ z (ball_subset_closedBall hz) t le_rfl)
      have hdq_at : ContDiffAt ℝ 1 (diffQuot k t u) z := by
        unfold diffQuot
        exact (((hu_cd.contDiffAt (isOpen_ball.mem_nhds hzt_in)).comp z
          (contDiffAt_id.add contDiffAt_const)).sub
          (hu_cd.contDiffAt (isOpen_ball.mem_nhds hz_in))).div_const t
      have hχ1 : ContDiff ℝ 1 χ := hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
      exact (hχ1.contDiffAt.pow 2).mul hdq_at
    · have hnot : z ∉ tsupport χ := by
        rw [hχ_tsupp, mem_closedBall, dist_zero_right]
        rw [mem_ball, dist_zero_right, not_lt] at hz; linarith
      have hev : v =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
        simp [v, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hv_tsupp : tsupport v ⊆ closedBall (0 : Coord n) (2 * r₀) :=
    (tsupport_mul_subset_left (f := fun z => (χ z) ^ 2) (g := diffQuot k t u)).trans <|
      (closure_minimal (fun z hz => by
        rw [Function.mem_support] at hz
        have hne : χ z ≠ 0 := fun h0 => hz (by simp [h0])
        exact subset_tsupport χ (Function.mem_support.mpr hne)) (isClosed_tsupport χ)).trans hχ_supp2
  have hv_supp : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport v).trans hv_tsupp)
  have hψ_cd : ContDiff ℝ 1 ψ := by
    unfold ψ diffQuot
    exact (((hv_cd.comp (contDiff_id.add contDiff_const)).sub hv_cd).div_const (-t)).neg
  have hψ_tsupp : tsupport ψ ⊆ K₃ := by
    refine closure_minimal (fun z hz => ?_) hK₃_comp.isClosed
    by_contra hnot
    have hgt : 3 * r₀ < ‖z‖ := by
      simpa [K₃, mem_closedBall, dist_zero_right, not_le] using hnot
    have h1 : v z = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have := hv_tsupp hm; rw [mem_closedBall, dist_zero_right] at this; linarith
    have h2 : v (z + (-t) • eVec k) = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have hle := hv_tsupp hm; rw [mem_closedBall, dist_zero_right] at hle
      have htri : ‖z‖ ≤ ‖z + (-t) • eVec k‖ + ‖(-t) • eVec k‖ := by
        simpa using norm_sub_le (z + (-t) • eVec k) ((-t) • eVec k)
      rw [norm_smul, Real.norm_eq_abs, abs_neg, norm_eVec, mul_one] at htri
      linarith
    have hψ0 : ψ z = 0 := by simp only [ψ, diffQuot, h1, h2, sub_self, zero_div, neg_zero]
    exact hz hψ0
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hK₃_comp ((subset_tsupport ψ).trans hψ_tsupp)
  have hweq := D.hweak γ ψ hψ_cd hψ_supp (hψ_tsupp.trans hK₃_sub)
  have hpd_ψ : ∀ i z, partialDeriv i ψ z = - diffQuot k (-t) (partialDeriv i v) z := by
    intro i z
    have h1 : ψ = fun y => (-1 : ℝ) * diffQuot k (-t) v y := by ext y; simp [ψ]
    have hdiff_dq : DifferentiableAt ℝ (diffQuot k (-t) v) z :=
      differentiableAt_diffQuot k (-t) (hv_cd.differentiable one_ne_zero _)
        (hv_cd.differentiable one_ne_zero z)
    rw [h1, partialDeriv_const_mul (-1) hdiff_dq i,
      partialDeriv_diffQuot k i (-t) (hv_cd.differentiable one_ne_zero _)
        (hv_cd.differentiable one_ne_zero _)]
    ring
  have hpd_v_supp : ∀ i, tsupport (partialDeriv i v) ⊆ closedBall (0 : Coord n) (2 * r₀) := fun i =>
    (closure_minimal (fun z hz => by
      by_contra hnot
      have hev : v =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hz (by rw [partialDeriv_congr_of_eventuallyEq hev i]; simp [partialDeriv]))
      (isClosed_tsupport v)).trans hv_tsupp
  have hpd_v_cont : ∀ i, Continuous (partialDeriv i v) := fun i => by
    rw [← continuousOn_univ]; exact partialDeriv_continuousOn isOpen_univ hv_cd.contDiffOn i
  have hpd_v_cs : ∀ i, HasCompactSupport (partialDeriv i v) := fun i =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans (hpd_v_supp i))
  have hint_new : ∀ i j : Fin n, Integrable (fun z =>
      diffQuot k t (fun y => D.a i j y * partialDeriv j u y) z * partialDeriv i v z) volume := by
    intro i j
    have hc : Continuous (fun z =>
        diffQuot k t (fun y => D.a i j y * partialDeriv j u y) z * partialDeriv i v z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ ball (0 : Coord n) (5 * r₀ / 2)
      · have hz_in : z ∈ ball 0 D.r := ball_subset_ball (by linarith) hz
        have hzt_in : z + t • eVec k ∈ ball 0 D.r :=
          hK₃_sub (hshift_in_K₃ z (ball_subset_closedBall hz) t le_rfl)
        have h1 : ContinuousAt (fun y => D.a i j y * partialDeriv j u y) z :=
          ((D.ha_cd i j).continuousOn.continuousAt (isOpen_ball.mem_nhds hz_in)).mul
            ((partialDeriv_continuousOn isOpen_ball hu_cd j).continuousAt
              (isOpen_ball.mem_nhds hz_in))
        have h2 : ContinuousAt (fun y => D.a i j y * partialDeriv j u y) (z + t • eVec k) :=
          ((D.ha_cd i j).continuousOn.continuousAt (isOpen_ball.mem_nhds hzt_in)).mul
            ((partialDeriv_continuousOn isOpen_ball hu_cd j).continuousAt
              (isOpen_ball.mem_nhds hzt_in))
        have hdq : ContinuousAt (diffQuot k t (fun y => D.a i j y * partialDeriv j u y)) z := by
          unfold diffQuot
          exact ((continuousAt_comp_add_right h2).sub h1).div_const t
        exact hdq.mul (hpd_v_cont i).continuousAt
      · have hnot : z ∉ tsupport (partialDeriv i v) := fun hm => by
          have := hpd_v_supp i hm; rw [mem_closedBall, dist_zero_right] at this
          rw [mem_ball, dist_zero_right, not_lt] at hz; linarith
        have hev : (fun y => diffQuot k t (fun w => D.a i j w * partialDeriv j u w) y *
            partialDeriv i v y) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport (partialDeriv i v)).isOpen_compl.mem_nhds hnot]
            with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact hc.integrable_of_hasCompactSupport (hpd_v_cs i).mul_left
  have hlhs_shift :
      ∫ z : Coord n, (∑ i : Fin n, ∑ j : Fin n,
        D.a i j z * partialDeriv j u z * partialDeriv i ψ z) =
      ∫ z : Coord n, (∑ i : Fin n, ∑ j : Fin n,
        diffQuot k t (fun y => D.a i j y * partialDeriv j u y) z * partialDeriv i v z) := by
    have hint_orig : ∀ i j : Fin n, Integrable (fun z =>
        D.a i j z * partialDeriv j u z * partialDeriv i ψ z) volume := fun i j => by
      have hc : Continuous (fun z => D.a i j z * partialDeriv j u z * partialDeriv i ψ z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball 0 D.r
        · exact (((D.ha_cd i j).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).mul
            ((partialDeriv_continuousOn isOpen_ball hu_cd j).continuousAt
              (isOpen_ball.mem_nhds hz))).mul
            ((partialDeriv_continuousOn isOpen_univ hψ_cd.contDiffOn i).continuousAt
              (isOpen_univ.mem_nhds trivial))
        · have hnot : z ∉ tsupport ψ := fun hm => hz (hK₃_sub (hψ_tsupp hm))
          have hev : (fun y => D.a i j y * partialDeriv j u y * partialDeriv i ψ y) =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
            have hψ_ev : ψ =ᶠ[𝓝 y] 0 := by
              filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with w hw
              exact image_eq_zero_of_notMem_tsupport hw
            have hpd0 : partialDeriv i ψ y = 0 := by
              rw [partialDeriv_congr_of_eventuallyEq hψ_ev i]; simp [partialDeriv]
            simp [hpd0]
          exact continuousAt_const.congr hev.symm
      have hpdψ_cs : HasCompactSupport (partialDeriv i ψ) :=
        HasCompactSupport.of_support_subset_isCompact hψ_supp fun z hz => by
          by_contra hnot
          have hev : ψ =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact hz (by rw [partialDeriv_congr_of_eventuallyEq hev i]; simp [partialDeriv])
      exact hc.integrable_of_hasCompactSupport hpdψ_cs.mul_left
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_orig i j,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_new i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_orig i j,
      integral_finsetSum _ fun j _ => hint_new i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq_neg : ∫ z : Coord n, D.a i j z * partialDeriv j u z * partialDeriv i ψ z =
        - ∫ z : Coord n, (D.a i j z * partialDeriv j u z) *
          diffQuot k (-t) (partialDeriv i v) z := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only; rw [hpd_ψ i z]; ring
    rw [heq_neg]
    have h_ibp := integral_diffQuot_mul_eq_neg (u := fun y => D.a i j y * partialDeriv j u y)
      (v := partialDeriv i v) k ht
    have hint_uv : Integrable (fun z => D.a i j z * partialDeriv j u z * partialDeriv i v z)
        volume := by
      have hc : Continuous (fun z => D.a i j z * partialDeriv j u z * partialDeriv i v z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball 0 D.r
        · exact (((D.ha_cd i j).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).mul
            ((partialDeriv_continuousOn isOpen_ball hu_cd j).continuousAt
              (isOpen_ball.mem_nhds hz))).mul
            (hpd_v_cont i).continuousAt
        · have hnot : z ∉ tsupport (partialDeriv i v) := fun hm =>
            hz (hK₃_sub (closedBall_subset_closedBall (by linarith) (hpd_v_supp i hm)))
          have hev : (fun y => D.a i j y * partialDeriv j u y * partialDeriv i v y) =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport (partialDeriv i v)).isOpen_compl.mem_nhds hnot]
              with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      exact hc.integrable_of_hasCompactSupport (hpd_v_cs i).mul_left
    have hint_uvs : Integrable (fun z => D.a i j (z + t • eVec k) *
        partialDeriv j u (z + t • eVec k) * partialDeriv i v z) volume := by
      have hc : Continuous (fun z => D.a i j (z + t • eVec k) *
          partialDeriv j u (z + t • eVec k) * partialDeriv i v z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball (0 : Coord n) (5 * r₀ / 2)
        · have hzt : z + t • eVec k ∈ ball 0 D.r :=
            hK₃_sub (hshift_in_K₃ z (ball_subset_closedBall hz) t le_rfl)
          have ha_c := continuousAt_comp_add_right
            ((D.ha_cd i j).continuousOn.continuousAt (isOpen_ball.mem_nhds hzt))
          have hu_c := continuousAt_comp_add_right
            ((partialDeriv_continuousOn isOpen_ball hu_cd j).continuousAt
              (isOpen_ball.mem_nhds hzt))
          exact (ha_c.mul hu_c).mul (hpd_v_cont i).continuousAt
        · have hnot : z ∉ tsupport (partialDeriv i v) := fun hm => by
            have := hpd_v_supp i hm; rw [mem_closedBall, dist_zero_right] at this
            rw [mem_ball, dist_zero_right, not_lt] at hz; linarith
          have hev : (fun y => D.a i j (y + t • eVec k) * partialDeriv j u (y + t • eVec k) *
              partialDeriv i v y) =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport (partialDeriv i v)).isOpen_compl.mem_nhds hnot]
              with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      exact hc.integrable_of_hasCompactSupport (hpd_v_cs i).mul_left
    exact (h_ibp hint_uv hint_uvs).symm
  have hpd_v_formula : ∀ i, ∀ z ∈ closedBall (0 : Coord n) (2 * r₀),
      partialDeriv i v z =
        (χ z) ^ 2 * diffQuot k t (partialDeriv i u) z +
          2 * χ z * partialDeriv i χ z * diffQuot k t u z := by
    intro i z hz
    have hz_in : z ∈ ball 0 D.r := hK₃_sub (closedBall_subset_closedBall (by linarith) hz)
    have hzt_in : z + t • eVec k ∈ ball 0 D.r :=
      hK₃_sub (hshift_in_K₃ z (closedBall_subset_closedBall (by linarith) hz) t le_rfl)
    have hdu1 : DifferentiableAt ℝ u (z + t • eVec k) :=
      (hu_cd.differentiableOn one_ne_zero _ hzt_in).differentiableAt (isOpen_ball.mem_nhds hzt_in)
    have hdu2 : DifferentiableAt ℝ u z :=
      (hu_cd.differentiableOn one_ne_zero _ hz_in).differentiableAt (isOpen_ball.mem_nhds hz_in)
    have hdq_diff : DifferentiableAt ℝ (diffQuot k t u) z :=
      differentiableAt_diffQuot k t hdu1 hdu2
    have hχ1 : ContDiff ℝ 1 χ := hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
    have hχ_diff : DifferentiableAt ℝ χ z := hχ1.differentiable one_ne_zero z
    have hχ2_diff : DifferentiableAt ℝ (fun y => (χ y) ^ 2) z := hχ_diff.pow 2
    have hpd_χ2 : partialDeriv i (fun y => (χ y) ^ 2) z = 2 * χ z * partialDeriv i χ z := by
      have heq : (fun y => (χ y) ^ 2) = fun y => χ y * χ y := by ext y; ring
      rw [heq, partialDeriv_mul hχ_diff hχ_diff i]; ring
    change partialDeriv i (fun y => (χ y) ^ 2 * diffQuot k t u y) z = _
    rw [partialDeriv_mul hχ2_diff hdq_diff i, hpd_χ2, partialDeriv_diffQuot k i t hdu1 hdu2]
    ring
  let E : Coord n → ℝ := fun z =>
    (χ z) ^ 2 * ∑ i : Fin n, (diffQuot k t (partialDeriv i u) z) ^ 2
  have hE_int : Integrable E volume := by
    have hc : Continuous E := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ ball (0 : Coord n) (5 * r₀ / 2)
      · refine (hχ_cd.continuous.continuousAt.pow 2).mul (tendsto_finsetSum _ fun i _ => ?_)
        have hz_in : z ∈ ball 0 D.r := ball_subset_ball (by linarith) hz
        have hzt_in : z + t • eVec k ∈ ball 0 D.r :=
          hK₃_sub (hshift_in_K₃ z (ball_subset_closedBall hz) t le_rfl)
        have h1 := (partialDeriv_continuousOn isOpen_ball hu_cd i).continuousAt
          (isOpen_ball.mem_nhds hz_in)
        have h2 := continuousAt_comp_add_right
          ((partialDeriv_continuousOn isOpen_ball hu_cd i).continuousAt
            (isOpen_ball.mem_nhds hzt_in))
        unfold diffQuot
        exact ((h2.sub h1).div_const t).pow 2
      · have hnot : z ∉ tsupport χ := by
          rw [hχ_tsupp, mem_closedBall, dist_zero_right]
          rw [mem_ball, dist_zero_right, not_lt] at hz; linarith
        have hev : E =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
          simp [E, image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    have hcs : HasCompactSupport E :=
      HasCompactSupport.of_support_subset_isCompact hχ_supp fun z hz => by
        by_contra hnot; exact hz (by simp [E, image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  let C_lhs : ℝ := (n : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) * (Mχ * Ma * Mdu) ^ 2 +
    8 * ((n : ℝ) + 1) * (Mda * Mdu) ^ 2 + 2 * Mχ * Mda * Mdu ^ 2)
  have hlhs_pt : ∀ z : Coord n,
      (1 / 4 : ℝ) * E z - K₃.indicator (fun _ => C_lhs) z ≤
        ∑ i : Fin n, ∑ j : Fin n,
          diffQuot k t (fun y => D.a i j y * partialDeriv j u y) z * partialDeriv i v z :=
    fun z => nirenberg_lhs_pointwise D γ k hMa_nn hMda_nn hMdu_nn hMχ_nn hMa hMda hMdu hMχ
      hχ_tsupp hχ_nonneg hχ_le1 ht ht_lt hpd_v_supp hpd_v_formula z
  have hrhs_le : ∫ z : Coord n, D.Ψ γ z * ψ z ≤
      (1 / 8 : ℝ) * (∫ z : Coord n, E z) + ((Mχ * Mdu) ^ 2 + 4 * MΨ ^ 2) * vol3 := by
    have hψ_sq : ∫ z : Coord n, (ψ z) ^ 2 ≤ ∫ z : Coord n, (partialDeriv k v z) ^ 2 := by
      have heq : (fun z => (ψ z) ^ 2) = fun z => (diffQuot k (-t) v z) ^ 2 := by
        ext z; simp [ψ]
      rw [heq]
      exact integral_diffQuot_sq_le_integral_partialDeriv_sq hv_cd hv_supp k (neg_ne_zero.mpr ht)
    have hpd_v_sq_le : ∫ z : Coord n, (partialDeriv k v z) ^ 2 ≤
        2 * (∫ z : Coord n, E z) + 8 * (Mχ * Mdu) ^ 2 * vol3 := by
      have hpt : ∀ z : Coord n, (partialDeriv k v z) ^ 2 ≤
          2 * E z + K₃.indicator (fun _ => 8 * (Mχ * Mdu) ^ 2) z := by
        intro z
        by_cases hz : z ∈ closedBall (0 : Coord n) (2 * r₀)
        · have hz_K₃ : z ∈ K₃ := closedBall_subset_closedBall (by linarith) hz
          have hseg_K₃ : ∀ τ ∈ uIcc (0 : ℝ) t, z + τ • eVec k ∈ K₃ := fun τ hτ =>
            hshift_in_K₃ z (closedBall_subset_closedBall (by linarith) hz) τ (by
              rcases le_total 0 t with h0 | h0
              · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
              · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1])
          have hdq_u : |diffQuot k t u z| ≤ Mdu :=
            abs_diffQuot_le_of_partialDeriv_le isOpen_ball hu_cd ht
              (fun τ hτ => hK₃_sub (hseg_K₃ τ hτ)) (fun τ hτ => hMdu k _ (hseg_K₃ τ hτ))
          rw [hpd_v_formula k z hz, indicator_of_mem hz_K₃]
          have hsq2 : ((χ z) ^ 2 * diffQuot k t (partialDeriv k u) z +
              2 * χ z * partialDeriv k χ z * diffQuot k t u z) ^ 2 ≤
              2 * ((χ z) ^ 2 * diffQuot k t (partialDeriv k u) z) ^ 2 +
              2 * (2 * χ z * partialDeriv k χ z * diffQuot k t u z) ^ 2 := by
            nlinarith only [sq_nonneg ((χ z) ^ 2 * diffQuot k t (partialDeriv k u) z -
              2 * χ z * partialDeriv k χ z * diffQuot k t u z)]
          have h1 : ((χ z) ^ 2 * diffQuot k t (partialDeriv k u) z) ^ 2 ≤ E z := by
            have hχ4 : (χ z) ^ 4 ≤ (χ z) ^ 2 := by
              have h0 := hχ_nonneg z; have h1 := hχ_le1 z
              have hχ2 : (χ z) ^ 2 ≤ 1 := by nlinarith only [h0, h1]
              nlinarith only [hχ2, sq_nonneg (χ z)]
            have hk_le : (diffQuot k t (partialDeriv k u) z) ^ 2 ≤
                ∑ i : Fin n, (diffQuot k t (partialDeriv i u) z) ^ 2 :=
              Finset.single_le_sum (f := fun i : Fin n => (diffQuot k t (partialDeriv i u) z) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
            dsimp only [E]
            calc ((χ z) ^ 2 * diffQuot k t (partialDeriv k u) z) ^ 2
                = (χ z) ^ 4 * (diffQuot k t (partialDeriv k u) z) ^ 2 := by ring
              _ ≤ (χ z) ^ 2 * (diffQuot k t (partialDeriv k u) z) ^ 2 :=
                  mul_le_mul_of_nonneg_right hχ4 (sq_nonneg _)
              _ ≤ (χ z) ^ 2 * ∑ i : Fin n, (diffQuot k t (partialDeriv i u) z) ^ 2 :=
                  mul_le_mul_of_nonneg_left hk_le (sq_nonneg _)
          have h2 : (2 * χ z * partialDeriv k χ z * diffQuot k t u z) ^ 2 ≤
              4 * (Mχ * Mdu) ^ 2 := by
            have hprod : |χ z * partialDeriv k χ z * diffQuot k t u z| ≤ Mχ * Mdu := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hχ_nonneg z)]
              calc χ z * |partialDeriv k χ z| * |diffQuot k t u z|
                  ≤ (1 * Mχ) * Mdu := mul_le_mul
                    (mul_le_mul (hχ_le1 z) (hMχ k z) (abs_nonneg _) zero_le_one)
                    hdq_u (abs_nonneg _) (by positivity)
                _ = Mχ * Mdu := by ring
            have hsq_p : (χ z * partialDeriv k χ z * diffQuot k t u z) ^ 2 ≤ (Mχ * Mdu) ^ 2 := by
              nlinarith only [hprod, sq_abs (χ z * partialDeriv k χ z * diffQuot k t u z),
                abs_nonneg (χ z * partialDeriv k χ z * diffQuot k t u z)]
            nlinarith only [hsq_p]
          linarith
        · have hpd0 : partialDeriv k v z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm => hz (hpd_v_supp k hm)
          have hE_nn : 0 ≤ E z := mul_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun i _ => sq_nonneg _)
          have hind_nn : 0 ≤ K₃.indicator (fun _ => 8 * (Mχ * Mdu) ^ 2) z := by
            by_cases hm : z ∈ K₃
            · simp only [indicator_of_mem hm]; positivity
            · simp [indicator_of_notMem hm]
          simp only [hpd0, zero_pow two_ne_zero]
          linarith
      have hint_lhs : Integrable (fun z => (partialDeriv k v z) ^ 2) volume := by
        have heq : (fun z => (partialDeriv k v z) ^ 2) =
            fun z => partialDeriv k v z * partialDeriv k v z := by ext z; ring
        rw [heq]
        exact ((hpd_v_cont k).mul (hpd_v_cont k)).integrable_of_hasCompactSupport (hpd_v_cs k).mul_left
      have hint_ind : Integrable (K₃.indicator (fun _ : Coord n => 8 * (Mχ * Mdu) ^ 2)) volume :=
        IntegrableOn.integrable_indicator (integrableOn_const hK₃_comp.measure_lt_top.ne)
          hK₃_comp.measurableSet
      have hmono := integral_mono hint_lhs ((hE_int.const_mul 2).add hint_ind) hpt
      simp only [Pi.add_apply] at hmono
      rw [integral_add (hE_int.const_mul 2) hint_ind, integral_const_mul,
        integral_indicator hK₃_comp.measurableSet, setIntegral_const, Measure.real_def,
        smul_eq_mul] at hmono
      dsimp only [vol3]; linarith
    have hyoung_rhs : ∀ z : Coord n,
        D.Ψ γ z * ψ z ≤ (1 / 16 : ℝ) * (ψ z) ^ 2 + K₃.indicator (fun _ => 4 * MΨ ^ 2) z := by
      intro z
      by_cases hz : z ∈ K₃
      · rw [indicator_of_mem hz]
        have h1 : |D.Ψ γ z| ≤ MΨ := hMΨ z hz
        have h2 : (D.Ψ γ z) ^ 2 ≤ MΨ ^ 2 := by
          nlinarith only [h1, sq_abs (D.Ψ γ z), abs_nonneg (D.Ψ γ z)]
        nlinarith only [h2, sq_nonneg (ψ z / 4 - 2 * D.Ψ γ z)]
      · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hψ_tsupp hm)
        simp [hψ0, indicator_of_notMem hz]
    have hint_Ψψ : Integrable (fun z => D.Ψ γ z * ψ z) volume := by
      have hc : Continuous (fun z => D.Ψ γ z * ψ z) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ ball 0 D.r
        · exact ((D.hΨ_cont γ).continuousAt (isOpen_ball.mem_nhds hz)).mul
            hψ_cd.continuous.continuousAt
        · have hnot : z ∉ tsupport ψ := fun hm => hz (hK₃_sub (hψ_tsupp hm))
          have hev : (fun y => D.Ψ γ y * ψ y) =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      exact hc.integrable_of_hasCompactSupport hψ_supp.mul_left
    have hint_ψ2 : Integrable (fun z => (1 / 16 : ℝ) * (ψ z) ^ 2) volume := by
      have heq : (fun z => (ψ z) ^ 2) = fun z => ψ z * ψ z := by ext z; ring
      have hsq_int : Integrable (fun z => (ψ z) ^ 2) volume := by
        rw [heq]
        exact (hψ_cd.continuous.mul hψ_cd.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
      exact hsq_int.const_mul _
    have hint_ind : Integrable (K₃.indicator (fun _ : Coord n => 4 * MΨ ^ 2)) volume :=
      IntegrableOn.integrable_indicator (integrableOn_const hK₃_comp.measure_lt_top.ne)
        hK₃_comp.measurableSet
    have hmono := integral_mono hint_Ψψ (hint_ψ2.add hint_ind) hyoung_rhs
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint_ψ2 hint_ind, integral_const_mul,
      integral_indicator hK₃_comp.measurableSet, setIntegral_const, Measure.real_def,
      smul_eq_mul] at hmono
    dsimp only [vol3, K₃] at hmono hpd_v_sq_le ⊢
    have hnn : 0 ≤ (Mχ * Mdu) ^ 2 * (volume (closedBall (0 : Coord n) (3 * r₀))).toReal :=
      mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    linarith [hψ_sq, hpd_v_sq_le, hmono, hnn]
  have hint_Clhs : Integrable (K₃.indicator (fun _ : Coord n => C_lhs)) volume :=
    IntegrableOn.integrable_indicator (integrableOn_const hK₃_comp.measure_lt_top.ne)
      hK₃_comp.measurableSet
  have hint_shifted : Integrable (fun z => ∑ i : Fin n, ∑ j : Fin n,
      diffQuot k t (fun y => D.a i j y * partialDeriv j u y) z * partialDeriv i v z) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_new i j
  have hE_tot_le : (1 / 4 : ℝ) * (∫ z : Coord n, E z) - C_lhs * vol3 ≤
      (1 / 8 : ℝ) * (∫ z : Coord n, E z) + ((Mχ * Mdu) ^ 2 + 4 * MΨ ^ 2) * vol3 := by
    have hm := integral_mono ((hE_int.const_mul (1 / 4)).sub hint_Clhs) hint_shifted hlhs_pt
    simp only [Pi.sub_apply] at hm
    rw [integral_sub (hE_int.const_mul (1 / 4)) hint_Clhs, integral_const_mul,
      integral_indicator hK₃_comp.measurableSet, setIntegral_const, Measure.real_def,
      smul_eq_mul] at hm
    dsimp only [vol3] at hm ⊢
    linarith
  have hE_bound : ∫ z : Coord n, E z ≤ 8 * (C_pt * vol3 + 1) := by
    dsimp only [C_pt, C_lhs] at hE_tot_le ⊢
    linarith
  have hcont_dq : ContinuousOn (diffQuot k t (partialDeriv j₀ u)) (closedBall (0 : Coord n) r₀) := by
    have h1 : ContinuousOn (partialDeriv j₀ u) (closedBall (0 : Coord n) r₀) :=
      (partialDeriv_continuousOn isOpen_ball hu_cd j₀).mono (closedBall_subset_ball (by linarith))
    have h2 : ContinuousOn (fun z => partialDeriv j₀ u (z + t • eVec k))
        (closedBall (0 : Coord n) r₀) :=
      (partialDeriv_continuousOn isOpen_ball hu_cd j₀).comp (by fun_prop) fun z hz =>
        hK₃_sub (hshift_in_K₃ z (closedBall_subset_closedBall (by linarith) hz) t le_rfl)
    unfold diffQuot
    exact (h2.sub h1).div_const t
  have hmem : MemLp (diffQuot k t (partialDeriv j₀ u)) 2 (volume.restrict (ball 0 r₀)) := by
    rw [memLp_two_iff_integrable_sq_norm
      ((hcont_dq.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)]
    exact ((hcont_dq.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  refine ⟨hmem, ?_⟩
  calc ∫ z in ball (0 : Coord n) r₀, (diffQuot k t (partialDeriv j₀ u) z) ^ 2
      ≤ ∫ z in ball (0 : Coord n) r₀, E z := by
        refine setIntegral_mono_on hmem.integrable_sq hE_int.integrableOn measurableSet_ball
          fun z hz => ?_
        have hχ1 : χ z = 1 := hχ_one z (ball_subset_closedBall hz)
        dsimp only [E]
        rw [hχ1, one_pow, one_mul]
        exact Finset.single_le_sum
          (f := fun i : Fin n => (diffQuot k t (partialDeriv i u) z) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
    _ ≤ ∫ z : Coord n, E z :=
        setIntegral_le_integral hE_int (Eventually.of_forall fun z =>
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))
    _ ≤ 8 * (C_pt * vol3 + 1) := hE_bound
lemma exists_H_weak_second_derivs {N : NormalizedLocalIsometry n} (D : PartialGraphSwapData N) :
    ∃ (w : Fin n → Fin n → Fin n → Coord n → ℝ),
      ∀ γ j k : Fin n,
        MemLp (w γ j k) 2 (volume.restrict (ball (0 : Coord n) (D.r / 4))) ∧
        HasWeakPartial (partialDeriv j (fun z => D.H z γ)) (w γ j k) k
          (ball (0 : Coord n) (D.r / 4)) := by
  let r₀ : ℝ := D.r / 4
  have hr₀ : 0 < r₀ := div_pos D.hr (by norm_num)
  have hr₀_3 : 3 * r₀ < D.r := by dsimp only [r₀]; linarith [D.hr]
  let χ_bump : ContDiffBump (0 : Coord n) := ⟨r₀, 2 * r₀, hr₀, by linarith⟩
  have hχ_cd : ContDiff ℝ ∞ (χ_bump : Coord n → ℝ) := χ_bump.contDiff
  have hχ_tsupp : tsupport (χ_bump : Coord n → ℝ) = closedBall (0 : Coord n) (2 * r₀) :=
    χ_bump.tsupport_eq
  let K₃ : Set (Coord n) := closedBall (0 : Coord n) (3 * r₀)
  have hK₃_comp : IsCompact K₃ := isCompact_closedBall _ _
  have hK₃_sub : K₃ ⊆ ball 0 D.r := closedBall_subset_ball hr₀_3
  have hMχ_ex : ∃ Mχ ≥ 0, ∀ i : Fin n, ∀ z : Coord n, |partialDeriv i χ_bump z| ≤ Mχ := by
    have h1 : ∀ i : Fin n, ∃ Mi ≥ 0, ∀ z : Coord n, |partialDeriv i χ_bump z| ≤ Mi := fun i => by
      have hχ1 : ContDiff ℝ 1 (χ_bump : Coord n → ℝ) :=
        hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
      have hc : Continuous (partialDeriv i χ_bump) := by
        rw [← continuousOn_univ]; exact partialDeriv_continuousOn isOpen_univ hχ1.contDiffOn i
      obtain ⟨Mi, hMi⟩ := (isCompact_closedBall (0 : Coord n) (2 * r₀)).exists_bound_of_continuousOn
        hc.continuousOn
      refine ⟨max Mi 0, le_max_right _ _, fun z => ?_⟩
      by_cases hz : z ∈ closedBall (0 : Coord n) (2 * r₀)
      · exact (hMi z hz).trans (le_max_left _ _)
      · have hnot : z ∉ tsupport (χ_bump : Coord n → ℝ) := by rwa [hχ_tsupp]
        have hev : (χ_bump : Coord n → ℝ) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have h0 : partialDeriv i χ_bump z = 0 := by
          rw [partialDeriv_congr_of_eventuallyEq hev i]; simp [partialDeriv]
        simp [h0]
    choose Mi hMi_nn hMi using h1
    exact ⟨Finset.univ.sum Mi, Finset.sum_nonneg fun i _ => hMi_nn i, fun i z =>
      (hMi i z).trans (Finset.single_le_sum (fun j _ => hMi_nn j) (Finset.mem_univ i))⟩
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := hMχ_ex
  have hMa_ex : ∃ Ma ≥ 0, ∀ i j : Fin n, ∀ z ∈ K₃, |D.a i j z| ≤ Ma := by
    have h1 : ∀ p : Fin n × Fin n, ∃ Mp ≥ 0, ∀ z ∈ K₃, |D.a p.1 p.2 z| ≤ Mp := fun ⟨i, j⟩ => by
      obtain ⟨Mp, hMp⟩ := hK₃_comp.exists_bound_of_continuousOn
        ((D.ha_cd i j).continuousOn.mono hK₃_sub)
      exact ⟨max Mp 0, le_max_right _ _, fun z hz => (hMp z hz).trans (le_max_left _ _)⟩
    choose Mp hMp_nn hMp using h1
    exact ⟨Finset.univ.sum Mp, Finset.sum_nonneg fun p _ => hMp_nn p, fun i j z hz =>
      (hMp (i, j) z hz).trans (Finset.single_le_sum (fun p _ => hMp_nn p) (Finset.mem_univ _))⟩
  obtain ⟨Ma, hMa_nn, hMa⟩ := hMa_ex
  have hex : ∀ p : Fin n × Fin n × Fin n, ∃ wp : Coord n → ℝ,
      MemLp wp 2 (volume.restrict (ball (0 : Coord n) r₀)) ∧
      HasWeakPartial (partialDeriv p.2.1 (fun z => D.H z p.1)) wp p.2.2 (ball 0 r₀) := by
    rintro ⟨γ, j, k⟩
    have hu_cd : ContDiffOn ℝ 1 (fun z => D.H z γ) (ball 0 D.r) := ContDiffOn.coord_iff.mp D.hH_cd γ
    have hMda_ex : ∃ Mda ≥ 0, ∀ i l : Fin n, ∀ z ∈ K₃, |partialDeriv k (D.a i l) z| ≤ Mda := by
      have h1 : ∀ q : Fin n × Fin n, ∃ Mq ≥ 0, ∀ z ∈ K₃,
          |partialDeriv k (D.a q.1 q.2) z| ≤ Mq := fun ⟨i, l⟩ => by
        obtain ⟨Mq, hMq⟩ := hK₃_comp.exists_bound_of_continuousOn
          ((partialDeriv_continuousOn isOpen_ball (D.ha_cd i l) k).mono hK₃_sub)
        exact ⟨max Mq 0, le_max_right _ _, fun z hz => (hMq z hz).trans (le_max_left _ _)⟩
      choose Mq hMq_nn hMq using h1
      exact ⟨Finset.univ.sum Mq, Finset.sum_nonneg fun q _ => hMq_nn q, fun i l z hz =>
        (hMq (i, l) z hz).trans (Finset.single_le_sum (fun q _ => hMq_nn q) (Finset.mem_univ _))⟩
    obtain ⟨Mda, hMda_nn, hMda⟩ := hMda_ex
    have hMdu_ex : ∃ Mdu ≥ 0, ∀ l : Fin n, ∀ z ∈ K₃,
        |partialDeriv l (fun y => D.H y γ) z| ≤ Mdu := by
      have h1 : ∀ l : Fin n, ∃ Ml ≥ 0, ∀ z ∈ K₃,
          |partialDeriv l (fun y => D.H y γ) z| ≤ Ml := fun l => by
        obtain ⟨Ml, hMl⟩ := hK₃_comp.exists_bound_of_continuousOn
          ((partialDeriv_continuousOn isOpen_ball hu_cd l).mono hK₃_sub)
        exact ⟨max Ml 0, le_max_right _ _, fun z hz => (hMl z hz).trans (le_max_left _ _)⟩
      choose Ml hMl_nn hMl using h1
      exact ⟨Finset.univ.sum Ml, Finset.sum_nonneg fun l _ => hMl_nn l, fun l z hz =>
        (hMl l z hz).trans (Finset.single_le_sum (fun i _ => hMl_nn i) (Finset.mem_univ l))⟩
    obtain ⟨Mdu, hMdu_nn, hMdu⟩ := hMdu_ex
    obtain ⟨MΨ0, hMΨ0⟩ := hK₃_comp.exists_bound_of_continuousOn ((D.hΨ_cont γ).mono hK₃_sub)
    let MΨ : ℝ := max MΨ0 0
    have hMΨ_nn : 0 ≤ MΨ := le_max_right _ _
    have hMΨ : ∀ z ∈ K₃, |D.Ψ γ z| ≤ MΨ := fun z hz => (hMΨ0 z hz).trans (le_max_left _ _)
    let vol3 : ℝ := (volume K₃).toReal
    let C_pt : ℝ :=
      (n : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) * (Mχ * Ma * Mdu) ^ 2 +
        8 * ((n : ℝ) + 1) * (Mda * Mdu) ^ 2 + 2 * Mχ * Mda * Mdu ^ 2) +
      (Mχ * Mdu) ^ 2 + 4 * MΨ ^ 2
    let C : ℝ := Real.sqrt (8 * (C_pt * vol3 + 1))
    have hC_sq : C ^ 2 = 8 * (C_pt * vol3 + 1) :=
      Real.sq_sqrt (by dsimp only [C_pt, vol3]; positivity)
    have hloc : LocallyIntegrableOn (partialDeriv j (fun z => D.H z γ)) (ball 0 r₀) volume :=
      ((partialDeriv_continuousOn isOpen_ball hu_cd j).mono
        (ball_subset_ball (by linarith))).locallyIntegrableOn measurableSet_ball
    obtain ⟨w, hw_mem, _, hw_weak⟩ :=
      exists_weakDeriv_L2_of_diffQuot_bounded isOpen_ball hloc k (Real.sqrt_nonneg _)
        (by positivity : 0 < r₀ / 4) (fun t ht ht_lt => by
          have hstep := nirenberg_energy_for_t D γ k χ_bump rfl rfl hMa_nn hMda_nn hMdu_nn
            hMχ_nn hMΨ_nn hMa hMda hMdu hMχ hMΨ ht ht_lt j
          rw [hC_sq]
          exact hstep)
    exact ⟨w, hw_mem, hw_weak⟩
  choose w hw using hex
  exact ⟨fun γ j k => w (γ, j, k), fun γ j k => hw (γ, j, k)⟩
end NirenbergW22
end Mod3a

section Mod3b
open Filter Topology Set Metric MeasureTheory ContinuousLinearMap Matrix
open scoped ContDiff Topology Matrix ENNReal RealInnerProductSpace
section SmoothTransfer
variable {n : ℕ}
private lemma contDiffOn_one_partialDeriv_of_infty {s : Set (Coord n)} (hs : IsOpen s)
    {g : Coord n → Coord n} (hg : ContDiffOn ℝ ∞ g s) (a b : Fin n) :
    ContDiffOn ℝ 1 (fun x => partialDeriv b (fun y => g y a) x) s := by
  have hle : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have h2 : ContDiffOn ℝ 2 (fun x => g x a) s := (ContDiffOn.coord_iff.mp hg a).of_le hle
  have hsucc : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
  rw [hsucc, contDiffOn_succ_iff_fderiv_of_isOpen hs] at h2
  exact (ContinuousLinearMap.apply ℝ ℝ (eVec b)).contDiff.contDiffOn.comp h2.2.2 (mapsTo_univ _ _)
private structure MollifiedSwapApprox {N : NormalizedLocalIsometry n} (D : PartialGraphSwapData N) where
  ρ : ℝ
  hρ_pos : 0 < ρ
  hρ_lt_r₀2 : ρ < (D.r / 4) / 2
  hρ_lt_Rdom : ρ < N.R_dom
  hE_sum : D.E_pos + D.E_neg = 1
  hEp_sq : D.E_pos * D.E_pos = D.E_pos
  hEn_sq : D.E_neg * D.E_neg = D.E_neg
  hEpEn : D.E_pos * D.E_neg = 0
  hEnEp : D.E_neg * D.E_pos = 0
  hEp_norm : ‖matCLM D.E_pos‖ ≤ 1
  hH_near1 : ∀ z ∈ closedBall (0 : Coord n) ρ,
    ∑ i : Fin n, ∑ j : Fin n, |jacMat D.H z i j - (1 : Mat n) i j| ≤ 1 / 4
  Hm : ℕ → Coord n → Coord n
  hHm_cd : ∀ m, ContDiff ℝ ∞ (Hm m)
  CW_sq : ℝ
  hCW_nn : 0 ≤ CW_sq
  hhess_L2 : ∀ m γ j k,
    ∫ z in ball (0 : Coord n) ρ, (partialDeriv k (fun y => jacMat (Hm m) y γ j) z) ^ 2 ≤ CW_sq
  hHm_unif : ∀ γ, TendstoUniformlyOn (fun m z => Hm m z γ) (fun z => D.H z γ) atTop
    (closedBall 0 ρ)
  hjac_Hm_unif : ∀ γ j, TendstoUniformlyOn (fun m z => jacMat (Hm m) z γ j)
    (fun z => jacMat D.H z γ j) atTop (closedBall 0 ρ)
  Ψ : Coord n → Coord n
  Ψm : ℕ → Coord n → Coord n
  hΨ_def : ∀ z, Ψ z = matCLM D.E_pos (D.H z) + matCLM D.E_neg z
  hΨm_def : ∀ m z, Ψm m z = matCLM D.E_pos (Hm m z) + matCLM D.E_neg z
  hΨ_eq : ∀ z ∈ ball (0 : Coord n) D.r, Ψ z = D.Φ_inv z
  hΨm_cd : ∀ m, ContDiff ℝ ∞ (Ψm m)
  N₀ : ℕ
  hN0 : ∀ m ≥ N₀, ‖Ψm m 0‖ ≤ ρ / 8 ∧
    ∀ z ∈ closedBall (0 : Coord n) ρ,
      ∑ i : Fin n, ∑ j : Fin n, |jacMat (Hm m) z i j - (1 : Mat n) i j| ≤ 1 / 2
private lemma exists_mollified_swap_approx {N : NormalizedLocalIsometry n}
    (D : PartialGraphSwapData N)
    {w : Fin n → Fin n → Fin n → Coord n → ℝ}
    (hw : ∀ γ j k : Fin n,
      MemLp (w γ j k) 2 (volume.restrict (ball (0 : Coord n) (D.r / 4))) ∧
      HasWeakPartial (partialDeriv j (fun z => D.H z γ)) (w γ j k) k
        (ball (0 : Coord n) (D.r / 4))) :
    Nonempty (MollifiedSwapApprox D) := by
  let r₀ : ℝ := D.r / 4
  have hr₀ : 0 < r₀ := div_pos D.hr (by norm_num)
  have hr₀_lt_Dr : r₀ < D.r := by dsimp only [r₀]; linarith [D.hr]
  have hE_sum : D.E_pos + D.E_neg = 1 := by
    rw [D.hE_pos_def, D.hE_neg_def]; ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> norm_num
    · simp [h]
  have hEp_sq : D.E_pos * D.E_pos = D.E_pos := by
    rw [D.hE_pos_def]; simp only [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> norm_num
  have hEn_sq : D.E_neg * D.E_neg = D.E_neg := by
    rw [D.hE_neg_def]; simp only [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> norm_num
  have hEpEn : D.E_pos * D.E_neg = 0 := by
    rw [D.hE_pos_def, D.hE_neg_def]; simp only [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.zero_apply]; split_ifs <;> norm_num
  have hEnEp : D.E_neg * D.E_pos = 0 := by
    rw [D.hE_pos_def, D.hE_neg_def]; simp only [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.zero_apply]; split_ifs <;> norm_num
  have hEp_norm : ‖matCLM D.E_pos‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have h1 : matCLM D.E_pos v i = @ite ℝ (N.P i) (N.decP i) (v i) 0 := by
      simp [matCLM_apply, D.hE_pos_def, Matrix.diagonal_apply]
    rw [h1]
    split_ifs <;> simp [Real.norm_eq_abs, sq_nonneg]
  have hρ_ex : ∃ ρ ∈ Ioo (0 : ℝ) (min (r₀ / 2) N.R_dom),
      ∀ z ∈ closedBall (0 : Coord n) ρ,
        ∑ i : Fin n, ∑ j : Fin n, |jacMat D.H z i j - (1 : Mat n) i j| ≤ 1 / 4 := by
    have hc : ContinuousAt (fun z => ∑ i : Fin n, ∑ j : Fin n,
        |jacMat D.H z i j - (1 : Mat n) i j|) 0 := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      have h1 := (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp D.hH_cd i) j).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self D.hr))
      exact (h1.sub continuousAt_const).abs
    obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.continuousAt_iff.mp hc (1 / 4) (by norm_num)
    let ρ := min (ρ₁ / 2) (min (r₀ / 2) N.R_dom / 2)
    refine ⟨ρ, ⟨lt_min (half_pos hρ₁) (half_pos (lt_min (half_pos hr₀) N.hR_dom)),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self (lt_min (half_pos hr₀) N.hR_dom))⟩,
      fun z hz => ?_⟩
    have hz₁ : z ∈ ball (0 : Coord n) ρ₁ :=
      closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₁)) hz
    have h1 := (hball hz₁).le
    have h0 : ∑ i : Fin n, ∑ j : Fin n, |jacMat D.H 0 i j - (1 : Mat n) i j| = 0 := by
      simp [D.hH_jac0]
    rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)] at h1
    exact h1
  obtain ⟨ρ, ⟨hρ_pos, hρ_lt⟩, hH_near1⟩ := hρ_ex
  have hρ_lt_r₀2 : ρ < r₀ / 2 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρ_lt_Rdom : ρ < N.R_dom := lt_of_lt_of_le hρ_lt (min_le_right _ _)
  let H₀ : Fin n → Coord n → ℝ := fun γ => (ball (0 : Coord n) r₀).indicator (fun z => D.H z γ)
  let dH₀ : Fin n → Fin n → Coord n → ℝ := fun γ j =>
    (ball (0 : Coord n) r₀).indicator (partialDeriv j (fun z => D.H z γ))
  let w₀ : Fin n → Fin n → Fin n → Coord n → ℝ := fun γ j k =>
    (ball (0 : Coord n) r₀).indicator (w γ j k)
  have hH₀_int : ∀ γ, Integrable (H₀ γ) volume := fun γ => by
    have hc := (ContDiffOn.coord_iff.mp D.hH_cd γ).continuousOn.mono
      (closedBall_subset_ball hr₀_lt_Dr)
    exact IntegrableOn.integrable_indicator
      ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      measurableSet_ball
  have hdH₀_int : ∀ γ j, Integrable (dH₀ γ j) volume := fun γ j => by
    have hc := (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp D.hH_cd γ) j).mono
      (closedBall_subset_ball hr₀_lt_Dr)
    exact IntegrableOn.integrable_indicator
      ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      measurableSet_ball
  have hw₀_int : ∀ γ j k, Integrable (w₀ γ j k) volume := fun γ j k => by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Coord n) r₀)) :=
      ⟨by simp [measure_ball_lt_top]⟩
    exact IntegrableOn.integrable_indicator ((hw γ j k).1.integrable one_le_two) measurableSet_ball
  have hH₀_weak : ∀ γ j, HasWeakPartial (H₀ γ) (dH₀ γ j) j (ball 0 r₀) := by
    intro γ j φ hφ hsupp hsub
    have h1 : (fun z => H₀ γ z * partialDeriv j φ z) = fun z => D.H z γ * partialDeriv j φ z := by
      ext z
      by_cases hz : z ∈ ball (0 : Coord n) r₀
      · simp [H₀, indicator_of_mem hz]
      · have hnot : z ∉ tsupport φ := fun hm => hz (hsub hm)
        have hev : φ =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hpd0 : partialDeriv j φ z = 0 := by
          rw [partialDeriv_congr_of_eventuallyEq hev j]; simp [partialDeriv]
        simp [H₀, indicator_of_notMem hz, hpd0]
    have h2 : (fun z => dH₀ γ j z * φ z) = fun z => partialDeriv j (fun y => D.H y γ) z * φ z := by
      ext z
      by_cases hz : z ∈ ball (0 : Coord n) r₀
      · simp [dH₀, indicator_of_mem hz]
      · simp [dH₀, indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport fun hm => hz (hsub hm)]
    rw [h1, h2]
    exact integral_mul_partialDeriv_eq_neg isOpen_ball
      ((ContDiffOn.coord_iff.mp D.hH_cd γ).mono (ball_subset_ball hr₀_lt_Dr.le))
      (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp hsub j
  have hdH₀_weak : ∀ γ j k, HasWeakPartial (dH₀ γ j) (w₀ γ j k) k (ball 0 r₀) := by
    intro γ j k φ hφ hsupp hsub
    have h1 : (fun z => dH₀ γ j z * partialDeriv k φ z) =
        fun z => partialDeriv j (fun y => D.H y γ) z * partialDeriv k φ z := by
      ext z
      by_cases hz : z ∈ ball (0 : Coord n) r₀
      · simp [dH₀, indicator_of_mem hz]
      · have hnot : z ∉ tsupport φ := fun hm => hz (hsub hm)
        have hev : φ =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hpd0 : partialDeriv k φ z = 0 := by
          rw [partialDeriv_congr_of_eventuallyEq hev k]; simp [partialDeriv]
        simp [dH₀, indicator_of_notMem hz, hpd0]
    have h2 : (fun z => w₀ γ j k z * φ z) = fun z => w γ j k z * φ z := by
      ext z
      by_cases hz : z ∈ ball (0 : Coord n) r₀
      · simp [w₀, indicator_of_mem hz]
      · simp [w₀, indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport fun hm => hz (hsub hm)]
    rw [h1, h2]
    exact (hw γ j k).2 φ hφ hsupp hsub
  let ε : ℕ → ℝ := fun m => (r₀ / 4) / ((m : ℝ) + 1)
  have hε_pos : ∀ m, 0 < ε m := fun m => by positivity
  have hε_le : ∀ m, ε m ≤ r₀ / 4 := fun m =>
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, div_eq_mul_inv] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r₀ / 4)
  let Hm : ℕ → Coord n → Coord n := fun m z => ofVec (fun γ => mollify (hε_pos m) (H₀ γ) z)
  have hHm_cd : ∀ m, ContDiff ℝ ∞ (Hm m) := fun m => by
    rw [← contDiffOn_univ, ContDiffOn.coord_iff]
    exact fun γ => (mollify_contDiff (hε_pos m) (hH₀_int γ).locallyIntegrable).contDiffOn
  have hρ_eps : ∀ m, ∀ z ∈ closedBall (0 : Coord n) ρ, closedBall z (ε m) ⊆ ball (0 : Coord n) r₀ := by
    intro m z hz y hy
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball, dist_zero_right]
    have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
    linarith [hε_le m]
  have hjac_Hm : ∀ m, ∀ z ∈ closedBall (0 : Coord n) ρ, ∀ γ j,
      jacMat (Hm m) z γ j = mollify (hε_pos m) (dH₀ γ j) z := fun m z hz γ j =>
    partialDeriv_mollify_of_hasWeakPartial (hε_pos m) (hH₀_int γ).locallyIntegrable
      (hH₀_weak γ j) (hρ_eps m z hz)
  have hhess_Hm : ∀ m, ∀ z ∈ ball (0 : Coord n) ρ, ∀ γ j k,
      partialDeriv k (fun y => jacMat (Hm m) y γ j) z = mollify (hε_pos m) (w₀ γ j k) z := by
    intro m z hz γ j k
    have hev : (fun y => jacMat (Hm m) y γ j) =ᶠ[𝓝 z] mollify (hε_pos m) (dH₀ γ j) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact hjac_Hm m y (ball_subset_closedBall hy) γ j
    rw [partialDeriv_congr_of_eventuallyEq hev k]
    exact partialDeriv_mollify_of_hasWeakPartial (hε_pos m) (hdH₀_int γ j).locallyIntegrable
      (hdH₀_weak γ j k) (hρ_eps m z (ball_subset_closedBall hz))
  let CW_sq : ℝ := ∑ γ : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    ∫ z in ball (0 : Coord n) r₀, (w γ j k z) ^ 2
  have hCW_nn : 0 ≤ CW_sq := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hhess_L2 : ∀ m γ j k,
      ∫ z in ball (0 : Coord n) ρ, (partialDeriv k (fun y => jacMat (Hm m) y γ j) z) ^ 2 ≤ CW_sq := by
    intro m γ j k
    have hρ_plus : ρ + ε m ≤ r₀ := by linarith [hε_le m]
    have heq_moll : ∀ z ∈ ball (0 : Coord n) ρ,
        mollify (hε_pos m) (w₀ γ j k) z =
          mollify (hε_pos m) ((ball (0 : Coord n) (ρ + ε m)).indicator (w γ j k)) z := fun z hz => by
      refine mollify_eq_of_eqOn (hε_pos m) fun y hy => ?_
      have hy_sub : y ∈ ball (0 : Coord n) (ρ + ε m) := by
        rw [mem_ball, dist_zero_right] at hz ⊢; rw [mem_ball, dist_eq_norm] at hy
        have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
        linarith
      simp [w₀, indicator_of_mem hy_sub, indicator_of_mem (ball_subset_ball hρ_plus hy_sub)]
    calc ∫ z in ball (0 : Coord n) ρ, (partialDeriv k (fun y => jacMat (Hm m) y γ j) z) ^ 2
        = ∫ z in ball (0 : Coord n) ρ,
            (mollify (hε_pos m) ((ball (0 : Coord n) (ρ + ε m)).indicator (w γ j k)) z) ^ 2 := by
          refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
          rw [hhess_Hm m z hz γ j k, heq_moll z hz]
      _ ≤ ∫ z in ball (0 : Coord n) (ρ + ε m), (w γ j k z) ^ 2 :=
          setIntegral_mollify_sq_le (hε_pos m) hρ_pos
            ((hw γ j k).1.mono_measure (Measure.restrict_mono (ball_subset_ball hρ_plus) le_rfl))
      _ ≤ ∫ z in ball (0 : Coord n) r₀, (w γ j k z) ^ 2 :=
          setIntegral_mono_set (hw γ j k).1.integrable_sq
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall fun _ h => ball_subset_ball hρ_plus h)
      _ ≤ CW_sq := by
          refine le_trans (Finset.single_le_sum (fun _ _ => setIntegral_nonneg measurableSet_ball
            fun _ _ => sq_nonneg _) (Finset.mem_univ k)) ?_
          refine le_trans (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
            setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _) (Finset.mem_univ j)) ?_
          exact Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg
            fun _ _ => setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _) (Finset.mem_univ γ)
  have hHm_unif : ∀ γ, TendstoUniformlyOn (fun m z => Hm m z γ) (fun z => D.H z γ) atTop
      (closedBall 0 ρ) := fun γ =>
    mollify_tendstoUniformlyOn isOpen_ball (isCompact_closedBall _ _)
      (closedBall_subset_ball (by linarith))
      ((ContDiffOn.coord_iff.mp D.hH_cd γ).continuousOn.mono
        (ball_subset_ball hr₀_lt_Dr.le))
      (fun z hz => indicator_of_mem hz _) (hH₀_int γ).aestronglyMeasurable hε_pos hε_lim
  have hjac_Hm_unif : ∀ γ j, TendstoUniformlyOn (fun m z => jacMat (Hm m) z γ j)
      (fun z => jacMat D.H z γ j) atTop (closedBall 0 ρ) := fun γ j =>
    (mollify_tendstoUniformlyOn isOpen_ball (isCompact_closedBall _ _)
      (closedBall_subset_ball (by linarith))
      ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp D.hH_cd γ) j).mono
        (ball_subset_ball hr₀_lt_Dr.le))
      (fun z hz => indicator_of_mem hz _) (hdH₀_int γ j).aestronglyMeasurable hε_pos hε_lim).congr
      (Eventually.of_forall fun m z hz => (hjac_Hm m z hz γ j).symm)
  let Ψ : Coord n → Coord n := fun z => matCLM D.E_pos (D.H z) + matCLM D.E_neg z
  let Ψm : ℕ → Coord n → Coord n := fun m z => matCLM D.E_pos (Hm m z) + matCLM D.E_neg z
  have hΨ_eq : ∀ z ∈ ball (0 : Coord n) D.r, Ψ z = D.Φ_inv z := by
    intro z hz
    have hΦz : matCLM D.E_pos (N.f (D.Φ_inv z)) + matCLM D.E_neg (D.Φ_inv z) = z := by
      simpa [D.hΦ_def] using D.hΦ_right_inv z hz
    dsimp only [Ψ]
    rw [D.hH_def z, map_add, ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEp_sq,
      ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEpEn]
    have hEnz : matCLM D.E_neg z = matCLM D.E_neg (D.Φ_inv z) := by
      have h1 := congrArg (matCLM D.E_neg) hΦz.symm
      rw [map_add, ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEnEp,
        ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEn_sq, matCLM_zero, zero_add] at h1
      exact h1
    simp only [hEnz, matCLM_zero, add_zero, ← matCLM_add, hE_sum, matCLM_one,
      ContinuousLinearMap.id_apply]
  have hΨm_cd : ∀ m, ContDiff ℝ ∞ (Ψm m) := fun m =>
    ((matCLM D.E_pos).contDiff.comp (hHm_cd m)).add (matCLM D.E_neg).contDiff
  have hN0_ex : ∃ N₀ : ℕ, ∀ m ≥ N₀,
      ‖Ψm m 0‖ ≤ ρ / 8 ∧
      ∀ z ∈ closedBall (0 : Coord n) ρ,
        ∑ i : Fin n, ∑ j : Fin n, |jacMat (Hm m) z i j - (1 : Mat n) i j| ≤ 1 / 2 := by
    have h1 : ∃ N1 : ℕ, ∀ m ≥ N1, ‖Ψm m 0‖ ≤ ρ / 8 := by
      have hlim : Tendsto (fun m => Ψm m 0) atTop (𝓝 0) := by
        have hHm0 : Tendsto (fun m => Hm m 0) atTop (𝓝 0) := by
          have heq : (fun m => Hm m 0) = fun m => ∑ γ : Fin n, (Hm m 0 γ) • eVec γ := by
            ext m i; exact congrArg (fun v : Coord n => v i) (coord_eq_sum_eVec (Hm m 0))
          rw [heq]
          have h0 : (0 : Coord n) = ∑ γ : Fin n, (D.H 0 γ) • eVec γ := by
            rw [D.hH_zero]; simp
          conv_rhs => rw [h0]
          exact tendsto_finsetSum _ fun γ _ =>
            ((hHm_unif γ).tendsto_at (mem_closedBall_self hρ_pos.le)).smul tendsto_const_nhds
        simpa [Ψm, Function.comp_def] using ((matCLM D.E_pos).continuous.tendsto 0).comp hHm0
      obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hlim (ρ / 8) (by positivity))
      exact ⟨N1, fun m hm => by simpa [dist_zero_right] using (hN1 m hm).le⟩
    have h2 : ∃ N2 : ℕ, ∀ m ≥ N2, ∀ z ∈ closedBall (0 : Coord n) ρ,
        ∑ i : Fin n, ∑ j : Fin n, |jacMat (Hm m) z i j - (1 : Mat n) i j| ≤ 1 / 2 := by
      have hpair : ∀ p : Fin n × Fin n, ∃ Np : ℕ, ∀ m ≥ Np, ∀ z ∈ closedBall (0 : Coord n) ρ,
          |jacMat (Hm m) z p.1 p.2 - jacMat D.H z p.1 p.2| ≤ 1 / (4 * ((n : ℝ) ^ 2 + 1)) := by
        intro ⟨i, j⟩
        obtain ⟨Np, hNp⟩ := (Metric.tendstoUniformlyOn_iff.mp (hjac_Hm_unif i j)
          (1 / (4 * ((n : ℝ) ^ 2 + 1))) (by positivity)).exists_forall_of_atTop
        exact ⟨Np, fun m hm z hz => by
          simpa [Real.dist_eq, abs_sub_comm] using (hNp m hm z hz).le⟩
      choose Np hNp using hpair
      refine ⟨Finset.univ.sup Np, fun m hm z hz => ?_⟩
      have hdiff_sum : ∑ i : Fin n, ∑ j : Fin n, |jacMat (Hm m) z i j - jacMat D.H z i j| ≤ 1 / 4 := by
        calc ∑ i : Fin n, ∑ j : Fin n, |jacMat (Hm m) z i j - jacMat D.H z i j|
            ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 / (4 * ((n : ℝ) ^ 2 + 1))) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                hNp (i, j) m (le_trans (Finset.le_sup (Finset.mem_univ (i, j))) hm) z hz
          _ = (n : ℝ) ^ 2 / (4 * ((n : ℝ) ^ 2 + 1)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have htri : ∑ i : Fin n, ∑ j : Fin n, |jacMat (Hm m) z i j - (1 : Mat n) i j| ≤
          (∑ i : Fin n, ∑ j : Fin n, |jacMat (Hm m) z i j - jacMat D.H z i j|) +
          ∑ i : Fin n, ∑ j : Fin n, |jacMat D.H z i j - (1 : Mat n) i j| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        simpa using abs_add_le (jacMat (Hm m) z i j - jacMat D.H z i j) (jacMat D.H z i j - (1 : Mat n) i j)
      linarith [hH_near1 z hz]
    obtain ⟨N1, hN1⟩ := h1; obtain ⟨N2, hN2⟩ := h2
    exact ⟨max N1 N2, fun m hm => ⟨hN1 m (le_trans (le_max_left _ _) hm),
      hN2 m (le_trans (le_max_right _ _) hm)⟩⟩
  obtain ⟨N₀, hN0⟩ := hN0_ex
  exact ⟨{
    ρ := ρ
    hρ_pos := hρ_pos
    hρ_lt_r₀2 := hρ_lt_r₀2
    hρ_lt_Rdom := hρ_lt_Rdom
    hE_sum := hE_sum
    hEp_sq := hEp_sq
    hEn_sq := hEn_sq
    hEpEn := hEpEn
    hEnEp := hEnEp
    hEp_norm := hEp_norm
    hH_near1 := hH_near1
    Hm := Hm
    hHm_cd := hHm_cd
    CW_sq := CW_sq
    hCW_nn := hCW_nn
    hhess_L2 := hhess_L2
    hHm_unif := hHm_unif
    hjac_Hm_unif := hjac_Hm_unif
    Ψ := Ψ
    Ψm := Ψm
    hΨ_def := fun _ => rfl
    hΨm_def := fun _ _ => rfl
    hΨ_eq := hΨ_eq
    hΨm_cd := hΨm_cd
    N₀ := N₀
    hN0 := hN0
  }⟩
private structure InvertedSwapApprox {N : NormalizedLocalIsometry n}
    {D : PartialGraphSwapData N} (A : MollifiedSwapApprox D) where
  Φm : ℕ → Coord n → Coord n
  fm : ℕ → Coord n → Coord n
  hfm_def : ∀ m x, fm m x = matCLM D.E_pos (Φm m x) + matCLM D.E_neg (A.Hm m (Φm m x))
  hjac_Ψm : ∀ m z, jacMat (A.Ψm m) z = D.E_pos * jacMat (A.Hm m) z + D.E_neg
  hΦm_in_ball : ∀ m ≥ A.N₀, ∀ x ∈ closedBall (0 : Coord n) (A.ρ / 4), Φm m x ∈ ball (0 : Coord n) A.ρ
  hΦm_right : ∀ m ≥ A.N₀, ∀ x ∈ closedBall (0 : Coord n) (A.ρ / 4), A.Ψm m (Φm m x) = x
  hΨm_inj : ∀ m ≥ A.N₀, ∀ z₁ ∈ closedBall (0 : Coord n) A.ρ, ∀ z₂ ∈ closedBall (0 : Coord n) A.ρ,
    A.Ψm m z₁ = A.Ψm m z₂ → z₁ = z₂
  hΦ_good : ∀ x ∈ closedBall (0 : Coord n) (A.ρ / 4), D.Φ x ∈ ball (0 : Coord n) A.ρ ∧ A.Ψ (D.Φ x) = x
  hΦm_unif : TendstoUniformlyOn Φm D.Φ atTop (closedBall 0 (A.ρ / 4))
  hΦm_cd : ∀ m ≥ A.N₀, ContDiffOn ℝ ∞ (Φm m) (ball 0 (A.ρ / 4))
  hjac_Φm_inv : ∀ m ≥ A.N₀, ∀ x ∈ ball (0 : Coord n) (A.ρ / 4),
    jacMat (A.Ψm m) (Φm m x) * jacMat (Φm m) x = 1
  hΦm_lip_bound : ∀ m ≥ A.N₀, ∀ x ∈ ball (0 : Coord n) (A.ρ / 4),
    ∀ i j : Fin n, |jacMat (Φm m) x i j| ≤ 2
  hHm_jac_bd : ∀ m ≥ A.N₀, ∀ z ∈ closedBall (0 : Coord n) A.ρ,
    ∀ i j : Fin n, |jacMat (A.Hm m) z i j| ≤ 2
  M_det : ℝ
  hM_det_pos : 0 < M_det
  hΦm_det_ge : ∀ m ≥ A.N₀, ∀ x ∈ ball (0 : Coord n) (A.ρ / 4),
    M_det⁻¹ ≤ |(fderiv ℝ (Φm m) x).toLinearMap.det|
  hfm_cd : ∀ m ≥ A.N₀, ContDiffOn ℝ ∞ (fm m) (ball 0 (A.ρ / 4))
  hf_eq_swap : ∀ x ∈ ball (0 : Coord n) (A.ρ / 4),
    N.f x = matCLM D.E_pos (D.Φ x) + matCLM D.E_neg (D.H (D.Φ x))
private structure FixedPointSwapApprox {N : NormalizedLocalIsometry n}
    {D : PartialGraphSwapData N} (A : MollifiedSwapApprox D) where
  Φm : ℕ → Coord n → Coord n
  hjac_Ψm : ∀ m z, jacMat (A.Ψm m) z = D.E_pos * jacMat (A.Hm m) z + D.E_neg
  hΨm_contr_deriv : ∀ m ≥ A.N₀, ∀ z ∈ closedBall (0 : Coord n) A.ρ,
    ‖fderiv ℝ (fun y => y - A.Ψm m y) z‖ ≤ 1 / 2
  hΦm_in_ball : ∀ m ≥ A.N₀, ∀ x ∈ closedBall (0 : Coord n) (A.ρ / 4),
    Φm m x ∈ ball (0 : Coord n) A.ρ
  hΦm_right : ∀ m ≥ A.N₀, ∀ x ∈ closedBall (0 : Coord n) (A.ρ / 4), A.Ψm m (Φm m x) = x
  hΨm_inj : ∀ m ≥ A.N₀, ∀ z₁ ∈ closedBall (0 : Coord n) A.ρ,
    ∀ z₂ ∈ closedBall (0 : Coord n) A.ρ, A.Ψm m z₁ = A.Ψm m z₂ → z₁ = z₂
  hΦ_good : ∀ x ∈ closedBall (0 : Coord n) (A.ρ / 4),
    D.Φ x ∈ ball (0 : Coord n) A.ρ ∧ A.Ψ (D.Φ x) = x
  hΦm_unif : TendstoUniformlyOn Φm D.Φ atTop (closedBall (0 : Coord n) (A.ρ / 4))
private lemma swap_contraction_derivs {N : NormalizedLocalIsometry n}
    {D : PartialGraphSwapData N} (A : MollifiedSwapApprox D) :
    (∀ m z, jacMat (A.Ψm m) z = D.E_pos * jacMat (A.Hm m) z + D.E_neg) ∧
    (∀ m ≥ A.N₀, ∀ z ∈ closedBall (0 : Coord n) A.ρ,
      ‖fderiv ℝ (fun y => y - A.Ψm m y) z‖ ≤ 1 / 2) ∧
    (∀ m ≥ A.N₀, ∀ z₁ ∈ closedBall (0 : Coord n) A.ρ, ∀ z₂ ∈ closedBall (0 : Coord n) A.ρ,
      ‖(z₁ - A.Ψm m z₁) - (z₂ - A.Ψm m z₂)‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖) ∧
    (∀ z₁ ∈ closedBall (0 : Coord n) A.ρ, ∀ z₂ ∈ closedBall (0 : Coord n) A.ρ,
      ‖(z₁ - A.Ψ z₁) - (z₂ - A.Ψ z₂)‖ ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖) := by
  have hρ_lt_Dr : A.ρ < D.r := by linarith [A.hρ_lt_r₀2, D.hr]
  have hΨ_fun : A.Ψ = fun z => matCLM D.E_pos (D.H z) + matCLM D.E_neg z := funext A.hΨ_def
  have hΨm_fun : ∀ m, A.Ψm m = fun z => matCLM D.E_pos (A.Hm m z) + matCLM D.E_neg z :=
    fun m => funext (A.hΨm_def m)
  have hjac_Ψm : ∀ m z, jacMat (A.Ψm m) z = D.E_pos * jacMat (A.Hm m) z + D.E_neg := by
    intro m z
    have hfd : HasFDerivAt (A.Ψm m)
        ((matCLM D.E_pos).comp (fderiv ℝ (A.Hm m) z) + matCLM D.E_neg) z := by
      rw [hΨm_fun m]
      exact ((matCLM D.E_pos).hasFDerivAt.comp z
        ((A.hHm_cd m).differentiable (by simp) z).hasFDerivAt).fun_add
        (matCLM D.E_neg).hasFDerivAt
    ext i j
    rw [jacMat_eq_of_hasFDerivAt hfd i j,
      fderiv_eq_matCLM_jacMat ((A.hHm_cd m).differentiable (by simp) z), ← matCLM_mul]
    simp [matCLM_eVec, Matrix.add_apply]
  have hΨm_contr_deriv : ∀ m ≥ A.N₀, ∀ z ∈ closedBall (0 : Coord n) A.ρ,
      ‖fderiv ℝ (fun y => y - A.Ψm m y) z‖ ≤ 1 / 2 := by
    intro m hm z hz
    have hfd : HasFDerivAt (fun y => y - A.Ψm m y)
        (ContinuousLinearMap.id ℝ (Coord n) - fderiv ℝ (A.Ψm m) z) z :=
      (hasFDerivAt_id z).fun_sub ((A.hΨm_cd m).differentiable (by simp) z).hasFDerivAt
    rw [hfd.fderiv, fderiv_eq_matCLM_jacMat ((A.hΨm_cd m).differentiable (by simp) z), hjac_Ψm m z]
    have hsub_eq : ContinuousLinearMap.id ℝ (Coord n) -
        matCLM (D.E_pos * jacMat (A.Hm m) z + D.E_neg) =
        (matCLM D.E_pos).comp (matCLM (1 - jacMat (A.Hm m) z)) := by
      ext v i
      simp only [_root_.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, ← matCLM_mul, Matrix.mul_sub, Matrix.mul_one]
      have h1 : v i - matCLM (D.E_pos * jacMat (A.Hm m) z + D.E_neg) v i =
          matCLM (1 - (D.E_pos * jacMat (A.Hm m) z + D.E_neg)) v i := by
        have hv : v i = matCLM (1 : Mat n) v i := by rw [matCLM_one]; rfl
        rw [hv]; simp [matCLM_apply, sub_mul, Finset.sum_sub_distrib]
      have h2 : (1 : Mat n) - (D.E_pos * jacMat (A.Hm m) z + D.E_neg) =
          D.E_pos - D.E_pos * jacMat (A.Hm m) z := by rw [← A.hE_sum]; abel
      change v i - matCLM (D.E_pos * jacMat (A.Hm m) z + D.E_neg) v i = _
      rw [h1, h2]
    rw [hsub_eq]
    calc ‖(matCLM D.E_pos).comp (matCLM (1 - jacMat (A.Hm m) z))‖
        ≤ ‖matCLM D.E_pos‖ * ‖matCLM (1 - jacMat (A.Hm m) z)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (∑ i : Fin n, ∑ j : Fin n, |(1 - jacMat (A.Hm m) z) i j|) :=
          mul_le_mul A.hEp_norm (norm_matCLM_le _) (norm_nonneg _) zero_le_one
      _ = ∑ i : Fin n, ∑ j : Fin n, |jacMat (A.Hm m) z i j - (1 : Mat n) i j| := by
          rw [one_mul]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp [abs_sub_comm]
      _ ≤ 1 / 2 := (A.hN0 m hm).2 z hz
  have hΨ_contr_deriv : ∀ z ∈ closedBall (0 : Coord n) A.ρ,
      ‖fderiv ℝ (fun y => y - A.Ψ y) z‖ ≤ 1 / 4 := by
    intro z hz
    have hz_in : z ∈ ball (0 : Coord n) D.r := closedBall_subset_ball hρ_lt_Dr hz
    have hH_diff : DifferentiableAt ℝ D.H z :=
      (D.hH_cd.differentiableOn one_ne_zero z hz_in).differentiableAt (isOpen_ball.mem_nhds hz_in)
    have hΨ_fd : HasFDerivAt A.Ψ ((matCLM D.E_pos).comp (fderiv ℝ D.H z) + matCLM D.E_neg) z := by
      rw [hΨ_fun]
      exact ((matCLM D.E_pos).hasFDerivAt.comp z hH_diff.hasFDerivAt).fun_add
        (matCLM D.E_neg).hasFDerivAt
    have hfd : HasFDerivAt (fun y => y - A.Ψ y)
        (ContinuousLinearMap.id ℝ (Coord n) -
          ((matCLM D.E_pos).comp (fderiv ℝ D.H z) + matCLM D.E_neg)) z :=
      (hasFDerivAt_id z).fun_sub hΨ_fd
    rw [hfd.fderiv, fderiv_eq_matCLM_jacMat hH_diff, ← matCLM_mul]
    have hsub_eq : ContinuousLinearMap.id ℝ (Coord n) -
        (matCLM (D.E_pos * jacMat D.H z) + matCLM D.E_neg) =
        (matCLM D.E_pos).comp (matCLM (1 - jacMat D.H z)) := by
      ext v i
      simp only [_root_.sub_apply, ContinuousLinearMap.id_apply,
        _root_.add_apply, ContinuousLinearMap.comp_apply, ← matCLM_mul,
        Matrix.mul_sub, Matrix.mul_one]
      have h1 : v i - (matCLM (D.E_pos * jacMat D.H z) v i + matCLM D.E_neg v i) =
          matCLM (1 - (D.E_pos * jacMat D.H z + D.E_neg)) v i := by
        have hv : v i = matCLM (1 : Mat n) v i := by rw [matCLM_one]; rfl
        rw [hv]; simp [matCLM_apply, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h2 : (1 : Mat n) - (D.E_pos * jacMat D.H z + D.E_neg) =
          D.E_pos - D.E_pos * jacMat D.H z := by rw [← A.hE_sum]; abel
      change v i - (matCLM (D.E_pos * jacMat D.H z) v i + matCLM D.E_neg v i) = _
      rw [h1, h2]
    rw [hsub_eq]
    calc ‖(matCLM D.E_pos).comp (matCLM (1 - jacMat D.H z))‖
        ≤ ‖matCLM D.E_pos‖ * ‖matCLM (1 - jacMat D.H z)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (∑ i : Fin n, ∑ j : Fin n, |(1 - jacMat D.H z) i j|) :=
          mul_le_mul A.hEp_norm (norm_matCLM_le _) (norm_nonneg _) zero_le_one
      _ = ∑ i : Fin n, ∑ j : Fin n, |jacMat D.H z i j - (1 : Mat n) i j| := by
          rw [one_mul]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp [abs_sub_comm]
      _ ≤ 1 / 4 := A.hH_near1 z hz
  refine ⟨hjac_Ψm, hΨm_contr_deriv, ?_, ?_⟩
  · intro m hm z₁ hz₁ z₂ hz₂
    exact (convex_closedBall (0 : Coord n) A.ρ).norm_image_sub_le_of_norm_fderiv_le
      (f := fun y => y - A.Ψm m y)
      (fun z _ => differentiableAt_id.fun_sub ((A.hΨm_cd m).differentiable (by simp) z))
      (fun z hz => hΨm_contr_deriv m hm z hz) hz₂ hz₁
  · intro z₁ hz₁ z₂ hz₂
    exact (convex_closedBall (0 : Coord n) A.ρ).norm_image_sub_le_of_norm_fderiv_le
      (f := fun y => y - A.Ψ y)
      (fun z hz => by
        have hz_in : z ∈ ball (0 : Coord n) D.r := closedBall_subset_ball hρ_lt_Dr hz
        rw [hΨ_fun]
        exact differentiableAt_id.fun_sub (((matCLM D.E_pos).differentiableAt.comp z
          ((D.hH_cd.differentiableOn one_ne_zero z hz_in).differentiableAt
            (isOpen_ball.mem_nhds hz_in))).fun_add (matCLM D.E_neg).differentiableAt))
      (fun z hz => hΨ_contr_deriv z hz) hz₂ hz₁
private lemma exists_fixedPoint_swap_approx {N : NormalizedLocalIsometry n}
    {D : PartialGraphSwapData N} (A : MollifiedSwapApprox D) :
    Nonempty (FixedPointSwapApprox A) := by
  classical
  obtain ⟨hjac_Ψm, hΨm_contr_deriv, hΨm_lip, hΨ_lip⟩ := swap_contraction_derivs A
  have hρ_lt_Dr : A.ρ < D.r := by linarith [A.hρ_lt_r₀2, D.hr]
  let ρ := A.ρ; let hρ_pos := A.hρ_pos; let N₀ := A.N₀
  let Ψ := A.Ψ; let Ψm := A.Ψm; let hΨ_eq := A.hΨ_eq; let hN0 := A.hN0
  let Bρ := closedBall (0 : Coord n) ρ
  have : CompleteSpace Bρ := isClosed_closedBall.completeSpace_coe
  have : Nonempty Bρ := ⟨⟨0, mem_closedBall_self hρ_pos.le⟩⟩
  have hTm_mem : ∀ m ≥ N₀, ∀ x ∈ closedBall (0 : Coord n) (ρ / 4), ∀ z : Bρ,
      x + (z.1 - Ψm m z.1) ∈ Bρ := by
    intro m hm x hx z
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    have hz0 := hΨm_lip m hm z.1 z.2 0 (mem_closedBall_self hρ_pos.le)
    rw [sub_zero] at hz0
    have hz_le : ‖z.1‖ ≤ ρ := mem_closedBall_zero_iff.mp z.2
    have h0_le : ‖Ψm m 0‖ ≤ ρ / 8 := (hN0 m hm).1
    have hsplit : x + (z.1 - Ψm m z.1) =
        x + ((z.1 - Ψm m z.1) - (0 - Ψm m 0)) - Ψm m 0 := by abel
    rw [hsplit]
    have htri : ‖x + ((z.1 - Ψm m z.1) - (0 - Ψm m 0)) - Ψm m 0‖ ≤
        ‖x‖ + ‖(z.1 - Ψm m z.1) - (0 - Ψm m 0)‖ + ‖Ψm m 0‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [hx, hz0, hz_le, h0_le, htri, hρ_pos]
  have hTm_contr : ∀ m (hm : m ≥ N₀), ∀ x (hx : x ∈ closedBall (0 : Coord n) (ρ / 4)),
      ContractingWith (1 / 2 : NNReal)
        (fun z : Bρ => (⟨x + (z.1 - Ψm m z.1), hTm_mem m hm x hx z⟩ : Bρ)) := by
    intro m hm x hx
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
    change dist (x + (z₁.1 - Ψm m z₁.1)) (x + (z₂.1 - Ψm m z₂.1)) ≤ (1 / 2 : ℝ) * dist z₁.1 z₂.1
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
    exact hΨm_lip m hm z₁.1 z₁.2 z₂.1 z₂.2
  let Φm : ℕ → Coord n → Coord n := fun m x =>
    if hm : m ≥ N₀ then
      if hx : x ∈ closedBall (0 : Coord n) (ρ / 4) then
        ((hTm_contr m hm x hx).fixedPoint _).1
      else 0
    else 0
  have hΦm_in_ball : ∀ m ≥ N₀, ∀ x ∈ closedBall (0 : Coord n) (ρ / 4),
      Φm m x ∈ ball (0 : Coord n) ρ := by
    intro m hm x hx
    simp only [Φm, dif_pos hm, dif_pos hx]
    let z := (hTm_contr m hm x hx).fixedPoint _
    have hfp : z.1 = x + (z.1 - Ψm m z.1) := by
      have h := congrArg Subtype.val ((hTm_contr m hm x hx).fixedPoint_isFixedPt).symm
      exact h
    have hz_le : ‖z.1‖ ≤ ρ := mem_closedBall_zero_iff.mp z.2
    have hx_le : ‖x‖ ≤ ρ / 4 := mem_closedBall_zero_iff.mp hx
    have h0_le : ‖Ψm m 0‖ ≤ ρ / 8 := (hN0 m hm).1
    have hlip := hΨm_lip m hm z.1 z.2 0 (mem_closedBall_self hρ_pos.le)
    rw [sub_zero] at hlip
    have hsplit : z.1 = x + ((z.1 - Ψm m z.1) - (0 - Ψm m 0)) - Ψm m 0 := by
      conv_lhs => rw [hfp]
      abel
    rw [mem_ball, dist_zero_right, hsplit]
    have htri : ‖x + ((z.1 - Ψm m z.1) - (0 - Ψm m 0)) - Ψm m 0‖ ≤
        ‖x‖ + ‖(z.1 - Ψm m z.1) - (0 - Ψm m 0)‖ + ‖Ψm m 0‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [hx_le, hlip, hz_le, h0_le, htri, hρ_pos]
  have hΦm_right : ∀ m ≥ N₀, ∀ x ∈ closedBall (0 : Coord n) (ρ / 4),
      Ψm m (Φm m x) = x := by
    intro m hm x hx
    simp only [Φm, dif_pos hm, dif_pos hx]
    have hfp : x + (((hTm_contr m hm x hx).fixedPoint _).1 -
        Ψm m ((hTm_contr m hm x hx).fixedPoint _).1) = ((hTm_contr m hm x hx).fixedPoint _).1 :=
      congrArg Subtype.val ((hTm_contr m hm x hx).fixedPoint_isFixedPt)
    have hsub : x - Ψm m ((hTm_contr m hm x hx).fixedPoint _).1 = 0 := by
      calc x - Ψm m ((hTm_contr m hm x hx).fixedPoint _).1
          = (x + (((hTm_contr m hm x hx).fixedPoint _).1 -
              Ψm m ((hTm_contr m hm x hx).fixedPoint _).1)) -
              ((hTm_contr m hm x hx).fixedPoint _).1 := by abel
        _ = 0 := by rw [hfp, sub_self]
    exact (sub_eq_zero.mp hsub).symm
  have hΨm_inj : ∀ m ≥ N₀, ∀ z₁ ∈ Bρ, ∀ z₂ ∈ Bρ, Ψm m z₁ = Ψm m z₂ → z₁ = z₂ := by
    intro m hm z₁ hz₁ z₂ hz₂ heq
    have hlip := hΨm_lip m hm z₁ hz₁ z₂ hz₂
    dsimp only [Ψm] at heq
    rw [heq, sub_sub_sub_cancel_right] at hlip
    have h0 : ‖z₁ - z₂‖ ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hΦ_good : ∀ x ∈ closedBall (0 : Coord n) (ρ / 4),
      D.Φ x ∈ ball (0 : Coord n) ρ ∧ Ψ (D.Φ x) = x := by
    intro x hx
    have hT_mem : ∀ z : Bρ, x + (z.1 - Ψ z.1) ∈ Bρ := fun z => by
      rw [mem_closedBall, dist_zero_right] at hx ⊢
      have hlip := hΨ_lip z.1 z.2 0 (mem_closedBall_self hρ_pos.le)
      have hΨ0 : A.Ψ 0 = 0 := by simp [A.hΨ_def, D.hH_zero]
      rw [hΨ0, sub_zero, sub_zero, sub_zero] at hlip
      have hz_le : ‖z.1‖ ≤ ρ := mem_closedBall_zero_iff.mp z.2
      have h1 : ‖z.1 - A.Ψ z.1‖ ≤ (1 / 4 : ℝ) * ρ := by linarith only [hlip, hz_le]
      calc ‖x + (z.1 - Ψ z.1)‖ ≤ ‖x‖ + ‖z.1 - Ψ z.1‖ := norm_add_le _ _
        _ ≤ ρ / 4 + (1 / 4) * ρ := add_le_add hx h1
        _ ≤ ρ := by linarith only [hρ_pos]
    have hTc : ContractingWith (1 / 4 : NNReal)
        (fun z : Bρ => (⟨x + (z.1 - Ψ z.1), hT_mem z⟩ : Bρ)) :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ => by
        change dist (x + (z₁.1 - Ψ z₁.1)) (x + (z₂.1 - Ψ z₂.1)) ≤ (1 / 4 : ℝ) * dist z₁.1 z₂.1
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
        exact hΨ_lip z₁.1 z₁.2 z₂.1 z₂.2⟩
    let z := hTc.fixedPoint _
    have hfp : Ψ z.1 = x := by
      have h1 : x + (z.1 - Ψ z.1) = z.1 := congrArg Subtype.val hTc.fixedPoint_isFixedPt
      have h3 : x - Ψ z.1 = 0 := by
        calc x - Ψ z.1 = (x + (z.1 - Ψ z.1)) - z.1 := by abel
          _ = 0 := by rw [h1, sub_self]
      exact (sub_eq_zero.mp h3).symm
    have hz_ball : z.1 ∈ ball (0 : Coord n) ρ := by
      have hlip := hΨ_lip z.1 z.2 0 (mem_closedBall_self hρ_pos.le)
      have hΨ0 : A.Ψ 0 = 0 := by simp [A.hΨ_def, D.hH_zero]
      have hfp' : A.Ψ z.1 = x := hfp
      rw [hΨ0, sub_zero, sub_zero, sub_zero, hfp'] at hlip
      have hx_le : ‖x‖ ≤ ρ / 4 := mem_closedBall_zero_iff.mp hx
      have hz_le : ‖z.1‖ ≤ ρ := mem_closedBall_zero_iff.mp z.2
      have htri : ‖z.1‖ ≤ ‖z.1 - x‖ + ‖x‖ := by simpa using norm_add_le (z.1 - x) x
      rw [mem_ball, dist_zero_right]; linarith only [hlip, hx_le, hz_le, htri, hρ_pos]
    have hz_in_Dr : z.1 ∈ ball (0 : Coord n) D.r := ball_subset_ball hρ_lt_Dr.le hz_ball
    have hΦinv_z : D.Φ_inv z.1 = x := by rw [← hΨ_eq z.1 hz_in_Dr]; exact hfp
    have hΦx : D.Φ x = z.1 := by rw [← hΦinv_z, D.hΦ_right_inv z.1 hz_in_Dr]
    rw [hΦx]
    exact ⟨hz_ball, hfp⟩
  have hΦm_unif : TendstoUniformlyOn Φm D.Φ atTop (closedBall 0 (ρ / 4)) := by
    have hΨm_unif : TendstoUniformlyOn Ψm Ψ atTop Bρ := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro η hη
      have heach : ∀ γ : Fin n, ∀ᶠ m in atTop, ∀ z ∈ Bρ,
          |A.Hm m z γ - D.H z γ| < η / ((n : ℝ) + 1) := fun γ => by
        have h1 := Metric.tendstoUniformlyOn_iff.mp (A.hHm_unif γ) (η / ((n : ℝ) + 1)) (by positivity)
        filter_upwards [h1] with m hm z hz
        simpa [Real.dist_eq, abs_sub_comm] using hm z hz
      have hall : ∀ᶠ m in atTop, ∀ γ : Fin n, ∀ z ∈ Bρ,
          |A.Hm m z γ - D.H z γ| < η / ((n : ℝ) + 1) :=
        Filter.eventually_all.mpr heach
      filter_upwards [hall] with m hm z hz
      rw [dist_eq_norm, show Ψ z - Ψm m z = matCLM D.E_pos (D.H z - A.Hm m z) by
        simp only [Ψ, Ψm, A.hΨ_def, A.hΨm_def, map_sub]; abel]
      have h1 : ‖matCLM D.E_pos (D.H z - A.Hm m z)‖ ≤ ‖D.H z - A.Hm m z‖ := by
        simpa using ContinuousLinearMap.le_of_opNorm_le (matCLM D.E_pos) A.hEp_norm (D.H z - A.Hm m z)
      have h2 : ‖D.H z - A.Hm m z‖ ≤ ∑ γ : Fin n, |A.Hm m z γ - D.H z γ| := by
        have hv : D.H z - A.Hm m z = ∑ γ : Fin n, (D.H z γ - A.Hm m z γ) • eVec γ :=
          coord_eq_sum_eVec _
        rw [hv]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one, abs_sub_comm]
      have h3 : ∑ γ : Fin n, |A.Hm m z γ - D.H z γ| ≤ (n : ℝ) * (η / ((n : ℝ) + 1)) := by
        calc ∑ γ : Fin n, |A.Hm m z γ - D.H z γ|
            ≤ ∑ _γ : Fin n, (η / ((n : ℝ) + 1)) := Finset.sum_le_sum fun γ _ => (hm γ z hz).le
          _ = (n : ℝ) * (η / ((n : ℝ) + 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
      have h4 : (n : ℝ) * (η / ((n : ℝ) + 1)) < η := by
        have hlt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have heq1 : (n : ℝ) * (η / ((n : ℝ) + 1)) = ((n : ℝ) / ((n : ℝ) + 1)) * η := by ring
        nlinarith only [hlt1, heq1, hη]
      linarith
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Filter.eventually_ge_atTop N₀,
      Metric.tendstoUniformlyOn_iff.mp hΨm_unif (η / 2) (half_pos hη)] with m hm hΨ_close x hx
    have hΦx_mem : D.Φ x ∈ Bρ := ball_subset_closedBall (hΦ_good x hx).1
    have hΦm_mem : Φm m x ∈ Bρ := ball_subset_closedBall (hΦm_in_ball m hm x hx)
    have hlip := hΨm_lip m hm (Φm m x) hΦm_mem (D.Φ x) hΦx_mem
    have heq : Φm m x - D.Φ x = ((Φm m x - Ψm m (Φm m x)) - (D.Φ x - Ψm m (D.Φ x))) +
        (Ψ (D.Φ x) - Ψm m (D.Φ x)) := by
      rw [hΦm_right m hm x hx, (hΦ_good x hx).2]; abel
    have htri : ‖Φm m x - D.Φ x‖ ≤ (1 / 2 : ℝ) * ‖Φm m x - D.Φ x‖ + ‖Ψ (D.Φ x) - Ψm m (D.Φ x)‖ := by
      calc ‖Φm m x - D.Φ x‖
          ≤ ‖(Φm m x - Ψm m (Φm m x)) - (D.Φ x - Ψm m (D.Φ x))‖ + ‖Ψ (D.Φ x) - Ψm m (D.Φ x)‖ := by
            rw [heq]; exact norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ‖Φm m x - D.Φ x‖ + ‖Ψ (D.Φ x) - Ψm m (D.Φ x)‖ :=
            add_le_add hlip le_rfl
    have hclose : ‖Ψ (D.Φ x) - Ψm m (D.Φ x)‖ < η / 2 := by
      simpa [dist_eq_norm] using hΨ_close (D.Φ x) hΦx_mem
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  exact ⟨{
    Φm := Φm
    hjac_Ψm := hjac_Ψm
    hΨm_contr_deriv := hΨm_contr_deriv
    hΦm_in_ball := hΦm_in_ball
    hΦm_right := hΦm_right
    hΨm_inj := hΨm_inj
    hΦ_good := hΦ_good
    hΦm_unif := hΦm_unif
  }⟩
private lemma exists_inverted_swap_approx {N : NormalizedLocalIsometry n}
    {D : PartialGraphSwapData N} (A : MollifiedSwapApprox D) :
    Nonempty (InvertedSwapApprox A) := by
  classical
  obtain ⟨F⟩ := exists_fixedPoint_swap_approx A
  let ρ := A.ρ; let hρ_pos := A.hρ_pos
  have hρ_lt_Dr : ρ < D.r := by dsimp only [ρ]; linarith [A.hρ_lt_r₀2, D.hr]
  let hE_sum := A.hE_sum; let hEp_sq := A.hEp_sq; let hEn_sq := A.hEn_sq
  let hEpEn := A.hEpEn; let hEnEp := A.hEnEp
  let Hm := A.Hm; let hHm_cd := A.hHm_cd
  let Ψ := A.Ψ; let hΨ_eq := A.hΨ_eq
  let Ψm := A.Ψm; let hΨm_cd := A.hΨm_cd
  let N₀ := A.N₀; let hN0 := A.hN0
  let Bρ := closedBall (0 : Coord n) ρ
  let Φm := F.Φm; let hjac_Ψm := F.hjac_Ψm; let hΨm_contr_deriv := F.hΨm_contr_deriv
  let hΦm_in_ball := F.hΦm_in_ball; let hΦm_right := F.hΦm_right
  let hΨm_inj := F.hΨm_inj; let hΦ_good := F.hΦ_good; let hΦm_unif := F.hΦm_unif
  have hΦm_cd : ∀ m ≥ N₀, ContDiffOn ℝ ∞ (Φm m) (ball 0 (ρ / 4)) := by
    intro m hm x₀ hx₀
    have hz₀ : Φm m x₀ ∈ ball (0 : Coord n) ρ := hΦm_in_ball m hm x₀ (ball_subset_closedBall hx₀)
    have hfd_Ψm : HasFDerivAt (Ψm m) (fderiv ℝ (Ψm m) (Φm m x₀)) (Φm m x₀) :=
      ((hΨm_cd m).differentiable (by simp) (Φm m x₀)).hasFDerivAt
    have hnorm_sub : ‖ContinuousLinearMap.id ℝ (Coord n) - fderiv ℝ (Ψm m) (Φm m x₀)‖ ≤ 1 / 2 := by
      have hfd : HasFDerivAt (fun y => y - Ψm m y)
          (ContinuousLinearMap.id ℝ (Coord n) - fderiv ℝ (Ψm m) (Φm m x₀)) (Φm m x₀) :=
        (hasFDerivAt_id (Φm m x₀)).fun_sub hfd_Ψm
      have := hΨm_contr_deriv m hm (Φm m x₀) (ball_subset_closedBall hz₀)
      rwa [hfd.fderiv] at this
    have hdet_ne : (jacMat (Ψm m) (Φm m x₀)).det ≠ 0 := by
      intro h0
      have hker : ∃ v : Coord n, v ≠ 0 ∧ fderiv ℝ (Ψm m) (Φm m x₀) v = 0 := by
        rw [fderiv_eq_matCLM_jacMat ((hΨm_cd m).differentiable (by simp) _)]
        obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        refine ⟨ofVec u, fun heq => hu_ne (congrArg toVec heq), ?_⟩
        ext i; exact congrFun hu0 i
      obtain ⟨v, hv_ne, hv0⟩ := hker
      have h1 : ‖v‖ = ‖(ContinuousLinearMap.id ℝ (Coord n) - fderiv ℝ (Ψm m) (Φm m x₀)) v‖ := by
        simp [hv0]
      have h2 : ‖(ContinuousLinearMap.id ℝ (Coord n) - fderiv ℝ (Ψm m) (Φm m x₀)) v‖ ≤
          (1 / 2 : ℝ) * ‖v‖ :=
        ContinuousLinearMap.le_of_opNorm_le _ hnorm_sub v
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      linarith
    let J := jacMat (Ψm m) (Φm m x₀)
    let L_cle : Coord n ≃L[ℝ] Coord n :=
      { toFun := matCLM J
        invFun := matCLM J⁻¹
        map_add' := (matCLM J).map_add'
        map_smul' := (matCLM J).map_smul'
        left_inv := fun v => by
          have h1 := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet_ne)
          change ((matCLM J⁻¹).comp (matCLM J)) v = v; rw [← matCLM_mul, h1, matCLM_one]; rfl
        right_inv := fun v => by
          have h1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdet_ne)
          change ((matCLM J).comp (matCLM J⁻¹)) v = v; rw [← matCLM_mul, h1, matCLM_one]; rfl
        continuous_toFun := (matCLM J).continuous
        continuous_invFun := (matCLM J⁻¹).continuous }
    have hfd_cle : HasFDerivAt (Ψm m) (L_cle : Coord n →L[ℝ] Coord n) (Φm m x₀) := by
      have h1 := hfd_Ψm
      rwa [fderiv_eq_matCLM_jacMat ((hΨm_cd m).differentiable (by simp) _)] at h1
    have hcd_loc := ((hΨm_cd m).contDiffAt (x := Φm m x₀)).to_localInverse hfd_cle (by simp)
    rw [hΦm_right m hm x₀ (ball_subset_closedBall hx₀)] at hcd_loc
    have hstrict := ((hΨm_cd m).contDiffAt (x := Φm m x₀)).hasStrictFDerivAt' hfd_cle (by simp)
    have hright := hstrict.eventually_right_inverse
    rw [hΦm_right m hm x₀ (ball_subset_closedBall hx₀)] at hright
    have hcont_inv := hcd_loc.continuousAt
    have hval0 : ((hΨm_cd m).contDiffAt (x := Φm m x₀)).localInverse hfd_cle (by simp) x₀ = Φm m x₀ := by
      have h := ((hΨm_cd m).contDiffAt (x := Φm m x₀)).localInverse_apply_image hfd_cle (by simp)
      rwa [hΦm_right m hm x₀ (ball_subset_closedBall hx₀)] at h
    have hin_ball : ∀ᶠ x in 𝓝 x₀,
        ((hΨm_cd m).contDiffAt (x := Φm m x₀)).localInverse hfd_cle (by simp) x ∈ ball (0 : Coord n) ρ :=
      hcont_inv.eventually (isOpen_ball.mem_nhds (by rw [hval0]; exact hz₀))
    have hev_eq : Φm m =ᶠ[𝓝 x₀]
        ((hΨm_cd m).contDiffAt (x := Φm m x₀)).localInverse hfd_cle (by simp) := by
      filter_upwards [isOpen_ball.mem_nhds hx₀, hright, hin_ball] with x hx hrx hbx
      refine hΨm_inj m hm (Φm m x) (ball_subset_closedBall (hΦm_in_ball m hm x (ball_subset_closedBall hx)))
        _ (ball_subset_closedBall hbx) ?_
      rw [hΦm_right m hm x (ball_subset_closedBall hx)]
      exact hrx.symm
    exact (hcd_loc.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  have hjac_Φm_inv : ∀ m ≥ N₀, ∀ x ∈ ball (0 : Coord n) (ρ / 4),
      jacMat (Ψm m) (Φm m x) * jacMat (Φm m) x = 1 := by
    intro m hm x hx
    have hev : (Ψm m ∘ Φm m) =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hΦm_right m hm y (ball_subset_closedBall hy)
    have hcomp := jacMat_comp ((hΨm_cd m).differentiable (by simp) (Φm m x))
      (((hΦm_cd m hm).differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx))
    rw [← hcomp]
    ext i j
    have hfd : HasFDerivAt (Ψm m ∘ Φm m) (ContinuousLinearMap.id ℝ (Coord n)) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq hev
    rw [jacMat_eq_of_hasFDerivAt hfd i j]
    simp [Matrix.one_apply, eVec_apply]
  have hΦm_lip_bound : ∀ m ≥ N₀, ∀ x ∈ ball (0 : Coord n) (ρ / 4),
      ∀ i j : Fin n, |jacMat (Φm m) x i j| ≤ 2 := by
    intro m hm x hx i j
    have hΦ_diff : DifferentiableAt ℝ (Φm m) x :=
      ((hΦm_cd m hm).differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
    have hΨ_diff : DifferentiableAt ℝ (Ψm m) (Φm m x) := (hΨm_cd m).differentiable (by simp) _
    let v := fderiv ℝ (Φm m) x (eVec j)
    have h1 : fderiv ℝ (Ψm m) (Φm m x) v = eVec j := by
      have hcomp := hjac_Φm_inv m hm x hx
      have hev : ((matCLM (jacMat (Ψm m) (Φm m x))).comp (matCLM (jacMat (Φm m) x))) (eVec j) = eVec j := by
        rw [← matCLM_mul, hcomp, matCLM_one]; rfl
      simpa [v, fderiv_eq_matCLM_jacMat hΦ_diff, fderiv_eq_matCLM_jacMat hΨ_diff] using hev
    have hsub_fd : HasFDerivAt (fun y => y - Ψm m y)
        (ContinuousLinearMap.id ℝ (Coord n) - fderiv ℝ (Ψm m) (Φm m x)) (Φm m x) :=
      (hasFDerivAt_id _).sub hΨ_diff.hasFDerivAt
    have hnorm := hΨm_contr_deriv m hm (Φm m x)
      (ball_subset_closedBall (hΦm_in_ball m hm x (ball_subset_closedBall hx)))
    rw [hsub_fd.fderiv] at hnorm
    have h2 : ‖v - eVec j‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      have h3 := ContinuousLinearMap.le_of_opNorm_le _ hnorm v
      simpa [h1] using h3
    have htri : ‖v‖ ≤ ‖v - eVec j‖ + ‖eVec j‖ := by simpa using norm_add_le (v - eVec j) (eVec j)
    rw [norm_eVec] at htri
    have hv_le2 : ‖v‖ ≤ 2 := by linarith
    have heq : jacMat (Φm m) x i j = v i := by
      rw [jacMat_eq_of_hasFDerivAt hΦ_diff.hasFDerivAt i j]
    rw [heq]
    exact (abs_coord_le_norm v i).trans hv_le2
  have hHm_jac_bd : ∀ m ≥ N₀, ∀ z ∈ Bρ, ∀ i j : Fin n, |jacMat (Hm m) z i j| ≤ 2 := by
    intro m hm z hz i j
    have h1 : |jacMat (Hm m) z i j - (1 : Mat n) i j| ≤ 1 / 2 :=
      (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans <|
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)).trans ((hN0 m hm).2 z hz)
    have h1_le : |(1 : Mat n) i j| ≤ 1 := by
      simp only [Matrix.one_apply]; split_ifs <;> norm_num
    have htri := abs_add_le (jacMat (Hm m) z i j - (1 : Mat n) i j) ((1 : Mat n) i j)
    simp only [sub_add_cancel] at htri
    linarith
  have hΨm_det_bd : ∃ M_det > 0, ∀ m ≥ N₀, ∀ z ∈ Bρ, |(jacMat (Ψm m) z).det| ≤ M_det := by
    let M_det : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (3 : ℝ) ^ n + 1
    refine ⟨M_det, by positivity, fun m hm z hz => ?_⟩
    have hentry : ∀ a b : Fin n, |jacMat (Ψm m) z a b| ≤ 3 := fun a b => by
      rw [hjac_Ψm m z]
      have h1 : (D.E_pos * jacMat (Hm m) z + D.E_neg) a b =
          @ite ℝ (N.P a) (N.decP a) (jacMat (Hm m) z a b) ((1 : Mat n) a b) := by
        simp only [Matrix.add_apply, Matrix.mul_apply, D.hE_pos_def, D.hE_neg_def,
          Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hp : N.P a <;> simp [hp]
      rw [h1]
      split_ifs
      · linarith [hHm_jac_bd m hm z hz a b]
      · simp only [Matrix.one_apply]; split_ifs <;> norm_num
    rw [Matrix.det_apply']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, jacMat (Ψm m) z (σ i) i|
        ≤ ∑ _σ : Equiv.Perm (Fin n), (3 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [abs_mul, abs_perm_sign_cast, one_mul, Finset.abs_prod]
          have := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _) fun i _ => hentry (σ i) i
          simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
      _ ≤ M_det := by
          simp only [M_det, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
  obtain ⟨M_det, hM_det_pos, hM_det_bd⟩ := hΨm_det_bd
  have hΦm_det_ge : ∀ m ≥ N₀, ∀ x ∈ ball (0 : Coord n) (ρ / 4),
      M_det⁻¹ ≤ |(fderiv ℝ (Φm m) x).toLinearMap.det| := by
    intro m hm x hx
    have hdiff : DifferentiableAt ℝ (Φm m) x :=
      ((hΦm_cd m hm).differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
    rw [fderiv_eq_matCLM_jacMat hdiff, det_matCLM]
    have hmul : (jacMat (Ψm m) (Φm m x)).det * (jacMat (Φm m) x).det = 1 := by
      rw [← Matrix.det_mul, hjac_Φm_inv m hm x hx, Matrix.det_one]
    have hprod_abs : |(jacMat (Ψm m) (Φm m x)).det| * |(jacMat (Φm m) x).det| = 1 := by
      rw [← abs_mul, hmul, abs_one]
    have hpos : 0 < |(jacMat (Ψm m) (Φm m x)).det| := by
      by_contra hle; push Not at hle
      have h0 : |(jacMat (Ψm m) (Φm m x)).det| = 0 := le_antisymm hle (abs_nonneg _)
      rw [h0, zero_mul] at hprod_abs; exact zero_ne_one hprod_abs
    have hle := hM_det_bd m hm (Φm m x) (ball_subset_closedBall (hΦm_in_ball m hm x (ball_subset_closedBall hx)))
    have heq : |(jacMat (Φm m) x).det| = |(jacMat (Ψm m) (Φm m x)).det|⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod_abs
    rw [heq]
    exact inv_anti₀ hpos hle
  let fm : ℕ → Coord n → Coord n := fun m x =>
    matCLM D.E_pos (Φm m x) + matCLM D.E_neg (Hm m (Φm m x))
  have hfm_cd : ∀ m ≥ N₀, ContDiffOn ℝ ∞ (fm m) (ball 0 (ρ / 4)) := fun m hm =>
    ((matCLM D.E_pos).contDiff.contDiffOn.comp (hΦm_cd m hm) (mapsTo_univ _ _)).add
      ((matCLM D.E_neg).contDiff.contDiffOn.comp
        ((hHm_cd m).contDiffOn.comp (hΦm_cd m hm) (mapsTo_univ _ _)) (mapsTo_univ _ _))
  have hf_eq_swap : ∀ x ∈ ball (0 : Coord n) (ρ / 4),
      N.f x = matCLM D.E_pos (D.Φ x) + matCLM D.E_neg (D.H (D.Φ x)) := by
    intro x hx
    have hΦx_ball : D.Φ x ∈ ball (0 : Coord n) ρ := (hΦ_good x (ball_subset_closedBall hx)).1
    have hΦx_Dr : D.Φ x ∈ ball (0 : Coord n) D.r := ball_subset_ball hρ_lt_Dr.le hΦx_ball
    have hΦinv_x : D.Φ_inv (D.Φ x) = x := by
      rw [← hΨ_eq (D.Φ x) hΦx_Dr, (hΦ_good x (ball_subset_closedBall hx)).2]
    rw [D.hH_def (D.Φ x), hΦinv_x, D.hΦ_def x, map_add, map_add,
      ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEp_sq,
      ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEpEn,
      ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEnEp,
      ← ContinuousLinearMap.comp_apply, ← matCLM_mul, hEn_sq]
    simp only [matCLM_zero, add_zero, zero_add, ← matCLM_add, hE_sum, matCLM_one,
      ContinuousLinearMap.id_apply]
  exact ⟨{
    Φm := Φm
    fm := fm
    hfm_def := fun _ _ => rfl
    hjac_Ψm := hjac_Ψm
    hΦm_in_ball := hΦm_in_ball
    hΦm_right := hΦm_right
    hΨm_inj := hΨm_inj
    hΦ_good := hΦ_good
    hΦm_unif := hΦm_unif
    hΦm_cd := hΦm_cd
    hjac_Φm_inv := hjac_Φm_inv
    hΦm_lip_bound := hΦm_lip_bound
    hHm_jac_bd := hHm_jac_bd
    M_det := M_det
    hM_det_pos := hM_det_pos
    hΦm_det_ge := hΦm_det_ge
    hfm_cd := hfm_cd
    hf_eq_swap := hf_eq_swap
  }⟩
private lemma fm_hessian_pt_bound {N : NormalizedLocalIsometry n} {D : PartialGraphSwapData N}
    {A : MollifiedSwapApprox D} (I : InvertedSwapApprox A) :
    ∃ C_tr ≥ 0, ∀ m ≥ A.N₀, ∀ x ∈ ball (0 : Coord n) (A.ρ / 4), ∀ γ j k : Fin n,
      (partialDeriv k (partialDeriv j (fun y => I.fm m y γ)) x) ^ 2 ≤
        C_tr * ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (partialDeriv c (fun y => jacMat (A.Hm m) y d b) (I.Φm m x)) ^ 2 := by
  let ρ := A.ρ; let N₀ := A.N₀; let Hm := A.Hm; let hHm_cd := A.hHm_cd
  let Ψm := A.Ψm; let Φm := I.Φm; let fm := I.fm
  let hΦm_cd := I.hΦm_cd; let hΦm_in_ball := I.hΦm_in_ball
  let hjac_Ψm := I.hjac_Ψm; let hjac_Φm_inv := I.hjac_Φm_inv
  let hΦm_lip_bound := I.hΦm_lip_bound; let hHm_jac_bd := I.hHm_jac_bd
  have hfm_eq : ∀ m x, fm m x = matCLM D.E_pos (Φm m x) + matCLM D.E_neg (Hm m (Φm m x)) :=
    I.hfm_def
  have hpd_Φm : ∀ m ≥ N₀, ∀ x ∈ ball (0 : Coord n) (ρ / 4), ∀ α j k : Fin n,
      partialDeriv k (fun y => jacMat (Φm m) y α j) x =
      - ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          jacMat (Φm m) x α p * D.E_pos p q *
            partialDeriv s (fun y => jacMat (Hm m) y q r) (Φm m x) *
            jacMat (Φm m) x s k * jacMat (Φm m) x r j := by
    intro m hm x hx α j k
    have hΦ_diff : DifferentiableAt ℝ (Φm m) x :=
      ((hΦm_cd m hm).differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
    have hJΦ_cd : ContDiffMatOn 1 (jacMat (Φm m)) (ball 0 (ρ / 4)) := fun a b =>
      contDiffOn_one_partialDeriv_of_infty isOpen_ball (hΦm_cd m hm) a b
    have hJΨ_cd : ContDiffMatOn 1 (jacMat (Ψm m)) univ := fun a b =>
      contDiffOn_one_partialDeriv_of_infty isOpen_univ (A.hΨm_cd m).contDiffOn a b
    have hdiff_id : ∀ p : Fin n,
        ∑ r : Fin n, jacMat (Ψm m) (Φm m x) p r * partialDeriv k (fun y => jacMat (Φm m) y r j) x =
        - ∑ r : Fin n, partialDeriv k (fun y => jacMat (Ψm m) (Φm m y) p r) x * jacMat (Φm m) x r j := by
      intro p
      have hev : (fun y => ∑ r : Fin n, jacMat (Ψm m) (Φm m y) p r * jacMat (Φm m) y r j) =ᶠ[𝓝 x]
          fun _ => (1 : Mat n) p j := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        exact congrFun (congrFun (hjac_Φm_inv m hm y hy) p) j
      have hpd0 : partialDeriv k (fun y => ∑ r : Fin n,
          jacMat (Ψm m) (Φm m y) p r * jacMat (Φm m) y r j) x = 0 := by
        rw [partialDeriv_congr_of_eventuallyEq hev k]; simp [partialDeriv]
      have h1 : ∀ r : Fin n, DifferentiableAt ℝ (fun y => jacMat (Ψm m) (Φm m y) p r) x := fun r =>
        ((hJΨ_cd p r).differentiableOn one_ne_zero _ trivial |>.differentiableAt
          (isOpen_univ.mem_nhds trivial)).comp x hΦ_diff
      have h2 : ∀ r : Fin n, DifferentiableAt ℝ (fun y => jacMat (Φm m) y r j) x := fun r =>
        ((hJΦ_cd r j).differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)
      have hsum_fd : HasFDerivAt (fun y => ∑ r : Fin n,
          jacMat (Ψm m) (Φm m y) p r * jacMat (Φm m) y r j)
          (∑ r : Fin n, fderiv ℝ (fun y => jacMat (Ψm m) (Φm m y) p r * jacMat (Φm m) y r j) x) x :=
        HasFDerivAt.fun_sum fun r _ => ((h1 r).mul (h2 r)).hasFDerivAt
      rw [partialDeriv_eq_of_hasFDerivAt hsum_fd k] at hpd0
      simp only [FunLike.coe_sum, Finset.sum_apply] at hpd0
      have hterm : ∀ r : Fin n,
          fderiv ℝ (fun y => jacMat (Ψm m) (Φm m y) p r * jacMat (Φm m) y r j) x (eVec k) =
          partialDeriv k (fun y => jacMat (Ψm m) (Φm m y) p r) x * jacMat (Φm m) x r j +
          jacMat (Ψm m) (Φm m x) p r * partialDeriv k (fun y => jacMat (Φm m) y r j) x := fun r =>
        partialDeriv_mul (h1 r) (h2 r) k
      simp_rw [hterm, Finset.sum_add_distrib] at hpd0
      linarith
    have hchain_Ψ : ∀ p r : Fin n,
        partialDeriv k (fun y => jacMat (Ψm m) (Φm m y) p r) x =
        ∑ q : Fin n, ∑ s : Fin n, D.E_pos p q *
          partialDeriv s (fun y => jacMat (Hm m) y q r) (Φm m x) * jacMat (Φm m) x s k := by
      intro p r
      have hΨ_diff_r : DifferentiableAt ℝ (fun w => jacMat (Ψm m) w p r) (Φm m x) :=
        ((hJΨ_cd p r).differentiableOn one_ne_zero _ trivial).differentiableAt
          (isOpen_univ.mem_nhds trivial)
      have hcomp := hΨ_diff_r.hasFDerivAt.comp x hΦ_diff.hasFDerivAt
      change partialDeriv k ((fun w => jacMat (Ψm m) w p r) ∘ Φm m) x = _
      rw [partialDeriv_eq_of_hasFDerivAt hcomp k, ContinuousLinearMap.comp_apply]
      have hvec : fderiv ℝ (Φm m) x (eVec k) = ∑ s : Fin n, jacMat (Φm m) x s k • eVec s := by
        rw [coord_eq_sum_eVec (fderiv ℝ (Φm m) x (eVec k))]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [jacMat_eq_of_hasFDerivAt hΦ_diff.hasFDerivAt s k]
      rw [hvec, map_sum]
      have hstep : ∀ s : Fin n,
          fderiv ℝ (fun w => jacMat (Ψm m) w p r) (Φm m x) (jacMat (Φm m) x s k • eVec s) =
          ∑ q : Fin n, D.E_pos p q *
            partialDeriv s (fun y => jacMat (Hm m) y q r) (Φm m x) * jacMat (Φm m) x s k := by
        intro s
        rw [map_smul, smul_eq_mul]
        have hJ_eq : (fun w => jacMat (Ψm m) w p r) =
            fun w => (∑ q : Fin n, D.E_pos p q * jacMat (Hm m) w q r) + D.E_neg p r := by
          ext w; rw [hjac_Ψm m w]; simp [Matrix.add_apply, Matrix.mul_apply]; rfl
        have hJH_cd : ∀ q, ContDiffOn ℝ 1 (fun w => jacMat (Hm m) w q r) univ := fun q =>
          contDiffOn_one_partialDeriv_of_infty isOpen_univ (hHm_cd m).contDiffOn q r
        have hfd_sum : HasFDerivAt (fun w => jacMat (Ψm m) w p r)
            (∑ q : Fin n, D.E_pos p q • fderiv ℝ (fun w => jacMat (Hm m) w q r) (Φm m x)) (Φm m x) := by
          rw [hJ_eq]
          have h1 : HasFDerivAt (fun w => ∑ q : Fin n, D.E_pos p q * jacMat (Hm m) w q r)
              (∑ q : Fin n, D.E_pos p q • fderiv ℝ (fun w => jacMat (Hm m) w q r) (Φm m x))
              (Φm m x) :=
            HasFDerivAt.fun_sum fun q _ =>
              (((hJH_cd q).differentiableOn one_ne_zero _ trivial).differentiableAt
                (isOpen_univ.mem_nhds trivial)).hasFDerivAt.const_mul (D.E_pos p q)
          simpa using h1.add_const (D.E_neg p r)
        rw [hfd_sum.fderiv]
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        change jacMat (Φm m) x s k * (D.E_pos p q * partialDeriv s (fun w => jacMat (Hm m) w q r) (Φm m x)) = _
        ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
    have hΦΨ_id : jacMat (Φm m) x * jacMat (Ψm m) (Φm m x) = 1 := by
      have h1 := hjac_Φm_inv m hm x hx
      have hdet_ne : (jacMat (Ψm m) (Φm m x)).det ≠ 0 := by
        intro h0; have := congrArg Matrix.det h1; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
        exact zero_ne_one this
      have hinv := Matrix.nonsing_inv_mul (jacMat (Ψm m) (Φm m x)) (isUnit_iff_ne_zero.mpr hdet_ne)
      have heq : jacMat (Φm m) x = (jacMat (Ψm m) (Φm m x))⁻¹ := by
        calc jacMat (Φm m) x = 1 * jacMat (Φm m) x := (Matrix.one_mul _).symm
          _ = ((jacMat (Ψm m) (Φm m x))⁻¹ * jacMat (Ψm m) (Φm m x)) * jacMat (Φm m) x := by rw [hinv]
          _ = (jacMat (Ψm m) (Φm m x))⁻¹ * (jacMat (Ψm m) (Φm m x) * jacMat (Φm m) x) := Matrix.mul_assoc _ _ _
          _ = (jacMat (Ψm m) (Φm m x))⁻¹ := by rw [h1, Matrix.mul_one]
      rw [heq, hinv]
    have hlhs : partialDeriv k (fun y => jacMat (Φm m) y α j) x =
        ∑ p : Fin n, jacMat (Φm m) x α p *
          ∑ r : Fin n, jacMat (Ψm m) (Φm m x) p r * partialDeriv k (fun y => jacMat (Φm m) y r j) x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin n,
          (∑ p : Fin n, jacMat (Φm m) x α p * (jacMat (Ψm m) (Φm m x) p r *
            partialDeriv k (fun y => jacMat (Φm m) y r j) x)) =
          (1 : Mat n) α r * partialDeriv k (fun y => jacMat (Φm m) y r j) x := fun r => by
        have h1 : (∑ p : Fin n, jacMat (Φm m) x α p * jacMat (Ψm m) (Φm m x) p r) = (1 : Mat n) α r :=
          congrFun (congrFun hΦΨ_id α) r
        rw [← h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by ring
      simp_rw [hinner, Matrix.one_apply]
      simp
    rw [hlhs]
    simp_rw [hdiff_id, hchain_Ψ, mul_neg, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  let K_lin : ℝ := (n : ℝ) ^ 4 * 16 + (n : ℝ) ^ 5 * 32 + (n : ℝ) ^ 2 * 4
  refine ⟨((n : ℝ) ^ 3 + 1) * K_lin ^ 2, by positivity, fun m hm x hx γ j k => ?_⟩
  have hΦ_diff : DifferentiableAt ℝ (Φm m) x :=
    ((hΦm_cd m hm).differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hJΦ_cd : ContDiffMatOn 1 (jacMat (Φm m)) (ball 0 (ρ / 4)) := fun a b =>
    contDiffOn_one_partialDeriv_of_infty isOpen_ball (hΦm_cd m hm) a b
  have hJH_cd : ContDiffMatOn 1 (jacMat (Hm m)) univ := fun a b =>
    contDiffOn_one_partialDeriv_of_infty isOpen_univ (hHm_cd m).contDiffOn a b
  let S_hess : ℝ := ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
    |partialDeriv c (fun y => jacMat (Hm m) y d b) (Φm m x)|
  have hS_hess_nn : 0 ≤ S_hess := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hEp_le1 : ∀ a b : Fin n, |D.E_pos a b| ≤ 1 := fun a b => by
    rw [D.hE_pos_def, Matrix.diagonal_apply]; split_ifs <;> norm_num
  have hEn_le1 : ∀ a b : Fin n, |D.E_neg a b| ≤ 1 := fun a b => by
    rw [D.hE_neg_def, Matrix.diagonal_apply]; split_ifs <;> norm_num
  have hpd_Φm_bd : ∀ α j' : Fin n,
      |partialDeriv k (fun y => jacMat (Φm m) y α j') x| ≤ 8 * (n : ℝ) * S_hess := by
    intro α j'
    rw [hpd_Φm m hm x hx α j' k, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p : Fin n, |∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
            jacMat (Φm m) x α p * D.E_pos p q *
              partialDeriv s (fun y => jacMat (Hm m) y q r) (Φm m x) *
              jacMat (Φm m) x s k * jacMat (Φm m) x r j'|
        ≤ ∑ _p : Fin n, 8 * S_hess := by
          refine Finset.sum_le_sum fun p _ => ?_
          dsimp only [S_hess]
          simp only [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun q _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
              Finset.sum_le_sum fun r _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
                Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have h1 := hΦm_lip_bound m hm x hx α p
          have h2 := hEp_le1 p q
          have h3 := hΦm_lip_bound m hm x hx s k
          have h4 := hΦm_lip_bound m hm x hx r j'
          calc |jacMat (Φm m) x α p| * |D.E_pos p q| *
                |partialDeriv s (fun y => jacMat (Hm m) y q r) (Φm m x)| *
                |jacMat (Φm m) x s k| * |jacMat (Φm m) x r j'|
              ≤ 2 * 1 * |partialDeriv s (fun y => jacMat (Hm m) y q r) (Φm m x)| * 2 * 2 := by
                gcongr
            _ = 8 * |partialDeriv s (fun y => jacMat (Hm m) y q r) (Φm m x)| := by ring
      _ = 8 * (n : ℝ) * S_hess := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hjac_fm_ev : partialDeriv j (fun y => fm m y γ) =ᶠ[𝓝 x]
      fun y => (∑ a : Fin n, D.E_pos γ a * jacMat (Φm m) y a j) +
        ∑ a : Fin n, ∑ b : Fin n, D.E_neg γ a * jacMat (Hm m) (Φm m y) a b * jacMat (Φm m) y b j := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hΦy : DifferentiableAt ℝ (Φm m) y :=
      ((hΦm_cd m hm).differentiableOn (by simp) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
    have hHy : DifferentiableAt ℝ (Hm m) (Φm m y) := (hHm_cd m).differentiable (by simp) _
    have hfm_fun : fm m = fun z => matCLM D.E_pos (Φm m z) + matCLM D.E_neg (Hm m (Φm m z)) :=
      funext (hfm_eq m)
    have hfd : HasFDerivAt (fm m)
        ((matCLM D.E_pos).comp (fderiv ℝ (Φm m) y) +
          (matCLM D.E_neg).comp ((fderiv ℝ (Hm m) (Φm m y)).comp (fderiv ℝ (Φm m) y))) y := by
      rw [hfm_fun]
      exact ((matCLM D.E_pos).hasFDerivAt.comp y hΦy.hasFDerivAt).fun_add
        ((matCLM D.E_neg).hasFDerivAt.comp y (hHy.hasFDerivAt.comp y hΦy.hasFDerivAt))
    change jacMat (fm m) y γ j = _
    rw [jacMat_eq_of_hasFDerivAt hfd γ j, fderiv_eq_matCLM_jacMat hΦy, fderiv_eq_matCLM_jacMat hHy,
      ← matCLM_mul, ← matCLM_mul, ← matCLM_mul]
    simp only [_root_.add_apply, PiLp.add_apply, matCLM_eVec, Matrix.mul_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [partialDeriv_congr_of_eventuallyEq hjac_fm_ev k]
  have hd1 : DifferentiableAt ℝ (fun y => ∑ a : Fin n, D.E_pos γ a * jacMat (Φm m) y a j) x :=
    DifferentiableAt.fun_sum fun a _ =>
      (((hJΦ_cd a j).differentiableOn one_ne_zero x hx).differentiableAt
        (isOpen_ball.mem_nhds hx)).const_mul _
  have hd2 : DifferentiableAt ℝ (fun y => ∑ a : Fin n, ∑ b : Fin n,
      D.E_neg γ a * jacMat (Hm m) (Φm m y) a b * jacMat (Φm m) y b j) x :=
    DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((((hJH_cd a b).differentiableOn one_ne_zero _ trivial |>.differentiableAt
        (isOpen_univ.mem_nhds trivial)).comp x hΦ_diff).const_mul _).mul
        (((hJΦ_cd b j).differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx))
  rw [partialDeriv_add hd1 hd2 k]
  have hp1 : |partialDeriv k (fun y => ∑ a : Fin n, D.E_pos γ a * jacMat (Φm m) y a j) x| ≤
      8 * (n : ℝ) ^ 2 * S_hess := by
    have hfd : HasFDerivAt (fun y => ∑ a : Fin n, D.E_pos γ a * jacMat (Φm m) y a j)
        (∑ a : Fin n, D.E_pos γ a • fderiv ℝ (fun y => jacMat (Φm m) y a j) x) x :=
      HasFDerivAt.fun_sum fun a _ =>
        (((hJΦ_cd a j).differentiableOn one_ne_zero x hx).differentiableAt
          (isOpen_ball.mem_nhds hx)).hasFDerivAt.const_mul _
    rw [partialDeriv_eq_of_hasFDerivAt hfd k]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin n, |D.E_pos γ a * partialDeriv k (fun y => jacMat (Φm m) y a j) x|
        ≤ ∑ _a : Fin n, 8 * (n : ℝ) * S_hess := Finset.sum_le_sum fun a _ => by
          rw [abs_mul]
          calc |D.E_pos γ a| * |partialDeriv k (fun y => jacMat (Φm m) y a j) x|
              ≤ 1 * (8 * (n : ℝ) * S_hess) := mul_le_mul (hEp_le1 γ a) (hpd_Φm_bd a j)
                (abs_nonneg _) zero_le_one
            _ = 8 * (n : ℝ) * S_hess := one_mul _
      _ = 8 * (n : ℝ) ^ 2 * S_hess := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hp2 : |partialDeriv k (fun y => ∑ a : Fin n, ∑ b : Fin n,
      D.E_neg γ a * jacMat (Hm m) (Φm m y) a b * jacMat (Φm m) y b j) x| ≤
      (4 * (n : ℝ) + 16 * (n : ℝ) ^ 3) * S_hess := by
    have hfd : HasFDerivAt (fun y => ∑ a : Fin n, ∑ b : Fin n,
        D.E_neg γ a * jacMat (Hm m) (Φm m y) a b * jacMat (Φm m) y b j)
        (∑ a : Fin n, ∑ b : Fin n, fderiv ℝ (fun y =>
          D.E_neg γ a * jacMat (Hm m) (Φm m y) a b * jacMat (Φm m) y b j) x) x :=
      HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
        (((((hJH_cd a b).differentiableOn one_ne_zero _ trivial |>.differentiableAt
          (isOpen_univ.mem_nhds trivial)).comp x hΦ_diff).const_mul _).mul
          (((hJΦ_cd b j).differentiableOn one_ne_zero x hx).differentiableAt
            (isOpen_ball.mem_nhds hx))).hasFDerivAt
    rw [partialDeriv_eq_of_hasFDerivAt hfd k]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hterm_bd : ∀ a b : Fin n,
        |fderiv ℝ (fun y => D.E_neg γ a * jacMat (Hm m) (Φm m y) a b * jacMat (Φm m) y b j) x (eVec k)| ≤
        4 * (∑ c : Fin n, |partialDeriv c (fun y => jacMat (Hm m) y a b) (Φm m x)|) +
        16 * (n : ℝ) * S_hess := by
      intro a b
      have h1 : DifferentiableAt ℝ (fun y => D.E_neg γ a * jacMat (Hm m) (Φm m y) a b) x :=
        (((hJH_cd a b).differentiableOn one_ne_zero _ trivial |>.differentiableAt
          (isOpen_univ.mem_nhds trivial)).comp x hΦ_diff).const_mul _
      have h2 : DifferentiableAt ℝ (fun y => jacMat (Φm m) y b j) x :=
        ((hJΦ_cd b j).differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)
      change |partialDeriv k (fun y => (D.E_neg γ a * jacMat (Hm m) (Φm m y) a b) *
          jacMat (Φm m) y b j) x| ≤ _
      rw [partialDeriv_mul h1 h2 k]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · have hdiff_comp : DifferentiableAt ℝ (fun y => jacMat (Hm m) (Φm m y) a b) x :=
          ((hJH_cd a b).differentiableOn one_ne_zero _ trivial |>.differentiableAt
            (isOpen_univ.mem_nhds trivial)).comp x hΦ_diff
        rw [partialDeriv_const_mul (D.E_neg γ a) hdiff_comp k]
        have hchain : partialDeriv k (fun y => jacMat (Hm m) (Φm m y) a b) x =
            ∑ c : Fin n, partialDeriv c (fun w => jacMat (Hm m) w a b) (Φm m x) *
              jacMat (Φm m) x c k := by
          have hcomp := (((hJH_cd a b).differentiableOn one_ne_zero _ trivial).differentiableAt
            (isOpen_univ.mem_nhds trivial)).hasFDerivAt.comp x hΦ_diff.hasFDerivAt
          change partialDeriv k ((fun w => jacMat (Hm m) w a b) ∘ Φm m) x = _
          rw [partialDeriv_eq_of_hasFDerivAt hcomp k, ContinuousLinearMap.comp_apply]
          have hvec : fderiv ℝ (Φm m) x (eVec k) = ∑ c : Fin n, jacMat (Φm m) x c k • eVec c := by
            rw [coord_eq_sum_eVec (fderiv ℝ (Φm m) x (eVec k))]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [jacMat_eq_of_hasFDerivAt hΦ_diff.hasFDerivAt c k]
          rw [hvec, map_sum]
          refine Finset.sum_congr rfl fun c _ => by
            rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rw [hchain, abs_mul, abs_mul]
        have hsum_le : |∑ c : Fin n, partialDeriv c (fun w => jacMat (Hm m) w a b) (Φm m x) *
            jacMat (Φm m) x c k| ≤ 2 * ∑ c : Fin n, |partialDeriv c (fun w => jacMat (Hm m) w a b) (Φm m x)| := by
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hΦm_lip_bound m hm x hx c k) (abs_nonneg _)
        have hEn := hEn_le1 γ a
        have hJΦ := hΦm_lip_bound m hm x hx b j
        have hnn : 0 ≤ ∑ c : Fin n, |partialDeriv c (fun w => jacMat (Hm m) w a b) (Φm m x)| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        calc |D.E_neg γ a| * |∑ c : Fin n, partialDeriv c (fun w => jacMat (Hm m) w a b) (Φm m x) *
              jacMat (Φm m) x c k| * |jacMat (Φm m) x b j|
            ≤ 1 * (2 * ∑ c : Fin n, |partialDeriv c (fun w => jacMat (Hm m) w a b) (Φm m x)|) * 2 := by
              gcongr
          _ = 4 * ∑ c : Fin n, |partialDeriv c (fun w => jacMat (Hm m) w a b) (Φm m x)| := by ring
      · rw [abs_mul, abs_mul]
        have h1' := hEn_le1 γ a
        have h2' := hHm_jac_bd m hm (Φm m x)
          (ball_subset_closedBall (hΦm_in_ball m hm x (ball_subset_closedBall hx))) a b
        have h3' := hpd_Φm_bd b j
        calc |D.E_neg γ a| * |jacMat (Hm m) (Φm m x) a b| *
              |partialDeriv k (fun y => jacMat (Φm m) y b j) x|
            ≤ 1 * 2 * (8 * (n : ℝ) * S_hess) := by gcongr
          _ = 16 * (n : ℝ) * S_hess := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun b _ => hterm_bd a b).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have heq_S : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        |partialDeriv c (fun y => jacMat (Hm m) y a b) (Φm m x)| = S_hess := rfl
    rw [heq_S]
    have hn_le : (4 : ℝ) * S_hess ≤ 4 * (n : ℝ) * S_hess ∨ n = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Or.inr rfl
      · left
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
        nlinarith
    have hdeg : (n : ℝ) * ((n : ℝ) * (16 * (n : ℝ) * S_hess)) = 16 * (n : ℝ) ^ 3 * S_hess := by
      ring
    have hrhs : (4 * (n : ℝ) + 16 * (n : ℝ) ^ 3) * S_hess =
        4 * (n : ℝ) * S_hess + 16 * (n : ℝ) ^ 3 * S_hess := add_mul _ _ _
    rcases hn_le with hle | rfl
    · linarith only [hle, hdeg, hrhs]
    · simp [S_hess]
  have htot_abs : |partialDeriv k (fun y => ∑ a : Fin n, D.E_pos γ a * jacMat (Φm m) y a j) x +
      partialDeriv k (fun y => ∑ a : Fin n, ∑ b : Fin n,
        D.E_neg γ a * jacMat (Hm m) (Φm m y) a b * jacMat (Φm m) y b j) x| ≤ K_lin * S_hess := by
    have htri := (abs_add_le _ _).trans (add_le_add hp1 hp2)
    have hK_ge : 8 * (n : ℝ) ^ 2 + (4 * (n : ℝ) + 16 * (n : ℝ) ^ 3) ≤ K_lin := by
      dsimp only [K_lin]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · norm_num
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
        have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
        have hn3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith only [hn1, hn2]
        have hn4 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by nlinarith only [hn1, hn3]
        have hn5 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by nlinarith only [hn1, hn4]
        linarith only [hn1, hn2, hn3, hn4, hn5]
    nlinarith only [htri, hK_ge, hS_hess_nn]
  have hCS_S : S_hess ^ 2 ≤ ((n : ℝ) ^ 3 + 1) * ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      (partialDeriv c (fun y => jacMat (Hm m) y d b) (Φm m x)) ^ 2 := by
    have hfin : (∑ p : Fin n × Fin n × Fin n,
        |partialDeriv p.2.2 (fun y => jacMat (Hm m) y p.1 p.2.1) (Φm m x)|) ^ 2 ≤
        (Fintype.card (Fin n × Fin n × Fin n) : ℝ) *
          ∑ p : Fin n × Fin n × Fin n,
            (partialDeriv p.2.2 (fun y => jacMat (Hm m) y p.1 p.2.1) (Φm m x)) ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun p : Fin n × Fin n × Fin n =>
          |partialDeriv p.2.2 (fun y => jacMat (Hm m) y p.1 p.2.1) (Φm m x)|)
      simpa [sq_abs] using h1
    have hS_eq : S_hess = ∑ p : Fin n × Fin n × Fin n,
        |partialDeriv p.2.2 (fun y => jacMat (Hm m) y p.1 p.2.1) (Φm m x)| := by
      simp [S_hess, Fintype.sum_prod_type]
    have hSq_eq : ∑ p : Fin n × Fin n × Fin n,
        (partialDeriv p.2.2 (fun y => jacMat (Hm m) y p.1 p.2.1) (Φm m x)) ^ 2 =
        ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (partialDeriv c (fun y => jacMat (Hm m) y d b) (Φm m x)) ^ 2 := by
      simp [Fintype.sum_prod_type]
    have hcard : (Fintype.card (Fin n × Fin n × Fin n) : ℝ) = (n : ℝ) ^ 3 := by
      simp [Fintype.card_prod]; ring
    rw [← hS_eq, hSq_eq, hcard] at hfin
    have hsum_nn : 0 ≤ ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (partialDeriv c (fun y => jacMat (Hm m) y d b) (Φm m x)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul_exp : ((n : ℝ) ^ 3 + 1) * ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (partialDeriv c (fun y => jacMat (Hm m) y d b) (Φm m x)) ^ 2 =
        (n : ℝ) ^ 3 * (∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (partialDeriv c (fun y => jacMat (Hm m) y d b) (Φm m x)) ^ 2) +
        ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (partialDeriv c (fun y => jacMat (Hm m) y d b) (Φm m x)) ^ 2 := by ring
    linarith only [hfin, hsum_nn, hmul_exp]
  have hsq1 : (partialDeriv k (fun y => ∑ a : Fin n, D.E_pos γ a * jacMat (Φm m) y a j) x +
      partialDeriv k (fun y => ∑ a : Fin n, ∑ b : Fin n,
        D.E_neg γ a * jacMat (Hm m) (Φm m y) a b * jacMat (Φm m) y b j) x) ^ 2 ≤
      (K_lin * S_hess) ^ 2 := by
    have hK_nn : 0 ≤ K_lin * S_hess := mul_nonneg (by dsimp only [K_lin]; positivity) hS_hess_nn
    nlinarith only [sq_abs (partialDeriv k (fun y => ∑ a : Fin n, D.E_pos γ a * jacMat (Φm m) y a j) x +
      partialDeriv k (fun y => ∑ a : Fin n, ∑ b : Fin n,
        D.E_neg γ a * jacMat (Hm m) (Φm m y) a b * jacMat (Φm m) y b j) x),
      htot_abs, hK_nn,
      abs_nonneg (partialDeriv k (fun y => ∑ a : Fin n, D.E_pos γ a * jacMat (Φm m) y a j) x +
        partialDeriv k (fun y => ∑ a : Fin n, ∑ b : Fin n,
          D.E_neg γ a * jacMat (Hm m) (Φm m y) a b * jacMat (Φm m) y b j) x)]
  calc _ ≤ K_lin ^ 2 * S_hess ^ 2 := by rw [← mul_pow]; exact hsq1
    _ ≤ K_lin ^ 2 * (((n : ℝ) ^ 3 + 1) * ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (partialDeriv c (fun y => jacMat (Hm m) y d b) (Φm m x)) ^ 2) :=
        mul_le_mul_of_nonneg_left hCS_S (sq_nonneg _)
    _ = ((n : ℝ) ^ 3 + 1) * K_lin ^ 2 * ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (partialDeriv c (fun y => jacMat (Hm m) y d b) (Φm m x)) ^ 2 := by ring
private lemma fm_hessian_L2_bound {N : NormalizedLocalIsometry n} {D : PartialGraphSwapData N}
    {A : MollifiedSwapApprox D} (I : InvertedSwapApprox A)
    {C_tr : ℝ} (hC_tr_nn : 0 ≤ C_tr)
    (hfm_hess_pt : ∀ m ≥ A.N₀, ∀ x ∈ ball (0 : Coord n) (A.ρ / 4), ∀ γ j k : Fin n,
      (partialDeriv k (partialDeriv j (fun y => I.fm m y γ)) x) ^ 2 ≤
        C_tr * ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (partialDeriv c (fun y => jacMat (A.Hm m) y d b) (I.Φm m x)) ^ 2) :
    let C_f : ℝ := Real.sqrt (C_tr * I.M_det * ((n : ℝ) ^ 3 * A.CW_sq) + 1)
    ∀ m ≥ A.N₀, ∀ γ j k : Fin n,
      MemLp (partialDeriv k (partialDeriv j (fun y => I.fm m y γ))) 2
        (volume.restrict (ball (0 : Coord n) (A.ρ / 4))) ∧
      ∫ x in ball (0 : Coord n) (A.ρ / 4),
        (partialDeriv k (partialDeriv j (fun y => I.fm m y γ)) x) ^ 2 ≤ C_f ^ 2 := by
  intro C_f m hm γ j k
  let ρ := A.ρ; let hρ_pos := A.hρ_pos; let N₀ := A.N₀; let Hm := A.Hm; let hHm_cd := A.hHm_cd
  let CW_sq := A.CW_sq; let hCW_nn := A.hCW_nn; let hhess_L2 := A.hhess_L2
  let Φm := I.Φm; let fm := I.fm; let M_det := I.M_det; let hM_det_pos := I.hM_det_pos
  let hΦm_in_ball := I.hΦm_in_ball; let hΦm_right := I.hΦm_right; let hΦm_cd := I.hΦm_cd
  let hΦm_det_ge := I.hΦm_det_ge; let hfm_cd := I.hfm_cd
  let g_sum : Coord n → ℝ := fun z => ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
    (partialDeriv c (fun y => jacMat (Hm m) y d b) z) ^ 2
  have hg_cont : Continuous g_sum := by
    refine continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun c _ => Continuous.pow ?_ 2
    have hjb : ContDiffOn ℝ 1 (fun y => jacMat (Hm m) y d b) univ :=
      contDiffOn_one_partialDeriv_of_infty isOpen_univ (hHm_cd m).contDiffOn d b
    rw [← continuousOn_univ]; exact partialDeriv_continuousOn isOpen_univ hjb c
  have hg_int : ∫ z in ball (0 : Coord n) ρ, g_sum z ≤ (n : ℝ) ^ 3 * CW_sq := by
    have hint_each : ∀ d b c : Fin n, IntegrableOn
        (fun z => (partialDeriv c (fun y => jacMat (Hm m) y d b) z) ^ 2)
        (ball (0 : Coord n) ρ) volume := fun d b c => by
      have hjb : ContDiffOn ℝ 1 (fun y => jacMat (Hm m) y d b) univ :=
        contDiffOn_one_partialDeriv_of_infty isOpen_univ (hHm_cd m).contDiffOn d b
      have hc : Continuous (fun z => (partialDeriv c (fun y => jacMat (Hm m) y d b) z) ^ 2) := by
        refine Continuous.pow ?_ 2
        rw [← continuousOn_univ]; exact partialDeriv_continuousOn isOpen_univ hjb c
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    dsimp only [g_sum]
    rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => hint_each d b c]
    calc ∑ d : Fin n, ∫ z in ball (0 : Coord n) ρ, ∑ b : Fin n, ∑ c : Fin n,
            (partialDeriv c (fun y => jacMat (Hm m) y d b) z) ^ 2
        = ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            ∫ z in ball (0 : Coord n) ρ, (partialDeriv c (fun y => jacMat (Hm m) y d b) z) ^ 2 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint_each d b c]
          refine Finset.sum_congr rfl fun b _ =>
            integral_finsetSum _ fun c _ => hint_each d b c
      _ ≤ ∑ _d : Fin n, ∑ _b : Fin n, ∑ _c : Fin n, CW_sq :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun c _ => hhess_L2 m d b c
      _ = (n : ℝ) ^ 3 * CW_sq := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hΦm_inj : InjOn (Φm m) (ball (0 : Coord n) (ρ / 4)) := fun x₁ hx₁ x₂ hx₂ heq => by
    dsimp only [Φm] at heq
    have h1 := hΦm_right m hm x₁ (ball_subset_closedBall hx₁)
    have h2 := hΦm_right m hm x₂ (ball_subset_closedBall hx₂)
    rw [← h1, ← h2, heq]
  have hcov : ∫⁻ x in ball (0 : Coord n) (ρ / 4),
        ENNReal.ofReal |(fderiv ℝ (Φm m) x).toLinearMap.det| * ENNReal.ofReal (g_sum (Φm m x)) =
      ∫⁻ z in (Φm m) '' ball (0 : Coord n) (ρ / 4), ENNReal.ofReal (g_sum z) := by
    exact (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball
      (fun x hx => (((hΦm_cd m hm).differentiableOn (by simp) x hx).differentiableAt
        (isOpen_ball.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt)
      hΦm_inj (fun z => ENNReal.ofReal (g_sum z))).symm
  have hlint_le : ∫⁻ x in ball (0 : Coord n) (ρ / 4), ENNReal.ofReal (g_sum (Φm m x)) ≤
      ENNReal.ofReal M_det * ∫⁻ z in ball (0 : Coord n) ρ, ENNReal.ofReal (g_sum z) := by
    have h1 : ENNReal.ofReal M_det⁻¹ *
          (∫⁻ x in ball (0 : Coord n) (ρ / 4), ENNReal.ofReal (g_sum (Φm m x))) ≤
        ∫⁻ z in ball (0 : Coord n) ρ, ENNReal.ofReal (g_sum z) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ x in ball (0 : Coord n) (ρ / 4),
            ENNReal.ofReal M_det⁻¹ * ENNReal.ofReal (g_sum (Φm m x))
          ≤ ∫⁻ x in ball (0 : Coord n) (ρ / 4),
              ENNReal.ofReal |(fderiv ℝ (Φm m) x).toLinearMap.det| *
                ENNReal.ofReal (g_sum (Φm m x)) := by
            refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hΦm_det_ge m hm x hx)) le_rfl
        _ = ∫⁻ z in (Φm m) '' ball (0 : Coord n) (ρ / 4), ENNReal.ofReal (g_sum z) := hcov
        _ ≤ ∫⁻ z in ball (0 : Coord n) ρ, ENNReal.ofReal (g_sum z) :=
            lintegral_mono_set (by
              rintro _ ⟨x, hx, rfl⟩; exact hΦm_in_ball m hm x (ball_subset_closedBall hx))
    have hM_mul : ENNReal.ofReal M_det * ENNReal.ofReal M_det⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hM_det_pos.le, mul_inv_cancel₀ hM_det_pos.ne', ENNReal.ofReal_one]
    calc ∫⁻ x in ball (0 : Coord n) (ρ / 4), ENNReal.ofReal (g_sum (Φm m x))
        = (ENNReal.ofReal M_det * ENNReal.ofReal M_det⁻¹) *
            ∫⁻ x in ball (0 : Coord n) (ρ / 4), ENNReal.ofReal (g_sum (Φm m x)) := by
          rw [hM_mul, one_mul]
      _ = ENNReal.ofReal M_det * (ENNReal.ofReal M_det⁻¹ *
            ∫⁻ x in ball (0 : Coord n) (ρ / 4), ENNReal.ofReal (g_sum (Φm m x))) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal M_det * ∫⁻ z in ball (0 : Coord n) ρ, ENNReal.ofReal (g_sum z) :=
          mul_le_mul' le_rfl h1
  have hg_fin : ∫⁻ z in ball (0 : Coord n) ρ, ENNReal.ofReal (g_sum z) ≠ ⊤ := by
    have hint : IntegrableOn g_sum (ball (0 : Coord n) ρ) volume :=
      (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun z => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hpd2_cont : ContinuousOn (partialDeriv k (partialDeriv j (fun y => fm m y γ)))
      (ball (0 : Coord n) (ρ / 4)) := by
    have h1 : ContDiffOn ℝ 1 (partialDeriv j (fun y => fm m y γ)) (ball 0 (ρ / 4)) :=
      contDiffOn_one_partialDeriv_of_infty isOpen_ball (hfm_cd m hm) γ j
    exact partialDeriv_continuousOn isOpen_ball h1 k
  have hpd2_lint : ∫⁻ x in ball (0 : Coord n) (ρ / 4),
        ENNReal.ofReal ((partialDeriv k (partialDeriv j (fun y => fm m y γ)) x) ^ 2) ≤
      ENNReal.ofReal (C_tr * M_det) * ∫⁻ z in ball (0 : Coord n) ρ, ENNReal.ofReal (g_sum z) := by
    calc ∫⁻ x in ball (0 : Coord n) (ρ / 4),
          ENNReal.ofReal ((partialDeriv k (partialDeriv j (fun y => fm m y γ)) x) ^ 2)
        ≤ ∫⁻ x in ball (0 : Coord n) (ρ / 4),
            ENNReal.ofReal C_tr * ENNReal.ofReal (g_sum (Φm m x)) := by
          refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
          rw [← ENNReal.ofReal_mul hC_tr_nn]
          exact ENNReal.ofReal_le_ofReal (hfm_hess_pt m hm x hx γ j k)
      _ = ENNReal.ofReal C_tr * ∫⁻ x in ball (0 : Coord n) (ρ / 4), ENNReal.ofReal (g_sum (Φm m x)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C_tr * (ENNReal.ofReal M_det *
            ∫⁻ z in ball (0 : Coord n) ρ, ENNReal.ofReal (g_sum z)) :=
          mul_le_mul' le_rfl hlint_le
      _ = ENNReal.ofReal (C_tr * M_det) * ∫⁻ z in ball (0 : Coord n) ρ, ENNReal.ofReal (g_sum z) := by
          rw [← mul_assoc, ENNReal.ofReal_mul hC_tr_nn]
  have hpd2_int : IntegrableOn (fun x => (partialDeriv k (partialDeriv j (fun y => fm m y γ)) x) ^ 2)
      (ball (0 : Coord n) (ρ / 4)) volume := by
    refine ⟨(hpd2_cont.pow 2).aestronglyMeasurable measurableSet_ball, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hpd2_lint (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hg_fin))
  have hpd2_mem : MemLp (partialDeriv k (partialDeriv j (fun y => fm m y γ))) 2
      (volume.restrict (ball (0 : Coord n) (ρ / 4))) := by
    rw [memLp_two_iff_integrable_sq_norm (hpd2_cont.aestronglyMeasurable measurableSet_ball)]
    have hsq_eq : (fun x => ‖partialDeriv k (partialDeriv j (fun y => fm m y γ)) x‖ ^ 2) =
        fun x => (partialDeriv k (partialDeriv j (fun y => fm m y γ)) x) ^ 2 := by
      ext x; rw [Real.norm_eq_abs, sq_abs]
    rw [hsq_eq]
    exact hpd2_int
  refine ⟨hpd2_mem, ?_⟩
  have hg_int_on : IntegrableOn g_sum (ball (0 : Coord n) ρ) volume :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hreal_le : ∫ x in ball (0 : Coord n) (ρ / 4),
        (partialDeriv k (partialDeriv j (fun y => fm m y γ)) x) ^ 2 ≤
      C_tr * M_det * ∫ z in ball (0 : Coord n) ρ, g_sum z := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_fin) hpd2_lint
    rw [← ofReal_integral_eq_lintegral_ofReal hpd2_int (Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hg_int_on
        (Eventually.of_forall fun z => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC_tr_nn hM_det_pos.le),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          sq_nonneg _)] at h1
    exact h1
  have hCf_sq : C_f ^ 2 = C_tr * M_det * ((n : ℝ) ^ 3 * CW_sq) + 1 :=
    Real.sq_sqrt (by positivity)
  rw [hCf_sq]
  have hmul := mul_le_mul_of_nonneg_left hg_int (mul_nonneg hC_tr_nn hM_det_pos.le)
  linarith
private lemma phi_m_jac_tendstoUniformlyOn {N : NormalizedLocalIsometry n}
    {D : PartialGraphSwapData N} {A : MollifiedSwapApprox D} (I : InvertedSwapApprox A)
    (K : Set (Coord n)) (hK : IsCompact K) (hK_sub : K ⊆ ball (0 : Coord n) (A.ρ / 4)) :
    ∀ a b : Fin n, TendstoUniformlyOn
      (fun m x => jacMat (I.Φm (m + A.N₀)) x a b)
      (fun x => jacMat D.Φ x a b) atTop K := by
  let ρ := A.ρ
  have hρ_lt_Dr : ρ < D.r := by dsimp only [ρ]; linarith [A.hρ_lt_r₀2, D.hr]
  have hρ4_lt_Rdom : ρ / 4 < N.R_dom := by dsimp only [ρ]; linarith [A.hρ_lt_Rdom, A.hρ_pos]
  let Bρ := closedBall (0 : Coord n) ρ
  let N₀ := A.N₀; let Hm := A.Hm; let hjac_Hm_unif := A.hjac_Hm_unif
  let Ψ := A.Ψ; let Ψm := A.Ψm
  let Φm := I.Φm; let hjac_Ψm := I.hjac_Ψm
  let hΦm_in_ball := I.hΦm_in_ball; let hΦ_good := I.hΦ_good; let hΦm_unif := I.hΦm_unif
  let hjac_Φm_inv := I.hjac_Φm_inv; let hΦm_lip_bound := I.hΦm_lip_bound
  have hΨ_fun : Ψ = fun z => matCLM D.E_pos (D.H z) + matCLM D.E_neg z := funext A.hΨ_def
  have hΨm_Φm_unif : ∀ a b : Fin n, TendstoUniformlyOn
      (fun m x => jacMat (Ψm (m + N₀)) (Φm (m + N₀) x) a b)
      (fun x => (D.E_pos * jacMat D.H (D.Φ x) + D.E_neg) a b) atTop K := by
    intro a b
    have hHm_Φm : ∀ d : Fin n, TendstoUniformlyOn
        (fun m x => jacMat (Hm (m + N₀)) (Φm (m + N₀) x) d b)
        (fun x => jacMat D.H (D.Φ x) d b) atTop K := fun d => by
      rw [Metric.tendstoUniformlyOn_iff]
      intro η hη
      have huc : UniformContinuousOn (fun z => jacMat D.H z d b) Bρ :=
        (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
          ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp D.hH_cd d) b).mono
            (closedBall_subset_ball hρ_lt_Dr))
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη)
      have h1 := (tendsto_add_atTop_nat N₀).eventually
        (Metric.tendstoUniformlyOn_iff.mp (hjac_Hm_unif d b) (η / 2) (half_pos hη))
      have h2 := (tendsto_add_atTop_nat N₀).eventually
        (Metric.tendstoUniformlyOn_iff.mp (hΦm_unif.mono (hK_sub.trans ball_subset_closedBall)) δ hδ)
      filter_upwards [h1, h2] with m hm1 hm2 x hx
      have hΦm_mem : Φm (m + N₀) x ∈ Bρ :=
        ball_subset_closedBall (hΦm_in_ball (m + N₀) (Nat.le_add_left _ _) x
          (ball_subset_closedBall (hK_sub hx)))
      have hΦ_mem : D.Φ x ∈ Bρ :=
        ball_subset_closedBall (hΦ_good x (ball_subset_closedBall (hK_sub hx))).1
      have hd1 := hm1 (Φm (m + N₀) x) hΦm_mem
      have hd2 := hδ_uc (D.Φ x) hΦ_mem (Φm (m + N₀) x) hΦm_mem (hm2 x hx)
      exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
    have heq_m : ∀ m x, jacMat (Ψm (m + N₀)) (Φm (m + N₀) x) a b =
        (∑ d : Fin n, D.E_pos a d * jacMat (Hm (m + N₀)) (Φm (m + N₀) x) d b) + D.E_neg a b :=
      fun m x => by rw [hjac_Ψm]; simp [Matrix.add_apply, Matrix.mul_apply]; rfl
    have heq_lim : ∀ x, (D.E_pos * jacMat D.H (D.Φ x) + D.E_neg) a b =
        (∑ d : Fin n, D.E_pos a d * jacMat D.H (D.Φ x) d b) + D.E_neg a b :=
      fun x => by simp [Matrix.add_apply, Matrix.mul_apply]
    simp_rw [heq_m, heq_lim]
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hall : ∀ᶠ m in atTop, ∀ d : Fin n, ∀ x ∈ K,
        |jacMat D.H (D.Φ x) d b - jacMat (Hm (m + N₀)) (Φm (m + N₀) x) d b| <
          η / ((n : ℝ) + 1) :=
      Filter.eventually_all.mpr fun d => by
        have h := Metric.tendstoUniformlyOn_iff.mp (hHm_Φm d) (η / ((n : ℝ) + 1)) (by positivity)
        filter_upwards [h] with m hm x hx; simpa [Real.dist_eq] using hm x hx
    filter_upwards [hall] with m hm x hx
    rw [Real.dist_eq]
    have hsub : (∑ d : Fin n, D.E_pos a d * jacMat D.H (D.Φ x) d b) + D.E_neg a b -
        ((∑ d : Fin n, D.E_pos a d * jacMat (Hm (m + N₀)) (Φm (m + N₀) x) d b) + D.E_neg a b) =
        ∑ d : Fin n, D.E_pos a d * (jacMat D.H (D.Φ x) d b - jacMat (Hm (m + N₀)) (Φm (m + N₀) x) d b) := by
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsub]
    calc |∑ d : Fin n, D.E_pos a d *
            (jacMat D.H (D.Φ x) d b - jacMat (Hm (m + N₀)) (Φm (m + N₀) x) d b)|
        ≤ ∑ d : Fin n, |D.E_pos a d| *
            |jacMat D.H (D.Φ x) d b - jacMat (Hm (m + N₀)) (Φm (m + N₀) x) d b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => by rw [abs_mul])
      _ ≤ ∑ _d : Fin n, (η / ((n : ℝ) + 1)) := Finset.sum_le_sum fun d _ => by
          have h1 : |D.E_pos a d| ≤ 1 := by
            rw [D.hE_pos_def, Matrix.diagonal_apply]; split_ifs <;> norm_num
          exact (mul_le_mul h1 (hm d x hx).le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      _ = (n : ℝ) * (η / ((n : ℝ) + 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < η := by
          have : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          nlinarith [show (n : ℝ) * (η / ((n : ℝ) + 1)) = ((n : ℝ) / ((n : ℝ) + 1)) * η by ring]
  have hjac_Φ_inv : ∀ x ∈ ball (0 : Coord n) (ρ / 4),
      (D.E_pos * jacMat D.H (D.Φ x) + D.E_neg) * jacMat D.Φ x = 1 := by
    intro x hx
    have hx_dom : x ∈ ball 0 N.R_dom := ball_subset_ball hρ4_lt_Rdom.le hx
    have hΦx_Dr : D.Φ x ∈ ball (0 : Coord n) D.r :=
      ball_subset_ball hρ_lt_Dr.le (hΦ_good x (ball_subset_closedBall hx)).1
    have hΦ_diff : DifferentiableAt ℝ D.Φ x := by
      have h1 : ContDiffOn ℝ 1 D.Φ (ball 0 N.R_dom) :=
        ((matCLM D.E_pos).contDiff.contDiffOn.comp N.hf_cd (mapsTo_univ _ _)).add
          (matCLM D.E_neg).contDiff.contDiffOn |> fun h => by
            exact h.congr fun y _ => D.hΦ_def y
      exact (h1.differentiableOn one_ne_zero x hx_dom).differentiableAt (isOpen_ball.mem_nhds hx_dom)
    have hH_diff : DifferentiableAt ℝ D.H (D.Φ x) :=
      (D.hH_cd.differentiableOn one_ne_zero _ hΦx_Dr).differentiableAt (isOpen_ball.mem_nhds hΦx_Dr)
    have hΨ_diff : DifferentiableAt ℝ Ψ (D.Φ x) := by
      rw [hΨ_fun]
      exact ((matCLM D.E_pos).differentiableAt.comp _ hH_diff).fun_add
        (matCLM D.E_neg).differentiableAt
    have hev : (Ψ ∘ D.Φ) =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (hΦ_good y (ball_subset_closedBall hy)).2
    have hjac_Ψ : jacMat Ψ (D.Φ x) = D.E_pos * jacMat D.H (D.Φ x) + D.E_neg := by
      have hfd : HasFDerivAt Ψ ((matCLM D.E_pos).comp (fderiv ℝ D.H (D.Φ x)) + matCLM D.E_neg) (D.Φ x) := by
        rw [hΨ_fun]
        exact ((matCLM D.E_pos).hasFDerivAt.comp _ hH_diff.hasFDerivAt).fun_add
          (matCLM D.E_neg).hasFDerivAt
      ext a b
      rw [jacMat_eq_of_hasFDerivAt hfd a b, fderiv_eq_matCLM_jacMat hH_diff, ← matCLM_mul]
      simp [matCLM_eVec, Matrix.add_apply]
    rw [← hjac_Ψ, ← jacMat_comp hΨ_diff hΦ_diff]
    ext a b
    have hfd : HasFDerivAt (Ψ ∘ D.Φ) (ContinuousLinearMap.id ℝ (Coord n)) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq hev
    rw [jacMat_eq_of_hasFDerivAt hfd a b]; simp [Matrix.one_apply, eVec_apply]
  have hΦ_jac_unif : ∀ a b : Fin n, TendstoUniformlyOn
      (fun m x => jacMat (Φm (m + N₀)) x a b) (fun x => jacMat D.Φ x a b) atTop K := by
    intro a b
    have hΦ_cd_dom : ContDiffOn ℝ 1 D.Φ (ball 0 N.R_dom) :=
      (((matCLM D.E_pos).contDiff.contDiffOn.comp N.hf_cd (mapsTo_univ _ _)).add
        (matCLM D.E_neg).contDiff.contDiffOn).congr fun y _ => D.hΦ_def y
    have hMΦ_ex : ∃ MΦ ≥ 0, ∀ p q : Fin n, ∀ x ∈ K, |jacMat D.Φ x p q| ≤ MΦ := by
      have h1 : ∀ pq : Fin n × Fin n, ∃ Mpq ≥ 0, ∀ x ∈ K, |jacMat D.Φ x pq.1 pq.2| ≤ Mpq :=
        fun ⟨p, q⟩ => by
          obtain ⟨Mpq, hMpq⟩ := hK.exists_bound_of_continuousOn
            ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp hΦ_cd_dom p) q).mono
              (hK_sub.trans (ball_subset_ball hρ4_lt_Rdom.le)))
          exact ⟨max Mpq 0, le_max_right _ _, fun x hx => (hMpq x hx).trans (le_max_left _ _)⟩
      choose Mpq hnn hbd using h1
      exact ⟨Finset.univ.sum Mpq, Finset.sum_nonneg fun pq _ => hnn pq, fun p q x hx =>
        (hbd (p, q) x hx).trans (Finset.single_le_sum (fun pq _ => hnn pq) (Finset.mem_univ _))⟩
    obtain ⟨MΦ, hMΦ_nn, hMΦ⟩ := hMΦ_ex
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    let δ_mat : ℝ := η / (2 * ((n : ℝ) ^ 2 + 1) * (MΦ + 1))
    have hall : ∀ᶠ m in atTop, ∀ p q : Fin n, ∀ x ∈ K,
        |(D.E_pos * jacMat D.H (D.Φ x) + D.E_neg) p q -
          jacMat (Ψm (m + N₀)) (Φm (m + N₀) x) p q| < δ_mat :=
      Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q => by
        have h := Metric.tendstoUniformlyOn_iff.mp (hΨm_Φm_unif p q) δ_mat (by positivity)
        filter_upwards [h] with m hm x hx; simpa [Real.dist_eq] using hm x hx
    filter_upwards [hall] with m hm x hx
    have hΦΨ_id : jacMat (Φm (m + N₀)) x * jacMat (Ψm (m + N₀)) (Φm (m + N₀) x) = 1 := by
      have h1 := hjac_Φm_inv (m + N₀) (Nat.le_add_left _ _) x (hK_sub hx)
      have hdet_ne : (jacMat (Ψm (m + N₀)) (Φm (m + N₀) x)).det ≠ 0 := by
        intro h0; have := congrArg Matrix.det h1; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
        exact zero_ne_one this
      have hinv := Matrix.nonsing_inv_mul (jacMat (Ψm (m + N₀)) (Φm (m + N₀) x))
        (isUnit_iff_ne_zero.mpr hdet_ne)
      have heq : jacMat (Φm (m + N₀)) x = (jacMat (Ψm (m + N₀)) (Φm (m + N₀) x))⁻¹ := by
        calc jacMat (Φm (m + N₀)) x = 1 * jacMat (Φm (m + N₀)) x := (Matrix.one_mul _).symm
          _ = ((jacMat (Ψm (m + N₀)) (Φm (m + N₀) x))⁻¹ * jacMat (Ψm (m + N₀)) (Φm (m + N₀) x)) *
              jacMat (Φm (m + N₀)) x := by rw [hinv]
          _ = (jacMat (Ψm (m + N₀)) (Φm (m + N₀) x))⁻¹ *
              (jacMat (Ψm (m + N₀)) (Φm (m + N₀) x) * jacMat (Φm (m + N₀)) x) := Matrix.mul_assoc _ _ _
          _ = (jacMat (Ψm (m + N₀)) (Φm (m + N₀) x))⁻¹ := by rw [h1, Matrix.mul_one]
      rw [heq, hinv]
    have hdiff_mat : jacMat D.Φ x - jacMat (Φm (m + N₀)) x =
        jacMat (Φm (m + N₀)) x *
          (jacMat (Ψm (m + N₀)) (Φm (m + N₀) x) - (D.E_pos * jacMat D.H (D.Φ x) + D.E_neg)) *
          jacMat D.Φ x := by
      symm
      calc jacMat (Φm (m + N₀)) x *
            (jacMat (Ψm (m + N₀)) (Φm (m + N₀) x) - (D.E_pos * jacMat D.H (D.Φ x) + D.E_neg)) *
            jacMat D.Φ x
          = (jacMat (Φm (m + N₀)) x * jacMat (Ψm (m + N₀)) (Φm (m + N₀) x)) * jacMat D.Φ x -
            jacMat (Φm (m + N₀)) x * ((D.E_pos * jacMat D.H (D.Φ x) + D.E_neg) * jacMat D.Φ x) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = jacMat D.Φ x - jacMat (Φm (m + N₀)) x := by
            rw [hΦΨ_id, hjac_Φ_inv x (hK_sub hx), Matrix.one_mul, Matrix.mul_one]
    rw [Real.dist_eq]
    have hent := congrFun (congrFun hdiff_mat a) b
    simp only [Matrix.sub_apply, Matrix.mul_apply] at hent
    rw [hent]
    have hstep1 : |∑ q : Fin n, (∑ p : Fin n, jacMat (Φm (m + N₀)) x a p *
          (jacMat (Ψm (m + N₀)) (Φm (m + N₀) x) p q -
            (D.E_pos * jacMat D.H (D.Φ x) + D.E_neg) p q)) *
          jacMat D.Φ x q b| ≤ ∑ _q : Fin n, ∑ _p : Fin n, 2 * δ_mat * MΦ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [abs_mul, abs_sub_comm]
      have h1 := hΦm_lip_bound (m + N₀) (Nat.le_add_left _ _) x (hK_sub hx) a p
      have h2 := (hm p q x hx).le
      have h3 := hMΦ q b x hx
      gcongr
    have hstep2 : (∑ _q : Fin n, ∑ _p : Fin n, 2 * δ_mat * MΦ) = (n : ℝ) ^ 2 * (2 * δ_mat * MΦ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hstep3 : (n : ℝ) ^ 2 * (2 * δ_mat * MΦ) < η := by
      dsimp only [δ_mat]
      have hden : 0 < 2 * ((n : ℝ) ^ 2 + 1) * (MΦ + 1) := by positivity
      have hlt : (n : ℝ) ^ 2 * 2 * MΦ < 2 * ((n : ℝ) ^ 2 + 1) * (MΦ + 1) := by
        nlinarith only [sq_nonneg (n : ℝ), hMΦ_nn]
      have heq : (n : ℝ) ^ 2 * (2 * (η / (2 * ((n : ℝ) ^ 2 + 1) * (MΦ + 1))) * MΦ) =
          η * (((n : ℝ) ^ 2 * 2 * MΦ) / (2 * ((n : ℝ) ^ 2 + 1) * (MΦ + 1))) := by ring
      rw [heq]
      have hfrac : ((n : ℝ) ^ 2 * 2 * MΦ) / (2 * ((n : ℝ) ^ 2 + 1) * (MΦ + 1)) < 1 :=
        (div_lt_one hden).mpr hlt
      nlinarith only [hfrac, hη]
    exact (hstep1.trans_eq hstep2).trans_lt hstep3
  exact hΦ_jac_unif
private lemma fm_jac_tendstoUniformlyOn {N : NormalizedLocalIsometry n}
    {D : PartialGraphSwapData N} {A : MollifiedSwapApprox D} (I : InvertedSwapApprox A)
    (γ j : Fin n) (K : Set (Coord n)) (hK : IsCompact K) (hK_sub : K ⊆ ball (0 : Coord n) (A.ρ / 4)) :
    TendstoUniformlyOn (fun m => partialDeriv j (fun y => I.fm (m + A.N₀) y γ))
      (partialDeriv j (fun y => N.f y γ)) atTop K := by
  let ρ := A.ρ
  have hρ_lt_Dr : ρ < D.r := by dsimp only [ρ]; linarith [A.hρ_lt_r₀2, D.hr]
  have hρ4_lt_Rdom : ρ / 4 < N.R_dom := by dsimp only [ρ]; linarith [A.hρ_lt_Rdom, A.hρ_pos]
  let Bρ := closedBall (0 : Coord n) ρ
  let N₀ := A.N₀; let Hm := A.Hm; let hHm_cd := A.hHm_cd
  let hjac_Hm_unif := A.hjac_Hm_unif; let hH_near1 := A.hH_near1
  let Φm := I.Φm; let fm := I.fm; let hΦm_in_ball := I.hΦm_in_ball
  let hΦ_good := I.hΦ_good; let hΦm_unif := I.hΦm_unif; let hΦm_cd := I.hΦm_cd
  let hΦm_lip_bound := I.hΦm_lip_bound; let hf_eq_swap := I.hf_eq_swap
  have hfm_eq_def : ∀ m x, fm m x = matCLM D.E_pos (Φm m x) + matCLM D.E_neg (Hm m (Φm m x)) :=
    I.hfm_def
  have hΦ_jac_unif := phi_m_jac_tendstoUniformlyOn I K hK hK_sub
  have hjac_fm_eq : ∀ m, ∀ x ∈ K, partialDeriv j (fun y => fm (m + N₀) y γ) x =
      (∑ a : Fin n, D.E_pos γ a * jacMat (Φm (m + N₀)) x a j) +
      ∑ a : Fin n, ∑ b : Fin n, D.E_neg γ a *
        jacMat (Hm (m + N₀)) (Φm (m + N₀) x) a b * jacMat (Φm (m + N₀)) x b j := by
    intro m x hx
    have hΦx : DifferentiableAt ℝ (Φm (m + N₀)) x :=
      ((hΦm_cd (m + N₀) (Nat.le_add_left _ _)).differentiableOn (by simp) x (hK_sub hx)).differentiableAt
        (isOpen_ball.mem_nhds (hK_sub hx))
    have hHx : DifferentiableAt ℝ (Hm (m + N₀)) (Φm (m + N₀) x) :=
      (hHm_cd (m + N₀)).differentiable (by simp) _
    have hfm_fun : fm (m + N₀) = fun y =>
        matCLM D.E_pos (Φm (m + N₀) y) + matCLM D.E_neg (Hm (m + N₀) (Φm (m + N₀) y)) :=
      funext (hfm_eq_def (m + N₀))
    have hfd : HasFDerivAt (fm (m + N₀))
        ((matCLM D.E_pos).comp (fderiv ℝ (Φm (m + N₀)) x) +
          (matCLM D.E_neg).comp ((fderiv ℝ (Hm (m + N₀)) (Φm (m + N₀) x)).comp
            (fderiv ℝ (Φm (m + N₀)) x))) x := by
      rw [hfm_fun]
      exact ((matCLM D.E_pos).hasFDerivAt.comp x hΦx.hasFDerivAt).fun_add
        ((matCLM D.E_neg).hasFDerivAt.comp x (hHx.hasFDerivAt.comp x hΦx.hasFDerivAt))
    change jacMat (fm (m + N₀)) x γ j = _
    rw [jacMat_eq_of_hasFDerivAt hfd γ j, fderiv_eq_matCLM_jacMat hΦx, fderiv_eq_matCLM_jacMat hHx,
      ← matCLM_mul, ← matCLM_mul, ← matCLM_mul]
    simp only [_root_.add_apply, PiLp.add_apply, matCLM_eVec, Matrix.mul_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hjac_f_eq : ∀ x ∈ K, partialDeriv j (fun y => N.f y γ) x =
      (∑ a : Fin n, D.E_pos γ a * jacMat D.Φ x a j) +
      ∑ a : Fin n, ∑ b : Fin n, D.E_neg γ a * jacMat D.H (D.Φ x) a b * jacMat D.Φ x b j := by
    intro x hx
    have hx_dom : x ∈ ball 0 N.R_dom := ball_subset_ball hρ4_lt_Rdom.le (hK_sub hx)
    have hΦ_cd_dom : ContDiffOn ℝ 1 D.Φ (ball 0 N.R_dom) :=
      (((matCLM D.E_pos).contDiff.contDiffOn.comp N.hf_cd (mapsTo_univ _ _)).add
        (matCLM D.E_neg).contDiff.contDiffOn).congr fun y _ => D.hΦ_def y
    have hΦx : DifferentiableAt ℝ D.Φ x :=
      (hΦ_cd_dom.differentiableOn one_ne_zero x hx_dom).differentiableAt (isOpen_ball.mem_nhds hx_dom)
    have hΦx_Dr : D.Φ x ∈ ball (0 : Coord n) D.r :=
      ball_subset_ball hρ_lt_Dr.le (hΦ_good x (ball_subset_closedBall (hK_sub hx))).1
    have hHx : DifferentiableAt ℝ D.H (D.Φ x) :=
      (D.hH_cd.differentiableOn one_ne_zero _ hΦx_Dr).differentiableAt (isOpen_ball.mem_nhds hΦx_Dr)
    have hev : N.f =ᶠ[𝓝 x] fun y => matCLM D.E_pos (D.Φ y) + matCLM D.E_neg (D.H (D.Φ y)) := by
      filter_upwards [isOpen_ball.mem_nhds (hK_sub hx)] with y hy; exact hf_eq_swap y hy
    have hfd : HasFDerivAt N.f
        ((matCLM D.E_pos).comp (fderiv ℝ D.Φ x) +
          (matCLM D.E_neg).comp ((fderiv ℝ D.H (D.Φ x)).comp (fderiv ℝ D.Φ x))) x :=
      (((matCLM D.E_pos).hasFDerivAt.comp x hΦx.hasFDerivAt).fun_add
        ((matCLM D.E_neg).hasFDerivAt.comp x (hHx.hasFDerivAt.comp x hΦx.hasFDerivAt))).congr_of_eventuallyEq
        hev
    change jacMat N.f x γ j = _
    rw [jacMat_eq_of_hasFDerivAt hfd γ j, fderiv_eq_matCLM_jacMat hΦx, fderiv_eq_matCLM_jacMat hHx,
      ← matCLM_mul, ← matCLM_mul, ← matCLM_mul]
    simp only [_root_.add_apply, PiLp.add_apply, matCLM_eVec, Matrix.mul_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hHm_Φm_all : ∀ a b : Fin n, TendstoUniformlyOn
      (fun m x => jacMat (Hm (m + N₀)) (Φm (m + N₀) x) a b)
      (fun x => jacMat D.H (D.Φ x) a b) atTop K := by
    intro a b
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have huc : UniformContinuousOn (fun z => jacMat D.H z a b) Bρ :=
      (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
        ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp D.hH_cd a) b).mono
          (closedBall_subset_ball hρ_lt_Dr))
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη)
    have h1 := (tendsto_add_atTop_nat N₀).eventually
      (Metric.tendstoUniformlyOn_iff.mp (hjac_Hm_unif a b) (η / 2) (half_pos hη))
    have h2 := (tendsto_add_atTop_nat N₀).eventually
      (Metric.tendstoUniformlyOn_iff.mp (hΦm_unif.mono (hK_sub.trans ball_subset_closedBall)) δ hδ)
    filter_upwards [h1, h2] with m hm1 hm2 x hx
    have hΦm_mem : Φm (m + N₀) x ∈ Bρ :=
      ball_subset_closedBall (hΦm_in_ball (m + N₀) (Nat.le_add_left _ _) x
        (ball_subset_closedBall (hK_sub hx)))
    have hΦ_mem : D.Φ x ∈ Bρ :=
      ball_subset_closedBall (hΦ_good x (ball_subset_closedBall (hK_sub hx))).1
    exact lt_of_le_of_lt (dist_triangle _ _ _)
      (by linarith [hm1 (Φm (m + N₀) x) hΦm_mem, hδ_uc (D.Φ x) hΦ_mem (Φm (m + N₀) x) hΦm_mem (hm2 x hx)])
  have hH_bd : ∀ a b : Fin n, ∀ x ∈ K, |jacMat D.H (D.Φ x) a b| ≤ 2 := by
    intro a b x hx
    have hmem : D.Φ x ∈ Bρ := ball_subset_closedBall (hΦ_good x (ball_subset_closedBall (hK_sub hx))).1
    have h1 : |jacMat D.H (D.Φ x) a b - (1 : Mat n) a b| ≤ 1 / 4 :=
      (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans <|
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ a)).trans (hH_near1 _ hmem)
    have h2 : |(1 : Mat n) a b| ≤ 1 := by
      simp only [Matrix.one_apply]
      split_ifs <;> norm_num
    have htri := abs_add_le (jacMat D.H (D.Φ x) a b - (1 : Mat n) a b) ((1 : Mat n) a b)
    simp only [sub_add_cancel] at htri
    linarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  let δu : ℝ := η / (6 * ((n : ℝ) ^ 2 + 1))
  have hall1 : ∀ᶠ m in atTop, ∀ a b : Fin n, ∀ x ∈ K,
      |jacMat D.Φ x a b - jacMat (Φm (m + N₀)) x a b| < δu :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => by
      have h := Metric.tendstoUniformlyOn_iff.mp (hΦ_jac_unif a b) δu (by positivity)
      filter_upwards [h] with m hm x hx; simpa [Real.dist_eq] using hm x hx
  have hall2 : ∀ᶠ m in atTop, ∀ a b : Fin n, ∀ x ∈ K,
      |jacMat D.H (D.Φ x) a b - jacMat (Hm (m + N₀)) (Φm (m + N₀) x) a b| < δu :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => by
      have h := Metric.tendstoUniformlyOn_iff.mp (hHm_Φm_all a b) δu (by positivity)
      filter_upwards [h] with m hm x hx; simpa [Real.dist_eq] using hm x hx
  filter_upwards [hall1, hall2] with m hm1 hm2 x hx
  rw [Real.dist_eq, hjac_f_eq x hx, hjac_fm_eq m x hx]
  have hEp_le1 : ∀ a : Fin n, |D.E_pos γ a| ≤ 1 := fun a => by
    rw [D.hE_pos_def, Matrix.diagonal_apply]; split_ifs <;> norm_num
  have hEn_le1 : ∀ a : Fin n, |D.E_neg γ a| ≤ 1 := fun a => by
    rw [D.hE_neg_def, Matrix.diagonal_apply]; split_ifs <;> norm_num
  have h1 : |(∑ a : Fin n, D.E_pos γ a * jacMat D.Φ x a j) -
      ∑ a : Fin n, D.E_pos γ a * jacMat (Φm (m + N₀)) x a j| ≤ (n : ℝ) * δu := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin n, |D.E_pos γ a * jacMat D.Φ x a j - D.E_pos γ a * jacMat (Φm (m + N₀)) x a j|
        ≤ ∑ _a : Fin n, δu := Finset.sum_le_sum fun a _ => by
          rw [← mul_sub, abs_mul]
          exact (mul_le_mul (hEp_le1 a) (hm1 a j x hx).le (abs_nonneg _) zero_le_one).trans
            (by rw [one_mul])
      _ = (n : ℝ) * δu := by simp [Finset.sum_const, nsmul_eq_mul]
  have h2 : |(∑ a : Fin n, ∑ b : Fin n, D.E_neg γ a * jacMat D.H (D.Φ x) a b * jacMat D.Φ x b j) -
      ∑ a : Fin n, ∑ b : Fin n, D.E_neg γ a *
        jacMat (Hm (m + N₀)) (Φm (m + N₀) x) a b * jacMat (Φm (m + N₀)) x b j| ≤
      4 * (n : ℝ) ^ 2 * δu := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin n, |(∑ b : Fin n, D.E_neg γ a * jacMat D.H (D.Φ x) a b * jacMat D.Φ x b j) -
            ∑ b : Fin n, D.E_neg γ a * jacMat (Hm (m + N₀)) (Φm (m + N₀) x) a b *
              jacMat (Φm (m + N₀)) x b j|
        ≤ ∑ _a : Fin n, ∑ _b : Fin n, 4 * δu := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          have hsplit : D.E_neg γ a * jacMat D.H (D.Φ x) a b * jacMat D.Φ x b j -
              D.E_neg γ a * jacMat (Hm (m + N₀)) (Φm (m + N₀) x) a b * jacMat (Φm (m + N₀)) x b j =
              D.E_neg γ a * jacMat D.H (D.Φ x) a b * (jacMat D.Φ x b j - jacMat (Φm (m + N₀)) x b j) +
              D.E_neg γ a * (jacMat D.H (D.Φ x) a b - jacMat (Hm (m + N₀)) (Φm (m + N₀) x) a b) *
                jacMat (Φm (m + N₀)) x b j := by ring
          rw [hsplit]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have ha1 := hEn_le1 a
          have ha2 := hH_bd a b x hx
          have ha3 := (hm1 b j x hx).le
          have ha4 := (hm2 a b x hx).le
          have ha5 := hΦm_lip_bound (m + N₀) (Nat.le_add_left _ _) x (hK_sub hx) b j
          have hb1 : |D.E_neg γ a| * |jacMat D.H (D.Φ x) a b| *
              |jacMat D.Φ x b j - jacMat (Φm (m + N₀)) x b j| ≤ 2 * δu := by
            calc _ ≤ 1 * 2 * δu := by gcongr
              _ = 2 * δu := by ring
          have hb2 : |D.E_neg γ a| *
              |jacMat D.H (D.Φ x) a b - jacMat (Hm (m + N₀)) (Φm (m + N₀) x) a b| *
              |jacMat (Φm (m + N₀)) x b j| ≤ 2 * δu := by
            calc _ ≤ 1 * δu * 2 := by gcongr
              _ = 2 * δu := by ring
          linarith
      _ = 4 * (n : ℝ) ^ 2 * δu := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsplit_tot : ((∑ a : Fin n, D.E_pos γ a * jacMat D.Φ x a j) +
        ∑ a : Fin n, ∑ b : Fin n, D.E_neg γ a * jacMat D.H (D.Φ x) a b * jacMat D.Φ x b j) -
      ((∑ a : Fin n, D.E_pos γ a * jacMat (Φm (m + N₀)) x a j) +
        ∑ a : Fin n, ∑ b : Fin n, D.E_neg γ a *
          jacMat (Hm (m + N₀)) (Φm (m + N₀) x) a b * jacMat (Φm (m + N₀)) x b j) =
      ((∑ a : Fin n, D.E_pos γ a * jacMat D.Φ x a j) -
        ∑ a : Fin n, D.E_pos γ a * jacMat (Φm (m + N₀)) x a j) +
      ((∑ a : Fin n, ∑ b : Fin n, D.E_neg γ a * jacMat D.H (D.Φ x) a b * jacMat D.Φ x b j) -
        ∑ a : Fin n, ∑ b : Fin n, D.E_neg γ a *
          jacMat (Hm (m + N₀)) (Φm (m + N₀) x) a b * jacMat (Φm (m + N₀)) x b j) := by ring
  rw [hsplit_tot]
  have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsmall : (n : ℝ) * δu + 4 * (n : ℝ) ^ 2 * δu < η := by
    dsimp only [δu]
    have hden : 0 < 6 * ((n : ℝ) ^ 2 + 1) := by positivity
    have hlt : (n : ℝ) + 4 * (n : ℝ) ^ 2 < 6 * ((n : ℝ) ^ 2 + 1) := by
      nlinarith only [sq_nonneg ((n : ℝ) - 1)]
    have heq : (n : ℝ) * (η / (6 * ((n : ℝ) ^ 2 + 1))) +
        4 * (n : ℝ) ^ 2 * (η / (6 * ((n : ℝ) ^ 2 + 1))) =
        η * (((n : ℝ) + 4 * (n : ℝ) ^ 2) / (6 * ((n : ℝ) ^ 2 + 1))) := by ring
    rw [heq]
    have hfrac : ((n : ℝ) + 4 * (n : ℝ) ^ 2) / (6 * ((n : ℝ) ^ 2 + 1)) < 1 :=
      (div_lt_one hden).mpr hlt
    nlinarith only [hfrac, hη]
  linarith
lemma exists_f_W22_of_H_W22 {N : NormalizedLocalIsometry n} (D : PartialGraphSwapData N)
    {w : Fin n → Fin n → Fin n → Coord n → ℝ}
    (hw : ∀ γ j k : Fin n,
      MemLp (w γ j k) 2 (volume.restrict (ball (0 : Coord n) (D.r / 4))) ∧
      HasWeakPartial (partialDeriv j (fun z => D.H z γ)) (w γ j k) k
        (ball (0 : Coord n) (D.r / 4))) :
    ∃ (r_f : ℝ), 0 < r_f ∧ r_f < N.R_dom ∧
    ∃ (v : Fin n → Fin n → Fin n → Coord n → ℝ) (C_f δ_f : ℝ),
      0 ≤ C_f ∧ 0 < δ_f ∧
      ∀ γ j k : Fin n,
        MemLp (v γ j k) 2 (volume.restrict (ball (0 : Coord n) r_f)) ∧
        HasWeakPartial (partialDeriv j (fun x => N.f x γ)) (v γ j k) k (ball 0 r_f) ∧
        (∀ t : ℝ, t ≠ 0 → |t| < δ_f →
          MemLp (diffQuot k t (partialDeriv j (fun x => N.f x γ))) 2
            (volume.restrict (ball (0 : Coord n) r_f)) ∧
          ∫ x in ball (0 : Coord n) r_f,
            (diffQuot k t (partialDeriv j (fun x => N.f x γ)) x) ^ 2 ≤ C_f ^ 2) := by
  obtain ⟨A⟩ := exists_mollified_swap_approx D hw
  obtain ⟨I⟩ := exists_inverted_swap_approx A
  obtain ⟨C_tr, hC_tr_nn, hfm_hess_pt⟩ := fm_hessian_pt_bound I
  let C_f : ℝ := Real.sqrt (C_tr * I.M_det * ((n : ℝ) ^ 3 * A.CW_sq) + 1)
  have hC_f_nn : 0 ≤ C_f := Real.sqrt_nonneg _
  have hfm_L2 := fm_hessian_L2_bound I hC_tr_nn hfm_hess_pt
  have hjac_fm_unif := fm_jac_tendstoUniformlyOn I
  let r_f : ℝ := A.ρ / 8
  have hr_f_pos : 0 < r_f := div_pos A.hρ_pos (by norm_num)
  have hr_f_lt4 : r_f < A.ρ / 4 := by dsimp only [r_f]; linarith [A.hρ_pos]
  have hr_f_lt : r_f < N.R_dom := by dsimp only [r_f]; linarith [A.hρ_lt_Rdom, A.hρ_pos]
  have hex_v : ∀ p : Fin n × Fin n × Fin n, ∃ vp : Coord n → ℝ,
      MemLp vp 2 (volume.restrict (ball (0 : Coord n) r_f)) ∧
      HasWeakPartial (partialDeriv p.2.1 (fun x => N.f x p.1)) vp p.2.2 (ball 0 r_f) := by
    rintro ⟨γ, j, k⟩
    obtain ⟨vp, hvp_mem, _, hvp_weak⟩ := exists_weakDeriv_L2_of_smooth_approx isOpen_ball
      (fun m => partialDeriv j (fun y => I.fm (m + A.N₀) y γ)) k hC_f_nn
      (fun m =>
        (contDiffOn_one_partialDeriv_of_infty isOpen_ball
          (I.hfm_cd (m + A.N₀) (Nat.le_add_left _ _)) γ j).mono (ball_subset_ball hr_f_lt4.le))
      (fun K hK hK_sub => hjac_fm_unif γ j K hK (hK_sub.trans (ball_subset_ball hr_f_lt4.le)))
      (fun m => by
        obtain ⟨hm_mem, hm_sq⟩ := hfm_L2 (m + A.N₀) (Nat.le_add_left _ _) γ j k
        refine ⟨hm_mem.mono_measure (Measure.restrict_mono (ball_subset_ball hr_f_lt4.le) le_rfl),
          ?_⟩
        exact (setIntegral_mono_set hm_mem.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
          (LE.le.eventuallyLE (ball_subset_ball hr_f_lt4.le))).trans hm_sq)
    exact ⟨vp, hvp_mem, hvp_weak⟩
  choose v hv using hex_v
  refine ⟨r_f, hr_f_pos, hr_f_lt, fun γ j k => v (γ, j, k), C_f, A.ρ / 16, hC_f_nn,
    div_pos A.hρ_pos (by norm_num),
    fun γ j k => ⟨(hv (γ, j, k)).1, (hv (γ, j, k)).2, fun t ht ht_lt => ?_⟩⟩
  have hrf_t : r_f + |t| < A.ρ / 4 := by dsimp only [r_f]; linarith [A.hρ_pos]
  have hrf_t_Rdom : r_f + |t| < N.R_dom := by linarith [A.hρ_lt_Rdom, A.hρ_pos]
  have hcont_dq : ContinuousOn (diffQuot k t (partialDeriv j (fun x => N.f x γ)))
      (closedBall (0 : Coord n) r_f) := by
    have h1 : ContinuousOn (partialDeriv j (fun x => N.f x γ)) (closedBall (0 : Coord n) r_f) :=
      (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd γ) j).mono
        (closedBall_subset_ball hr_f_lt)
    have h2 : ContinuousOn (fun x => partialDeriv j (fun y => N.f y γ) (x + t • eVec k))
        (closedBall (0 : Coord n) r_f) :=
      (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd γ) j).comp
        (by fun_prop) fun x hx => by
          rw [mem_closedBall, dist_zero_right] at hx
          rw [mem_ball, dist_zero_right]
          calc ‖x + t • eVec k‖ ≤ ‖x‖ + ‖t • eVec k‖ := norm_add_le _ _
            _ = ‖x‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
            _ < N.R_dom := by linarith
    unfold diffQuot; exact (h2.sub h1).div_const t
  have hmem_dq : MemLp (diffQuot k t (partialDeriv j (fun x => N.f x γ))) 2
      (volume.restrict (ball (0 : Coord n) r_f)) := by
    rw [memLp_two_iff_integrable_sq_norm
      ((hcont_dq.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)]
    exact ((hcont_dq.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  refine ⟨hmem_dq, ?_⟩
  have hm_bd : ∀ m : ℕ, ∫ x in ball (0 : Coord n) r_f,
      (diffQuot k t (partialDeriv j (fun y => I.fm (m + A.N₀) y γ)) x) ^ 2 ≤ C_f ^ 2 := by
    intro m
    have hcd1 : ContDiffOn ℝ 1 (partialDeriv j (fun y => I.fm (m + A.N₀) y γ)) (ball 0 (A.ρ / 4)) :=
      contDiffOn_one_partialDeriv_of_infty isOpen_ball
        (I.hfm_cd (m + A.N₀) (Nat.le_add_left _ _)) γ j
    have hstep := setIntegral_diffQuot_sq_le_of_contDiffOn hr_f_pos ht hrf_t hcd1 k
    obtain ⟨hm_mem, hm_sq⟩ := hfm_L2 (m + A.N₀) (Nat.le_add_left _ _) γ j k
    have hmono := setIntegral_mono_set hm_mem.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)
      (LE.le.eventuallyLE (ball_subset_ball hrf_t.le))
    exact hstep.trans (hmono.trans hm_sq)
  have hunif_big := hjac_fm_unif γ j (closedBall (0 : Coord n) (r_f + |t|))
    (isCompact_closedBall _ _) (closedBall_subset_ball hrf_t)
  have hlim_dq : Tendsto (fun m => ∫ x in ball (0 : Coord n) r_f,
      (diffQuot k t (partialDeriv j (fun y => I.fm (m + A.N₀) y γ)) x) ^ 2) atTop
      (𝓝 (∫ x in ball (0 : Coord n) r_f,
        (diffQuot k t (partialDeriv j (fun y => N.f y γ)) x) ^ 2)) := by
    obtain ⟨N1, hN1⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp hunif_big 1 zero_lt_one).exists_forall_of_atTop
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Coord n) (r_f + |t|)).exists_bound_of_continuousOn
      ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd γ) j).mono
        (closedBall_subset_ball hrf_t_Rdom))
    let dom_c : ℝ := ((2 * (max M0 0 + 1)) / |t|) ^ 2
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => dom_c) ?_ ?_
      (integrableOn_const (measure_ball_lt_top.ne)) ?_
    · refine Eventually.of_forall fun m => ?_
      have hcd1 : ContDiffOn ℝ 1 (partialDeriv j (fun y => I.fm (m + A.N₀) y γ))
          (ball 0 (A.ρ / 4)) :=
        contDiffOn_one_partialDeriv_of_infty isOpen_ball
          (I.hfm_cd (m + A.N₀) (Nat.le_add_left _ _)) γ j
      have hc : ContinuousOn (fun x =>
          (diffQuot k t (partialDeriv j (fun y => I.fm (m + A.N₀) y γ)) x) ^ 2) (ball 0 r_f) := by
        unfold diffQuot
        have h1 : ContinuousOn (fun x =>
            partialDeriv j (fun y => I.fm (m + A.N₀) y γ) (x + t • eVec k)) (ball 0 r_f) :=
          hcd1.continuousOn.comp (by fun_prop) fun x hx => by
            rw [mem_ball, dist_zero_right] at hx ⊢
            calc ‖x + t • eVec k‖ ≤ ‖x‖ + ‖t • eVec k‖ := norm_add_le _ _
              _ = ‖x‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
              _ < A.ρ / 4 := by linarith
        exact (((h1.sub (hcd1.continuousOn.mono
          (ball_subset_ball hr_f_lt4.le))).div_const t).pow 2)
      exact hc.aestronglyMeasurable measurableSet_ball
    · filter_upwards [Filter.eventually_ge_atTop N1] with m hm
      rw [ae_restrict_iff' measurableSet_ball]
      refine Eventually.of_forall fun x hx => ?_
      have hx_cl : x ∈ closedBall (0 : Coord n) (r_f + |t|) :=
        ball_subset_closedBall (ball_subset_ball (by linarith [abs_nonneg t]) hx)
      have hxt_cl : x + t • eVec k ∈ closedBall (0 : Coord n) (r_f + |t|) := by
        rw [mem_ball, dist_zero_right] at hx
        rw [mem_closedBall, dist_zero_right]
        calc ‖x + t • eVec k‖ ≤ ‖x‖ + ‖t • eVec k‖ := norm_add_le _ _
          _ = ‖x‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
          _ ≤ r_f + |t| := by linarith
      have hbd_pt : ∀ y ∈ closedBall (0 : Coord n) (r_f + |t|),
          |partialDeriv j (fun w => I.fm (m + A.N₀) w γ) y| ≤ max M0 0 + 1 := fun y hy => by
        have hd : |partialDeriv j (fun w => I.fm (m + A.N₀) w γ) y -
            partialDeriv j (fun w => N.f w γ) y| < 1 := by
          have h1 := hN1 m hm y hy
          rw [Real.dist_eq, abs_sub_comm] at h1
          exact h1
        have hb : |partialDeriv j (fun w => N.f w γ) y| ≤ max M0 0 :=
          (hM0 y hy).trans (le_max_left _ _)
        linarith [abs_sub_abs_le_abs_sub (partialDeriv j (fun w => I.fm (m + A.N₀) w γ) y)
          (partialDeriv j (fun w => N.f w γ) y)]
      have hdq_abs : |diffQuot k t (partialDeriv j (fun y => I.fm (m + A.N₀) y γ)) x| ≤
          (2 * (max M0 0 + 1)) / |t| := by
        rw [diffQuot, abs_div]
        refine div_le_div_of_nonneg_right ?_ (abs_nonneg t)
        have htri := (abs_sub _ _).trans (add_le_add (hbd_pt _ hxt_cl) (hbd_pt _ hx_cl))
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [dom_c]
      nlinarith only [hdq_abs, sq_abs (diffQuot k t (partialDeriv j (fun y => I.fm (m + A.N₀) y γ)) x),
        abs_nonneg (diffQuot k t (partialDeriv j (fun y => I.fm (m + A.N₀) y γ)) x),
        div_nonneg (by positivity : (0 : ℝ) ≤ 2 * (max M0 0 + 1)) (abs_nonneg t)]
    · rw [ae_restrict_iff' measurableSet_ball]
      refine Eventually.of_forall fun x hx => ?_
      have hx_cl : x ∈ closedBall (0 : Coord n) (r_f + |t|) :=
        ball_subset_closedBall (ball_subset_ball (by linarith [abs_nonneg t]) hx)
      have hxt_cl : x + t • eVec k ∈ closedBall (0 : Coord n) (r_f + |t|) := by
        rw [mem_ball, dist_zero_right] at hx
        rw [mem_closedBall, dist_zero_right]
        calc ‖x + t • eVec k‖ ≤ ‖x‖ + ‖t • eVec k‖ := norm_add_le _ _
          _ = ‖x‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
          _ ≤ r_f + |t| := by linarith
      unfold diffQuot
      exact (((hunif_big.tendsto_at hxt_cl).sub (hunif_big.tendsto_at hx_cl)).div_const t).pow 2
  exact le_of_tendsto hlim_dq (Eventually.of_forall hm_bd)
end SmoothTransfer
end Mod3b

section Mod3c
open Filter Topology Set Metric MeasureTheory ContinuousLinearMap Matrix
open scoped ContDiff Topology Matrix ENNReal RealInnerProductSpace
section KoszulAndBootstrap
variable {n : ℕ}
private lemma locallyIntegrableOn_finset_sum_fun {ι : Type*} (s : Finset ι)
    {f : ι → Coord n → ℝ} {U : Set (Coord n)}
    (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) U volume) :
    LocallyIntegrableOn (fun x => ∑ i ∈ s, f i x) U volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (locallyIntegrableOn_const (0 : ℝ))
  | insert a t hat ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma isom_term2_tendsto (N : NormalizedLocalIsometry n)
    {r_f C_f δ_f δ₁ : ℝ} (hr_f_lt : r_f < N.R_dom)
    (hC_f_nn : 0 ≤ C_f) (hδ_f_pos : 0 < δ_f) (hδ₁ : 0 < δ₁)
    {v : Fin n → Fin n → Fin n → Coord n → ℝ}
    (hv : ∀ γ j k : Fin n,
      MemLp (v γ j k) 2 (volume.restrict (ball (0 : Coord n) r_f)) ∧
      HasWeakPartial (partialDeriv j (fun x => N.f x γ)) (v γ j k) k (ball 0 r_f) ∧
      (∀ t : ℝ, t ≠ 0 → |t| < δ_f →
        MemLp (diffQuot k t (partialDeriv j (fun x => N.f x γ))) 2
          (volume.restrict (ball (0 : Coord n) r_f)) ∧
        ∫ x in ball (0 : Coord n) r_f,
          (diffQuot k t (partialDeriv j (fun x => N.f x γ)) x) ^ 2 ≤ C_f ^ 2))
    {φ : Coord n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ ball (0 : Coord n) r_f)
    (hct_sub : cthickening δ₁ (tsupport φ) ⊆ ball (0 : Coord n) r_f)
    (i j k α β : Fin n) :
    Tendsto (fun t : ℝ => ∫ x in ball (0 : Coord n) r_f,
      N.h (N.f x) α β * diffQuot k t (partialDeriv i (fun w => N.f w α)) x *
        partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x) (𝓝[≠] 0)
      (𝓝 (∫ x in ball (0 : Coord n) r_f, N.h (N.f x) α β * v α i k x *
        partialDeriv j (fun w => N.f w β) x * φ x)) := by
  let B : Set (Coord n) := ball (0 : Coord n) r_f
  have hB_sub : B ⊆ ball (0 : Coord n) N.R_dom := ball_subset_ball hr_f_lt.le
  let δ₂ : ℝ := min (δ₁ / 2) (δ_f / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hδ₁) (half_pos hδ_f_pos)
  have hK₂_sub : cthickening δ₁ (tsupport φ) ⊆ B := hct_sub
  have hK₂_comp : IsCompact (cthickening δ₁ (tsupport φ)) := hsupp.cthickening
  have hthick_in : ∀ t : ℝ, |t| < δ₂ → ∀ x ∈ Metric.thickening (δ₁ / 2) (tsupport φ),
      x ∈ cthickening δ₁ (tsupport φ) ∧ x + t • eVec k ∈ cthickening δ₁ (tsupport φ) := by
    intro t ht x hx
    rw [Metric.mem_thickening_iff] at hx
    obtain ⟨y, hy, hdist⟩ := hx
    have h1 : x ∈ cthickening δ₁ (tsupport φ) :=
      Metric.mem_cthickening_of_dist_le x y δ₁ (tsupport φ) hy (by linarith)
    have h2 : x + t • eVec k ∈ cthickening δ₁ (tsupport φ) := by
      refine Metric.mem_cthickening_of_dist_le (x + t • eVec k) y δ₁ (tsupport φ) hy ?_
      have htri : dist (x + t • eVec k) y ≤ dist (x + t • eVec k) x + dist x y :=
        dist_triangle _ _ _
      have hdx : dist (x + t • eVec k) x = |t| := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
      have ht1 : |t| < δ₁ / 2 := lt_of_lt_of_le ht (min_le_left _ _)
      linarith
    exact ⟨h1, h2⟩
  have hnot_thick : ∀ x ∉ Metric.thickening (δ₁ / 2) (tsupport φ), φ =ᶠ[𝓝 x] 0 := by
    intro x hx
    have hnot : x ∉ tsupport φ := fun hm =>
      hx (Metric.self_subset_thickening (half_pos hδ₁) _ hm)
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hseg_in : ∀ t : ℝ, |t| < δ₂ → ∀ x ∈ tsupport φ, ∀ τ ∈ uIcc (0 : ℝ) t,
      x + τ • eVec k ∈ cthickening δ₁ (tsupport φ) := by
    intro t ht x hx τ hτ
    have hτ_le : |τ| ≤ |t| := by
      rcases le_total 0 t with h0 | h0
      · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
      · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1]
    have ht1 : |t| < δ₁ / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    refine Metric.mem_cthickening_of_dist_le (x + τ • eVec k) x δ₁ (tsupport φ) hx ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
    linarith
  have hmk_test : ∀ F : Coord n → ℝ, ContinuousOn F B →
      Continuous (fun x => B.indicator F x * φ x) ∧
      HasCompactSupport (fun x => B.indicator F x * φ x) ∧
      tsupport (fun x => B.indicator F x * φ x) ⊆ B := by
    intro F hF
    have hc : Continuous (fun x => B.indicator F x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ B
      · have hev : B.indicator F =ᶠ[𝓝 x] F := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy; exact indicator_of_mem hy F
        exact ((hF.continuousAt (isOpen_ball.mem_nhds hx)).congr hev.symm).mul
          hφ.continuous.continuousAt
      · have hnot : x ∉ tsupport φ := fun hm => hx (hsub hm)
        have hev : (fun y => B.indicator F y * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact ⟨hc, hsupp.mul_left, (tsupport_mul_subset_right (f := B.indicator F) (g := φ)).trans hsub⟩
  let F_main : Coord n → ℝ := fun x =>
    B.indicator (fun y => N.h (N.f y) α β * partialDeriv j (fun w => N.f w β) y) x * φ x
  have hF_c : ContinuousOn (fun y => N.h (N.f y) α β * partialDeriv j (fun w => N.f w β) y) B :=
    ((N.hh_cd α β).continuousOn.comp (N.hf_cd.continuousOn.mono hB_sub)
      (fun y hy => N.hf_maps (hB_sub hy))).mul
      ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).mono hB_sub)
  obtain ⟨hFm_cont, hFm_supp, hFm_sub⟩ := hmk_test _ hF_c
  have hloc_df : LocallyIntegrableOn (partialDeriv i (fun w => N.f w α)) B volume :=
    ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) i).mono
      hB_sub).locallyIntegrableOn measurableSet_ball
  have hmain := tendsto_integral_diffQuot_mul_of_continuous isOpen_ball hloc_df
    (hv α i k).1 k (hv α i k).2.1 hC_f_nn hδ_f_pos (hv α i k).2.2
    hFm_cont hFm_supp hFm_sub
  have herr0 : Tendsto (fun t : ℝ => ∫ x in B,
      diffQuot k t (partialDeriv i (fun w => N.f w α)) x *
        (N.h (N.f x) α β * (partialDeriv j (fun w => N.f w β) (x + t • eVec k) -
          partialDeriv j (fun w => N.f w β) x) * φ x)) (𝓝[≠] 0) (𝓝 0) := by
    obtain ⟨Mh, hMh⟩ := hsupp.exists_bound_of_continuousOn
      (((N.hh_cd α β).continuousOn.comp (N.hf_cd.continuousOn.mono hB_sub)
        (fun y hy => N.hf_maps (hB_sub hy))).mul hφ.continuous.continuousOn |>.mono hsub)
    let M_prod : ℝ := max Mh 0
    have huc : UniformContinuousOn (partialDeriv j (fun w => N.f w β))
        (cthickening δ₁ (tsupport φ)) :=
      hK₂_comp.uniformContinuousOn_of_continuous
        ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).mono
          (hK₂_sub.trans hB_sub))
    rw [Metric.tendsto_nhds]
    intro η hη
    let vol_B : ℝ := (volume B).toReal
    let denom : ℝ := (C_f + 1) * (M_prod + 1) * (Real.sqrt vol_B + 1)
    have hden_pos : 0 < denom := by positivity
    obtain ⟨ρ_uc, hρ_uc, huc_bd⟩ := Metric.uniformContinuousOn_iff.mp huc (η / denom) (by positivity)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₂_pos hρ_uc)] with t ht hne
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht2 : |t| < δ₂ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht_uc : |t| < ρ_uc := lt_of_lt_of_le ht (min_le_right _ _)
    have ht_δf : |t| < δ_f := lt_of_lt_of_le ht2 ((min_le_right _ _).trans (half_lt_self hδ_f_pos).le)
    obtain ⟨hdq_mem, hdq_sq⟩ := (hv α i k).2.2 t hne ht_δf
    let G : Coord n → ℝ := fun x =>
      N.h (N.f x) α β * (partialDeriv j (fun w => N.f w β) (x + t • eVec k) -
        partialDeriv j (fun w => N.f w β) x) * φ x
    have hG_bd : ∀ x ∈ B, |G x| ≤ M_prod * (η / denom) := by
      intro x _
      by_cases hts : x ∈ tsupport φ
      · have hxK : x ∈ cthickening δ₁ (tsupport φ) := Metric.self_subset_cthickening _ hts
        have hxtK : x + t • eVec k ∈ cthickening δ₁ (tsupport φ) :=
          hseg_in t ht2 x hts t Set.right_mem_uIcc
        have hdist : dist (x + t • eVec k) x < ρ_uc := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
          exact ht_uc
        have hdiff := (huc_bd _ hxtK _ hxK hdist).le
        rw [Real.dist_eq] at hdiff
        have hhp : |N.h (N.f x) α β * φ x| ≤ M_prod := (hMh x hts).trans (le_max_left _ _)
        have hGeq : G x = (N.h (N.f x) α β * φ x) *
            (partialDeriv j (fun w => N.f w β) (x + t • eVec k) -
              partialDeriv j (fun w => N.f w β) x) := by dsimp only [G]; ring
        rw [hGeq, abs_mul]
        exact mul_le_mul hhp hdiff (abs_nonneg _) (by positivity)
      · simp only [G, image_eq_zero_of_notMem_tsupport hts, mul_zero, abs_zero]
        positivity
    have hG_cont : Continuous G := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Metric.thickening (δ₁ / 2) (tsupport φ)
      · obtain ⟨hxK, hxtK⟩ := hthick_in t ht2 x hx
        have hxB := hK₂_sub hxK; have hxtB := hK₂_sub hxtK
        have hh := (N.hh_cd α β).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (N.hf_maps (hB_sub hxB))) |>.comp
          (N.hf_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hB_sub hxB)))
        have hB1 := continuousAt_comp_add_right ((partialDeriv_continuousOn isOpen_ball
          (ContDiffOn.coord_iff.mp N.hf_cd β) j).continuousAt
          (isOpen_ball.mem_nhds (hB_sub hxtB)))
        have hB2 := (partialDeriv_continuousOn isOpen_ball
          (ContDiffOn.coord_iff.mp N.hf_cd β) j).continuousAt
          (isOpen_ball.mem_nhds (hB_sub hxB))
        exact (hh.mul (hB1.sub hB2)).mul hφ.continuous.continuousAt
      · have hev : G =ᶠ[𝓝 x] 0 := by
          filter_upwards [hnot_thick x hx] with y hy; simp [G, hy]
        exact continuousAt_const.congr hev.symm
    have hG_mem : MemLp G 2 (volume.restrict B) :=
      (hG_cont.memLp_of_hasCompactSupport hsupp.mul_left).restrict B
    have hCS := abs_real_inner_le_norm (hdq_mem.toLp _) (hG_mem.toLp G)
    have hinner : ⟪hdq_mem.toLp _, hG_mem.toLp G⟫ =
        ∫ x in B, diffQuot k t (partialDeriv i (fun w => N.f w α)) x * G x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdq_mem.coeFn_toLp, hG_mem.coeFn_toLp] with x h1 h2
      simp [h1, h2, mul_comm]
    have hnf : ‖hdq_mem.toLp _‖ ≤ C_f := by
      have hsq : ‖hdq_mem.toLp (diffQuot k t (partialDeriv i (fun w => N.f w α)))‖ ^ 2 =
          ∫ x in B, (diffQuot k t (partialDeriv i (fun w => N.f w α)) x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hdq_mem.coeFn_toLp] with x h1; simp [h1, sq]
      nlinarith [norm_nonneg (hdq_mem.toLp (diffQuot k t (partialDeriv i (fun w => N.f w α))))]
    have hng : ‖hG_mem.toLp G‖ ≤ M_prod * (η / denom) * Real.sqrt vol_B := by
      have hsq : ‖hG_mem.toLp G‖ ^ 2 ≤ (M_prod * (η / denom)) ^ 2 * vol_B := by
        have heq : ‖hG_mem.toLp G‖ ^ 2 = ∫ x in B, (G x) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hG_mem.coeFn_toLp] with x h1; simp [h1, sq]
        rw [heq]
        calc ∫ x in B, (G x) ^ 2
            ≤ ∫ _x in B, (M_prod * (η / denom)) ^ 2 := by
              refine setIntegral_mono_on hG_mem.integrable_sq
                (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun x hx => ?_
              have := hG_bd x hx
              nlinarith [sq_abs (G x), abs_nonneg (G x)]
          _ = (M_prod * (η / denom)) ^ 2 * vol_B := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      have hsq' : ‖hG_mem.toLp G‖ ^ 2 ≤ (M_prod * (η / denom) * Real.sqrt vol_B) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; exact hsq
      nlinarith [norm_nonneg (hG_mem.toLp G), Real.sqrt_nonneg vol_B,
        mul_nonneg (mul_nonneg (le_max_right Mh 0) (div_nonneg hη.le hden_pos.le))
          (Real.sqrt_nonneg vol_B)]
    rw [Real.dist_eq, sub_zero, ← hinner]
    have hle : |⟪hdq_mem.toLp _, hG_mem.toLp G⟫| ≤
        C_f * (M_prod * (η / denom) * Real.sqrt vol_B) :=
      hCS.trans (mul_le_mul hnf hng (norm_nonneg _) hC_f_nn)
    have hlt : C_f * (M_prod * (η / denom) * Real.sqrt vol_B) < η := by
      have hlt1 : C_f * M_prod * Real.sqrt vol_B < denom := by
        dsimp only [denom]
        have h1 : C_f < C_f + 1 := by linarith
        have h2 : M_prod < M_prod + 1 := by linarith
        have h3 : Real.sqrt vol_B < Real.sqrt vol_B + 1 := by linarith
        nlinarith [Real.sqrt_nonneg vol_B, le_max_right Mh 0]
      have heq : C_f * (M_prod * (η / denom) * Real.sqrt vol_B) =
          η * ((C_f * M_prod * Real.sqrt vol_B) / denom) := by ring
      rw [heq]
      have hfrac : (C_f * M_prod * Real.sqrt vol_B) / denom < 1 :=
        (div_lt_one hden_pos).mpr hlt1
      nlinarith
    linarith
  have hsum := hmain.add herr0
  rw [add_zero] at hsum
  have hlim_eq : ∫ x in B, v α i k x * F_main x =
      ∫ x in B, N.h (N.f x) α β * v α i k x * partialDeriv j (fun w => N.f w β) x * φ x := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    simp only [F_main, indicator_of_mem hx]; ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₂_pos] with t ht hne
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have ht_δf : |t| < δ_f := lt_of_lt_of_le ht ((min_le_right _ _).trans (half_lt_self hδ_f_pos).le)
  obtain ⟨hdq_mem, _⟩ := (hv α i k).2.2 t hne ht_δf
  let G : Coord n → ℝ := fun x =>
    N.h (N.f x) α β * (partialDeriv j (fun w => N.f w β) (x + t • eVec k) -
      partialDeriv j (fun w => N.f w β) x) * φ x
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Metric.thickening (δ₁ / 2) (tsupport φ)
    · obtain ⟨hxK, hxtK⟩ := hthick_in t ht x hx
      have hxB := hK₂_sub hxK; have hxtB := hK₂_sub hxtK
      have hh := (N.hh_cd α β).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (N.hf_maps (hB_sub hxB))) |>.comp
        (N.hf_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hB_sub hxB)))
      have hB1 := continuousAt_comp_add_right ((partialDeriv_continuousOn isOpen_ball
        (ContDiffOn.coord_iff.mp N.hf_cd β) j).continuousAt
        (isOpen_ball.mem_nhds (hB_sub hxtB)))
      have hB2 := (partialDeriv_continuousOn isOpen_ball
        (ContDiffOn.coord_iff.mp N.hf_cd β) j).continuousAt
        (isOpen_ball.mem_nhds (hB_sub hxB))
      exact (hh.mul (hB1.sub hB2)).mul hφ.continuous.continuousAt
    · have hev : G =ᶠ[𝓝 x] 0 := by
        filter_upwards [hnot_thick x hx] with y hy; simp [G, hy]
      exact continuousAt_const.congr hev.symm
  have hG_mem : MemLp G 2 (volume.restrict B) :=
    (hG_cont.memLp_of_hasCompactSupport hsupp.mul_left).restrict B
  have hFm_mem : MemLp F_main 2 (volume.restrict B) :=
    (hFm_cont.memLp_of_hasCompactSupport hFm_supp).restrict B
  have h1 : IntegrableOn
      (fun x => diffQuot k t (partialDeriv i (fun w => N.f w α)) x * F_main x) B volume :=
    hdq_mem.integrable_mul hFm_mem
  have h2 : IntegrableOn
      (fun x => diffQuot k t (partialDeriv i (fun w => N.f w α)) x * G x) B volume :=
    hdq_mem.integrable_mul hG_mem
  change (∫ x in B, diffQuot k t (partialDeriv i (fun w => N.f w α)) x * F_main x) +
      (∫ x in B, diffQuot k t (partialDeriv i (fun w => N.f w α)) x * G x) = _
  rw [← integral_add h1 h2]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  simp only [F_main, G, indicator_of_mem hx]; ring
private lemma isom_weak_first_deriv_ae (N : NormalizedLocalIsometry n)
    {r_f C_f δ_f : ℝ} (hr_f_pos : 0 < r_f) (hr_f_lt : r_f < N.R_dom)
    (hC_f_nn : 0 ≤ C_f) (hδ_f_pos : 0 < δ_f)
    {v : Fin n → Fin n → Fin n → Coord n → ℝ}
    (hv : ∀ γ j k : Fin n,
      MemLp (v γ j k) 2 (volume.restrict (ball (0 : Coord n) r_f)) ∧
      HasWeakPartial (partialDeriv j (fun x => N.f x γ)) (v γ j k) k (ball 0 r_f) ∧
      (∀ t : ℝ, t ≠ 0 → |t| < δ_f →
        MemLp (diffQuot k t (partialDeriv j (fun x => N.f x γ))) 2
          (volume.restrict (ball (0 : Coord n) r_f)) ∧
        ∫ x in ball (0 : Coord n) r_f,
          (diffQuot k t (partialDeriv j (fun x => N.f x γ)) x) ^ 2 ≤ C_f ^ 2))
    (i j k : Fin n) :
    let B : Set (Coord n) := ball (0 : Coord n) r_f
    let dh_comp : Fin n → Fin n → Fin n → Coord n → ℝ := fun α β c x =>
      ∑ δ : Fin n, partialDeriv δ (fun y => N.h y α β) (N.f x) *
        partialDeriv c (fun y => N.f y δ) x
    ∀ᵐ x ∂(volume.restrict B),
      (∑ α : Fin n, ∑ β : Fin n,
        N.h (N.f x) α β * (v α i k x * partialDeriv j (fun y => N.f y β) x +
          partialDeriv i (fun y => N.f y α) x * v β j k x)) +
      (∑ α : Fin n, ∑ β : Fin n,
        dh_comp α β k x * partialDeriv i (fun y => N.f y α) x *
          partialDeriv j (fun y => N.f y β) x) -
      partialDeriv k (fun y => N.g y i j) x = 0 := by
  intro B dh_comp
  have hB_sub : B ⊆ ball (0 : Coord n) N.R_dom := ball_subset_ball hr_f_lt.le
  have hdh_eq : ∀ α β c, ∀ x ∈ B,
      partialDeriv c (fun y => N.h (N.f y) α β) x = dh_comp α β c x := by
    intro α β c x hx
    have hx_dom : x ∈ ball 0 N.R_dom := hB_sub hx
    have hf_diff : DifferentiableAt ℝ N.f x :=
      (N.hf_cd.differentiableOn one_ne_zero x hx_dom).differentiableAt (isOpen_ball.mem_nhds hx_dom)
    have hh_diff : DifferentiableAt ℝ (fun y => N.h y α β) (N.f x) :=
      ((N.hh_cd α β).differentiableOn (by simp) _ (N.hf_maps hx_dom)).differentiableAt
        (isOpen_ball.mem_nhds (N.hf_maps hx_dom))
    have hcomp := hh_diff.hasFDerivAt.comp x hf_diff.hasFDerivAt
    change partialDeriv c ((fun y => N.h y α β) ∘ N.f) x = _
    rw [partialDeriv_eq_of_hasFDerivAt hcomp c, ContinuousLinearMap.comp_apply]
    have hvec : fderiv ℝ N.f x (eVec c) =
        ∑ δ : Fin n, partialDeriv c (fun y => N.f y δ) x • eVec δ := by
      rw [coord_eq_sum_eVec (fderiv ℝ N.f x (eVec c))]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [← jacMat_eq_of_hasFDerivAt hf_diff.hasFDerivAt δ c]; rfl
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun δ _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  let W : Coord n → ℝ := fun x =>
    (∑ α : Fin n, ∑ β : Fin n,
      N.h (N.f x) α β * (v α i k x * partialDeriv j (fun y => N.f y β) x +
        partialDeriv i (fun y => N.f y α) x * v β j k x)) +
    (∑ α : Fin n, ∑ β : Fin n,
      dh_comp α β k x * partialDeriv i (fun y => N.f y α) x * partialDeriv j (fun y => N.f y β) x) -
    partialDeriv k (fun y => N.g y i j) x
  have hW_loc : LocallyIntegrableOn W B volume := by
    have hcont_h : ∀ α β, ContinuousOn (fun x => N.h (N.f x) α β) B := fun α β =>
      (N.hh_cd α β).continuousOn.comp (N.hf_cd.continuousOn.mono hB_sub)
        (fun x hx => N.hf_maps (hB_sub hx))
    have hcont_df : ∀ α a, ContinuousOn (partialDeriv a (fun y => N.f y α)) B := fun α a =>
      (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) a).mono hB_sub
    have hcont_dh : ∀ α β, ContinuousOn (dh_comp α β k) B := fun α β =>
      continuousOn_finsetSum _ fun δ _ =>
        ((partialDeriv_continuousOn isOpen_ball
          ((N.hh_cd α β).of_le (WithTop.coe_le_coe.mpr le_top)) δ).comp
          (N.hf_cd.continuousOn.mono hB_sub) (fun x hx => N.hf_maps (hB_sub hx))).mul (hcont_df δ k)
    have hcont_dg : ContinuousOn (partialDeriv k (fun y => N.g y i j)) B :=
      (partialDeriv_continuousOn isOpen_ball
        ((N.hg_cd i j).of_le (WithTop.coe_le_coe.mpr le_top)) k).mono hB_sub
    have hloc_v_mul : ∀ (c : Coord n → ℝ) (α a : Fin n), ContinuousOn c B →
        LocallyIntegrableOn (fun x => c x * v α a k x) B volume := fun c α a hc => by
      intro x hx
      obtain ⟨ρ₁, hρ₁, hcl⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
      refine ⟨ball x (ρ₁ / 2), nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (half_pos hρ₁))), ?_⟩
      have hsub' : closedBall x (ρ₁ / 2) ⊆ B :=
        (closedBall_subset_ball (half_lt_self hρ₁)).trans hcl
      obtain ⟨Mc, hMc⟩ := (isCompact_closedBall x (ρ₁ / 2)).exists_bound_of_continuousOn (hc.mono hsub')
      have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [B, measure_ball_lt_top]⟩
      have hv1 : IntegrableOn (v α a k) (ball x (ρ₁ / 2)) volume :=
        IntegrableOn.mono_set ((hv α a k).1.integrable one_le_two)
          (ball_subset_closedBall.trans hsub')
      refine (hv1.norm.const_mul (max Mc 0)).mono'
        (((hc.mono (ball_subset_closedBall.trans hsub')).aestronglyMeasurable measurableSet_ball).mul
          ((hv α a k).1.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono (ball_subset_closedBall.trans hsub') le_rfl))) ?_
      rw [ae_restrict_iff' measurableSet_ball]
      refine Eventually.of_forall fun y hy => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hMc y (ball_subset_closedBall hy)).trans (le_max_left _ _)) (norm_nonneg _)
    have h1 : LocallyIntegrableOn (fun x => ∑ α : Fin n, ∑ β : Fin n,
        N.h (N.f x) α β * (v α i k x * partialDeriv j (fun y => N.f y β) x +
          partialDeriv i (fun y => N.f y α) x * v β j k x)) B volume := by
      have heq : (fun x => ∑ α : Fin n, ∑ β : Fin n,
          N.h (N.f x) α β * (v α i k x * partialDeriv j (fun y => N.f y β) x +
            partialDeriv i (fun y => N.f y α) x * v β j k x)) =
          fun x => ∑ α : Fin n, ∑ β : Fin n,
            ((N.h (N.f x) α β * partialDeriv j (fun y => N.f y β) x) * v α i k x +
             (N.h (N.f x) α β * partialDeriv i (fun y => N.f y α) x) * v β j k x) := by
        ext x; refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      rw [heq]
      exact locallyIntegrableOn_finset_sum_fun _ fun α _ =>
        locallyIntegrableOn_finset_sum_fun _ fun β _ =>
          (hloc_v_mul _ α i ((hcont_h α β).mul (hcont_df β j))).add
            (hloc_v_mul _ β j ((hcont_h α β).mul (hcont_df α i)))
    have h2 : LocallyIntegrableOn (fun x => ∑ α : Fin n, ∑ β : Fin n,
        dh_comp α β k x * partialDeriv i (fun y => N.f y α) x *
          partialDeriv j (fun y => N.f y β) x) B volume :=
      (continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun β _ =>
        ((hcont_dh α β).mul (hcont_df α i)).mul (hcont_df β j)).locallyIntegrableOn measurableSet_ball
    exact (h1.add h2).sub (hcont_dg.locallyIntegrableOn measurableSet_ball)
  refine ae_eq_zero_of_forall_test isOpen_ball hW_loc fun φ hφ hsupp hsub => ?_
  obtain ⟨δ₁, hδ₁, hct_sub⟩ := hsupp.exists_cthickening_subset_open isOpen_ball hsub
  let K := cthickening (min δ₁ (δ_f / 2)) (tsupport φ)
  have hK_comp : IsCompact K := hsupp.cthickening
  have hK_sub : K ⊆ B := (Metric.cthickening_mono (min_le_left _ _) _).trans hct_sub
  have h0_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ∫ x in B, (diffQuot k t (fun y =>
        (∑ α : Fin n, ∑ β : Fin n, N.h (N.f y) α β *
          partialDeriv i (fun w => N.f w α) y * partialDeriv j (fun w => N.f w β) y) -
        N.g y i j) x) * φ x = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₁ (half_pos hδ_f_pos))] with t ht _
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    by_cases hts : x ∈ tsupport φ
    · have hxt : x + t • eVec k ∈ B := by
        apply hK_sub
        refine Metric.mem_cthickening_of_dist_le (x + t • eVec k) x _ (tsupport φ) hts ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
        exact ht.le
      have hisom_pt : ∀ y ∈ B, (∑ α : Fin n, ∑ β : Fin n, N.h (N.f y) α β *
          partialDeriv i (fun w => N.f w α) y * partialDeriv j (fun w => N.f w β) y) = N.g y i j := by
        intro y hy
        have h1 := congrFun (congrFun (N.hisom y (hB_sub hy)) i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1
        rw [← h1]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
          simp only [jacMat]; ring
      simp [diffQuot, hisom_pt x hx, hisom_pt (x + t • eVec k) hxt]
    · simp [image_eq_zero_of_notMem_tsupport hts]
  have hlim_tot : Tendsto (fun t : ℝ => ∫ x in B, (diffQuot k t (fun y =>
      (∑ α : Fin n, ∑ β : Fin n, N.h (N.f y) α β *
        partialDeriv i (fun w => N.f w α) y * partialDeriv j (fun w => N.f w β) y) -
      N.g y i j) x) * φ x) (𝓝[≠] 0) (𝓝 (∫ x in B, W x * φ x)) := by
    let δ₂ : ℝ := min (δ₁ / 2) (δ_f / 2)
    have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hδ₁) (half_pos hδ_f_pos)
    have hK₂_sub : cthickening δ₁ (tsupport φ) ⊆ B := hct_sub
    have hK₂_comp : IsCompact (cthickening δ₁ (tsupport φ)) := hsupp.cthickening
    have hthick_in : ∀ t : ℝ, |t| < δ₂ → ∀ x ∈ Metric.thickening (δ₁ / 2) (tsupport φ),
        x ∈ cthickening δ₁ (tsupport φ) ∧ x + t • eVec k ∈ cthickening δ₁ (tsupport φ) := by
      intro t ht x hx
      rw [Metric.mem_thickening_iff] at hx
      obtain ⟨y, hy, hdist⟩ := hx
      have h1 : x ∈ cthickening δ₁ (tsupport φ) :=
        Metric.mem_cthickening_of_dist_le x y δ₁ (tsupport φ) hy (by linarith)
      have h2 : x + t • eVec k ∈ cthickening δ₁ (tsupport φ) := by
        refine Metric.mem_cthickening_of_dist_le (x + t • eVec k) y δ₁ (tsupport φ) hy ?_
        have htri : dist (x + t • eVec k) y ≤ dist (x + t • eVec k) x + dist x y :=
          dist_triangle _ _ _
        have hdx : dist (x + t • eVec k) x = |t| := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
        have ht1 : |t| < δ₁ / 2 := lt_of_lt_of_le ht (min_le_left _ _)
        linarith
      exact ⟨h1, h2⟩
    have hnot_thick : ∀ x ∉ Metric.thickening (δ₁ / 2) (tsupport φ), φ =ᶠ[𝓝 x] 0 := by
      intro x hx
      have hnot : x ∉ tsupport φ := fun hm =>
        hx (Metric.self_subset_thickening (half_pos hδ₁) _ hm)
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hseg_in : ∀ t : ℝ, |t| < δ₂ → ∀ x ∈ tsupport φ, ∀ τ ∈ uIcc (0 : ℝ) t,
        x + τ • eVec k ∈ cthickening δ₁ (tsupport φ) := by
      intro t ht x hx τ hτ
      have hτ_le : |τ| ≤ |t| := by
        rcases le_total 0 t with h0 | h0
        · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
        · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1]
      have ht1 : |t| < δ₁ / 2 := lt_of_lt_of_le ht (min_le_left _ _)
      refine Metric.mem_cthickening_of_dist_le (x + τ • eVec k) x δ₁ (tsupport φ) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]
      linarith
    have hmk_test : ∀ F : Coord n → ℝ, ContinuousOn F B →
        Continuous (fun x => B.indicator F x * φ x) ∧
        HasCompactSupport (fun x => B.indicator F x * φ x) ∧
        tsupport (fun x => B.indicator F x * φ x) ⊆ B := by
      intro F hF
      have hc : Continuous (fun x => B.indicator F x * φ x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ B
        · have hev : B.indicator F =ᶠ[𝓝 x] F := by
            filter_upwards [isOpen_ball.mem_nhds hx] with y hy; exact indicator_of_mem hy F
          exact ((hF.continuousAt (isOpen_ball.mem_nhds hx)).congr hev.symm).mul
            hφ.continuous.continuousAt
        · have hnot : x ∉ tsupport φ := fun hm => hx (hsub hm)
          have hev : (fun y => B.indicator F y * φ y) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      exact ⟨hc, hsupp.mul_left, (tsupport_mul_subset_right (f := B.indicator F) (g := φ)).trans hsub⟩
    have hterm1 : ∀ α β : Fin n, Tendsto (fun t : ℝ => ∫ x in B,
        diffQuot k t (fun y => N.h (N.f y) α β) x *
          partialDeriv i (fun w => N.f w α) (x + t • eVec k) *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x) (𝓝[≠] 0)
        (𝓝 (∫ x in B, dh_comp α β k x * partialDeriv i (fun w => N.f w α) x *
          partialDeriv j (fun w => N.f w β) x * φ x)) := by
      intro α β
      have hH_cd : ContDiffOn ℝ 1 (fun y => N.h (N.f y) α β) B :=
        ((N.hh_cd α β).of_le (WithTop.coe_le_coe.mpr le_top)).comp (N.hf_cd.mono hB_sub)
          (fun x hx => N.hf_maps (hB_sub hx))
      obtain ⟨M1, hM1⟩ := hK₂_comp.exists_bound_of_continuousOn
        ((partialDeriv_continuousOn isOpen_ball hH_cd k).mono hK₂_sub)
      obtain ⟨M2, hM2⟩ := hK₂_comp.exists_bound_of_continuousOn
        ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) i).mono
          (hK₂_sub.trans hB_sub))
      obtain ⟨M3, hM3⟩ := hK₂_comp.exists_bound_of_continuousOn
        ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).mono
          (hK₂_sub.trans hB_sub))
      obtain ⟨M4, hM4⟩ := hsupp.exists_bound_of_continuousOn hφ.continuous.continuousOn
      let dom_c : ℝ := max M1 0 * max M2 0 * max M3 0 * max M4 0
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => dom_c) ?_ ?_
        (integrableOn_const (measure_ball_lt_top.ne)) ?_
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₂_pos] with t ht _
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        have hc : Continuous (fun x => diffQuot k t (fun y => N.h (N.f y) α β) x *
            partialDeriv i (fun w => N.f w α) (x + t • eVec k) *
            partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x ∈ Metric.thickening (δ₁ / 2) (tsupport φ)
          · obtain ⟨hxK, hxtK⟩ := hthick_in t ht x hx
            have hxB := hK₂_sub hxK; have hxtB := hK₂_sub hxtK
            have h1 := continuousAt_comp_add_right (hH_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds hxtB))
            have h2 := hH_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds hxB)
            have hdq : ContinuousAt (diffQuot k t (fun y => N.h (N.f y) α β)) x := by
              unfold diffQuot; exact (h1.sub h2).div_const t
            have hA := continuousAt_comp_add_right ((partialDeriv_continuousOn isOpen_ball
              (ContDiffOn.coord_iff.mp N.hf_cd α) i).continuousAt
              (isOpen_ball.mem_nhds (hB_sub hxtB)))
            have hB' := continuousAt_comp_add_right ((partialDeriv_continuousOn isOpen_ball
              (ContDiffOn.coord_iff.mp N.hf_cd β) j).continuousAt
              (isOpen_ball.mem_nhds (hB_sub hxtB)))
            exact ((hdq.mul hA).mul hB').mul hφ.continuous.continuousAt
          · have hev : (fun y => diffQuot k t (fun w => N.h (N.f w) α β) y *
                partialDeriv i (fun w => N.f w α) (y + t • eVec k) *
                partialDeriv j (fun w => N.f w β) (y + t • eVec k) * φ y) =ᶠ[𝓝 x] 0 := by
              filter_upwards [hnot_thick x hx] with y hy; simp [hy]
            exact continuousAt_const.congr hev.symm
        exact hc.aestronglyMeasurable.restrict
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₂_pos] with t ht hne
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        rw [ae_restrict_iff' measurableSet_ball]
        refine Eventually.of_forall fun x _ => ?_
        by_cases hts : x ∈ tsupport φ
        · have hxtK := hseg_in t ht x hts t Set.right_mem_uIcc
          have h1 : |diffQuot k t (fun y => N.h (N.f y) α β) x| ≤ max M1 0 :=
            abs_diffQuot_le_of_partialDeriv_le isOpen_ball hH_cd hne
              (fun τ hτ => hK₂_sub (hseg_in t ht x hts τ hτ))
              (fun τ hτ => (hM1 _ (hseg_in t ht x hts τ hτ)).trans (le_max_left M1 0))
          have h2 : |partialDeriv i (fun w => N.f w α) (x + t • eVec k)| ≤ max M2 0 :=
            (hM2 _ hxtK).trans (le_max_left _ _)
          have h3 : |partialDeriv j (fun w => N.f w β) (x + t • eVec k)| ≤ max M3 0 :=
            (hM3 _ hxtK).trans (le_max_left _ _)
          have h4 : |φ x| ≤ max M4 0 := (hM4 x hts).trans (le_max_left _ _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          dsimp only [dom_c]; gcongr
        · simp only [image_eq_zero_of_notMem_tsupport hts, mul_zero, norm_zero]
          dsimp only [dom_c]; positivity
      · rw [ae_restrict_iff' measurableSet_ball]
        refine Eventually.of_forall fun x hx => ?_
        have h1 : Tendsto (fun t : ℝ => diffQuot k t (fun y => N.h (N.f y) α β) x) (𝓝[≠] 0)
            (𝓝 (dh_comp α β k x)) := by
          rw [← hdh_eq α β k x hx]
          exact tendsto_diffQuot_partialDeriv
            ((hH_cd.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)) k
        have hshift0 : Tendsto (fun t : ℝ => x + t • eVec k) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
          have h0 : Tendsto (fun t : ℝ => x + t • eVec k) (𝓝 (0 : ℝ)) (𝓝 x) := by
            simpa using (tendsto_const_nhds (x := x)).add
              ((continuous_id.smul (continuous_const (y := eVec k))).tendsto (0 : ℝ))
          exact h0.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun t : ℝ => partialDeriv i (fun w => N.f w α) (x + t • eVec k))
            (𝓝[≠] 0) (𝓝 (partialDeriv i (fun w => N.f w α) x)) :=
          ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) i).continuousAt
            (isOpen_ball.mem_nhds (hB_sub hx))).tendsto.comp hshift0
        have h3 : Tendsto (fun t : ℝ => partialDeriv j (fun w => N.f w β) (x + t • eVec k))
            (𝓝[≠] 0) (𝓝 (partialDeriv j (fun w => N.f w β) x)) :=
          ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).continuousAt
            (isOpen_ball.mem_nhds (hB_sub hx))).tendsto.comp hshift0
        exact ((h1.mul h2).mul h3).mul tendsto_const_nhds
    have hterm2 : ∀ α β : Fin n, Tendsto (fun t : ℝ => ∫ x in B,
        N.h (N.f x) α β * diffQuot k t (partialDeriv i (fun w => N.f w α)) x *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x) (𝓝[≠] 0)
        (𝓝 (∫ x in B, N.h (N.f x) α β * v α i k x *
          partialDeriv j (fun w => N.f w β) x * φ x)) := fun α β =>
      isom_term2_tendsto N hr_f_lt hC_f_nn hδ_f_pos hδ₁ hv hφ hsupp hsub hct_sub i j k α β
    have hterm3 : ∀ α β : Fin n, Tendsto (fun t : ℝ => ∫ x in B,
        N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x *
          diffQuot k t (partialDeriv j (fun w => N.f w β)) x * φ x) (𝓝[≠] 0)
        (𝓝 (∫ x in B, N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x *
          v β j k x * φ x)) := by
      intro α β
      let F_main : Coord n → ℝ := fun x =>
        B.indicator (fun y => N.h (N.f y) α β * partialDeriv i (fun w => N.f w α) y) x * φ x
      have hF_c : ContinuousOn (fun y => N.h (N.f y) α β * partialDeriv i (fun w => N.f w α) y) B :=
        ((N.hh_cd α β).continuousOn.comp (N.hf_cd.continuousOn.mono hB_sub)
          (fun y hy => N.hf_maps (hB_sub hy))).mul
          ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) i).mono hB_sub)
      obtain ⟨hFm_cont, hFm_supp, hFm_sub⟩ := hmk_test _ hF_c
      have hloc_df : LocallyIntegrableOn (partialDeriv j (fun w => N.f w β)) B volume :=
        ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).mono
          hB_sub).locallyIntegrableOn measurableSet_ball
      have hmain := tendsto_integral_diffQuot_mul_of_continuous isOpen_ball hloc_df
        (hv β j k).1 k (hv β j k).2.1 hC_f_nn hδ_f_pos (hv β j k).2.2
        hFm_cont hFm_supp hFm_sub
      have heq_t : ∀ t, ∫ x in B, diffQuot k t (partialDeriv j (fun w => N.f w β)) x * F_main x =
          ∫ x in B, N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x *
            diffQuot k t (partialDeriv j (fun w => N.f w β)) x * φ x := fun t =>
        setIntegral_congr_fun measurableSet_ball fun x hx => by
          simp only [F_main, indicator_of_mem hx]; ring
      have heq_lim : ∫ x in B, v β j k x * F_main x =
          ∫ x in B, N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x *
            v β j k x * φ x :=
        setIntegral_congr_fun measurableSet_ball fun x hx => by
          simp only [F_main, indicator_of_mem hx]; ring
      change Tendsto (fun t => ∫ x in B, diffQuot k t (partialDeriv j (fun w => N.f w β)) x * F_main x)
        (𝓝[≠] 0) (𝓝 (∫ x in B, v β j k x * F_main x)) at hmain
      rw [heq_lim] at hmain
      exact hmain.congr heq_t
    have hterm4 : Tendsto (fun t : ℝ => ∫ x in B, diffQuot k t (fun y => N.g y i j) x * φ x)
        (𝓝[≠] 0) (𝓝 (∫ x in B, partialDeriv k (fun y => N.g y i j) x * φ x)) := by
      have hg_cd1 : ContDiffOn ℝ 1 (fun y => N.g y i j) B :=
        ((N.hg_cd i j).of_le (WithTop.coe_le_coe.mpr le_top)).mono hB_sub
      obtain ⟨M1, hM1⟩ := hK₂_comp.exists_bound_of_continuousOn
        ((partialDeriv_continuousOn isOpen_ball hg_cd1 k).mono hK₂_sub)
      obtain ⟨M4, hM4⟩ := hsupp.exists_bound_of_continuousOn hφ.continuous.continuousOn
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M1 0 * max M4 0)
        ?_ ?_ (integrableOn_const measure_ball_lt_top.ne) ?_
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₂_pos] with t ht _
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        have hc : Continuous (fun x => diffQuot k t (fun y => N.g y i j) x * φ x) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x ∈ Metric.thickening (δ₁ / 2) (tsupport φ)
          · obtain ⟨hxK, hxtK⟩ := hthick_in t ht x hx
            have h1 := continuousAt_comp_add_right (hg_cd1.continuousOn.continuousAt (isOpen_ball.mem_nhds (hK₂_sub hxtK)))
            have h2 := hg_cd1.continuousOn.continuousAt (isOpen_ball.mem_nhds (hK₂_sub hxK))
            exact (((h1.sub h2).div_const t)).mul hφ.continuous.continuousAt
          · have hev : (fun y => diffQuot k t (fun w => N.g w i j) y * φ y) =ᶠ[𝓝 x] 0 := by
              filter_upwards [hnot_thick x hx] with y hy; simp [hy]
            exact continuousAt_const.congr hev.symm
        exact hc.aestronglyMeasurable.restrict
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₂_pos] with t ht hne
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        rw [ae_restrict_iff' measurableSet_ball]
        refine Eventually.of_forall fun x _ => ?_
        by_cases hts : x ∈ tsupport φ
        · have h1 := abs_diffQuot_le_of_partialDeriv_le isOpen_ball hg_cd1 hne
            (fun τ hτ => hK₂_sub (hseg_in t ht x hts τ hτ))
            (fun τ hτ => (hM1 _ (hseg_in t ht x hts τ hτ)).trans (le_max_left M1 0))
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul h1 ((hM4 x hts).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
        · simp only [image_eq_zero_of_notMem_tsupport hts, mul_zero, norm_zero]
          exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
      · rw [ae_restrict_iff' measurableSet_ball]
        refine Eventually.of_forall fun x hx => ?_
        exact (tendsto_diffQuot_partialDeriv
          ((hg_cd1.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)) k).mul
          tendsto_const_nhds
    have hcomb := (tendsto_finsetSum Finset.univ fun α _ =>
      tendsto_finsetSum Finset.univ fun β _ =>
        ((hterm1 α β).add (hterm2 α β)).add (hterm3 α β)).sub hterm4
    have hint_W_piece : ∀ F : Coord n → ℝ, LocallyIntegrableOn F B volume →
        IntegrableOn (fun x => F x * φ x) B volume := fun F hF => by
      have hFK := hF.integrableOn_compact_subset hsub hsupp
      obtain ⟨Mφ, hMφ⟩ := hsupp.exists_bound_of_continuousOn hφ.continuous.continuousOn
      have hdom : IntegrableOn ((tsupport φ).indicator (fun x => ‖F x‖ * max Mφ 0)) B volume :=
        (IntegrableOn.integrable_indicator (hFK.norm.mul_const (max Mφ 0))
          (isClosed_tsupport φ).measurableSet).integrableOn
      refine hdom.mono' ?_ (by
        rw [ae_restrict_iff' measurableSet_ball]
        refine Eventually.of_forall fun x _ => ?_
        by_cases hx : x ∈ tsupport φ
        · simp only [indicator_of_mem hx, norm_mul]
          exact mul_le_mul_of_nonneg_left ((hMφ x hx).trans (le_max_left _ _)) (norm_nonneg _)
        · simp only [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero, le_rfl])
      have heq : (fun x => F x * φ x) = fun x => (tsupport φ).indicator F x * φ x := by
        ext x; by_cases hx : x ∈ tsupport φ
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      rw [heq]
      exact ((IntegrableOn.integrable_indicator hFK
        (isClosed_tsupport φ).measurableSet).aestronglyMeasurable.mul
        hφ.continuous.aestronglyMeasurable).restrict
    have hlim_W : (∑ α : Fin n, ∑ β : Fin n,
        (((∫ x in B, dh_comp α β k x * partialDeriv i (fun w => N.f w α) x *
            partialDeriv j (fun w => N.f w β) x * φ x) +
          ∫ x in B, N.h (N.f x) α β * v α i k x * partialDeriv j (fun w => N.f w β) x * φ x) +
          ∫ x in B, N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x * v β j k x * φ x)) -
        ∫ x in B, partialDeriv k (fun y => N.g y i j) x * φ x = ∫ x in B, W x * φ x := by
      have hi1 : ∀ α β, IntegrableOn (fun x => dh_comp α β k x *
          partialDeriv i (fun w => N.f w α) x * partialDeriv j (fun w => N.f w β) x * φ x) B volume :=
        fun α β => hint_W_piece _ (by
          have hc1 : ContinuousOn (dh_comp α β k) B := continuousOn_finsetSum _ fun δ _ =>
            ((partialDeriv_continuousOn isOpen_ball
              ((N.hh_cd α β).of_le (WithTop.coe_le_coe.mpr le_top)) δ).comp
              (N.hf_cd.continuousOn.mono hB_sub) (fun x hx => N.hf_maps (hB_sub hx))).mul
              ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd δ) k).mono hB_sub)
          exact ((hc1.mul ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) i).mono hB_sub)).mul
            ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).mono hB_sub)).locallyIntegrableOn
            measurableSet_ball)
      have hi2 : ∀ α β, IntegrableOn (fun x => N.h (N.f x) α β * v α i k x *
          partialDeriv j (fun w => N.f w β) x * φ x) B volume := fun α β => by
        have hc := ((N.hh_cd α β).continuousOn.comp (N.hf_cd.continuousOn.mono hB_sub)
          (fun y hy => N.hf_maps (hB_sub hy))).mul
          ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).mono hB_sub)
        obtain ⟨hFc, hFs, _⟩ := hmk_test _ hc
        have hmul := (hv α i k).1.integrable_mul
          ((hFc.memLp_of_hasCompactSupport (p := 2) hFs).restrict B)
        refine hmul.congr ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
        refine Eventually.of_forall fun x hx => ?_
        have hxB : x ∈ B := hx
        simp only [Pi.mul_apply, Function.comp_apply, indicator_of_mem hxB]; ring
      have hi3 : ∀ α β, IntegrableOn (fun x => N.h (N.f x) α β *
          partialDeriv i (fun w => N.f w α) x * v β j k x * φ x) B volume := fun α β => by
        have hc := ((N.hh_cd α β).continuousOn.comp (N.hf_cd.continuousOn.mono hB_sub)
          (fun y hy => N.hf_maps (hB_sub hy))).mul
          ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) i).mono hB_sub)
        obtain ⟨hFc, hFs, _⟩ := hmk_test _ hc
        have hmul := (hv β j k).1.integrable_mul
          ((hFc.memLp_of_hasCompactSupport (p := 2) hFs).restrict B)
        refine hmul.congr ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
        refine Eventually.of_forall fun x hx => ?_
        have hxB : x ∈ B := hx
        simp only [Pi.mul_apply, Function.comp_apply, indicator_of_mem hxB]; ring
      have hi4 : IntegrableOn (fun x => partialDeriv k (fun y => N.g y i j) x * φ x) B volume :=
        hint_W_piece _ (((partialDeriv_continuousOn isOpen_ball
          ((N.hg_cd i j).of_le (WithTop.coe_le_coe.mpr le_top)) k).mono hB_sub).locallyIntegrableOn
          measurableSet_ball)
      have hi12 : ∀ α β, IntegrableOn (fun x =>
          dh_comp α β k x * partialDeriv i (fun w => N.f w α) x *
            partialDeriv j (fun w => N.f w β) x * φ x +
          N.h (N.f x) α β * v α i k x * partialDeriv j (fun w => N.f w β) x * φ x) B volume :=
        fun α β => (hi1 α β).add (hi2 α β)
      have hi123 : ∀ α β, IntegrableOn (fun x =>
          dh_comp α β k x * partialDeriv i (fun w => N.f w α) x *
            partialDeriv j (fun w => N.f w β) x * φ x +
          N.h (N.f x) α β * v α i k x * partialDeriv j (fun w => N.f w β) x * φ x +
          N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x * v β j k x * φ x) B volume :=
        fun α β => (hi12 α β).add (hi3 α β)
      have hstep1 : ∀ α β, ((∫ x in B, dh_comp α β k x * partialDeriv i (fun w => N.f w α) x *
            partialDeriv j (fun w => N.f w β) x * φ x) +
          ∫ x in B, N.h (N.f x) α β * v α i k x * partialDeriv j (fun w => N.f w β) x * φ x) +
          ∫ x in B, N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x * v β j k x * φ x =
          ∫ x in B, (dh_comp α β k x * partialDeriv i (fun w => N.f w α) x *
            partialDeriv j (fun w => N.f w β) x * φ x +
            N.h (N.f x) α β * v α i k x * partialDeriv j (fun w => N.f w β) x * φ x +
            N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x * v β j k x * φ x) := fun α β => by
        rw [← integral_add (hi1 α β) (hi2 α β), ← integral_add (hi12 α β) (hi3 α β)]
      simp_rw [hstep1,
        ← integral_finsetSum _ fun β _ => hi123 _ β,
        ← integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hi123 α β]
      rw [← integral_sub (integrable_finsetSum _ fun α _ =>
          integrable_finsetSum _ fun β _ => hi123 α β) hi4]
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      dsimp only [W]
      simp only [Finset.sum_add_distrib, Finset.sum_mul, sub_mul, add_mul, mul_add, mul_assoc]
      ring
    rw [hlim_W] at hcomb
    refine hcomb.congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₂_pos] with t ht hne
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht_δf : |t| < δ_f := lt_of_lt_of_le ht ((min_le_right _ _).trans (half_lt_self hδ_f_pos).le)
    have hint_cont : ∀ F : Coord n → ℝ, Continuous F → IntegrableOn (fun x => F x * φ x) B volume :=
      fun F hF => ((hF.mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
    have hqt_int : ∀ α β,
        IntegrableOn (fun x => diffQuot k t (fun y => N.h (N.f y) α β) x *
          partialDeriv i (fun w => N.f w α) (x + t • eVec k) *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x) B volume ∧
        IntegrableOn (fun x => N.h (N.f x) α β *
          diffQuot k t (partialDeriv i (fun w => N.f w α)) x *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x) B volume ∧
        IntegrableOn (fun x => N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x *
          diffQuot k t (partialDeriv j (fun w => N.f w β)) x * φ x) B volume := by
      intro α β
      have hmk_c : ∀ G : Coord n → ℝ,
          (∀ x ∈ Metric.thickening (δ₁ / 2) (tsupport φ), ContinuousAt G x) →
          IntegrableOn (fun x => G x * φ x) B volume := fun G hG => by
        have hc : Continuous (fun x => G x * φ x) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x ∈ Metric.thickening (δ₁ / 2) (tsupport φ)
          · exact (hG x hx).mul hφ.continuous.continuousAt
          · have hev : (fun y => G y * φ y) =ᶠ[𝓝 x] 0 := by
              filter_upwards [hnot_thick x hx] with y hy; simp [hy]
            exact continuousAt_const.congr hev.symm
        exact (hc.integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
      refine ⟨hmk_c _ fun x hx => ?_, hmk_c _ fun x hx => ?_, hmk_c _ fun x hx => ?_⟩
      · obtain ⟨hxK, hxtK⟩ := hthick_in t ht x hx
        have h1 := continuousAt_comp_add_right (((N.hh_cd α β).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (N.hf_maps (hB_sub (hK₂_sub hxtK))))).comp
          (N.hf_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxtK)))))
        have h2 := ((N.hh_cd α β).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (N.hf_maps (hB_sub (hK₂_sub hxK))))).comp
          (N.hf_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxK))))
        have hA := continuousAt_comp_add_right ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) i).continuousAt
          (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxtK))))
        have hB' := continuousAt_comp_add_right ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).continuousAt
          (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxtK))))
        exact (((h1.sub h2).div_const t).mul hA).mul hB'
      · obtain ⟨hxK, hxtK⟩ := hthick_in t ht x hx
        have hh := ((N.hh_cd α β).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (N.hf_maps (hB_sub (hK₂_sub hxK))))).comp
          (N.hf_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxK))))
        have hA1 := continuousAt_comp_add_right ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) i).continuousAt
          (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxtK))))
        have hA2 := (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) i).continuousAt
          (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxK)))
        have hB' := continuousAt_comp_add_right ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).continuousAt
          (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxtK))))
        exact (hh.mul ((hA1.sub hA2).div_const t)).mul hB'
      · obtain ⟨hxK, hxtK⟩ := hthick_in t ht x hx
        have hh := ((N.hh_cd α β).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (N.hf_maps (hB_sub (hK₂_sub hxK))))).comp
          (N.hf_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxK))))
        have hA := (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd α) i).continuousAt
          (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxK)))
        have hB1 := continuousAt_comp_add_right ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).continuousAt
          (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxtK))))
        have hB2 := (partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd β) j).continuousAt
          (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxK)))
        exact (hh.mul hA).mul ((hB1.sub hB2).div_const t)
    have hqt_g : IntegrableOn (fun x => diffQuot k t (fun y => N.g y i j) x * φ x) B volume := by
      have hc : Continuous (fun x => diffQuot k t (fun y => N.g y i j) x * φ x) := by
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ Metric.thickening (δ₁ / 2) (tsupport φ)
        · obtain ⟨hxK, hxtK⟩ := hthick_in t ht x hx
          have h1 := continuousAt_comp_add_right ((N.hg_cd i j).continuousOn.continuousAt
            (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxtK))))
          have h2 := (N.hg_cd i j).continuousOn.continuousAt
            (isOpen_ball.mem_nhds (hB_sub (hK₂_sub hxK)))
          exact ((h1.sub h2).div_const t).mul hφ.continuous.continuousAt
        · have hev : (fun y => diffQuot k t (fun w => N.g w i j) y * φ y) =ᶠ[𝓝 x] 0 := by
            filter_upwards [hnot_thick x hx] with y hy; simp [hy]
          exact continuousAt_const.congr hev.symm
      exact (hc.integrable_of_hasCompactSupport hsupp.mul_left).integrableOn
    have hqt12 : ∀ α β, IntegrableOn (fun x =>
        diffQuot k t (fun y => N.h (N.f y) α β) x *
          partialDeriv i (fun w => N.f w α) (x + t • eVec k) *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x +
        N.h (N.f x) α β * diffQuot k t (partialDeriv i (fun w => N.f w α)) x *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x) B volume :=
      fun α β => (hqt_int α β).1.add (hqt_int α β).2.1
    have hqt123 : ∀ α β, IntegrableOn (fun x =>
        diffQuot k t (fun y => N.h (N.f y) α β) x *
          partialDeriv i (fun w => N.f w α) (x + t • eVec k) *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x +
        N.h (N.f x) α β * diffQuot k t (partialDeriv i (fun w => N.f w α)) x *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x +
        N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x *
          diffQuot k t (partialDeriv j (fun w => N.f w β)) x * φ x) B volume :=
      fun α β => (hqt12 α β).add (hqt_int α β).2.2
    have hstep : ∀ α β,
        ((∫ x in B, diffQuot k t (fun y => N.h (N.f y) α β) x *
            partialDeriv i (fun w => N.f w α) (x + t • eVec k) *
            partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x) +
         ∫ x in B, N.h (N.f x) α β * diffQuot k t (partialDeriv i (fun w => N.f w α)) x *
            partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x) +
         ∫ x in B, N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x *
            diffQuot k t (partialDeriv j (fun w => N.f w β)) x * φ x =
        ∫ x in B, (diffQuot k t (fun y => N.h (N.f y) α β) x *
            partialDeriv i (fun w => N.f w α) (x + t • eVec k) *
            partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x +
          N.h (N.f x) α β * diffQuot k t (partialDeriv i (fun w => N.f w α)) x *
            partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x +
          N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x *
            diffQuot k t (partialDeriv j (fun w => N.f w β)) x * φ x) := fun α β => by
      rw [← integral_add (hqt_int α β).1 (hqt_int α β).2.1,
        ← integral_add (hqt12 α β) (hqt_int α β).2.2]
    simp_rw [hstep,
      ← integral_finsetSum _ fun β _ => hqt123 _ β,
      ← integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => hqt123 α β]
    rw [← integral_sub (integrable_finsetSum _ fun α _ =>
        integrable_finsetSum _ fun β _ => hqt123 α β) hqt_g]
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    simp only [diffQuot]
    have h3fac : ∀ α β,
        (N.h (N.f (x + t • eVec k)) α β - N.h (N.f x) α β) / t *
          partialDeriv i (fun w => N.f w α) (x + t • eVec k) *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x +
        N.h (N.f x) α β * ((partialDeriv i (fun w => N.f w α) (x + t • eVec k) -
          partialDeriv i (fun w => N.f w α) x) / t) *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) * φ x +
        N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x *
          ((partialDeriv j (fun w => N.f w β) (x + t • eVec k) -
            partialDeriv j (fun w => N.f w β) x) / t) * φ x =
        (N.h (N.f (x + t • eVec k)) α β * partialDeriv i (fun w => N.f w α) (x + t • eVec k) *
          partialDeriv j (fun w => N.f w β) (x + t • eVec k) -
         N.h (N.f x) α β * partialDeriv i (fun w => N.f w α) x *
          partialDeriv j (fun w => N.f w β) x) / t * φ x := fun α β => by ring
    simp_rw [h3fac, ← Finset.sum_mul]
    have hdiv_sum : ∀ (S : Finset (Fin n)) (a b : Fin n → ℝ),
        ∑ α ∈ S, (a α - b α) / t = ((∑ α ∈ S, a α) - ∑ α ∈ S, b α) / t := fun S a b => by
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp_rw [hdiv_sum]
    ring
  have h0_lim : Tendsto (fun t : ℝ => ∫ x in B, (diffQuot k t (fun y =>
      (∑ α : Fin n, ∑ β : Fin n, N.h (N.f y) α β *
        partialDeriv i (fun w => N.f w α) y * partialDeriv j (fun w => N.f w β) y) -
      N.g y i j) x) * φ x) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (h0_ev.mono fun _ h => h.symm)
  have hset_eq : ∫ x : Coord n, W x * φ x = ∫ x in B, W x * φ x := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ B
    · have hx' : x ∈ ball (0 : Coord n) r_f := hx
      simp [indicator_of_mem hx']
    · have hx' : x ∉ ball (0 : Coord n) r_f := hx
      simp [indicator_of_notMem hx', image_eq_zero_of_notMem_tsupport fun hm => hx (hsub hm)]
  rw [hset_eq]
  exact tendsto_nhds_unique hlim_tot h0_lim
theorem contDiffAt_infty_of_normalized (N : NormalizedLocalIsometry n) :
    ContDiffAt ℝ ∞ N.f 0 := by
  obtain ⟨D⟩ := exists_partialGraphSwapData N
  obtain ⟨w, hw⟩ := exists_H_weak_second_derivs D
  obtain ⟨r_f, hr_f_pos, hr_f_lt, v, C_f, δ_f, hC_f_nn, hδ_f_pos, hv⟩ :=
    exists_f_W22_of_H_W22 D hw
  let B : Set (Coord n) := ball (0 : Coord n) r_f
  have hB_sub : B ⊆ ball (0 : Coord n) N.R_dom := ball_subset_ball hr_f_lt.le
  have hv_loc : ∀ γ j k : Fin n, LocallyIntegrableOn (v γ j k) B volume := fun γ j k x hx => by
    have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [B, measure_ball_lt_top]⟩
    exact ⟨B, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx), (hv γ j k).1.integrable one_le_two⟩
  have hv_symm : ∀ γ j k : Fin n, ∀ᵐ x ∂(volume.restrict B), v γ j k x = v γ k j x := fun γ j k =>
    hasWeakPartial_symm isOpen_ball ((ContDiffOn.coord_iff.mp N.hf_cd γ).mono hB_sub)
      (hv_loc γ j k) (hv_loc γ k j) k j (hv γ j k).2.1 (hv γ k j).2.1
  let dh_comp : Fin n → Fin n → Fin n → Coord n → ℝ := fun α β k x =>
    ∑ δ : Fin n, partialDeriv δ (fun y => N.h y α β) (N.f x) * partialDeriv k (fun y => N.f y δ) x
  have hisom_weak_ae := fun i j k =>
    isom_weak_first_deriv_ae N hr_f_pos hr_f_lt hC_f_nn hδ_f_pos hv i j k
  let K_rhs : Fin n → Fin n → Fin n → Coord n → ℝ := fun γ j k x =>
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ m : Fin n,
      partialDeriv m (fun y => N.f y γ) x * (N.g x)⁻¹ m i *
      ((partialDeriv k (fun y => N.g y i j) x + partialDeriv j (fun y => N.g y i k) x -
          partialDeriv i (fun y => N.g y j k) x) -
        ∑ α : Fin n, ∑ β : Fin n,
          (dh_comp α β k x * partialDeriv i (fun y => N.f y α) x * partialDeriv j (fun y => N.f y β) x +
           dh_comp α β j x * partialDeriv i (fun y => N.f y α) x * partialDeriv k (fun y => N.f y β) x -
           dh_comp α β i x * partialDeriv j (fun y => N.f y α) x * partialDeriv k (fun y => N.f y β) x))
  have hv_eq_Krhs : ∀ γ j k : Fin n, ∀ᵐ x ∂(volume.restrict B), v γ j k x = K_rhs γ j k x := by
    intro γ j k
    have hall_isom : ∀ᵐ x ∂(volume.restrict B), ∀ i₁ j₁ k₁ : Fin n,
        (∑ α : Fin n, ∑ β : Fin n,
          N.h (N.f x) α β * (v α i₁ k₁ x * partialDeriv j₁ (fun y => N.f y β) x +
            partialDeriv i₁ (fun y => N.f y α) x * v β j₁ k₁ x)) +
        (∑ α : Fin n, ∑ β : Fin n,
          dh_comp α β k₁ x * partialDeriv i₁ (fun y => N.f y α) x * partialDeriv j₁ (fun y => N.f y β) x) -
        partialDeriv k₁ (fun y => N.g y i₁ j₁) x = 0 :=
      ae_all_iff.mpr fun i₁ => ae_all_iff.mpr fun j₁ => ae_all_iff.mpr fun k₁ =>
        hisom_weak_ae i₁ j₁ k₁
    have hall_symm : ∀ᵐ x ∂(volume.restrict B), ∀ α a b : Fin n, v α a b x = v α b a x :=
      ae_all_iff.mpr fun α => ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => hv_symm α a b
    rw [ae_restrict_iff' measurableSet_ball] at hall_isom hall_symm ⊢
    filter_upwards [hall_isom, hall_symm] with x hix hsym hx
    have hix' := hix hx; have hsym' := hsym hx
    have hx_dom : x ∈ ball 0 N.R_dom := hB_sub hx
    have hhh_sym : ∀ α β, N.h (N.f x) α β = N.h (N.f x) β α := fun α β => by
      have h := congrFun (congrFun (N.hh_symm (N.f x) (N.hf_maps hx_dom)) β) α
      simpa [Matrix.transpose_apply] using h
    have hkoszul : ∀ i : Fin n,
        2 * ∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β *
            partialDeriv i (fun y => N.f y α) x * v β j k x =
        (partialDeriv k (fun y => N.g y i j) x + partialDeriv j (fun y => N.g y i k) x -
          partialDeriv i (fun y => N.g y j k) x) -
        ∑ α : Fin n, ∑ β : Fin n,
          (dh_comp α β k x * partialDeriv i (fun y => N.f y α) x * partialDeriv j (fun y => N.f y β) x +
           dh_comp α β j x * partialDeriv i (fun y => N.f y α) x * partialDeriv k (fun y => N.f y β) x -
           dh_comp α β i x * partialDeriv j (fun y => N.f y α) x * partialDeriv k (fun y => N.f y β) x) := by
      intro i
      have e1 := hix' i j k
      have e2 := hix' i k j
      have e3 := hix' j k i
      have hswap : ∀ a b c : Fin n,
          (∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β * (v α a b x * partialDeriv c (fun y => N.f y β) x)) =
          ∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β * partialDeriv c (fun y => N.f y α) x * v β a b x := by
        intro a b c
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hhh_sym β α]; ring
      have hexp : ∀ a b c : Fin n,
          (∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β *
            (v α a c x * partialDeriv b (fun y => N.f y β) x +
             partialDeriv a (fun y => N.f y α) x * v β b c x)) =
          (∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β * partialDeriv b (fun y => N.f y α) x * v β a c x) +
          (∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β * partialDeriv a (fun y => N.f y α) x * v β b c x) := by
        intro a b c
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · exact hswap a c b
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      rw [hexp i j k] at e1
      rw [hexp i k j] at e2
      rw [hexp j k i] at e3
      have hs1 : (∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β * partialDeriv i (fun y => N.f y α) x * v β k j x) =
          ∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β * partialDeriv i (fun y => N.f y α) x * v β j k x :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hsym' β k j]
      have hs2 : (∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β * partialDeriv k (fun y => N.f y α) x * v β j i x) =
          ∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β * partialDeriv k (fun y => N.f y α) x * v β i j x :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hsym' β j i]
      have hs3 : (∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β * partialDeriv j (fun y => N.f y α) x * v β k i x) =
          ∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β * partialDeriv j (fun y => N.f y α) x * v β i k x :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hsym' β k i]
      rw [hs1] at e2; rw [hs2, hs3] at e3
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      linarith
    have hleft_inv : (jacMat N.f x * (N.g x)⁻¹) * ((jacMat N.f x)ᵀ * N.h (N.f x)) = 1 := by
      have hright : ((jacMat N.f x)ᵀ * N.h (N.f x)) * (jacMat N.f x * (N.g x)⁻¹) = 1 := by
        calc ((jacMat N.f x)ᵀ * N.h (N.f x)) * (jacMat N.f x * (N.g x)⁻¹)
            = ((jacMat N.f x)ᵀ * N.h (N.f x) * jacMat N.f x) * (N.g x)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = N.g x * (N.g x)⁻¹ := by rw [N.hisom x hx_dom]
          _ = 1 := Matrix.mul_nonsing_inv (N.g x) (isUnit_iff_ne_zero.mpr (N.hg_det x hx_dom))
      have hdet_ne : ((jacMat N.f x)ᵀ * N.h (N.f x)).det ≠ 0 := by
        intro h0
        have := congrArg Matrix.det hright
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
        exact zero_ne_one this
      have hinv := Matrix.nonsing_inv_mul ((jacMat N.f x)ᵀ * N.h (N.f x))
        (isUnit_iff_ne_zero.mpr hdet_ne)
      have heq : jacMat N.f x * (N.g x)⁻¹ = ((jacMat N.f x)ᵀ * N.h (N.f x))⁻¹ := by
        calc jacMat N.f x * (N.g x)⁻¹
            = 1 * (jacMat N.f x * (N.g x)⁻¹) := (Matrix.one_mul _).symm
          _ = (((jacMat N.f x)ᵀ * N.h (N.f x))⁻¹ * ((jacMat N.f x)ᵀ * N.h (N.f x))) *
              (jacMat N.f x * (N.g x)⁻¹) := by rw [hinv]
          _ = ((jacMat N.f x)ᵀ * N.h (N.f x))⁻¹ *
              (((jacMat N.f x)ᵀ * N.h (N.f x)) * (jacMat N.f x * (N.g x)⁻¹)) := Matrix.mul_assoc _ _ _
          _ = ((jacMat N.f x)ᵀ * N.h (N.f x))⁻¹ := by rw [hright, Matrix.mul_one]
      rw [heq, hinv]
    dsimp only [K_rhs]
    have hsum_rhs : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ m : Fin n,
        partialDeriv m (fun y => N.f y γ) x * (N.g x)⁻¹ m i *
        ((partialDeriv k (fun y => N.g y i j) x + partialDeriv j (fun y => N.g y i k) x -
          partialDeriv i (fun y => N.g y j k) x) -
          ∑ α : Fin n, ∑ β : Fin n,
            (dh_comp α β k x * partialDeriv i (fun y => N.f y α) x * partialDeriv j (fun y => N.f y β) x +
             dh_comp α β j x * partialDeriv i (fun y => N.f y α) x * partialDeriv k (fun y => N.f y β) x -
             dh_comp α β i x * partialDeriv j (fun y => N.f y α) x * partialDeriv k (fun y => N.f y β) x)) =
        ∑ β : Fin n, ((jacMat N.f x * (N.g x)⁻¹) * ((jacMat N.f x)ᵀ * N.h (N.f x))) γ β * v β j k x := by
      have h1 : ∀ i : Fin n, (∑ m : Fin n, partialDeriv m (fun y => N.f y γ) x * (N.g x)⁻¹ m i *
          ((partialDeriv k (fun y => N.g y i j) x + partialDeriv j (fun y => N.g y i k) x -
            partialDeriv i (fun y => N.g y j k) x) -
            ∑ α : Fin n, ∑ β : Fin n,
              (dh_comp α β k x * partialDeriv i (fun y => N.f y α) x * partialDeriv j (fun y => N.f y β) x +
               dh_comp α β j x * partialDeriv i (fun y => N.f y α) x * partialDeriv k (fun y => N.f y β) x -
               dh_comp α β i x * partialDeriv j (fun y => N.f y α) x * partialDeriv k (fun y => N.f y β) x))) =
          2 * ((jacMat N.f x * (N.g x)⁻¹) γ i *
            ∑ β : Fin n, ((jacMat N.f x)ᵀ * N.h (N.f x)) i β * v β j k x) := by
        intro i
        rw [← Finset.sum_mul, ← hkoszul i]
        have hC : (∑ m : Fin n, partialDeriv m (fun y => N.f y γ) x * (N.g x)⁻¹ m i) =
            (jacMat N.f x * (N.g x)⁻¹) γ i := by rw [Matrix.mul_apply]; rfl
        have hB' : (∑ α : Fin n, ∑ β : Fin n, N.h (N.f x) α β *
            partialDeriv i (fun y => N.f y α) x * v β j k x) =
            ∑ β : Fin n, ((jacMat N.f x)ᵀ * N.h (N.f x)) i β * v β j k x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by
            simp only [Matrix.transpose_apply, jacMat]; ring
        rw [hC, hB']; ring
      simp_rw [h1, ← Finset.mul_sum]
      calc (1 / 2 : ℝ) * (2 * ∑ i : Fin n, (jacMat N.f x * (N.g x)⁻¹) γ i *
              ∑ β : Fin n, ((jacMat N.f x)ᵀ * N.h (N.f x)) i β * v β j k x)
          = ∑ i : Fin n, ∑ β : Fin n, (jacMat N.f x * (N.g x)⁻¹) γ i *
              (((jacMat N.f x)ᵀ * N.h (N.f x)) i β * v β j k x) := by
            rw [show (1 / 2 : ℝ) * (2 * ∑ i : Fin n, (jacMat N.f x * (N.g x)⁻¹) γ i *
              ∑ β : Fin n, ((jacMat N.f x)ᵀ * N.h (N.f x)) i β * v β j k x) =
              ∑ i : Fin n, (jacMat N.f x * (N.g x)⁻¹) γ i *
                ∑ β : Fin n, ((jacMat N.f x)ᵀ * N.h (N.f x)) i β * v β j k x by ring]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ β : Fin n, ((jacMat N.f x * (N.g x)⁻¹) * ((jacMat N.f x)ᵀ * N.h (N.f x))) γ β *
              v β j k x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_rhs]
    simp only [hleft_inv, Matrix.one_apply]
    simp
  have hKrhs_weak : ∀ γ j k : Fin n,
      HasWeakPartial (partialDeriv j (fun y => N.f y γ)) (K_rhs γ j k) k B := by
    intro γ j k φ hφ hsupp hsub
    rw [(hv γ j k).2.1 φ hφ hsupp hsub]
    congr 1
    have h1 : ∀ w : Coord n → ℝ, ∫ x : Coord n, w x * φ x = ∫ x in B, w x * φ x := fun w => by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ B
      · have hx' : x ∈ ball (0 : Coord n) r_f := hx
        simp [indicator_of_mem hx']
      · have hx' : x ∉ ball (0 : Coord n) r_f := hx
        simp [indicator_of_notMem hx', image_eq_zero_of_notMem_tsupport fun hm => hx (hsub hm)]
    rw [h1, h1]
    refine integral_congr_ae ?_
    filter_upwards [hv_eq_Krhs γ j k] with x hx; rw [hx]
  have hKrhs_cd : ∀ m : ℕ, ContDiffOn ℝ (m + 1 : ℕ) N.f B →
      ∀ γ j k : Fin n, ContDiffOn ℝ m (K_rhs γ j k) B := by
    intro m hf_m γ j k
    have hdf_m : ∀ a b : Fin n, ContDiffOn ℝ m (partialDeriv b (fun y => N.f y a)) B := fun a b => by
      have ha := ContDiffOn.coord_iff.mp hf_m a
      have hsucc : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 := by norm_cast
      rw [hsucc, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball] at ha
      exact (ContinuousLinearMap.apply ℝ ℝ (eVec b)).contDiff.contDiffOn.comp ha.2.2 (mapsTo_univ _ _)
    have hginv_m : ContDiffMatOn m (fun x => (N.g x)⁻¹) B :=
      ((N.hg_cd.mono hB_sub).inv (fun x hx => N.hg_det x (hB_sub hx))).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hdg_m : ∀ a b c : Fin n, ContDiffOn ℝ m (partialDeriv c (fun y => N.g y a b)) B := fun a b c => by
      have h1 : ContDiffOn ℝ (m + 1 : ℕ) (fun y => N.g y a b) B :=
        ((N.hg_cd a b).mono hB_sub).of_le (WithTop.coe_le_coe.mpr le_top)
      have hsucc : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 := by norm_cast
      rw [hsucc, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball] at h1
      exact (ContinuousLinearMap.apply ℝ ℝ (eVec c)).contDiff.contDiffOn.comp h1.2.2 (mapsTo_univ _ _)
    have hdh_m : ∀ α β c : Fin n, ContDiffOn ℝ m (dh_comp α β c) B := fun α β c => by
      refine ContDiffOn.sum fun δ _ => ContDiffOn.mul ?_ (hdf_m δ c)
      have h1 : ContDiffOn ℝ (m + 1 : ℕ) (fun y => N.h y α β) (ball 0 N.R_cod) :=
        (N.hh_cd α β).of_le (WithTop.coe_le_coe.mpr le_top)
      have hsucc : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 := by norm_cast
      rw [hsucc, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball] at h1
      have hd_h : ContDiffOn ℝ m (partialDeriv δ (fun y => N.h y α β)) (ball 0 N.R_cod) :=
        (ContinuousLinearMap.apply ℝ ℝ (eVec δ)).contDiff.contDiffOn.comp h1.2.2 (mapsTo_univ _ _)
      exact hd_h.comp (hf_m.of_le (by exact_mod_cast Nat.le_succ m))
        (fun x hx => N.hf_maps (hB_sub hx))
    dsimp only [K_rhs]
    refine contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ => ?_)
    refine ((hdf_m γ l).mul (hginv_m l i)).mul ?_
    refine ((hdg_m i j k).add (hdg_m i k j) |>.sub (hdg_m j k i)).sub ?_
    exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
      (((hdh_m α β k).mul (hdf_m α i) |>.mul (hdf_m β j)).add
        ((hdh_m α β j).mul (hdf_m α i) |>.mul (hdf_m β k))).sub
        ((hdh_m α β i).mul (hdf_m α j) |>.mul (hdf_m β k))
  have hpd2_eq : ∀ γ j : Fin n, ContDiffOn ℝ 1 (partialDeriv j (fun y => N.f y γ)) B ∧
      ∀ k : Fin n, ∀ x ∈ B, partialDeriv k (partialDeriv j (fun y => N.f y γ)) x = K_rhs γ j k x := by
    intro γ j
    refine contDiffOn_one_of_continuous_hasWeakPartial isOpen_ball
      ((partialDeriv_continuousOn isOpen_ball (ContDiffOn.coord_iff.mp N.hf_cd γ) j).mono hB_sub)
      (fun k => (hKrhs_cd 0 (by simpa using N.hf_cd.mono hB_sub) γ j k).continuousOn)
      (fun k => hKrhs_weak γ j k)
  have hboot : ∀ m : ℕ, ContDiffOn ℝ (m + 1 : ℕ) N.f B := by
    intro m
    induction m with
    | zero => simpa using N.hf_cd.mono hB_sub
    | succ m ih =>
      rw [ContDiffOn.coord_iff]
      intro γ
      have hsucc2 : ((m + 1 + 1 : ℕ) : WithTop ℕ∞) = (m + 1 : ℕ) + 1 := by norm_cast
      rw [hsucc2, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨(ContDiffOn.coord_iff.mp ih γ).differentiableOn (by simp), by simp, ?_⟩
      have hfd_eq : EqOn (fderiv ℝ (fun y => N.f y γ))
          (fun x => ∑ j : Fin n, partialDeriv j (fun y => N.f y γ) x •
            (EuclideanSpace.proj j : Coord n →L[ℝ] ℝ)) B := by
        intro x hx
        have hdiff : DifferentiableAt ℝ (fun y => N.f y γ) x :=
          ((ContDiffOn.coord_iff.mp ih γ).differentiableOn (by simp) x hx).differentiableAt
            (isOpen_ball.mem_nhds hx)
        ext v
        have hv : v = ∑ j : Fin n, v j • eVec j := coord_eq_sum_eVec v
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
          _root_.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => by simp [partialDeriv, mul_comm]
      refine (ContDiffOn.sum fun j _ => ContDiffOn.smul_const ?_ _).congr hfd_eq
      have hsucc1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 := by norm_cast
      rw [hsucc1, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨(hpd2_eq γ j).1.differentiableOn one_ne_zero, by simp, ?_⟩
      have hfd2_eq : EqOn (fderiv ℝ (partialDeriv j (fun y => N.f y γ)))
          (fun x => ∑ k : Fin n, K_rhs γ j k x •
            (EuclideanSpace.proj k : Coord n →L[ℝ] ℝ)) B := by
        intro x hx
        have hdiff : DifferentiableAt ℝ (partialDeriv j (fun y => N.f y γ)) x :=
          ((hpd2_eq γ j).1.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)
        ext v
        have hv : v = ∑ k : Fin n, v k • eVec k := coord_eq_sum_eVec v
        conv_lhs => rw [hv]
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
          _root_.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ => by
          rw [← (hpd2_eq γ j).2 k x hx]; simp [partialDeriv, mul_comm]
      exact (ContDiffOn.sum fun k _ => (hKrhs_cd m ih γ j k).smul_const _).congr hfd2_eq
  have hinf : ContDiffOn ℝ ∞ N.f B :=
    contDiffOn_infty.mpr fun m => (hboot m).of_le (by exact_mod_cast Nat.le_succ m)
  exact hinf.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr_f_pos))
theorem contDiffAt_infty_of_local_isometry {R_dom R_cod : ℝ}
    (hR_dom : 0 < R_dom) (hR_cod : 0 < R_cod)
    {g h : Coord n → Mat n} {f : Coord n → Coord n}
    (hg_cd : ContDiffMatOn ∞ g (ball 0 R_dom)) (hh_cd : ContDiffMatOn ∞ h (ball 0 R_cod))
    (hg_symm : ∀ x ∈ ball 0 R_dom, (g x)ᵀ = g x) (hh_symm : ∀ y ∈ ball 0 R_cod, (h y)ᵀ = h y)
    (hg_det : ∀ x ∈ ball 0 R_dom, (g x).det ≠ 0) (hh_det : ∀ y ∈ ball 0 R_cod, (h y).det ≠ 0)
    (hf_cd : ContDiffOn ℝ 1 f (ball 0 R_dom)) (hf_maps : MapsTo f (ball 0 R_dom) (ball 0 R_cod))
    (hf_zero : f 0 = 0)
    (hisom : ∀ x ∈ ball 0 R_dom, (jacMat f x)ᵀ * h (f x) * jacMat f x = g x) :
    ContDiffAt ℝ ∞ f 0 := by
  obtain ⟨N, L_in, L_out, hNf⟩ :=
    exists_normalized_local_isometry hR_dom hR_cod hg_cd hh_cd hg_symm hh_symm hg_det hh_det
      hf_cd hf_maps hf_zero hisom
  have hN_inf : ContDiffAt ℝ ∞ N.f (L_in.symm 0) := by
    rw [map_zero]; exact contDiffAt_infty_of_normalized N
  have hf_eq : f = fun y => L_out (N.f (L_in.symm y)) := by
    ext y; rw [hNf (L_in.symm y), L_in.apply_symm_apply, L_out.apply_symm_apply]
  rw [hf_eq]
  exact L_out.contDiff.contDiffAt.comp 0 (hN_inf.comp (0 : Coord n) L_in.symm.contDiff.contDiffAt)
end KoszulAndBootstrap
end Mod3c

section Mod4
open Filter Topology Set Metric Manifold Bundle ContinuousLinearMap Matrix
open OMA.S_mo_433240
open scoped Manifold ContDiff Topology Matrix
section ManifoldAssembly
universe u
private lemma metric_in_chart_props
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Coord n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothPseudoRiemannianMetric n M) (b : M) {R : ℝ}
    (hmem : ∀ x ∈ ball (0 : Coord n) R, x + extChartAt (𝓡 n) b b ∈ (extChartAt (𝓡 n) b).target) :
    let φ := extChartAt (𝓡 n) b
    let x₀ := φ b
    let BilF := Coord n →L[ℝ] Coord n →L[ℝ] ℝ
    let BilE : M → Type := fun p => TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ
    let G_bil : Coord n → BilF := fun x =>
      (trivializationAt BilF BilE b ⟨φ.symm (x + x₀), g.form (φ.symm (x + x₀))⟩).2
    let g_loc : Coord n → Mat n := fun x i j => G_bil x (eVec i) (eVec j)
    (∀ x ∈ ball (0 : Coord n) R, ∀ u v : Coord n,
      G_bil x u v =
        g.form (φ.symm (x + x₀))
          ((trivializationAt (Coord n) (TangentSpace (𝓡 n)) b).symmL ℝ (φ.symm (x + x₀)) u)
          ((trivializationAt (Coord n) (TangentSpace (𝓡 n)) b).symmL ℝ (φ.symm (x + x₀)) v)) ∧
    ContDiffMatOn ∞ g_loc (ball (0 : Coord n) R) ∧
    (∀ x ∈ ball (0 : Coord n) R, (g_loc x)ᵀ = g_loc x) ∧
    (∀ x ∈ ball (0 : Coord n) R, (g_loc x).det ≠ 0) := by
  intro φ x₀ BilF BilE G_bil g_loc
  let e_b := trivializationAt BilF BilE b
  have hφ_tgt_open : IsOpen φ.target := isOpen_extChartAt_target b
  have he_base : ∀ p ∈ φ.source, p ∈ e_b.baseSet := fun p hp => by
    have hp' : p ∈ (chartAt (Coord n) b).source := by rwa [extChartAt_source] at hp
    simp only [e_b, BilF, BilE]
    simpa [TangentBundle.trivializationAt_baseSet] using hp'
  have hG_apply : ∀ x ∈ ball (0 : Coord n) R, ∀ u v : Coord n,
      G_bil x u v =
        g.form (φ.symm (x + x₀))
          ((trivializationAt (Coord n) (TangentSpace (𝓡 n)) b).symmL ℝ (φ.symm (x + x₀)) u)
          ((trivializationAt (Coord n) (TangentSpace (𝓡 n)) b).symmL ℝ (φ.symm (x + x₀)) v) := by
    intro x hx u v
    let p := φ.symm (x + x₀)
    have hp_src : p ∈ (chartAt (Coord n) b).source := by
      have := φ.map_target (hmem x hx); rwa [extChartAt_source] at this
    have hp_base : p ∈ (trivializationAt (Coord n) (TangentSpace (𝓡 n)) b).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hp_src
    change ContinuousLinearMap.inCoordinates (Coord n) (TangentSpace (𝓡 n))
        (Coord n →L[ℝ] ℝ) (fun q : M => TangentSpace (𝓡 n) q →L[ℝ] ℝ)
        b p b p (g.form p) u v = _
    rw [inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hp_base hp_base (mem_univ p)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    rw [Trivialization.symmL_apply _ hp_base, Trivialization.symmL_apply _ hp_base]
  have hg_cd : ContDiffMatOn ∞ g_loc (ball (0 : Coord n) R) := by
    have hsec : ContMDiffOn (𝓡 n) 𝓘(ℝ, BilF) ∞ (fun p : M => (e_b ⟨p, g.form p⟩).2) e_b.baseSet :=
      (e_b.contMDiffOn_section_baseSet_iff (IB := 𝓡 n) (n := ∞)).mp g.form.contMDiff.contMDiffOn
    have hG_cd : ContDiffOn ℝ ∞ G_bil (ball (0 : Coord n) R) := by
      intro x hx
      have hp_src : φ.symm (x + x₀) ∈ φ.source := φ.map_target (hmem x hx)
      have hp_base : φ.symm (x + x₀) ∈ e_b.baseSet := he_base _ hp_src
      have hsec_at : ContMDiffAt (𝓡 n) 𝓘(ℝ, BilF) ∞ (fun p : M => (e_b ⟨p, g.form p⟩).2)
          (φ.symm (x + x₀)) :=
        (hsec _ hp_base).contMDiffAt (e_b.open_baseSet.mem_nhds hp_base)
      have hφs : ContMDiffAt 𝓘(ℝ, Coord n) (𝓡 n) ∞ φ.symm (x + x₀) :=
        (contMDiffOn_extChartAt_symm b _ (hmem x hx)).contMDiffAt
          (hφ_tgt_open.mem_nhds (hmem x hx))
      have hadd : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (fun t : Coord n => t + x₀) x :=
        (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp (hsec_at.comp x (hφs.comp x hadd))).contDiffWithinAt
    intro i j
    have hev1 : ContDiff ℝ ∞ (fun B : BilF => B (eVec i)) :=
      (ContinuousLinearMap.apply ℝ (Coord n →L[ℝ] ℝ) (eVec i)).contDiff
    have hev2 : ContDiff ℝ ∞ (fun L : Coord n →L[ℝ] ℝ => L (eVec j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (eVec j)).contDiff
    exact (hev2.comp hev1).contDiffOn.comp hG_cd (mapsTo_univ _ _)
  have hg_symm : ∀ x ∈ ball (0 : Coord n) R, (g_loc x)ᵀ = g_loc x := fun x hx => by
    ext i j
    change G_bil x (eVec j) (eVec i) = G_bil x (eVec i) (eVec j)
    rw [hG_apply x hx, hG_apply x hx]
    exact g.symmetric _ _ _
  have hg_det : ∀ x ∈ ball (0 : Coord n) R, (g_loc x).det ≠ 0 := by
    intro x hx hdet0
    let p := φ.symm (x + x₀)
    have hp_src : p ∈ (chartAt (Coord n) b).source := by
      have := φ.map_target (hmem x hx); rwa [extChartAt_source] at this
    have hp_base : p ∈ (trivializationAt (Coord n) (TangentSpace (𝓡 n)) b).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hp_src
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let u : Coord n := WithLp.toLp 2 v
    have hu_ne : u ≠ 0 := fun h0 => hv_ne (by ext i; exact congrArg (fun z : Coord n => z i) h0)
    have hBu_zero : ∀ w : Coord n, G_bil x u w = 0 := by
      intro w
      rw [coord_eq_sum_eVec w, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      have hinner : G_bil x u (eVec j) = 0 := by
        rw [coord_eq_sum_eVec u, map_sum, FunLike.coe_sum, Finset.sum_apply]
        have hsum : ∑ i : Fin n, G_bil x (u i • eVec i) (eVec j) =
            ∑ i : Fin n, g_loc x j i * v i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, _root_.smul_apply, smul_eq_mul]
          have hsym := congrFun (congrFun (hg_symm x hx) i) j
          change g_loc x j i = g_loc x i j at hsym
          change u i * g_loc x i j = g_loc x j i * v i
          rw [← hsym]; ring
        rw [hsum]
        exact congrFun hv_mul j
      rw [hinner, mul_zero]
    let e_T := trivializationAt (Coord n) (TangentSpace (𝓡 n)) b
    have hgu_zero : ∀ w' : TangentSpace (𝓡 n) p, g.form p (e_T.symmL ℝ p u) w' = 0 := by
      intro w'
      have h1 := hBu_zero (e_T.continuousLinearMapAt ℝ p w')
      rw [hG_apply x hx, Trivialization.symmL_continuousLinearMapAt e_T hp_base] at h1
      exact h1
    have hLu0 : e_T.symmL ℝ p u = 0 := g.nondegenerate p (e_T.symmL ℝ p u) hgu_zero
    have hu0 : u = 0 := by
      have h1 := congrArg (e_T.continuousLinearMapAt ℝ p) hLu0
      rw [Trivialization.continuousLinearMapAt_symmL e_T hp_base, map_zero] at h1
      exact h1
    exact hu_ne hu0
  exact ⟨hG_apply, hg_cd, hg_symm, hg_det⟩
private lemma isometry_chart_pullback_eq
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Coord n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothPseudoRiemannianMetric n M)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M M 1)
    (hisom : ∀ (p : M) (v w : TangentSpace (𝓡 n) p),
      g.form (f p) (mfderiv (𝓡 n) (𝓡 n) f p v) (mfderiv (𝓡 n) (𝓡 n) f p w) = g.form p v w)
    (p₀ : M) {R_dom R_cod : ℝ}
    (hdom_tgt : ∀ x ∈ ball (0 : Coord n) R_dom,
      x + extChartAt (𝓡 n) p₀ p₀ ∈ (extChartAt (𝓡 n) p₀).target)
    (hdom_ψsrc : ∀ x ∈ ball (0 : Coord n) R_dom,
      f ((extChartAt (𝓡 n) p₀).symm (x + extChartAt (𝓡 n) p₀ p₀)) ∈ (extChartAt (𝓡 n) (f p₀)).source)
    (hcod_mem : ∀ y ∈ ball (0 : Coord n) R_cod,
      y + extChartAt (𝓡 n) (f p₀) (f p₀) ∈ (extChartAt (𝓡 n) (f p₀)).target)
    (hf_loc_maps : MapsTo
      (fun x => extChartAt (𝓡 n) (f p₀) (f ((extChartAt (𝓡 n) p₀).symm (x + extChartAt (𝓡 n) p₀ p₀))) -
        extChartAt (𝓡 n) (f p₀) (f p₀))
      (ball (0 : Coord n) R_dom) (ball (0 : Coord n) R_cod))
    (hf_loc_cd : ContDiffOn ℝ 1
      (fun x => extChartAt (𝓡 n) (f p₀) (f ((extChartAt (𝓡 n) p₀).symm (x + extChartAt (𝓡 n) p₀ p₀))) -
        extChartAt (𝓡 n) (f p₀) (f p₀))
      (ball (0 : Coord n) R_dom))
    {G_bil H_bil : Coord n → (Coord n →L[ℝ] Coord n →L[ℝ] ℝ)}
    (hG_bil_apply : ∀ x ∈ ball (0 : Coord n) R_dom, ∀ u v : Coord n,
      G_bil x u v =
        g.form ((extChartAt (𝓡 n) p₀).symm (x + extChartAt (𝓡 n) p₀ p₀))
          ((trivializationAt (Coord n) (TangentSpace (𝓡 n)) p₀).symmL ℝ
            ((extChartAt (𝓡 n) p₀).symm (x + extChartAt (𝓡 n) p₀ p₀)) u)
          ((trivializationAt (Coord n) (TangentSpace (𝓡 n)) p₀).symmL ℝ
            ((extChartAt (𝓡 n) p₀).symm (x + extChartAt (𝓡 n) p₀ p₀)) v))
    (hH_bil_apply : ∀ y ∈ ball (0 : Coord n) R_cod, ∀ u v : Coord n,
      H_bil y u v =
        g.form ((extChartAt (𝓡 n) (f p₀)).symm (y + extChartAt (𝓡 n) (f p₀) (f p₀)))
          ((trivializationAt (Coord n) (TangentSpace (𝓡 n)) (f p₀)).symmL ℝ
            ((extChartAt (𝓡 n) (f p₀)).symm (y + extChartAt (𝓡 n) (f p₀) (f p₀))) u)
          ((trivializationAt (Coord n) (TangentSpace (𝓡 n)) (f p₀)).symmL ℝ
            ((extChartAt (𝓡 n) (f p₀)).symm (y + extChartAt (𝓡 n) (f p₀) (f p₀))) v))
    (x : Coord n) (hx : x ∈ ball (0 : Coord n) R_dom) :
    let f_loc : Coord n → Coord n := fun t =>
      extChartAt (𝓡 n) (f p₀) (f ((extChartAt (𝓡 n) p₀).symm (t + extChartAt (𝓡 n) p₀ p₀))) -
        extChartAt (𝓡 n) (f p₀) (f p₀)
    (jacMat f_loc x)ᵀ * Matrix.of (fun i j => H_bil (f_loc x) (eVec i) (eVec j)) * jacMat f_loc x =
      Matrix.of (fun i j => G_bil x (eVec i) (eVec j)) := by
  intro f_loc
  let q₀ : M := f p₀
  let φ := extChartAt (𝓡 n) p₀
  let ψ := extChartAt (𝓡 n) q₀
  let x₀ : Coord n := φ p₀
  let y₀ : Coord n := ψ q₀
  let p : M := φ.symm (x + x₀)
  let q : M := f p
  have hrange : range (𝓡 n) = (univ : Set (Coord n)) := by
    ext z; simp [modelWithCornersSelf_coe]
  have hp_src : p ∈ φ.source := φ.map_target (hdom_tgt x hx)
  have hp_chart : p ∈ (chartAt (Coord n) p₀).source := by rwa [extChartAt_source] at hp_src
  have hq_src : q ∈ ψ.source := hdom_ψsrc x hx
  have hq_chart : q ∈ (chartAt (Coord n) q₀).source := by rwa [extChartAt_source] at hq_src
  have hφp : φ p = x + x₀ := φ.right_inv (hdom_tgt x hx)
  have hψq : ψ q = f_loc x + y₀ := by simp [f_loc, p, q, φ, ψ, x₀, y₀, q₀]
  have hψs_eq : ψ.symm (f_loc x + y₀) = q := by rw [← hψq]; exact ψ.left_inv hq_src
  have hdiff_floc : DifferentiableAt ℝ f_loc x :=
    (hf_loc_cd.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hchain : ∀ u : Coord n,
      (trivializationAt (Coord n) (TangentSpace (𝓡 n)) q₀).symmL ℝ q (fderiv ℝ f_loc x u) =
        mfderiv (𝓡 n) (𝓡 n) f p
          ((trivializationAt (Coord n) (TangentSpace (𝓡 n)) p₀).symmL ℝ p u) := by
    intro u
    have hsymm_p : (trivializationAt (Coord n) (TangentSpace (𝓡 n)) p₀).symmL ℝ p =
        mfderiv 𝓘(ℝ, Coord n) (𝓡 n) φ.symm (x + x₀) := by
      rw [TangentBundle.symmL_trivializationAt (I := 𝓡 n) hp_chart, hφp, hrange,
        mfderivWithin_univ]
    have hsymm_q : (trivializationAt (Coord n) (TangentSpace (𝓡 n)) q₀).symmL ℝ q =
        mfderiv 𝓘(ℝ, Coord n) (𝓡 n) ψ.symm (f_loc x + y₀) := by
      rw [TangentBundle.symmL_trivializationAt (I := 𝓡 n) hq_chart, hψq, hrange,
        mfderivWithin_univ]
    rw [hsymm_p, hsymm_q]
    have hev_eq : (fun t : Coord n => ψ.symm (f_loc t + y₀)) =ᶠ[𝓝 x]
        (fun t : Coord n => f (φ.symm (t + x₀))) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with t ht
      have h1 : f_loc t + y₀ = ψ (f (φ.symm (t + x₀))) := by simp [f_loc, φ, ψ, x₀, y₀, q₀]
      rw [h1]
      exact ψ.left_inv (hdom_ψsrc t ht)
    have hmd_φs : MDifferentiableAt 𝓘(ℝ, Coord n) (𝓡 n) φ.symm (x + x₀) := by
      have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) (x := p₀) (hdom_tgt x hx)
      rwa [hrange, mdifferentiableWithinAt_univ] at this
    have hmd_ψs : MDifferentiableAt 𝓘(ℝ, Coord n) (𝓡 n) ψ.symm (f_loc x + y₀) := by
      have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) (x := q₀)
        (hcod_mem (f_loc x) (hf_loc_maps hx))
      rwa [hrange, mdifferentiableWithinAt_univ] at this
    have hmd_f : MDifferentiableAt (𝓡 n) (𝓡 n) f p :=
      f.contMDiff.mdifferentiable one_ne_zero p
    have hmd_floc_add : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n)
        (fun t : Coord n => f_loc t + y₀) x :=
      (hdiff_floc.add_const y₀).mdifferentiableAt
    have hmd_addx : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n)
        (fun t : Coord n => t + x₀) x :=
      (differentiableAt_id.add_const x₀).mdifferentiableAt
    have hlhs : mfderiv 𝓘(ℝ, Coord n) (𝓡 n) (fun t : Coord n => ψ.symm (f_loc t + y₀)) x =
        (mfderiv 𝓘(ℝ, Coord n) (𝓡 n) ψ.symm (f_loc x + y₀)).comp (fderiv ℝ f_loc x) := by
      have hfd_add : HasFDerivAt (fun t : Coord n => f_loc t + y₀) (fderiv ℝ f_loc x) x :=
        hdiff_floc.hasFDerivAt.add_const y₀
      change mfderiv 𝓘(ℝ, Coord n) (𝓡 n) (ψ.symm ∘ fun t => f_loc t + y₀) x = _
      rw [mfderiv_comp x hmd_ψs hmd_floc_add, mfderiv_eq_fderiv, hfd_add.fderiv]
      rfl
    have hrhs : mfderiv 𝓘(ℝ, Coord n) (𝓡 n) (fun t : Coord n => f (φ.symm (t + x₀))) x =
        (mfderiv (𝓡 n) (𝓡 n) f p).comp (mfderiv 𝓘(ℝ, Coord n) (𝓡 n) φ.symm (x + x₀)) := by
      have hfd_id : HasFDerivAt (fun t : Coord n => t + x₀) (ContinuousLinearMap.id ℝ (Coord n)) x :=
        (hasFDerivAt_id x).add_const x₀
      change mfderiv 𝓘(ℝ, Coord n) (𝓡 n) (f ∘ (φ.symm ∘ fun t => t + x₀)) x = _
      rw [mfderiv_comp x hmd_f (hmd_φs.comp x hmd_addx),
        mfderiv_comp x hmd_φs hmd_addx, mfderiv_eq_fderiv, hfd_id.fderiv]
      ext v
      rfl
    have heq_mf : mfderiv 𝓘(ℝ, Coord n) (𝓡 n) (fun t : Coord n => ψ.symm (f_loc t + y₀)) x =
        mfderiv 𝓘(ℝ, Coord n) (𝓡 n) (fun t : Coord n => f (φ.symm (t + x₀))) x :=
      hev_eq.mfderiv_eq
    rw [hlhs, hrhs] at heq_mf
    exact congrArg (fun L => L u) heq_mf
  ext i j
  have hmat_entry : ((jacMat f_loc x)ᵀ *
      Matrix.of (fun a b => H_bil (f_loc x) (eVec a) (eVec b)) *
      jacMat f_loc x) i j =
      H_bil (f_loc x) (fderiv ℝ f_loc x (eVec i)) (fderiv ℝ f_loc x (eVec j)) := by
    have hfd_i : fderiv ℝ f_loc x (eVec i) = ∑ a : Fin n, jacMat f_loc x a i • eVec a := by
      rw [fderiv_eq_matCLM_jacMat hdiff_floc, coord_eq_sum_eVec (matCLM (jacMat f_loc x) (eVec i))]
      refine Finset.sum_congr rfl fun a _ => by rw [matCLM_eVec]
    have hfd_j : fderiv ℝ f_loc x (eVec j) = ∑ b : Fin n, jacMat f_loc x b j • eVec b := by
      rw [fderiv_eq_matCLM_jacMat hdiff_floc, coord_eq_sum_eVec (matCLM (jacMat f_loc x) (eVec j))]
      refine Finset.sum_congr rfl fun b _ => by rw [matCLM_eVec]
    rw [hfd_i, hfd_j]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hmat_entry, hH_bil_apply (f_loc x) (hf_loc_maps hx), hψs_eq, hchain (eVec i),
    hchain (eVec j), hisom p]
  exact (hG_bil_apply x hx (eVec i) (eVec j)).symm
lemma contMDiffAt_infty_of_pseudoRiemannian_isometry
    (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coord n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothPseudoRiemannianMetric n M)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M M 1)
    (hisom : ∀ (p : M) (v w : TangentSpace (𝓡 n) p),
      g.form (f p) (mfderiv (𝓡 n) (𝓡 n) f p v) (mfderiv (𝓡 n) (𝓡 n) f p w) = g.form p v w)
    (p₀ : M) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ f p₀ := by
  let q₀ : M := f p₀
  let φ := extChartAt (𝓡 n) p₀
  let ψ := extChartAt (𝓡 n) q₀
  let x₀ : Coord n := φ p₀
  let y₀ : Coord n := ψ q₀
  have hφ_src_open : IsOpen φ.source := isOpen_extChartAt_source p₀
  have hφ_tgt_open : IsOpen φ.target := isOpen_extChartAt_target p₀
  have hψ_src_open : IsOpen ψ.source := isOpen_extChartAt_source q₀
  have hψ_tgt_open : IsOpen ψ.target := isOpen_extChartAt_target q₀
  have hx₀_tgt : x₀ ∈ φ.target := mem_extChartAt_target p₀
  have hy₀_tgt : y₀ ∈ ψ.target := mem_extChartAt_target q₀
  let f_loc : Coord n → Coord n := fun x => ψ (f (φ.symm (x + x₀))) - y₀
  have hf_loc_zero : f_loc 0 = 0 := by
    simp only [f_loc, zero_add]
    have h1 : φ.symm x₀ = p₀ := extChartAt_to_inv p₀
    rw [h1]
    exact sub_self y₀
  obtain ⟨R_cod, hR_cod, hR_cod_sub⟩ := Metric.isOpen_iff.mp hψ_tgt_open y₀ hy₀_tgt
  have hcod_mem : ∀ y ∈ ball (0 : Coord n) R_cod, y + y₀ ∈ ψ.target := fun y hy => by
    apply hR_cod_sub
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hφ_symm_cont : ContinuousAt (fun x : Coord n => φ.symm (x + x₀)) 0 := by
    have hc : ContinuousAt φ.symm (0 + x₀) :=
      (continuousOn_extChartAt_symm (I := 𝓡 n) p₀).continuousAt
        (hφ_tgt_open.mem_nhds (by simpa using hx₀_tgt))
    exact ContinuousAt.comp (f := fun x : Coord n => x + x₀) (g := φ.symm) hc
      (continuousAt_id.add continuousAt_const)
  have hf_cont : Continuous f := f.contMDiff.continuous
  have hfφ_cont : ContinuousAt (fun x : Coord n => f (φ.symm (x + x₀))) 0 :=
    hf_cont.continuousAt.comp hφ_symm_cont
  have hfφ0 : f (φ.symm (0 + x₀)) = q₀ := by simp [q₀, x₀, φ]
  have hf_loc_cont0 : ContinuousAt f_loc 0 := by
    have hψc : ContinuousAt ψ (f (φ.symm (0 + x₀))) := by
      rw [hfφ0]
      exact (continuousOn_extChartAt (I := 𝓡 n) q₀).continuousAt
        (hψ_src_open.mem_nhds (mem_extChartAt_source q₀))
    exact (ContinuousAt.comp (f := fun x : Coord n => f (φ.symm (x + x₀))) (g := ψ) hψc
      hfφ_cont).sub continuousAt_const
  have hev_dom : ∀ᶠ x in 𝓝 (0 : Coord n),
      x + x₀ ∈ φ.target ∧ f (φ.symm (x + x₀)) ∈ ψ.source ∧ f_loc x ∈ ball (0 : Coord n) R_cod := by
    have h1 : ∀ᶠ x in 𝓝 (0 : Coord n), x + x₀ ∈ φ.target :=
      (continuousAt_id.add continuousAt_const).eventually
        (hφ_tgt_open.mem_nhds (by simpa using hx₀_tgt))
    have hmem_q0 : f (φ.symm (0 + x₀)) ∈ ψ.source := by
      rw [hfφ0]; exact mem_extChartAt_source q₀
    have h2 : ∀ᶠ x in 𝓝 (0 : Coord n), f (φ.symm (x + x₀)) ∈ ψ.source :=
      hfφ_cont.eventually (hψ_src_open.mem_nhds hmem_q0)
    have h3 : ∀ᶠ x in 𝓝 (0 : Coord n), f_loc x ∈ ball (0 : Coord n) R_cod :=
      hf_loc_cont0.eventually
        (isOpen_ball.mem_nhds (by rw [hf_loc_zero]; exact mem_ball_self hR_cod))
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  obtain ⟨R_dom, hR_dom, hdom_prop⟩ := Metric.eventually_nhds_iff_ball.mp hev_dom
  have hdom_tgt : ∀ x ∈ ball (0 : Coord n) R_dom, x + x₀ ∈ φ.target := fun x hx =>
    (hdom_prop x hx).1
  have hdom_ψsrc : ∀ x ∈ ball (0 : Coord n) R_dom, f (φ.symm (x + x₀)) ∈ ψ.source := fun x hx =>
    (hdom_prop x hx).2.1
  have hf_loc_maps : MapsTo f_loc (ball (0 : Coord n) R_dom) (ball (0 : Coord n) R_cod) :=
    fun x hx => (hdom_prop x hx).2.2
  have hf_loc_cd : ContDiffOn ℝ 1 f_loc (ball (0 : Coord n) R_dom) := by
    intro x hx
    have hle1 : (1 : WithTop ℕ∞) ≤ ∞ := by
      change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    have hadd : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) 1 (fun t : Coord n => t + x₀) x :=
      ((contDiff_id.add contDiff_const).contMDiff.contMDiffAt).of_le hle1
    have hφs : ContMDiffAt 𝓘(ℝ, Coord n) (𝓡 n) 1 φ.symm (x + x₀) :=
      ((contMDiffOn_extChartAt_symm p₀ _ (hdom_tgt x hx)).contMDiffAt
        (hφ_tgt_open.mem_nhds (hdom_tgt x hx))).of_le hle1
    have hf1 : ContMDiffAt (𝓡 n) (𝓡 n) 1 f (φ.symm (x + x₀)) := f.contMDiff.contMDiffAt
    have hψc : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coord n) 1 ψ (f (φ.symm (x + x₀))) :=
      (contMDiffAt_extChartAt' (by
        have := hdom_ψsrc x hx; rwa [extChartAt_source] at this)).of_le hle1
    have hsub : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) 1 (fun y : Coord n => y - y₀)
        (ψ (f (φ.symm (x + x₀)))) :=
      ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).of_le hle1
    have h1 : ContMDiffAt 𝓘(ℝ, Coord n) (𝓡 n) 1 (fun t : Coord n => φ.symm (t + x₀)) x :=
      hφs.comp x hadd
    have h2 : ContMDiffAt 𝓘(ℝ, Coord n) (𝓡 n) 1 (fun t : Coord n => f (φ.symm (t + x₀))) x :=
      hf1.comp x h1
    have h3 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) 1
        (fun t : Coord n => ψ (f (φ.symm (t + x₀)))) x :=
      hψc.comp x h2
    have hcomp : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) 1 f_loc x :=
      ContMDiffAt.comp (g := fun y : Coord n => y - y₀)
        (f := fun t : Coord n => ψ (f (φ.symm (t + x₀)))) x hsub h3
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt
  obtain ⟨hG_apply, hg_cd, hg_symm, hg_det⟩ := metric_in_chart_props g p₀ hdom_tgt
  obtain ⟨hH_apply, hh_cd, hh_symm, hh_det⟩ := metric_in_chart_props g q₀ hcod_mem
  have hf_loc_isom := fun x hx =>
    isometry_chart_pullback_eq g f hisom p₀ hdom_tgt hdom_ψsrc hcod_mem hf_loc_maps hf_loc_cd
      hG_apply hH_apply x hx
  have hf_loc_smooth : ContDiffAt ℝ ∞ f_loc 0 :=
    contDiffAt_infty_of_local_isometry hR_dom hR_cod hg_cd hh_cd hg_symm hh_symm
      hg_det hh_det hf_loc_cd hf_loc_maps hf_loc_zero hf_loc_isom
  have hback_ev : f =ᶠ[𝓝 p₀] fun p : M => ψ.symm (f_loc (φ p - x₀) + y₀) := by
    have h1 : ∀ᶠ p in 𝓝 p₀, p ∈ φ.source := hφ_src_open.mem_nhds (mem_extChartAt_source p₀)
    have h2 : ∀ᶠ p in 𝓝 p₀, f p ∈ ψ.source :=
      hf_cont.continuousAt.eventually (hψ_src_open.mem_nhds (mem_extChartAt_source q₀))
    filter_upwards [Filter.inter_mem h1 h2] with p ⟨hp_φ, hp_ψ⟩
    have h3 : f_loc (φ p - x₀) + y₀ = ψ (f p) := by
      simp only [f_loc, sub_add_cancel, φ.left_inv hp_φ]
    rw [h3, ψ.left_inv hp_ψ]
  have hφ_cmd : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coord n) ∞ φ p₀ := contMDiffAt_extChartAt
  have hsub_x0 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (fun x : Coord n => x - x₀) x₀ :=
    (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
  have hfloc_cmd : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ f_loc 0 :=
    contMDiffAt_iff_contDiffAt.mpr hf_loc_smooth
  have hadd_y0 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (fun y : Coord n => y + y₀) 0 :=
    (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  have hψs_cmd : ContMDiffAt 𝓘(ℝ, Coord n) (𝓡 n) ∞ ψ.symm y₀ :=
    (contMDiffOn_extChartAt_symm q₀ y₀ hy₀_tgt).contMDiffAt (hψ_tgt_open.mem_nhds hy₀_tgt)
  have hcomp_cmd : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun p : M => ψ.symm (f_loc (φ p - x₀) + y₀)) p₀ := by
    have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coord n) ∞ (fun p : M => φ p - x₀) p₀ :=
      ContMDiffAt.comp (g := fun x : Coord n => x - x₀) (f := φ) p₀ hsub_x0 hφ_cmd
    have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coord n) ∞ (fun p : M => f_loc (φ p - x₀)) p₀ := by
      have hf0 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ f_loc (φ p₀ - x₀) := by
        rw [show φ p₀ - x₀ = 0 from sub_self x₀]; exact hfloc_cmd
      exact ContMDiffAt.comp (g := f_loc) (f := fun p : M => φ p - x₀) p₀ hf0 h1
    have h3 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coord n) ∞ (fun p : M => f_loc (φ p - x₀) + y₀) p₀ := by
      have ha0 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞
          (fun y : Coord n => y + y₀) (f_loc (φ p₀ - x₀)) := by
        rw [show f_loc (φ p₀ - x₀) = 0 by rw [show φ p₀ - x₀ = 0 from sub_self x₀, hf_loc_zero]]
        exact hadd_y0
      exact ContMDiffAt.comp (g := fun y : Coord n => y + y₀)
        (f := fun p : M => f_loc (φ p - x₀)) p₀ ha0 h2
    have hψ0 : ContMDiffAt 𝓘(ℝ, Coord n) (𝓡 n) ∞ ψ.symm (f_loc (φ p₀ - x₀) + y₀) := by
      rw [show f_loc (φ p₀ - x₀) + y₀ = y₀ by
        rw [show φ p₀ - x₀ = 0 from sub_self x₀, hf_loc_zero, zero_add]]
      exact hψs_cmd
    exact ContMDiffAt.comp (g := ψ.symm)
      (f := fun p : M => f_loc (φ p - x₀) + y₀) p₀ hψ0 h3
  exact hcomp_cmd.congr_of_eventuallyEq hback_ev
theorem mo_433240_solution :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (g : SmoothPseudoRiemannianMetric n M) (f : Diffeomorph (𝓡 n) (𝓡 n) M M 1),
      ((∀ (p : M) (v w : TangentSpace (𝓡 n) p),
        g.form (f p) (mfderiv (𝓡 n) (𝓡 n) f p v) (mfderiv (𝓡 n) (𝓡 n) f p w) =
          g.form p v w) →
        ContMDiff (𝓡 n) (𝓡 n) ∞ f) := by
  intro n M _ _ _ _ _ _ g f hisom p₀
  exact contMDiffAt_infty_of_pseudoRiemannian_isometry n M g f hisom p₀
end ManifoldAssembly
end Mod4

end OMA.P_mo_433240

theorem OMA.solution : type_of% @OMA.S_mo_433240.main :=
  OMA.P_mo_433240.mo_433240_solution
