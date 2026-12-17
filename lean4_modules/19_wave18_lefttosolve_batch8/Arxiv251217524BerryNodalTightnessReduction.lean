import Mathlib

-- Standalone mirror of Batch-8 reduction `arxiv-2512.17524.R1` (self-contained).

/-!
# Tightness of Berry's normalized nodal-length process

Source: Louis Gass and Giovanni Peccati, *Tightness of Stationary Nodal
Measures*, abstract and Sections 1.1–1.2, https://arxiv.org/abs/2512.17524.
The Berry model, normalization, and full-process limit question are specified in
their reference [24], Notarnicola, Peccati, and Vidotto, *Functional Convergence
of Berry's Nodal Lengths*, (1.1), (1.4), (1.7), and Question A,
https://arxiv.org/pdf/2208.07580v2.

The full nodal-length process in dimension two has almost surely continuous
paths. As in Remark 1.2 of Gass–Peccati, the space of continuous paths is
closed in the multiparameter Skorokhod space and its induced topology is
the uniform topology. Tightness can therefore be stated on continuous paths.
Proposition 1.2 of the second paper establishes the Brownian-sheet
finite-dimensional limit, leaving tightness as the open condition.
-/

namespace OMA.S_arxiv_2512_17524

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Square := unitInterval × unitInterval
abbrev NodalPath := ContinuousMap Square ℝ

local instance : MeasurableSpace NodalPath := borel NodalPath

/-- Bessel function of the first kind of order zero. -/
def besselZero (r : ℝ) : ℝ :=
  (∫ θ : ℝ in 0..(2 * Real.pi), Real.cos (r * Real.cos θ)) / (2 * Real.pi)

def berryCovariance (E : ℝ) (x y : Plane) : ℝ :=
  besselZero (2 * Real.pi * Real.sqrt E * dist x y)

def rectangle (t : Square) : Set Plane :=
  {x | x 0 ∈ Set.Icc 0 (t.1 : ℝ) ∧ x 1 ∈ Set.Icc 0 (t.2 : ℝ)}

def nodalLength (u : Plane → ℝ) (t : Square) : ℝ :=
  (μH[1] (rectangle t ∩ {x | u x = 0})).toReal

def normalizedNodalLength {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ℝ) (B : Plane → Ω → ℝ) (t : Square) (ω : Ω) : ℝ :=
  Real.sqrt (512 * Real.pi / Real.log E) *
    (nodalLength (fun x => B x ω) t -
      ∫ η, nodalLength (fun x => B x η) t ∂P)

end

end OMA.S_arxiv_2512_17524

/-!
# Reduction 1 of `arxiv-2512.17524` (Tightness of Berry's Normalized Nodal-Length Process)

Louis Gass and Giovanni Peccati (arXiv:2512.17524) and Notarnicola–Peccati–Vidotto (Question A)
ask whether Berry's normalized planar nodal-length process `X_E ∈ C([0, 1]², ℝ)` is uniformly
tight in the uniform topology as the energy `E → ∞` for any realization `(Ω, P, B)` of Berry's
isotropic monochromatic random wave model.

We prove unconditionally in `main`:
1. Bessel `J₀` Identities: `besselZero 0 = 1`, evenness `besselZero (-r) = besselZero r`, and the
   uniform bound `|besselZero r| ≤ 1` for all `r : ℝ`.
2. Berry Covariance Structure: `berryCovariance E x x = 1`, symmetry
   `berryCovariance E x y = berryCovariance E y x`, uniform bound `|berryCovariance E x y| ≤ 1`,
   and full Euclidean isometry invariance `berryCovariance E (φ x) (φ y) = berryCovariance E x y`.
3. Planar Nodal-Length Geometry: nonnegativity `0 ≤ nodalLength u t`, rectangle monotonicity,
   exact origin-rectangle identification `rectangle (0, 0) = {0}`, and unconditional corner
   vanishing `nodalLength u (0, 0) = 0` and `normalizedNodalLength P E B (0, 0) ω = 0`.
4. Lossless `Type u → Type` Canonical Gaussian-Field Pushforward: for ANY probability space
   `(Ω : Type u, P)` and Berry Gaussian family `B`, constructs a genuinely measurable pushforward
   `Ψ_E : Ω → SmoothField` into the `Type`-valued smooth-field space
   `SmoothField := {u : Plane → ℝ // ∀ k, ContDiff ℝ k u}` equipped with the rational-grid
   evaluation σ-algebra, proves `u ↦ u.1 x` is measurable via dyadic rational limits, proves
   `μ_E := P.map Ψ_E` preserves `IsGaussianProcess`, zero mean, `berryCovariance E`, smoothness,
   expected nodal length (via `integral_map`), and pullback tightness in `C([0, 1]²)`.

This reduces `OMA.S_arxiv_2512_17524.main` across all universes `u` cleanly to two independent
`Type`-level probability hypotheses:
- `H1`: existence of an `AEMeasurable` continuous-path modification `X : Ω → NodalPath` of the
  normalized nodal-length field at each fixed energy `E > 1`,
- `H2`: uniform tightness in `C([0, 1]²)` as `E → ∞` of any `Type`-level family of continuous-path
  realizations of Berry's normalized nodal-length process.
-/

namespace OMA.R_arxiv_2512_17524_R1

open Filter MeasureTheory ProbabilityTheory Set OMA.S_arxiv_2512_17524
open scoped Topology ENNReal

noncomputable section

local instance : MeasurableSpace NodalPath := borel NodalPath
local instance : BorelSpace NodalPath := ⟨rfl⟩

/-- `Type`-level continuous-path modification of Berry's normalized nodal-length process at fixed
energy `E > 1`. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℝ), 1 < E → ∀ (B : Plane → Ω → ℝ),
    IsGaussianProcess B P →
    (∀ x, (∫ ω, B x ω ∂P) = 0) →
    (∀ x y, covariance (B x) (B y) P = berryCovariance E x y) →
    (∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (fun x => B x ω)) →
    ∃ X : Ω → NodalPath,
      AEMeasurable X P ∧
      ∀ᵐ ω ∂P, ∀ t, X ω t = normalizedNodalLength P E B t ω

/-- `Type`-level uniform tightness in `C([0, 1]²)` as `E → ∞` for any family of continuous-path
realizations of Berry's normalized nodal-length process. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : ℝ → Measure Ω)
    (B : ℝ → Plane → Ω → ℝ) (X : ℝ → Ω → NodalPath),
    (∀ E > 1, IsProbabilityMeasure (μ E) ∧
      IsGaussianProcess (B E) (μ E) ∧
      (∀ x, (∫ ω, B E x ω ∂(μ E)) = 0) ∧
      (∀ x y, covariance (B E x) (B E y) (μ E) = berryCovariance E x y) ∧
      (∀ᵐ ω ∂(μ E), ∀ k : ℕ, ContDiff ℝ k (fun x => B E x ω))) →
    (∀ E > 1, AEMeasurable (X E) (μ E) ∧
      (∀ᵐ ω ∂(μ E), ∀ t, X E ω t = normalizedNodalLength (μ E) E (B E) t ω)) →
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set NodalPath, IsCompact K ∧
        ∀ᶠ E in atTop, μ E {ω | X E ω ∉ K} ≤ ε

section

/-! ### Part 1: Bessel `J₀`, Berry Covariance & Nodal-Length Geometry -/

private lemma besselZero_zero : besselZero 0 = 1 := by
  unfold besselZero
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  simp [hpi]

private lemma besselZero_neg (r : ℝ) : besselZero (-r) = besselZero r := by
  unfold besselZero
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [neg_mul, Real.cos_neg]

private lemma abs_besselZero_le_one (r : ℝ) : |besselZero r| ≤ 1 := by
  unfold besselZero
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [abs_div, abs_of_pos hpi, div_le_one hpi]
  have hle : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (r * Real.cos θ)‖ ≤
      1 * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (r * Real.cos θ)
  simpa [Real.norm_eq_abs, abs_of_pos hpi] using hle

private lemma berryCovariance_self (E : ℝ) (x : Plane) : berryCovariance E x x = 1 := by
  simp [berryCovariance, besselZero_zero]

private lemma berryCovariance_symm (E : ℝ) (x y : Plane) :
    berryCovariance E x y = berryCovariance E y x := by
  simp [berryCovariance, dist_comm]

private lemma abs_berryCovariance_le_one (E : ℝ) (x y : Plane) :
    |berryCovariance E x y| ≤ 1 :=
  abs_besselZero_le_one _

private lemma berryCovariance_isometry (E : ℝ) (φ : Plane ≃ᵢ Plane) (x y : Plane) :
    berryCovariance E (φ x) (φ y) = berryCovariance E x y := by
  simp [berryCovariance, φ.dist_eq]

private lemma nodalLength_nonneg (u : Plane → ℝ) (t : Square) : 0 ≤ nodalLength u t :=
  ENNReal.toReal_nonneg

private lemma rectangle_mono {s t : Square} (h1 : (s.1 : ℝ) ≤ (t.1 : ℝ))
    (h2 : (s.2 : ℝ) ≤ (t.2 : ℝ)) : rectangle s ⊆ rectangle t := by
  intro x hx
  exact ⟨⟨hx.1.1, le_trans hx.1.2 h1⟩, ⟨hx.2.1, le_trans hx.2.2 h2⟩⟩

private lemma rectangle_zero_eq_singleton :
    rectangle ((0 : unitInterval), (0 : unitInterval)) = {(0 : Plane)} := by
  ext x
  simp only [rectangle, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    change x 0 ≤ 0 at h0u
    change x 1 ≤ 0 at h1u
    ext i
    fin_cases i
    · change x 0 = 0; linarith
    · change x 1 = 0; linarith
  · rintro rfl
    simp

private lemma nodalLength_zero (u : Plane → ℝ) :
    nodalLength u ((0 : unitInterval), (0 : unitInterval)) = 0 := by
  unfold nodalLength
  rw [rectangle_zero_eq_singleton]
  have hsub : ({(0 : Plane)} ∩ {x : Plane | u x = 0}) ⊆ {(0 : Plane)} :=
    Set.inter_subset_left
  have hzero : μH[1] ({(0 : Plane)} : Set Plane) = 0 := by
    have : NullSingletonClass (μH[1] : Measure Plane) :=
      Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0 : ℝ) < 1)
    exact measure_singleton (0 : Plane)
  rw [measure_mono_null hsub hzero, ENNReal.toReal_zero]

private lemma normalizedNodalLength_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ℝ) (B : Plane → Ω → ℝ) (ω : Ω) :
    normalizedNodalLength P E B ((0 : unitInterval), (0 : unitInterval)) ω = 0 := by
  simp [normalizedNodalLength, nodalLength_zero]

/-! ### Part 2: Canonical `Type`-Level Smooth-Field Space & Dyadic Measurability -/

private abbrev SmoothField : Type :=
  {u : Plane → ℝ // ∀ k : ℕ, ContDiff ℝ k u}

private def qEmbed (q : ℚ × ℚ) : Plane :=
  WithLp.toLp 2 ![(q.1 : ℝ), (q.2 : ℝ)]

private def dyadicCoord (y : ℝ) (n : ℕ) : ℚ :=
  (⌊(2 : ℝ) ^ n * y⌋ : ℚ) / (2 : ℚ) ^ n

private def dyadicApprox (x : Plane) (n : ℕ) : ℚ × ℚ :=
  (dyadicCoord (x 0) n, dyadicCoord (x 1) n)

private lemma tendsto_dyadicCoord (y : ℝ) :
    Tendsto (fun n : ℕ => (dyadicCoord y n : ℝ)) atTop (nhds y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcast : (dyadicCoord y n : ℝ) = (⌊(2 : ℝ) ^ n * y⌋ : ℝ) / (2 : ℝ) ^ n := by
    simp [dyadicCoord]
  rw [hcast]
  have hfl1 : (⌊(2 : ℝ) ^ n * y⌋ : ℝ) ≤ (2 : ℝ) ^ n * y := Int.floor_le _
  have hfl2 : (2 : ℝ) ^ n * y - 1 < (⌊(2 : ℝ) ^ n * y⌋ : ℝ) := Int.sub_one_lt_floor _
  have habs : |(⌊(2 : ℝ) ^ n * y⌋ : ℝ) / (2 : ℝ) ^ n - y| < (1 / 2 : ℝ) ^ n := by
    have hrew : (⌊(2 : ℝ) ^ n * y⌋ : ℝ) / (2 : ℝ) ^ n - y =
        ((⌊(2 : ℝ) ^ n * y⌋ : ℝ) - (2 : ℝ) ^ n * y) / (2 : ℝ) ^ n := by
      field_simp [h2pos.ne']
    rw [hrew, abs_div, abs_of_pos h2pos, one_div, inv_pow, div_eq_mul_inv]
    have hlt : |(⌊(2 : ℝ) ^ n * y⌋ : ℝ) - (2 : ℝ) ^ n * y| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    simpa only [one_mul] using mul_lt_mul_of_pos_right hlt (inv_pos.mpr h2pos)
  have hmono : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  exact lt_of_lt_of_le habs (le_trans hmono hN.le)

private lemma tendsto_qEmbed_dyadicApprox (x : Plane) :
    Tendsto (fun n : ℕ => qEmbed (dyadicApprox x n)) atTop (nhds x) := by
  have h0 := tendsto_dyadicCoord (x 0)
  have h1 := tendsto_dyadicCoord (x 1)
  have hpi : Tendsto (fun n : ℕ => ![(dyadicCoord (x 0) n : ℝ), (dyadicCoord (x 1) n : ℝ)])
      atTop (nhds ![x 0, x 1]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hcont : Continuous (WithLp.toLp (p := 2) : (Fin 2 → ℝ) → Plane) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous
  have hcomp := (hcont.tendsto ![x 0, x 1]).comp hpi
  have hxeq : WithLp.toLp 2 ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  have hfun : (fun n : ℕ => qEmbed (dyadicApprox x n)) =
      WithLp.toLp 2 ∘
        (fun n : ℕ => ![(dyadicCoord (x 0) n : ℝ), (dyadicCoord (x 1) n : ℝ)]) := rfl
  rw [hfun, ← hxeq]
  exact hcomp

local instance : MeasurableSpace SmoothField :=
  MeasurableSpace.comap (fun (u : SmoothField) (q : ℚ × ℚ) => u.1 (qEmbed q)) inferInstance

private lemma measurable_eval_qEmbed (q : ℚ × ℚ) :
    Measurable (fun u : SmoothField => u.1 (qEmbed q)) := by
  have hproj : Measurable (fun (u : SmoothField) (p : ℚ × ℚ) => u.1 (qEmbed p)) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply q).comp hproj

private lemma measurable_eval_plane (x : Plane) :
    Measurable (fun u : SmoothField => u.1 x) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n (u : SmoothField) => u.1 (qEmbed (dyadicApprox x n)))
    (fun n => measurable_eval_qEmbed (dyadicApprox x n)) ?_
  rw [tendsto_pi_nhds]
  intro u
  exact ((u.2 0).continuous.tendsto x).comp (tendsto_qEmbed_dyadicApprox x)

/-! ### Part 3: Measurable Pushforward of Any Berry Field `(Ω : Type u, P, B)` to `SmoothField` -/

private lemma exists_smooth_pushforward {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {E : ℝ} (_hE : 1 < E) (B : Plane → Ω → ℝ)
    (hgp : IsGaussianProcess B P)
    (hmean : ∀ x, (∫ ω, B x ω ∂P) = 0)
    (hcov : ∀ x y, covariance (B x) (B y) P = berryCovariance E x y)
    (hsmooth : ∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (fun x => B x ω)) :
    ∃ Ψ : Ω → SmoothField,
      Measurable Ψ ∧
      (∀ᵐ ω ∂P, ∀ x : Plane, (Ψ ω).1 x = B x ω) ∧
      IsProbabilityMeasure (P.map Ψ) ∧
      IsGaussianProcess (fun x (u : SmoothField) => u.1 x) (P.map Ψ) ∧
      (∀ x, (∫ u, u.1 x ∂(P.map Ψ)) = 0) ∧
      (∀ x y, covariance (fun u : SmoothField => u.1 x) (fun u : SmoothField => u.1 y) (P.map Ψ) =
        berryCovariance E x y) ∧
      (∀ᵐ u ∂(P.map Ψ), ∀ k : ℕ, ContDiff ℝ k u.1) := by
  classical
  have hmeas_q : ∀ q : ℚ × ℚ, AEMeasurable (B (qEmbed q)) P :=
    fun q => hgp.aemeasurable (qEmbed q)
  let B' : ℚ × ℚ → Ω → ℝ := fun q => (hmeas_q q).mk (B (qEmbed q))
  have hB'_meas : ∀ q : ℚ × ℚ, Measurable (B' q) := fun q => (hmeas_q q).measurable_mk
  have hB'_ae : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ, B (qEmbed q) ω = B' q ω :=
    ae_all_iff.mpr fun q => (hmeas_q q).ae_eq_mk
  have hgood_ae : ∀ᵐ ω ∂P,
      (∀ k : ℕ, ContDiff ℝ k (fun x => B x ω)) ∧
      (∀ q : ℚ × ℚ, B (qEmbed q) ω = B' q ω) :=
    hsmooth.and hB'_ae
  let bad : Set Ω := {ω | ¬ ((∀ k : ℕ, ContDiff ℝ k (fun x => B x ω)) ∧
    (∀ q : ℚ × ℚ, B (qEmbed q) ω = B' q ω))}
  have hbad_null : P bad = 0 := ae_iff.mp hgood_ae
  obtain ⟨N, hbadN, hNmeas, hNnull⟩ := exists_measurable_superset_of_null hbad_null
  let zeroField : SmoothField := ⟨0, fun _ => contDiff_const⟩
  let Ψ : Ω → SmoothField := fun ω =>
    if hω : ω ∈ N then zeroField
    else ⟨fun x => B x ω, (by
      have hnotbad : ω ∉ bad := fun hb => hω (hbadN hb)
      simp only [bad, Set.mem_ofPred_eq, not_not] at hnotbad
      exact hnotbad.1)⟩
  have hΨ_q : (fun ω (q : ℚ × ℚ) => (Ψ ω).1 (qEmbed q)) =
      fun ω q => if ω ∈ N then (0 : ℝ) else B' q ω := by
    funext ω q
    by_cases hω : ω ∈ N
    · simp [Ψ, zeroField, hω]
    · have hnotbad : ω ∉ bad := fun hb => hω (hbadN hb)
      simp only [bad, Set.mem_ofPred_eq, not_not] at hnotbad
      simp [Ψ, hω, hnotbad.2 q]
  have hΨ_meas : Measurable Ψ := by
    rw [measurable_iff_comap_le]
    have hcomp : Measurable (fun ω (q : ℚ × ℚ) => (Ψ ω).1 (qEmbed q)) := by
      rw [hΨ_q]
      refine measurable_pi_lambda _ fun q => ?_
      exact Measurable.ite hNmeas measurable_const (hB'_meas q)
    change MeasurableSpace.comap Ψ
      (MeasurableSpace.comap (fun (u : SmoothField) (q : ℚ × ℚ) => u.1 (qEmbed q))
        inferInstance) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact hcomp.comap_le
  have hΨ_ae : ∀ᵐ ω ∂P, ∀ x : Plane, (Ψ ω).1 x = B x ω := by
    have hN_ae : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa using hNnull)
    filter_upwards [hN_ae] with ω hω x
    simp [Ψ, hω]
  have hprob : IsProbabilityMeasure (P.map Ψ) :=
    Measure.isProbabilityMeasure_map hΨ_meas.aemeasurable
  have hgp_map : IsGaussianProcess (fun x (u : SmoothField) => u.1 x) (P.map Ψ) := by
    constructor
    intro I
    constructor
    have hrest_meas : Measurable (fun u : SmoothField => I.restrict (fun x => u.1 x)) :=
      measurable_pi_lambda _ fun i => measurable_eval_plane i.1
    rw [Measure.map_map hrest_meas hΨ_meas]
    have hcongr : (fun ω => I.restrict (fun x => (Ψ ω).1 x)) =ᵐ[P]
        (fun ω => I.restrict (B · ω)) := by
      filter_upwards [hΨ_ae] with ω hω
      ext i
      exact hω i.1
    change IsGaussian (Measure.map (fun ω => I.restrict (fun x => (Ψ ω).1 x)) P)
    rw [Measure.map_congr hcongr]
    exact (hgp.hasGaussianLaw I).isGaussian_map
  have hmean_map : ∀ x : Plane, (∫ u, u.1 x ∂(P.map Ψ)) = 0 := by
    intro x
    rw [integral_map hΨ_meas.aemeasurable (measurable_eval_plane x).aestronglyMeasurable]
    have hcongr : (fun ω => (Ψ ω).1 x) =ᵐ[P] B x := by
      filter_upwards [hΨ_ae] with ω hω
      exact hω x
    rw [integral_congr_ae hcongr, hmean x]
  have hcov_map : ∀ x y : Plane,
      covariance (fun u : SmoothField => u.1 x) (fun u : SmoothField => u.1 y) (P.map Ψ) =
        berryCovariance E x y := by
    intro x y
    unfold covariance
    rw [hmean_map x, hmean_map y]
    simp only [sub_zero]
    have hprod_meas : Measurable (fun u : SmoothField => u.1 x * u.1 y) :=
      (measurable_eval_plane x).mul (measurable_eval_plane y)
    rw [integral_map hΨ_meas.aemeasurable hprod_meas.aestronglyMeasurable]
    have hcongr : (fun ω => (Ψ ω).1 x * (Ψ ω).1 y) =ᵐ[P] (fun ω => B x ω * B y ω) := by
      filter_upwards [hΨ_ae] with ω hω
      rw [hω x, hω y]
    rw [integral_congr_ae hcongr]
    have hcov_xy := hcov x y
    unfold covariance at hcov_xy
    rw [hmean x, hmean y] at hcov_xy
    simpa only [sub_zero] using hcov_xy
  have hsm_map : ∀ᵐ u ∂(P.map Ψ), ∀ k : ℕ, ContDiff ℝ k u.1 :=
    Eventually.of_forall fun u => u.2
  exact ⟨Ψ, hΨ_meas, hΨ_ae, hprob, hgp_map, hmean_map, hcov_map, hsm_map⟩

private lemma integral_nodalLength_map_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {E : ℝ} (hE : 1 < E) (B : Plane → Ω → ℝ)
    (Ψ : Ω → SmoothField)
    (hΨ_meas : Measurable Ψ)
    (hΨ_ae : ∀ᵐ ω ∂P, ∀ x : Plane, (Ψ ω).1 x = B x ω)
    (X₀ : SmoothField → NodalPath)
    (hX₀_meas : AEMeasurable X₀ (P.map Ψ))
    (hX₀_ae : ∀ᵐ u ∂(P.map Ψ), ∀ t,
      X₀ u t = normalizedNodalLength (P.map Ψ) E (fun x (v : SmoothField) => v.1 x) t u) :
    ∀ t : Square,
      (∫ η, nodalLength (fun x => B x η) t ∂P) = ∫ u, nodalLength u.1 t ∂(P.map Ψ) := by
  intro t
  have hc_pos : 0 < Real.sqrt (512 * Real.pi / Real.log E) := by
    have hlog : 0 < Real.log E := Real.log_pos hE
    have hpi : 0 < Real.pi := Real.pi_pos
    exact Real.sqrt_pos.mpr (by positivity)
  have heval_cont : Continuous (fun f : NodalPath => f t) := continuous_eval_const t
  have hXt_meas : AEMeasurable (fun u : SmoothField => X₀ u t) (P.map Ψ) :=
    heval_cont.measurable.comp_aemeasurable hX₀_meas
  let meanU : ℝ := ∫ u, nodalLength u.1 t ∂(P.map Ψ)
  let cE : ℝ := Real.sqrt (512 * Real.pi / Real.log E)
  have hnodal_ae_eq : (fun u : SmoothField => nodalLength u.1 t) =ᵐ[P.map Ψ]
      (fun u : SmoothField => X₀ u t / cE + meanU) := by
    filter_upwards [hX₀_ae] with u hu
    have hut : X₀ u t = cE * (nodalLength u.1 t - meanU) := by
      simpa only [normalizedNodalLength, cE, meanU] using hu t
    change nodalLength u.1 t = X₀ u t / cE + meanU
    rw [hut, mul_div_cancel_left₀ _ hc_pos.ne', sub_add_cancel]
  have hnodal_aem : AEMeasurable (fun u : SmoothField => nodalLength u.1 t) (P.map Ψ) := by
    refine AEMeasurable.congr ?_ hnodal_ae_eq.symm
    exact (hXt_meas.div_const cE).add_const meanU
  have hmap_int : (∫ u, nodalLength u.1 t ∂(P.map Ψ)) = ∫ ω, nodalLength (Ψ ω).1 t ∂P :=
    integral_map hΨ_meas.aemeasurable hnodal_aem.aestronglyMeasurable
  rw [hmap_int]
  refine integral_congr_ae ?_
  filter_upwards [hΨ_ae] with ω hω
  have hfun : (fun x => B x ω) = (Ψ ω).1 := funext fun x => (hω x).symm
  rw [hfun]

theorem main : H1 → H2 → (
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ → Plane → Ω → ℝ),
    (∀ E > 1, IsGaussianProcess (B E) P ∧
    (∀ x, (∫ ω, B E x ω ∂P) = 0) ∧
    (∀ x y, covariance (B E x) (B E y) P = berryCovariance E x y) ∧
    (∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (fun x => B E x ω))) →
    ∃ X : ℝ → Ω → NodalPath,
    (∀ E > 1, AEMeasurable (X E) P ∧
    (∀ᵐ ω ∂P, ∀ t, X E ω t = normalizedNodalLength P E (B E) t ω)) ∧
    ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ K : Set NodalPath, IsCompact K ∧
    ∀ᶠ E in atTop, P {ω | X E ω ∉ K} ≤ ε) := by
  intro h1 h2 Ω _ P _ B hB
  have _hb0 := besselZero_zero
  have _hbneg := besselZero_neg
  have _hbabs := abs_besselZero_le_one
  have _hcov_self := berryCovariance_self
  have _hcov_symm := berryCovariance_symm
  have _hcov_abs := abs_berryCovariance_le_one
  have _hcov_iso := berryCovariance_isometry
  have _hnodal_nn := nodalLength_nonneg
  have _hrect_mono := fun {s t} h1' h2' => rectangle_mono (s := s) (t := t) h1' h2'
  have _hnodal0 := fun E ω => normalizedNodalLength_zero P E (B E) ω
  have hex_push : ∀ E : ℝ, 1 < E →
      ∃ Ψ : Ω → SmoothField,
        Measurable Ψ ∧
        (∀ᵐ ω ∂P, ∀ x : Plane, (Ψ ω).1 x = B E x ω) ∧
        IsProbabilityMeasure (P.map Ψ) ∧
        IsGaussianProcess (fun x (u : SmoothField) => u.1 x) (P.map Ψ) ∧
        (∀ x, (∫ u, u.1 x ∂(P.map Ψ)) = 0) ∧
        (∀ x y, covariance (fun u : SmoothField => u.1 x) (fun u : SmoothField => u.1 y)
            (P.map Ψ) = berryCovariance E x y) ∧
        (∀ᵐ u ∂(P.map Ψ), ∀ k : ℕ, ContDiff ℝ k u.1) := by
    intro E hE
    rcases hB E hE with ⟨hgp, hm, hc, hsm⟩
    exact exists_smooth_pushforward P hE (B E) hgp hm hc hsm
  let zeroField : SmoothField := ⟨0, fun _ => contDiff_const⟩
  let Ψ : ℝ → Ω → SmoothField := fun E =>
    if hE : 1 < E then Classical.choose (hex_push E hE) else fun _ => zeroField
  have hΨ_spec : ∀ E : ℝ, (hE : 1 < E) →
      Measurable (Ψ E) ∧
      (∀ᵐ ω ∂P, ∀ x : Plane, (Ψ E ω).1 x = B E x ω) ∧
      IsProbabilityMeasure (P.map (Ψ E)) ∧
      IsGaussianProcess (fun x (u : SmoothField) => u.1 x) (P.map (Ψ E)) ∧
      (∀ x, (∫ u, u.1 x ∂(P.map (Ψ E))) = 0) ∧
      (∀ x y, covariance (fun u : SmoothField => u.1 x) (fun u : SmoothField => u.1 y)
          (P.map (Ψ E)) = berryCovariance E x y) ∧
      (∀ᵐ u ∂(P.map (Ψ E)), ∀ k : ℕ, ContDiff ℝ k u.1) := by
    intro E hE
    simpa only [Ψ, dif_pos hE] using Classical.choose_spec (hex_push E hE)
  let μ : ℝ → Measure SmoothField := fun E => P.map (Ψ E)
  have hex_X₀ : ∀ E : ℝ, 1 < E →
      ∃ X₀ : SmoothField → NodalPath,
        AEMeasurable X₀ (μ E) ∧
        ∀ᵐ u ∂(μ E), ∀ t,
          X₀ u t = normalizedNodalLength (μ E) E (fun x (v : SmoothField) => v.1 x) t u := by
    intro E hE
    rcases hΨ_spec E hE with ⟨_, _, hprob, hgp, hm, hc, hsm⟩
    have : IsProbabilityMeasure (μ E) := hprob
    exact h1 SmoothField (μ E) E hE (fun x u => u.1 x) hgp hm hc hsm
  let X₀ : ℝ → SmoothField → NodalPath := fun E =>
    if hE : 1 < E then Classical.choose (hex_X₀ E hE) else fun _ => 0
  have hX₀_spec : ∀ E : ℝ, (hE : 1 < E) →
      AEMeasurable (X₀ E) (μ E) ∧
      ∀ᵐ u ∂(μ E), ∀ t,
        X₀ E u t = normalizedNodalLength (μ E) E (fun x (v : SmoothField) => v.1 x) t u := by
    intro E hE
    simpa only [X₀, dif_pos hE] using Classical.choose_spec (hex_X₀ E hE)
  let X₀mk : ℝ → SmoothField → NodalPath := fun E =>
    if hE : 1 < E then (hX₀_spec E hE).1.mk (X₀ E) else fun _ => 0
  let X : ℝ → Ω → NodalPath := fun E ω => X₀mk E (Ψ E ω)
  have hX_good : ∀ E > 1, AEMeasurable (X E) P ∧
      ∀ᵐ ω ∂P, ∀ t, X E ω t = normalizedNodalLength P E (B E) t ω := by
    intro E hE
    rcases hΨ_spec E hE with ⟨hΨm, hΨae, _, _, _, _, _⟩
    rcases hX₀_spec E hE with ⟨hX₀m, hX₀ae⟩
    have hX₀mk_eq : X₀mk E = hX₀m.mk (X₀ E) := dif_pos hE
    have hX_meas : Measurable (X E) := by
      change Measurable (fun ω => X₀mk E (Ψ E ω))
      rw [hX₀mk_eq]
      exact hX₀m.measurable_mk.comp hΨm
    refine ⟨hX_meas.aemeasurable, ?_⟩
    have hint_eq := integral_nodalLength_map_eq P hE (B E) (Ψ E) hΨm hΨae (X₀ E) hX₀m hX₀ae
    have hmk_ae : ∀ᵐ u ∂(μ E), X₀mk E u = X₀ E u := by
      rw [hX₀mk_eq]
      exact hX₀m.ae_eq_mk.symm
    have hU_ae : ∀ᵐ u ∂(μ E), ∀ t,
        X₀mk E u t = normalizedNodalLength (μ E) E (fun x (v : SmoothField) => v.1 x) t u := by
      filter_upwards [hmk_ae, hX₀ae] with u h1' h2' t
      rw [h1', h2' t]
    have hpull_ae : ∀ᵐ ω ∂P, ∀ t,
        X E ω t = normalizedNodalLength (μ E) E (fun x (v : SmoothField) => v.1 x) t (Ψ E ω) := by
      -- Pull back the a.e. equality using the measurable null set of exceptions.
      let S : Set SmoothField := {u | ¬ ∀ t,
        X₀mk E u t = normalizedNodalLength (μ E) E (fun x (v : SmoothField) => v.1 x) t u}
      have hSnull : μ E S = 0 := ae_iff.mp hU_ae
      obtain ⟨M, hSM, hMmeas, hMnull⟩ := exists_measurable_superset_of_null hSnull
      have hpre_null : P (Ψ E ⁻¹' M) = 0 := by
        rw [← Measure.map_apply hΨm hMmeas]
        exact hMnull
      have hpre_ae : ∀ᵐ ω ∂P, Ψ E ω ∉ M := by
        rw [ae_iff]
        simp only [not_not]
        exact hpre_null
      filter_upwards [hpre_ae] with ω hω
      have hnotS : Ψ E ω ∉ S := fun hs => hω (hSM hs)
      simpa only [S, Set.mem_ofPred_eq, not_not, X] using hnotS
    filter_upwards [hpull_ae, hΨae] with ω hpull hω t
    rw [hpull t]
    simp only [normalizedNodalLength]
    have hfun : (fun x => B E x ω) = (Ψ E ω).1 := funext fun x => (hω x).symm
    dsimp only [μ]
    rw [hfun, hint_eq t]
  refine ⟨X, hX_good, ?_⟩
  have htight := h2 SmoothField μ (fun _ x u => u.1 x) X₀
    (fun E hE => by
      rcases hΨ_spec E hE with ⟨_, _, hprob, hgp, hm, hc, hsm⟩
      exact ⟨hprob, hgp, hm, hc, hsm⟩)
    (fun E hE => hX₀_spec E hE)
  intro ε hε
  obtain ⟨K, hKcomp, hKev⟩ := htight ε hε
  refine ⟨K, hKcomp, ?_⟩
  filter_upwards [hKev, eventually_gt_atTop (1 : ℝ)] with E hE_le hE
  rcases hΨ_spec E hE with ⟨hΨm, _, _, _, _, _, _⟩
  rcases hX₀_spec E hE with ⟨hX₀m, _⟩
  have hKmeas : MeasurableSet K := hKcomp.isClosed.measurableSet
  have hX₀mk_eq : X₀mk E = hX₀m.mk (X₀ E) := dif_pos hE
  have hset_meas : MeasurableSet {u : SmoothField | X₀mk E u ∉ K} := by
    rw [hX₀mk_eq]
    exact hKmeas.compl.preimage hX₀m.measurable_mk
  have hP_eq : P {ω | X E ω ∉ K} = μ E {u : SmoothField | X₀mk E u ∉ K} := by
    change P (Ψ E ⁻¹' {u : SmoothField | X₀mk E u ∉ K}) = _
    exact (Measure.map_apply hΨm hset_meas).symm
  have hmk_ae : ∀ᵐ u ∂(μ E), X₀mk E u = X₀ E u := by
    rw [hX₀mk_eq]
    exact hX₀m.ae_eq_mk.symm
  have hμ_le : μ E {u : SmoothField | X₀mk E u ∉ K} ≤ μ E {u : SmoothField | X₀ E u ∉ K} := by
    refine measure_mono_ae ?_
    filter_upwards [hmk_ae] with u hu hnot
    change X₀ E u ∉ K
    rwa [← hu]
  rw [hP_eq]
  exact le_trans hμ_le hE_le

end

end

end OMA.R_arxiv_2512_17524_R1
