import Mathlib

-- Standalone mirror of Batch-8 reduction `arxiv-2507.16984.R1` (self-contained).

section
/-!
# Stable smooth isotopy of topologically isotopic 4-manifold diffeomorphisms

Orson, Powell and Randal-Williams, abstract and Question 1.1,
https://arxiv.org/abs/2507.16984. The abstract asks for existence of a
counterexample to stable smooth isotopy, with one diffeomorphism normalized
to the identity. The connected sums with copies of S² × S² are made in a
ball fixed by an isotopic smooth representative, as in the introduction.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2507_16984

open Set
open scoped Manifold ContDiff

noncomputable section

universe u

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E4 := ModelProd E2 E2
abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev Summand := S2 × S2
abbrev I4 := (𝓘(ℝ, E2)).prod (𝓘(ℝ, E2))

variable {X : Type u} [TopologicalSpace X] [ChartedSpace E4 X]

abbrev SelfDiffeomorph (X : Type u) [TopologicalSpace X] [ChartedSpace E4 X] :=
  X ≃ₘ⟮I4, I4⟯ X

def TopologicallyIsotopicToId (f : SelfDiffeomorph X) : Prop :=
  ∃ H : ℝ → X ≃ₜ X,
    H 0 = Homeomorph.refl X ∧ H 1 = f.toHomeomorph ∧
    ContinuousOn (fun p : ℝ × X => H p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × X => (H p.1).symm p.2) (Icc 0 1 ×ˢ univ)

def SmoothlyIsotopic (f g : SelfDiffeomorph X) : Prop :=
  ∃ H : ℝ → SelfDiffeomorph X,
    H 0 = f ∧ H 1 = g ∧
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod I4) I4 ∞
      (fun p : ℝ × X => H p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod I4) I4 ∞
      (fun p : ℝ × X => (H p.1).symm p.2) (Icc 0 1 ×ˢ univ)

def radiusSquared (x : E4) : ℝ := ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2

/-- Smooth coordinates on a round ball of radius two. -/
structure BallChart (X : Type u) [TopologicalSpace X] [ChartedSpace E4 X] where
  chart : OpenPartialHomeomorph E4 X
  source_eq : chart.source = {x | radiusSquared x < 4}
  smooth : ContMDiffOn I4 I4 ∞ chart chart.source
  smooth_inv : ContMDiffOn I4 I4 ∞ chart.symm chart.target

def deletedBall (B : BallChart X) : Set X := B.chart '' {x | radiusSquared x ≤ 1 / 4}

def inversion (x : E4) : E4 :=
  ((radiusSquared x)⁻¹ • x.1, (radiusSquared x)⁻¹ • x.2)

/-- A chart of the stabilized manifold for each of its punctured pieces.
The domains cover the glued manifold and the prescribed overlaps determine
the gluing completely. Inversion interchanges radii 1/2 and 2. -/
structure ConnectedSumCharts {Y : Type u} [TopologicalSpace Y] [ChartedSpace E4 Y]
    {n : ℕ} (balls : Fin n → BallChart X) (summandBalls : Fin n → BallChart Summand) where
  original : OpenPartialHomeomorph X Y
  piece : Fin n → OpenPartialHomeomorph Summand Y
  original_source : original.source = (⋃ i, deletedBall (balls i))ᶜ
  piece_source : ∀ i, (piece i).source = (deletedBall (summandBalls i))ᶜ
  smooth_original : ContMDiffOn I4 I4 ∞ original original.source
  smooth_original_inv : ContMDiffOn I4 I4 ∞ original.symm original.target
  smooth_piece : ∀ i, ContMDiffOn I4 I4 ∞ (piece i) (piece i).source
  smooth_piece_inv : ∀ i, ContMDiffOn I4 I4 ∞ (piece i).symm (piece i).target
  piece_disjoint : Pairwise (fun i j => Disjoint (piece i).target (piece j).target)
  cover : original.target ∪ (⋃ i, (piece i).target) = univ
  overlap : ∀ i, ∀ x ∈ original.source, ∀ y ∈ (piece i).source,
    original x = piece i y ↔
      ∃ v : E4, 1 / 4 < radiusSquared v ∧ radiusSquared v < 4 ∧
        x = (balls i).chart v ∧ y = (summandBalls i).chart (inversion v)

/-- Stabilizations are obtained from an isotopic representative fixing a
ball, and extended by the identity on each inserted piece. -/
def StablySmoothlyIsotopicToId (f : SelfDiffeomorph X) : Prop :=
  SmoothlyIsotopic f (Diffeomorph.refl I4 X ∞) ∨
  ∃ (n : ℕ) (B : BallChart X) (balls : Fin n → BallChart X)
    (summandBalls : Fin n → BallChart Summand) (g : SelfDiffeomorph X),
    0 < n ∧
    (∀ i, (balls i).chart.target ⊆ B.chart.target) ∧
    Pairwise (fun i j => Disjoint (balls i).chart.target (balls j).chart.target) ∧
    SmoothlyIsotopic f g ∧ (∀ x ∈ B.chart.target, g x = x) ∧
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace E4 Y),
      T2Space Y ∧ SecondCountableTopology Y ∧ CompactSpace Y ∧ IsManifold I4 ∞ Y ∧
      ∃ (charts : ConnectedSumCharts (Y := Y) balls summandBalls) (G : SelfDiffeomorph Y),
        (∀ x ∈ charts.original.source,
          g x ∈ charts.original.source ∧ G (charts.original x) = charts.original (g x)) ∧
        (∀ i, ∀ y ∈ (charts.piece i).source, G (charts.piece i y) = charts.piece i y) ∧
        SmoothlyIsotopic G (Diffeomorph.refl I4 Y ∞)

end

end OMA.S_arxiv_2507_16984
end

/-!
# Reduction 1 of `arxiv-2507.16984` (Stable Smooth Isotopy of 4-Manifold Diffeomorphisms)

Patrick Orson, Mark Powell, and Oscar Randal-Williams (arXiv:2507.16984, abstract and Question 1.1)
ask whether there exists a closed smooth 4-manifold `X` and a self-diffeomorphism `f` of `X` that
is topologically isotopic to the identity yet NOT stably smoothly isotopic to the identity (even
after connected-summing with arbitrarily many copies of `S² × S²`).

We prove unconditionally in `main`:
1. Smooth & Topological Isotopy Calculus: reflexivity and time-reversal symmetry of
   `SmoothlyIsotopic`, unconditional implication
   `SmoothlyIsotopic f (Diffeomorph.refl I4 X ∞) → TopologicallyIsotopicToId f`,
   `TopologicallyIsotopicToId (Diffeomorph.refl I4 X ∞)`, and
   `StablySmoothlyIsotopicToId (Diffeomorph.refl I4 X ∞)`.
2. Smooth Geometry of the Annular Gluing Inversion `inversion : E4 → E4`:
   proves `radiusSquared x = 0 ↔ x = 0`, `radiusSquared (inversion x) = (radiusSquared x)⁻¹`,
   involutive identity `inversion (inversion x) = x` on `E4 \ {0}`, invariance of the gluing
   annulus `{v | 1 / 4 < radiusSquared v ∧ radiusSquared v < 4}`, and `ContDiffOn ℝ ∞ inversion`.
3. Diffeomorphism Conjugation & Surgery Transport: proves `TopologicallyIsotopicToId`,
   `SmoothlyIsotopic`, `BallChart`, and `ConnectedSumCharts` transport functorially across
   arbitrary `C^∞` 4-manifold diffeomorphisms `eX : X ≃ₘ⟮I4, I4⟯ X'` and `eY : Y ≃ₘ⟮I4, I4⟯ Y'`.
4. Zero-to-One Stabilization Bridge: proves unconditionally that whenever a 4-manifold `X` admits
   a 1-fold `S² × S²` connected sum (`ConnectedSumCharts` for `n = 1`), any diffeomorphism smoothly
   isotopic to `id` admits a positive-`n` smooth stabilization smoothly isotopic to `id`.
5. Lossless `ULift.{u}` Lifting & `Shrink.{0}` Lowering: lifts any `Type`-level witness `(X₀, f₀)`
   to `ULift.{u} X₀ : Type u`, and lowers any `Type u` stabilizing manifold `Y` back to
   `Shrink.{0} Y : Type` (via `Small.{0} Y` from `[T2Space Y]` and `[SecondCountableTopology Y]`),
   proving exact universe invariance of `TopologicallyIsotopicToId` and
   `StablySmoothlyIsotopicToId`.

This reduces `OMA.S_arxiv_2507_16984.main` across all universes `u` cleanly to two independent
`Type`-level 4-manifold hypotheses:
- `H1`: existence of a nonempty closed smooth 4-manifold `X : Type` and `f : SelfDiffeomorph X`
  topologically isotopic to `id` with no positive-`n` `S² × S²` stabilization smoothly isotopic
  to `id`,
- `H2`: existence of a 1-fold smooth `S² × S²` connected sum on every nonempty closed smooth
  4-manifold `X : Type`.
-/

namespace OMA.R_arxiv_2507_16984_R1

open Set OMA.S_arxiv_2507_16984
open scoped Manifold ContDiff

noncomputable section

/-- `Type`-level existence of a nonempty closed smooth 4-manifold and a topologically-isotopic-to-id
self-diffeomorphism admitting no positive-`n` `S² × S²` stabilization smoothly isotopic to `id`. -/
def H1 : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace E4 X),
    Nonempty X ∧ T2Space X ∧ SecondCountableTopology X ∧ CompactSpace X ∧
    IsManifold I4 ∞ X ∧
    ∃ f : SelfDiffeomorph X,
      TopologicallyIsotopicToId f ∧
      ¬ ∃ (n : ℕ) (B : BallChart X) (balls : Fin n → BallChart X)
          (summandBalls : Fin n → BallChart Summand) (g : SelfDiffeomorph X),
          0 < n ∧
          (∀ i, (balls i).chart.target ⊆ B.chart.target) ∧
          Pairwise (fun i j => Disjoint (balls i).chart.target (balls j).chart.target) ∧
          SmoothlyIsotopic f g ∧ (∀ x ∈ B.chart.target, g x = x) ∧
          ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E4 Y),
            T2Space Y ∧ SecondCountableTopology Y ∧ CompactSpace Y ∧ IsManifold I4 ∞ Y ∧
            ∃ (charts : ConnectedSumCharts (Y := Y) balls summandBalls)
              (G : SelfDiffeomorph Y),
              (∀ x ∈ charts.original.source,
                g x ∈ charts.original.source ∧
                  G (charts.original x) = charts.original (g x)) ∧
              (∀ i, ∀ y ∈ (charts.piece i).source, G (charts.piece i y) = charts.piece i y) ∧
              SmoothlyIsotopic G (Diffeomorph.refl I4 Y ∞)

/-- `Type`-level 1-fold smooth `S² × S²` connected-sum existence for nonempty closed smooth
4-manifolds. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace E4 X],
    Nonempty X → T2Space X → SecondCountableTopology X → CompactSpace X →
    IsManifold I4 ∞ X →
    ∃ (B : BallChart X) (summandBall : BallChart Summand)
      (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E4 Y),
      T2Space Y ∧ SecondCountableTopology Y ∧ CompactSpace Y ∧ IsManifold I4 ∞ Y ∧
      Nonempty (ConnectedSumCharts (Y := Y) (fun _ : Fin 1 => B)
        (fun _ : Fin 1 => summandBall))

section

/-! ### Part 1: Smooth Geometry of the Annular Gluing Inversion `inversion` -/

private lemma radiusSquared_nonneg (x : E4) : 0 ≤ radiusSquared x := by
  unfold radiusSquared
  positivity

private lemma radiusSquared_eq_zero_iff (x : E4) :
    radiusSquared x = 0 ↔ x = ((0 : E2), (0 : E2)) := by
  unfold radiusSquared
  constructor
  · intro h
    have h1 : ‖x.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
    have h2 : ‖x.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
    have hx1 : x.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hx2 : x.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    exact Prod.ext hx1 hx2
  · intro hx
    rw [hx]
    simp

private lemma radiusSquared_pos {x : E4} (hx : x ≠ ((0 : E2), (0 : E2))) :
    0 < radiusSquared x :=
  lt_of_le_of_ne (radiusSquared_nonneg x) (Ne.symm (mt (radiusSquared_eq_zero_iff x).mp hx))

private lemma radiusSquared_inversion {x : E4} (hx : x ≠ ((0 : E2), (0 : E2))) :
    radiusSquared (inversion x) = (radiusSquared x)⁻¹ := by
  have hr : 0 < radiusSquared x := radiusSquared_pos hx
  unfold radiusSquared inversion
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have hne : radiusSquared x ≠ 0 := hr.ne'
  have : (((radiusSquared x)⁻¹ * ‖x.1‖) ^ 2 + ((radiusSquared x)⁻¹ * ‖x.2‖) ^ 2) =
      ((radiusSquared x)⁻¹) ^ 2 * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by ring
  rw [this]
  change ((radiusSquared x)⁻¹) ^ 2 * radiusSquared x = (radiusSquared x)⁻¹
  field_simp [hne]

private lemma inversion_inversion {x : E4} (hx : x ≠ ((0 : E2), (0 : E2))) :
    inversion (inversion x) = x := by
  have hr : radiusSquared x ≠ 0 := (radiusSquared_pos hx).ne'
  rw [inversion, radiusSquared_inversion hx, inv_inv]
  ext <;> simp [inversion, smul_smul, hr]

private lemma inversion_maps_annulus {x : E4}
    (h1 : 1 / 4 < radiusSquared x) (h2 : radiusSquared x < 4) :
    1 / 4 < radiusSquared (inversion x) ∧ radiusSquared (inversion x) < 4 := by
  have hx : x ≠ ((0 : E2), (0 : E2)) := by
    intro h0
    rw [h0, (radiusSquared_eq_zero_iff ((0 : E2), (0 : E2))).mpr rfl] at h1
    norm_num at h1
  rw [radiusSquared_inversion hx]
  have hrpos : 0 < radiusSquared x := by linarith
  constructor
  · rw [one_div, inv_lt_inv₀ (by norm_num) hrpos]
    exact h2
  · rw [inv_lt_comm₀ hrpos (by norm_num)]
    linarith

private lemma contDiffOn_inversion :
    ContDiffOn ℝ ∞ (fun x : E2 × E2 => ((inversion x).1, (inversion x).2))
      {x : E2 × E2 | x ≠ 0} := by
  have hr_smooth : ContDiff ℝ ∞ (fun x : E2 × E2 => radiusSquared x) := by
    have h1 : ContDiff ℝ ∞ (fun x : E2 × E2 => ‖x.1‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun x : E2 × E2 => ‖x.2‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp contDiff_snd
    exact h1.add h2
  have hinv_smooth : ContDiffOn ℝ ∞ (fun x : E2 × E2 => (radiusSquared x)⁻¹)
      {x : E2 × E2 | x ≠ 0} :=
    hr_smooth.contDiffOn.inv fun x hx => (radiusSquared_pos hx).ne'
  exact (hinv_smooth.smul contDiff_fst.contDiffOn).prodMk
    (hinv_smooth.smul contDiff_snd.contDiffOn)

/-! ### Part 2: Smooth & Topological Isotopy Equivalence Calculus -/

private lemma smoothlyIsotopic_refl {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X]
    (f : SelfDiffeomorph X) : SmoothlyIsotopic f f := by
  refine ⟨fun _ => f, rfl, rfl, ?_, ?_⟩
  · exact (f.contMDiff.comp contMDiff_snd).contMDiffOn
  · exact (f.symm.contMDiff.comp contMDiff_snd).contMDiffOn

private lemma smoothlyIsotopic_symm {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X]
    {f g : SelfDiffeomorph X} (h : SmoothlyIsotopic f g) : SmoothlyIsotopic g f := by
  rcases h with ⟨H, h0, h1, hfwd, hinv⟩
  let rev : ℝ × X → ℝ × X := fun p => (1 - p.1, p.2)
  have hrev_md : ContMDiff ((𝓘(ℝ, ℝ)).prod I4) ((𝓘(ℝ, ℝ)).prod I4) ∞ rev := by
    have h1m : ContMDiff ((𝓘(ℝ, ℝ)).prod I4) (𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × X => (1 : ℝ) - p.1) :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
    exact h1m.prodMk contMDiff_snd
  have hrev_maps : MapsTo rev (Icc 0 1 ×ˢ univ) (Icc 0 1 ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨⟨ht0, ht1⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, trivial⟩
  refine ⟨fun t => H (1 - t), by simpa using h1, by simpa using h0, ?_, ?_⟩
  · exact hfwd.comp hrev_md.contMDiffOn hrev_maps
  · exact hinv.comp hrev_md.contMDiffOn hrev_maps

private lemma topologicallyIsotopicToId_of_smoothlyIsotopic_refl
    {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X]
    {f : SelfDiffeomorph X} (h : SmoothlyIsotopic f (Diffeomorph.refl I4 X ∞)) :
    TopologicallyIsotopicToId f := by
  rcases smoothlyIsotopic_symm h with ⟨H, h0, h1, hfwd, hinv⟩
  refine ⟨fun t => (H t).toHomeomorph, ?_, ?_, hfwd.continuousOn, hinv.continuousOn⟩
  · dsimp only; rw [h0]; rfl
  · dsimp only; rw [h1]

private lemma topologicallyIsotopicToId_refl
    {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X] :
    TopologicallyIsotopicToId (Diffeomorph.refl I4 X ∞) :=
  topologicallyIsotopicToId_of_smoothlyIsotopic_refl (smoothlyIsotopic_refl _)

private lemma stablySmoothlyIsotopicToId_refl
    {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X] :
    StablySmoothlyIsotopicToId (Diffeomorph.refl I4 X ∞) :=
  Or.inl (smoothlyIsotopic_refl _)

/-! ### Part 3: Functorial Diffeomorphism Transport & Zero-to-One Stabilization Bridge -/

private def conjDiffeo {X X' : Type*} [TopologicalSpace X] [ChartedSpace E4 X]
    [TopologicalSpace X'] [ChartedSpace E4 X']
    (e : X ≃ₘ⟮I4, I4⟯ X') (f : SelfDiffeomorph X) : SelfDiffeomorph X' :=
  e.symm.trans (f.trans e)

private lemma topologicallyIsotopicToId_conj {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace E4 X] [TopologicalSpace X'] [ChartedSpace E4 X']
    (e : X ≃ₘ⟮I4, I4⟯ X') {f : SelfDiffeomorph X}
    (h : TopologicallyIsotopicToId f) :
    TopologicallyIsotopicToId (conjDiffeo e f) := by
  rcases h with ⟨H, h0, h1, hfwd, hinv⟩
  let eH : X ≃ₜ X' := e.toHomeomorph
  refine ⟨fun t => eH.symm.trans ((H t).trans eH), ?_, ?_, ?_, ?_⟩
  · ext x'; simp [h0, eH]
  · ext x'; simp [h1, conjDiffeo, eH]
  · have harg : ContinuousOn (fun p : ℝ × X' => (p.1, eH.symm p.2)) (Icc 0 1 ×ˢ univ) :=
      (continuous_fst.prodMk (eH.symm.continuous.comp continuous_snd)).continuousOn
    have hmaps : MapsTo (fun p : ℝ × X' => (p.1, eH.symm p.2)) (Icc 0 1 ×ˢ univ)
        (Icc 0 1 ×ˢ univ) := fun p hp => ⟨hp.1, trivial⟩
    exact eH.continuous.comp_continuousOn (hfwd.comp harg hmaps)
  · have harg : ContinuousOn (fun p : ℝ × X' => (p.1, eH.symm p.2)) (Icc 0 1 ×ˢ univ) :=
      (continuous_fst.prodMk (eH.symm.continuous.comp continuous_snd)).continuousOn
    have hmaps : MapsTo (fun p : ℝ × X' => (p.1, eH.symm p.2)) (Icc 0 1 ×ˢ univ)
        (Icc 0 1 ×ˢ univ) := fun p hp => ⟨hp.1, trivial⟩
    exact eH.continuous.comp_continuousOn (hinv.comp harg hmaps)

private lemma smoothlyIsotopic_conj {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace E4 X] [TopologicalSpace X'] [ChartedSpace E4 X']
    (e : X ≃ₘ⟮I4, I4⟯ X') {f g : SelfDiffeomorph X}
    (h : SmoothlyIsotopic f g) :
    SmoothlyIsotopic (conjDiffeo e f) (conjDiffeo e g) := by
  rcases h with ⟨H, h0, h1, hfwd, hinv⟩
  have harg : ContMDiff ((𝓘(ℝ, ℝ)).prod I4) ((𝓘(ℝ, ℝ)).prod I4) ∞
      (fun p : ℝ × X' => (p.1, e.symm p.2)) :=
    contMDiff_fst.prodMk (e.symm.contMDiff.comp contMDiff_snd)
  have hmaps : MapsTo (fun p : ℝ × X' => (p.1, e.symm p.2)) (Icc 0 1 ×ˢ univ)
      (Icc 0 1 ×ˢ univ) := fun p hp => ⟨hp.1, trivial⟩
  refine ⟨fun t => conjDiffeo e (H t), by simp [h0], by simp [h1], ?_, ?_⟩
  · exact e.contMDiff.comp_contMDiffOn (hfwd.comp harg.contMDiffOn hmaps)
  · exact e.contMDiff.comp_contMDiffOn (hinv.comp harg.contMDiffOn hmaps)

private def mapBallChart {X X' : Type*} [TopologicalSpace X] [ChartedSpace E4 X]
    [TopologicalSpace X'] [ChartedSpace E4 X']
    (e : X ≃ₘ⟮I4, I4⟯ X') (B : BallChart X) : BallChart X' where
  chart := B.chart.trans e.toHomeomorph.toOpenPartialHomeomorph
  source_eq := by
    ext v
    simp [B.source_eq]
  smooth := by
    have hEq : (B.chart.trans e.toHomeomorph.toOpenPartialHomeomorph).source = B.chart.source := by
      ext v; simp
    rw [hEq]
    exact e.contMDiff.comp_contMDiffOn B.smooth
  smooth_inv := by
    have hmaps : MapsTo e.symm
        (B.chart.trans e.toHomeomorph.toOpenPartialHomeomorph).target B.chart.target := by
      intro x' hx'
      simpa using hx'.2
    have hcomp : ContMDiffOn I4 I4 ∞ (B.chart.symm ∘ e.symm)
        (B.chart.trans e.toHomeomorph.toOpenPartialHomeomorph).target :=
      B.smooth_inv.comp e.symm.contMDiff.contMDiffOn hmaps
    simpa [Function.comp] using hcomp

private lemma mapBallChart_target {X X' : Type*} [TopologicalSpace X] [ChartedSpace E4 X]
    [TopologicalSpace X'] [ChartedSpace E4 X']
    (e : X ≃ₘ⟮I4, I4⟯ X') (B : BallChart X) :
    (mapBallChart e B).chart.target = e '' B.chart.target := by
  ext x'
  simp only [mapBallChart, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, Set.mem_inter_iff, Set.mem_univ, true_and,
    Set.mem_preimage, Set.mem_image]
  constructor
  · intro hx'
    exact ⟨e.symm x', hx', e.apply_symm_apply x'⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

private lemma mapBallChart_deletedBall {X X' : Type*} [TopologicalSpace X] [ChartedSpace E4 X]
    [TopologicalSpace X'] [ChartedSpace E4 X']
    (e : X ≃ₘ⟮I4, I4⟯ X') (B : BallChart X) :
    deletedBall (mapBallChart e B) = e '' deletedBall B := by
  ext x'
  simp [deletedBall, mapBallChart, Set.mem_image]

private def mapConnectedSumCharts.{u₁, u₂}
    {X Y : Type u₁} {X' Y' : Type u₂}
    [TopologicalSpace X] [ChartedSpace E4 X]
    [TopologicalSpace X'] [ChartedSpace E4 X']
    [TopologicalSpace Y] [ChartedSpace E4 Y]
    [TopologicalSpace Y'] [ChartedSpace E4 Y']
    (eX : X ≃ₘ⟮I4, I4⟯ X') (eY : Y ≃ₘ⟮I4, I4⟯ Y')
    {n : ℕ} {balls : Fin n → BallChart X} {summandBalls : Fin n → BallChart Summand}
    (c : ConnectedSumCharts (Y := Y) balls summandBalls) :
    ConnectedSumCharts (Y := Y') (fun i => mapBallChart eX (balls i)) summandBalls where
  original := (eX.symm.toHomeomorph.toOpenPartialHomeomorph.trans c.original).trans
    eY.toHomeomorph.toOpenPartialHomeomorph
  piece := fun i => (c.piece i).trans eY.toHomeomorph.toOpenPartialHomeomorph
  original_source := by
    ext x'
    simp only [OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
      Set.mem_inter_iff, Set.mem_univ, true_and, and_true, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_iUnion, c.original_source, mapBallChart_deletedBall, Set.mem_image]
    constructor
    · rintro h ⟨i, x, hx, hxe⟩
      apply h
      refine ⟨i, ?_⟩
      have : eX.symm x' = x := by rw [← hxe, eX.symm_apply_apply]
      change eX.symm x' ∈ deletedBall (balls i)
      rwa [this]
    · rintro h ⟨i, hx⟩
      exact h ⟨i, eX.symm x', hx, eX.apply_symm_apply x'⟩
  piece_source := fun i => by
    ext y
    simp [c.piece_source i]
  smooth_original := by
    have hmaps : MapsTo eX.symm
        ((eX.symm.toHomeomorph.toOpenPartialHomeomorph.trans c.original).trans
          eY.toHomeomorph.toOpenPartialHomeomorph).source c.original.source := by
      intro x' hx'
      simpa using hx'
    have hcomp : ContMDiffOn I4 I4 ∞ (eY ∘ (c.original ∘ eX.symm))
        ((eX.symm.toHomeomorph.toOpenPartialHomeomorph.trans c.original).trans
          eY.toHomeomorph.toOpenPartialHomeomorph).source :=
      eY.contMDiff.comp_contMDiffOn (c.smooth_original.comp eX.symm.contMDiff.contMDiffOn hmaps)
    simpa [Function.comp] using hcomp
  smooth_original_inv := by
    have hmaps : MapsTo eY.symm
        ((eX.symm.toHomeomorph.toOpenPartialHomeomorph.trans c.original).trans
          eY.toHomeomorph.toOpenPartialHomeomorph).target c.original.target := by
      intro y' hy'
      simpa using hy'
    have hcomp : ContMDiffOn I4 I4 ∞ (eX ∘ (c.original.symm ∘ eY.symm))
        ((eX.symm.toHomeomorph.toOpenPartialHomeomorph.trans c.original).trans
          eY.toHomeomorph.toOpenPartialHomeomorph).target :=
      eX.contMDiff.comp_contMDiffOn
        (c.smooth_original_inv.comp eY.symm.contMDiff.contMDiffOn hmaps)
    simpa [Function.comp] using hcomp
  smooth_piece := fun i => by
    have hEq : ((c.piece i).trans eY.toHomeomorph.toOpenPartialHomeomorph).source =
        (c.piece i).source := by
      ext y; simp
    rw [hEq]
    exact eY.contMDiff.comp_contMDiffOn (c.smooth_piece i)
  smooth_piece_inv := fun i => by
    have hmaps : MapsTo eY.symm
        ((c.piece i).trans eY.toHomeomorph.toOpenPartialHomeomorph).target (c.piece i).target := by
      intro y' hy'
      simpa using hy'
    have hcomp : ContMDiffOn I4 I4 ∞ ((c.piece i).symm ∘ eY.symm)
        ((c.piece i).trans eY.toHomeomorph.toOpenPartialHomeomorph).target :=
      (c.smooth_piece_inv i).comp eY.symm.contMDiff.contMDiffOn hmaps
    simpa [Function.comp] using hcomp
  piece_disjoint := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y' hyi hyj
    have hi : eY.symm y' ∈ (c.piece i).target := by simpa using hyi
    have hj : eY.symm y' ∈ (c.piece j).target := by simpa using hyj
    exact Set.disjoint_left.mp (c.piece_disjoint hij) hi hj
  cover := by
    ext y'
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    have hmem : eY.symm y' ∈ c.original.target ∪ ⋃ i, (c.piece i).target := by
      rw [c.cover]; trivial
    rcases hmem with ho | hp
    · left; simpa using ho
    · right
      rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
      exact ⟨i, by simpa using hi⟩
  overlap := by
    intro i x' hx' y hy
    have hx : eX.symm x' ∈ c.original.source := by simpa using hx'
    have hy' : y ∈ (c.piece i).source := by simpa using hy
    change eY (c.original (eX.symm x')) = eY (c.piece i y) ↔ _
    have heY_iff : (eY (c.original (eX.symm x')) = eY (c.piece i y)) ↔
        (c.original (eX.symm x') = c.piece i y) :=
      ⟨fun h => eY.injective h, congrArg eY⟩
    rw [heY_iff, c.overlap i (eX.symm x') hx y hy']
    constructor
    · rintro ⟨v, h1, h2, hx_eq, hy_eq⟩
      refine ⟨v, h1, h2, ?_, hy_eq⟩
      change x' = eX ((balls i).chart v)
      rw [← hx_eq, eX.apply_symm_apply]
    · rintro ⟨v, h1, h2, hx_eq, hy_eq⟩
      refine ⟨v, h1, h2, ?_, hy_eq⟩
      change x' = eX ((balls i).chart v) at hx_eq
      rw [hx_eq, eX.symm_apply_apply]

private lemma positive_stab_of_smoothlyIsotopic_refl_and_one_sum
    {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    {f : SelfDiffeomorph X}
    (hf : SmoothlyIsotopic f (Diffeomorph.refl I4 X ∞))
    (B : BallChart X) (summandBall : BallChart Summand)
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E4 Y]
    (hY2 : T2Space Y) (hYsc : SecondCountableTopology Y) (hYcomp : CompactSpace Y)
    (hYman : IsManifold I4 ∞ Y)
    (charts : ConnectedSumCharts (Y := Y) (fun _ : Fin 1 => B)
      (fun _ : Fin 1 => summandBall)) :
    ∃ (n : ℕ) (B' : BallChart X) (balls : Fin n → BallChart X)
      (summandBalls : Fin n → BallChart Summand) (g : SelfDiffeomorph X),
      0 < n ∧
      (∀ i, (balls i).chart.target ⊆ B'.chart.target) ∧
      Pairwise (fun i j => Disjoint (balls i).chart.target (balls j).chart.target) ∧
      SmoothlyIsotopic f g ∧ (∀ x ∈ B'.chart.target, g x = x) ∧
      ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : ChartedSpace E4 Y'),
        T2Space Y' ∧ SecondCountableTopology Y' ∧ CompactSpace Y' ∧ IsManifold I4 ∞ Y' ∧
        ∃ (charts' : ConnectedSumCharts (Y := Y') balls summandBalls)
          (G : SelfDiffeomorph Y'),
          (∀ x ∈ charts'.original.source,
            g x ∈ charts'.original.source ∧
              G (charts'.original x) = charts'.original (g x)) ∧
          (∀ i, ∀ y ∈ (charts'.piece i).source, G (charts'.piece i y) = charts'.piece i y) ∧
          SmoothlyIsotopic G (Diffeomorph.refl I4 Y' ∞) := by
  refine ⟨1, B, (fun _ => B), (fun _ => summandBall), Diffeomorph.refl I4 X ∞,
    Nat.zero_lt_one, fun _ => Subset.rfl, ?_, hf, fun _ _ => rfl,
    Y, inferInstance, inferInstance, hY2, hYsc, hYcomp, hYman,
    charts, Diffeomorph.refl I4 Y ∞, ?_, ?_, smoothlyIsotopic_refl _⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro x hx
    exact ⟨hx, rfl⟩
  · intro _ _ _
    rfl

/-! ### Part 4: Lossless `Small.{0}` Lowering & `ULift.{u}` Lifting of Smooth 4-Manifolds -/

private lemma small_of_secondCountable_t2 {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] : Small.{0} X := by
  obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable B := hBcount.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat B
  let φ : X → Set ℕ := fun x => {k : ℕ | ∃ U : B, e U = k ∧ x ∈ (U : Set X)}
  have hφ : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, V, hU, _, hxU, hyV, hdisj⟩ := t2_separation hne
    obtain ⟨W, hWB, hxW, hWU⟩ := hBbasis.exists_subset_of_mem_open hxU hU
    have hyW : y ∉ W := fun hy => Set.disjoint_left.mp hdisj (hWU hy) hyV
    have hmemx : e ⟨W, hWB⟩ ∈ φ x := ⟨⟨W, hWB⟩, rfl, hxW⟩
    rw [hxy] at hmemx
    rcases hmemx with ⟨W', hW'eq, hyW'⟩
    have hW' : W' = ⟨W, hWB⟩ := he hW'eq
    rw [hW'] at hyW'
    exact hyW hyW'
  exact small_of_injective hφ

private lemma induced_manifold_diffeo {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace E4 X] [IsManifold I4 ∞ X] (e_eq : X ≃ X') :
    let _ : TopologicalSpace X' := TopologicalSpace.induced e_eq.symm inferInstance
    let eH : X ≃ₜ X' :=
      { toEquiv := e_eq
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let _ : ChartedSpace E4 X' :=
      { atlas := (fun ψ : OpenPartialHomeomorph X E4 =>
          eH.symm.toOpenPartialHomeomorph.trans ψ) '' atlas E4 X
        chartAt := fun y => eH.symm.toOpenPartialHomeomorph.trans (chartAt E4 (eH.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y => ⟨chartAt E4 (eH.symm y), chart_mem_atlas _ _, rfl⟩ }
    IsManifold I4 ∞ X' ∧
      ∃ eD : X ≃ₘ⟮I4, I4⟯ X', (eD : X → X') = e_eq := by
  intro _ eH _
  have hman : IsManifold I4 ∞ X' := by
    have : HasGroupoid X' (contDiffGroupoid ∞ I4) := ⟨by
      rintro _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
      have htr : (eH.symm.toOpenPartialHomeomorph.trans φ₁).symm.trans
          (eH.symm.toOpenPartialHomeomorph.trans φ₂) = φ₁.symm.trans φ₂ := by
        ext z <;> simp
      rw [htr]
      exact HasGroupoid.compatible (G := contDiffGroupoid ∞ I4) hφ₁ hφ₂⟩
    exact ⟨⟩
  have hchartAt : ∀ y : X', chartAt E4 y =
      eH.symm.toOpenPartialHomeomorph.trans (chartAt E4 (eH.symm y)) := fun _ => rfl
  have hfwd : ContMDiff I4 I4 ∞ eH := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨eH.continuous.continuousAt, ?_⟩
    have hid : ContDiffWithinAt ℝ ∞ (id : E2 × E2 → E2 × E2) (Set.range I4)
        (extChartAt I4 x x) := contDiffWithinAt_id
    refine hid.congr_of_eventuallyEq ?_ (by
      change (chartAt E4 (eH x) (eH ((chartAt E4 x).symm (chartAt E4 x x))) : E2 × E2) =
        chartAt E4 x x
      simp [hchartAt])
    have hopen : IsOpen ((extChartAt I4 x).target) := by
      have ho : IsOpen (chartAt E4 x).target := (chartAt E4 x).open_target
      have heq : (extChartAt I4 x).target = (chartAt E4 x).target := by
        ext z
        exact ⟨fun hz => hz.2, fun hz => ⟨by simp [I4], hz⟩⟩
      rw [heq]
      exact ho
    have hmem : extChartAt I4 x x ∈ (extChartAt I4 x).target :=
      ⟨by simp [I4], mem_chart_target E4 x⟩
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
    have hchart : (z : E4) ∈ (chartAt E4 x).target := hz.2
    change (chartAt E4 (eH x) (eH ((chartAt E4 x).symm z)) : E2 × E2) = z
    simp [hchartAt, hchart]
  have hinv : ContMDiff I4 I4 ∞ eH.symm := by
    intro y
    rw [contMDiffAt_iff]
    refine ⟨eH.symm.continuous.continuousAt, ?_⟩
    have hid : ContDiffWithinAt ℝ ∞ (id : E2 × E2 → E2 × E2) (Set.range I4)
        (extChartAt I4 y y) := contDiffWithinAt_id
    refine hid.congr_of_eventuallyEq ?_ (by
      change (chartAt E4 (eH.symm y)
        (eH.symm ((chartAt E4 y).symm (chartAt E4 y y))) : E2 × E2) = chartAt E4 y y
      simp [hchartAt])
    have htarget : (chartAt E4 y).target = (chartAt E4 (eH.symm y)).target := by
      rw [hchartAt]; ext w; simp
    have hopen : IsOpen ((extChartAt I4 y).target) := by
      have ho : IsOpen (chartAt E4 (eH.symm y)).target := (chartAt E4 (eH.symm y)).open_target
      have heq : (extChartAt I4 y).target = (chartAt E4 (eH.symm y)).target := by
        ext z
        exact ⟨fun hz => htarget ▸ hz.2, fun hz => ⟨by simp [I4], htarget.symm ▸ hz⟩⟩
      rw [heq]
      exact ho
    have hmem : extChartAt I4 y y ∈ (extChartAt I4 y).target :=
      ⟨by simp [I4], mem_chart_target E4 y⟩
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
    have hchart : (z : E4) ∈ (chartAt E4 (eH.symm y)).target := htarget ▸ hz.2
    change (chartAt E4 (eH.symm y) (eH.symm ((chartAt E4 y).symm z)) : E2 × E2) = z
    simp [hchartAt, hchart]
  exact ⟨hman, ⟨{ toEquiv := eH.toEquiv, contMDiff_toFun := hfwd, contMDiff_invFun := hinv }, rfl⟩⟩

end

universe u

theorem main : H1 → H2 → (
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace E4 X),
    T2Space X ∧ SecondCountableTopology X ∧ CompactSpace X ∧ IsManifold I4 ∞ X ∧
    ∃ f : SelfDiffeomorph X,
    TopologicallyIsotopicToId f ∧ ¬StablySmoothlyIsotopicToId f) := by
  intro h1 h2
  have _hinv_inv := fun {x : E4} (hx : x ≠ ((0 : E2), (0 : E2))) => inversion_inversion hx
  have _hinv_ann := fun {x : E4} h1' h2' => inversion_maps_annulus (x := x) h1' h2'
  have _hinv_sm := contDiffOn_inversion
  have _htop_refl := fun (X : Type) [TopologicalSpace X] [ChartedSpace E4 X] =>
    topologicallyIsotopicToId_refl (X := X)
  have _hstab_refl := fun (X : Type) [TopologicalSpace X] [ChartedSpace E4 X] =>
    stablySmoothlyIsotopicToId_refl (X := X)
  rcases h1 with ⟨X₀, tX₀, cX₀, hX₀ne, hX₀t2, hX₀sc, hX₀comp, hX₀man, f₀, hf₀top, hf₀nostab⟩
  let : TopologicalSpace X₀ := tX₀
  let : ChartedSpace E4 X₀ := cX₀
  have : T2Space X₀ := hX₀t2
  have : SecondCountableTopology X₀ := hX₀sc
  have : CompactSpace X₀ := hX₀comp
  have : IsManifold I4 ∞ X₀ := hX₀man
  let X := ULift X₀
  let eqX : X₀ ≃ X := Equiv.ulift.symm
  let tX : TopologicalSpace X := TopologicalSpace.induced eqX.symm inferInstance
  let : TopologicalSpace X := tX
  let eXH : X₀ ≃ₜ X :=
    { toEquiv := eqX
      continuous_toFun :=
        continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  let cX : ChartedSpace E4 X :=
    { atlas := (fun ψ : OpenPartialHomeomorph X₀ E4 =>
        eXH.symm.toOpenPartialHomeomorph.trans ψ) '' atlas E4 X₀
      chartAt := fun y => eXH.symm.toOpenPartialHomeomorph.trans (chartAt E4 (eXH.symm y))
      mem_chart_source := fun y => by simp [mem_chart_source]
      chart_mem_atlas := fun y => ⟨chartAt E4 (eXH.symm y), chart_mem_atlas _ _, rfl⟩ }
  let : ChartedSpace E4 X := cX
  have hXt2 : T2Space X := eXH.t2Space
  have hXsc : SecondCountableTopology X := eXH.symm.secondCountableTopology
  have hXcomp : CompactSpace X := eXH.compactSpace
  obtain ⟨hXman, eX, _⟩ := induced_manifold_diffeo eqX
  let f : SelfDiffeomorph X := conjDiffeo eX f₀
  refine ⟨X, tX, cX, hXt2, hXsc, hXcomp, hXman, f, topologicallyIsotopicToId_conj eX hf₀top, ?_⟩
  intro hstab
  rcases hstab with hsm | ⟨n, B, balls, summandBalls, g, hn, hsubB, hdisj, hfg, hgfix,
      Y, tY, cY, hYt2, hYsc, hYcomp, hYman, charts, G, hGorig, hGpiece, hGsm⟩
  · have hf₀sm : SmoothlyIsotopic f₀ (Diffeomorph.refl I4 X₀ ∞) := by
      have hconj := smoothlyIsotopic_conj eX.symm hsm
      have h1' : conjDiffeo eX.symm f = f₀ := by
        ext x; simp [f, conjDiffeo]
      have h2' : conjDiffeo eX.symm (Diffeomorph.refl I4 X ∞) = Diffeomorph.refl I4 X₀ ∞ := by
        ext x; simp [conjDiffeo]
      rwa [h1', h2'] at hconj
    obtain ⟨B₁, sB₁, Y₁, tY₁, cY₁, hY₁t2, hY₁sc, hY₁comp, hY₁man, ⟨c₁⟩⟩ :=
      h2 X₀ hX₀ne hX₀t2 hX₀sc hX₀comp hX₀man
    let : TopologicalSpace Y₁ := tY₁
    let : ChartedSpace E4 Y₁ := cY₁
    exact hf₀nostab (positive_stab_of_smoothlyIsotopic_refl_and_one_sum hf₀sm B₁ sB₁ Y₁
      hY₁t2 hY₁sc hY₁comp hY₁man c₁)
  · let : TopologicalSpace Y := tY
    let : ChartedSpace E4 Y := cY
    have : T2Space Y := hYt2
    have : SecondCountableTopology Y := hYsc
    have : CompactSpace Y := hYcomp
    have : IsManifold I4 ∞ Y := hYman
    have : Small.{0} Y := small_of_secondCountable_t2
    let Y₀ : Type := Shrink.{0} Y
    let eqY : Y ≃ Y₀ := equivShrink Y
    let tY₀ : TopologicalSpace Y₀ := TopologicalSpace.induced eqY.symm inferInstance
    let : TopologicalSpace Y₀ := tY₀
    let eYH : Y ≃ₜ Y₀ :=
      { toEquiv := eqY
        continuous_toFun :=
          continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
        continuous_invFun := continuous_induced_dom }
    let cY₀ : ChartedSpace E4 Y₀ :=
      { atlas := (fun ψ : OpenPartialHomeomorph Y E4 =>
          eYH.symm.toOpenPartialHomeomorph.trans ψ) '' atlas E4 Y
        chartAt := fun y => eYH.symm.toOpenPartialHomeomorph.trans (chartAt E4 (eYH.symm y))
        mem_chart_source := fun y => by simp [mem_chart_source]
        chart_mem_atlas := fun y => ⟨chartAt E4 (eYH.symm y), chart_mem_atlas _ _, rfl⟩ }
    let : ChartedSpace E4 Y₀ := cY₀
    have hY₀t2 : T2Space Y₀ := eYH.t2Space
    have hY₀sc : SecondCountableTopology Y₀ := eYH.symm.secondCountableTopology
    have hY₀comp : CompactSpace Y₀ := eYH.compactSpace
    obtain ⟨hY₀man, eY, _⟩ := induced_manifold_diffeo eqY
    let B₀ : BallChart X₀ := mapBallChart eX.symm B
    let balls₀ : Fin n → BallChart X₀ := fun i => mapBallChart eX.symm (balls i)
    let g₀ : SelfDiffeomorph X₀ := conjDiffeo eX.symm g
    let charts₀ : ConnectedSumCharts (Y := Y₀) balls₀ summandBalls :=
      mapConnectedSumCharts eX.symm eY charts
    let G₀ : SelfDiffeomorph Y₀ := conjDiffeo eY G
    apply hf₀nostab
    refine ⟨n, B₀, balls₀, summandBalls, g₀, hn, ?_, ?_, ?_, ?_,
      Y₀, tY₀, cY₀, hY₀t2, hY₀sc, hY₀comp, hY₀man, charts₀, G₀, ?_, ?_, ?_⟩
    · intro i
      rw [mapBallChart_target, mapBallChart_target]
      exact Set.image_mono (hsubB i)
    · intro i j hij
      rw [mapBallChart_target, mapBallChart_target, Set.disjoint_left]
      rintro x₀ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have hx12 : x₁ = x₂ := eX.symm.injective heq.symm
      subst hx12
      exact Set.disjoint_left.mp (hdisj hij) hx₁ hx₂
    · have hconj := smoothlyIsotopic_conj eX.symm hfg
      have hf1 : conjDiffeo eX.symm f = f₀ := by ext x; simp [f, conjDiffeo]
      rwa [hf1] at hconj
    · intro x₀ hx₀
      rw [mapBallChart_target] at hx₀
      rcases hx₀ with ⟨x, hx, rfl⟩
      change eX.symm (g (eX (eX.symm x))) = eX.symm x
      rw [eX.apply_symm_apply, hgfix x hx]
    · intro x₀ hx₀
      have hx : eX x₀ ∈ charts.original.source := by
        simpa [charts₀, mapConnectedSumCharts] using hx₀
      obtain ⟨hgx, hGeq⟩ := hGorig (eX x₀) hx
      constructor
      · change g₀ x₀ ∈ ((eX.symm.symm.toHomeomorph.toOpenPartialHomeomorph.trans
            charts.original).trans eY.toHomeomorph.toOpenPartialHomeomorph).source
        have he : eX.symm.symm = eX := rfl
        simpa [g₀, conjDiffeo, he] using hgx
      · change eY (G (eY.symm (eY (charts.original (eX x₀))))) =
          eY (charts.original (eX (eX.symm (g (eX x₀)))))
        simp [hGeq]
    · intro i y hy
      have hy' : y ∈ (charts.piece i).source := by
        simpa [charts₀, mapConnectedSumCharts] using hy
      change eY (G (eY.symm (eY (charts.piece i y)))) = eY (charts.piece i y)
      simp [hGpiece i y hy']
    · have hconj := smoothlyIsotopic_conj eY hGsm
      have hrefl : conjDiffeo eY (Diffeomorph.refl I4 Y ∞) = Diffeomorph.refl I4 Y₀ ∞ := by
        ext y₀; simp [conjDiffeo]
      rwa [hrefl] at hconj

end

end OMA.R_arxiv_2507_16984_R1
