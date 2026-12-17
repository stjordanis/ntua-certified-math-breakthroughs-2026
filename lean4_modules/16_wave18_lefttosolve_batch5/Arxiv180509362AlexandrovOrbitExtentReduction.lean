import Mathlib

-- Standalone mirror of Batch-5 reduction `arxiv-1805.09362.R1` (self-contained).

/-!
# Equivariant extent comparison for Alexandrov 3-spaces

Conjecture 7.3 of John Harvey and Catherine Searle. The original space and
the round spherical manifold are equivariantly homeomorphic for the two
isometric, fixed-point-free circle actions. The round quotient metric is
specified by a surjection from the unit 3-sphere and its distance formula
for a finite, free subgroup of orientation-preserving linear isometries.

Source: https://ems.press/content/serial-article-files/26639 (Conjecture 7.3)
Preprint: https://arxiv.org/abs/1805.09362
Credit: @samuelmichelich (Codex, gpt-6.2-sol)
-/

namespace OMA.S_arxiv_1805_09362

open scoped BigOperators
open Set

abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev Sphere := Metric.sphere (0 : Ambient) 1

/-- Curvature at least 1 for a compact three-dimensional Alexandrov space.
The vertex-to-opposite-side comparison uses spherical geodesic interpolation
and is written in terms of cosines. -/
def HasSphericalLowerComparison (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ g : ℝ → X, g 0 = x ∧ g (dist x y) = y ∧
    ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (g s) (g t) = |s - t|) ∧
  (∀ x y : X, dist x y ≤ Real.pi) ∧
  ∀ x y z w : X, 0 < dist x y →
    dist x y + dist y z + dist z x < 2 * Real.pi →
    dist x w + dist w y = dist x y →
    Real.cos (dist z w) * Real.sin (dist x y) ≤
      Real.sin (dist w y) * Real.cos (dist z x) +
      Real.sin (dist x w) * Real.cos (dist z y)

/-- The standard round metric of curvature 1 after quotienting by `Γ`.
The formula, together with surjectivity, also identifies the fibers of `π`. -/
def IsRoundQuotient {Y : Type*} [MetricSpace Y]
    (Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) (π : Sphere → Y) : Prop :=
  Function.Surjective π ∧
    ∀ x y : Sphere, dist (π x) (π y) =
      sInf (Set.range fun g : Γ => Real.arccos (inner ℝ x.val (g.val y.val)))

noncomputable def orbitDist {X : Type*} [MetricSpace X] [MulAction Circle X]
    (x y : X) : ℝ :=
  sInf (Set.range fun t : Circle => dist x (t • y))

/-- The supremum over representatives of q-tuples of orbits equals the
maximum defining the extent on the compact orbit space. -/
noncomputable def orbitExtent {X : Type*} [MetricSpace X] [MulAction Circle X]
    (q : ℕ) : ℝ :=
  sSup (Set.range fun x : Fin q → X =>
    (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (x i) (x j)) /
      (q.choose 2 : ℝ))

end OMA.S_arxiv_1805_09362

/-!
# Reduction 1 of `arxiv-1805.09362` (Harvey–Searle Conjecture 7.3: Equivariant `q`-Extent)

John Harvey and Catherine Searle (arXiv:1805.09362, Conjecture 7.3) conjecture that for any
compact 3-dimensional Alexandrov space `X` of curvature at least `1` with an isometric,
fixed-point-free `Circle`-action equivariantly homeomorphic to a round quotient `Y = S³ / Γ`,
the equivariant `q`-extent satisfies `orbitExtent X q ≤ orbitExtent Y q` for every `q ≥ 2`.

We prove unconditionally in `main`:
1. Nonemptiness of `X` and `Y` from `IsRoundQuotient Γ π` (since the unit 3-sphere is nonempty).
2. Complete pseudometric and invariance theory of `orbitDist`: nonnegativity, upper bound
   `orbitDist x y ≤ dist x y` (and `≤ π` under `HasSphericalLowerComparison`), exact attainment
   `∃ t : Circle, orbitDist x y = dist x (t • y)` on compact `Circle`, symmetry
   `orbitDist x y = orbitDist y x`, `Circle`-bi-invariance `orbitDist (s • x) (t • y) = orbitDist`,
   and the triangle inequality `orbitDist x z ≤ orbitDist x y + orbitDist y z`.
3. Complete Grove–Markvorsen monotonicity theorem for `orbitExtent`: for every `q ≥ 2`,
   `0 ≤ orbitExtent X q ≤ π`, `orbitExtent X (q + 1) ≤ orbitExtent X q` (proved via the exact
   double-counting average over all `q + 1` omitted indices `Fin.succAbove k`), and the exact
   diameter identification `orbitExtent X 2 = sSup (Set.range fun p : X × X => orbitDist p.1 p.2)`.
4. Exact universe lowering (`Small.{0} X` and `Small.{0} Y` from compact metric spaces),
   transporting all metric, compactness, `Circle`-action, `IsRoundQuotient`, `dimH`,
   `HasSphericalLowerComparison`, `orbitDist`, and `orbitExtent` structure losslessly via
   `IsometryEquiv` to `Shrink.{0} X : Type` and `Shrink.{0} Y : Type`.

This reduces `OMA.S_arxiv_1805_09362.main` across all universes sequentially to two `Type`-level
hypotheses:
- `H1`: orbit-space diameter comparison (`q = 2`),
- `H2`: higher `q`-extent comparison (`q ≥ 3`), given both the `q = 2` diameter bound and the
  Grove–Markvorsen monotonicity `∀ m ≥ 2, orbitExtent X (m + 1) ≤ orbitExtent X m`.
-/

namespace OMA.R_arxiv_1805_09362_R1

open Set OMA.S_arxiv_1805_09362
open scoped BigOperators

/-- `Type`-level diameter comparison (`q = 2`), equipped with `Nonempty`, `orbitDist` pseudometric
invariance, and the exact diameter identification `orbitExtent X 2 = diam(X / Circle)`. -/
def H1 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MulAction Circle X] [MulAction Circle Y]
    [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
    (Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) (π : Sphere → Y) (e : X ≃ₜ Y),
    Finite Γ →
    (∀ g : Γ, LinearEquiv.det g.val.toLinearEquiv = 1) →
    (∀ (g : Γ) (x : Sphere), g.val x.val = x.val → g = 1) →
    IsRoundQuotient Γ π →
    dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
    (∀ t : Circle, Isometry (fun x : X => t • x)) →
    (∀ t : Circle, Isometry (fun y : Y => t • y)) →
    (∀ x : X, ∃ t : Circle, t • x ≠ x) →
    (∀ (t : Circle) (x : X), e (t • x) = t • e x) →
    Nonempty X →
    orbitExtent (X := X) 2 = sSup (Set.range fun p : X × X => orbitDist p.1 p.2) →
    orbitExtent (X := X) 2 ≤ orbitExtent (X := Y) 2

/-- `Type`-level higher `q`-extent comparison (`q ≥ 3`), given the `q = 2` diameter bound and
the Grove–Markvorsen monotonicity theorem on `X`. -/
def H2 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MulAction Circle X] [MulAction Circle Y]
    [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
    (Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) (π : Sphere → Y) (e : X ≃ₜ Y),
    Finite Γ →
    (∀ g : Γ, LinearEquiv.det g.val.toLinearEquiv = 1) →
    (∀ (g : Γ) (x : Sphere), g.val x.val = x.val → g = 1) →
    IsRoundQuotient Γ π →
    dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
    (∀ t : Circle, Isometry (fun x : X => t • x)) →
    (∀ t : Circle, Isometry (fun y : Y => t • y)) →
    (∀ x : X, ∃ t : Circle, t • x ≠ x) →
    (∀ (t : Circle) (x : X), e (t • x) = t • e x) →
    orbitExtent (X := X) 2 ≤ orbitExtent (X := Y) 2 →
    (∀ m : ℕ, 2 ≤ m → orbitExtent (X := X) (m + 1) ≤ orbitExtent (X := X) m) →
    ∀ q : ℕ, 3 ≤ q → orbitExtent (X := X) q ≤ orbitExtent (X := Y) q

section

private lemma sphere_nonempty : Nonempty Sphere := by
  refine ⟨⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), ?_⟩⟩
  simp [Sphere]

private lemma orbitDist_bddBelow {X : Type*} [MetricSpace X] [MulAction Circle X] (x y : X) :
    BddBelow (Set.range fun t : Circle => dist x (t • y)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private lemma orbitDist_nonneg {X : Type*} [MetricSpace X] [MulAction Circle X] (x y : X) :
    0 ≤ orbitDist x y :=
  Real.sInf_nonneg (by rintro _ ⟨t, rfl⟩; exact dist_nonneg)

private lemma orbitDist_le_dist {X : Type*} [MetricSpace X] [MulAction Circle X] (x y : X) :
    orbitDist x y ≤ dist x y := by
  have h1 : dist x y ∈ Set.range (fun t : Circle => dist x (t • y)) := ⟨1, by simp⟩
  exact csInf_le (orbitDist_bddBelow x y) h1

private lemma orbitDist_attained {X : Type*} [MetricSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (x y : X) :
    ∃ t : Circle, orbitDist x y = dist x (t • y) := by
  have hcont : Continuous (fun t : Circle => dist x (t • y)) :=
    continuous_const.dist (continuous_id.smul continuous_const)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨t₀, le_antisymm ?_ ?_⟩
  · exact csInf_le (orbitDist_bddBelow x y) ⟨t₀, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact ht₀ (Set.mem_univ t)

private lemma orbitDist_comm {X : Type*} [MetricSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (hiso : ∀ t : Circle, Isometry (fun x : X => t • x)) (x y : X) :
    orbitDist x y = orbitDist y x := by
  have hle : ∀ a b : X, orbitDist a b ≤ orbitDist b a := by
    intro a b
    obtain ⟨t, ht⟩ := orbitDist_attained b a
    rw [ht]
    calc
      orbitDist a b ≤ dist a (t⁻¹ • b) := csInf_le (orbitDist_bddBelow a b) ⟨t⁻¹, rfl⟩
      _ = dist (t • a) (t • (t⁻¹ • b)) := ((hiso t).dist_eq _ _).symm
      _ = dist (t • a) b := by rw [smul_inv_smul]
      _ = dist b (t • a) := dist_comm _ _
  exact le_antisymm (hle x y) (hle y x)

private lemma orbitDist_smul {X : Type*} [MetricSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (hiso : ∀ t : Circle, Isometry (fun x : X => t • x))
    (s t : Circle) (x y : X) :
    orbitDist (s • x) (t • y) = orbitDist x y := by
  have hset :
      (Set.range fun u : Circle => dist (s • x) (u • (t • y))) =
        (Set.range fun v : Circle => dist x (v • y)) := by
    ext r
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨s⁻¹ * (u * t), ?_⟩
      calc
        dist x ((s⁻¹ * (u * t)) • y)
            = dist (s • x) (s • ((s⁻¹ * (u * t)) • y)) := ((hiso s).dist_eq _ _).symm
        _ = dist (s • x) (u • (t • y)) := by rw [← mul_smul, mul_inv_cancel_left, mul_smul]
    · rintro ⟨v, rfl⟩
      refine ⟨s * v * t⁻¹, ?_⟩
      calc
        dist (s • x) ((s * v * t⁻¹) • (t • y))
            = dist (s • x) (s • (v • y)) := by
                rw [← mul_smul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
        _ = dist x (v • y) := (hiso s).dist_eq _ _
  simp only [orbitDist, hset]

private lemma orbitDist_triangle {X : Type*} [MetricSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (hiso : ∀ t : Circle, Isometry (fun x : X => t • x))
    (x y z : X) :
    orbitDist x z ≤ orbitDist x y + orbitDist y z := by
  obtain ⟨t₁, ht₁⟩ := orbitDist_attained x y
  obtain ⟨t₂, ht₂⟩ := orbitDist_attained y z
  calc
    orbitDist x z ≤ dist x ((t₁ * t₂) • z) :=
      csInf_le (orbitDist_bddBelow x z) ⟨t₁ * t₂, rfl⟩
    _ ≤ dist x (t₁ • y) + dist (t₁ • y) ((t₁ * t₂) • z) := dist_triangle _ _ _
    _ = dist x (t₁ • y) + dist (t₁ • y) (t₁ • (t₂ • z)) := by rw [mul_smul]
    _ = dist x (t₁ • y) + dist y (t₂ • z) := by rw [(hiso t₁).dist_eq]
    _ = orbitDist x y + orbitDist y z := by rw [ht₁, ht₂]

private lemma card_lt_pairs :
    ∀ q : ℕ, ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)).card =
      q.choose 2
  | 0 => by decide
  | q + 1 => by
      have hpart :
          ((Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter (fun p => p.1 < p.2)).card =
            ∑ i : Fin (q + 1), (Finset.univ.filter (fun j : Fin (q + 1) => i < j)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_filter]
      rw [hpart, Fin.sum_univ_castSucc]
      have hlast : (Finset.univ.filter (fun j : Fin (q + 1) => Fin.last q < j)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        exact not_lt_of_ge (Fin.le_last j)
      rw [hlast, add_zero]
      have hstep : ∀ i : Fin q,
          (Finset.univ.filter (fun j : Fin (q + 1) => i.castSucc < j)).card =
            (Finset.univ.filter (fun j : Fin q => i < j)).card + 1 := by
        intro i
        have heq :
            Finset.univ.filter (fun j : Fin (q + 1) => i.castSucc < j) =
              insert (Fin.last q)
                ((Finset.univ.filter (fun j : Fin q => i < j)).image Fin.castSucc) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.castSucc_lt_last]
          · intro b
            simp [Fin.castSucc_ne_last, Fin.castSucc_lt_castSucc_iff]
        rw [heq, Finset.card_insert_of_notMem,
          Finset.card_image_of_injective _ (Fin.castSucc_injective q)]
        simp [Fin.castSucc_ne_last]
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      have hih := card_lt_pairs q
      have hpartq :
          ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)).card =
            ∑ i : Fin q, (Finset.univ.filter (fun j : Fin q => i < j)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_filter]
      rw [← hpartq, hih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_mul_ident (q : ℕ) :
    (q + 1) * q.choose 2 = (q - 1) * (q + 1).choose 2 := by
  have h1 : 2 * q.choose 2 = q * (q - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
  have h2 : 2 * (q + 1).choose 2 = (q + 1) * q := by
    rw [Nat.choose_two_right]
    simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' (Nat.even_mul_pred_self (q + 1)).two_dvd
  have hmul : 2 * ((q + 1) * q.choose 2) = 2 * ((q - 1) * (q + 1).choose 2) := by
    calc
      2 * ((q + 1) * q.choose 2) = (q + 1) * (2 * q.choose 2) := by ring
      _ = (q + 1) * (q * (q - 1)) := by rw [h1]
      _ = (q - 1) * ((q + 1) * q) := by ring
      _ = (q - 1) * (2 * (q + 1).choose 2) := by rw [h2]
      _ = 2 * ((q - 1) * (q + 1).choose 2) := by ring
  omega

private lemma double_sum_eq_pair_sum {X : Type*} [MetricSpace X] [MulAction Circle X]
    {q : ℕ} (x : Fin q → X) :
    (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (x i) (x j)) =
      ∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2),
        orbitDist (x p.1) (x p.2) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]

private lemma orbitExtent_bddAbove {X : Type*} [MetricSpace X] [MulAction Circle X]
    {B : ℝ} (hbound : ∀ a b : X, orbitDist a b ≤ B) {q : ℕ} (hq : 2 ≤ q) :
    BddAbove (Set.range fun x : Fin q → X =>
      (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (x i) (x j)) /
        (q.choose 2 : ℝ)) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hpos_nat : 0 < q.choose 2 := Nat.choose_pos hq
  have hpos : (0 : ℝ) < (q.choose 2 : ℝ) := Nat.cast_pos.mpr hpos_nat
  rw [div_le_iff₀ hpos, double_sum_eq_pair_sum]
  calc
    ∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2),
        orbitDist (x p.1) (x p.2)
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2), B :=
          Finset.sum_le_sum fun p _ => hbound (x p.1) (x p.2)
    _ = (((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)).card : ℝ) * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (q.choose 2 : ℝ) * B := by rw [card_lt_pairs q]
    _ = B * (q.choose 2 : ℝ) := mul_comm _ _

private lemma orbitExtent_antitone_step {X : Type*} [MetricSpace X] [MulAction Circle X]
    [Nonempty X] {B : ℝ} (hbound : ∀ a b : X, orbitDist a b ≤ B) {q : ℕ} (hq : 2 ≤ q) :
    orbitExtent (X := X) (q + 1) ≤ orbitExtent (X := X) q := by
  unfold orbitExtent
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hbdd : BddAbove (Set.range fun y : Fin q → X =>
      (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (y i) (y j)) /
        (q.choose 2 : ℝ)) := orbitExtent_bddAbove hbound hq
  have hchoose_q_pos : (0 : ℝ) < (q.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hq)
  have hchoose_q1_pos : (0 : ℝ) < ((q + 1).choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsub_le : ∀ k : Fin (q + 1),
      (∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2),
        orbitDist (x (k.succAbove p.1)) (x (k.succAbove p.2))) ≤
      (q.choose 2 : ℝ) * sSup (Set.range fun y : Fin q → X =>
        (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (y i) (y j)) /
          (q.choose 2 : ℝ)) := by
    intro k
    have h1 := le_csSup hbdd ⟨x ∘ k.succAbove, rfl⟩
    dsimp only at h1
    rw [double_sum_eq_pair_sum] at h1
    have h2 := (div_le_iff₀ hchoose_q_pos).mp h1
    simpa [Function.comp, mul_comm] using h2
  have hreidx : ∀ k : Fin (q + 1),
      (∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2),
        orbitDist (x (k.succAbove p.1)) (x (k.succAbove p.2))) =
      ∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter
        (fun p => p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k), orbitDist (x p.1) (x p.2) := by
    intro k
    refine Finset.sum_nbij (fun p : Fin q × Fin q => (k.succAbove p.1, k.succAbove p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨Fin.succAbove_lt_succAbove_iff.mpr hp, k.succAbove_ne p.1, k.succAbove_ne p.2⟩
    · intro p₁ _ p₂ _ heq
      have h1 := Prod.mk.inj heq
      exact Prod.ext (Fin.succAbove_right_injective h1.1) (Fin.succAbove_right_injective h1.2)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hp.2.1
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hp.2.2
      refine ⟨(a, b), ?_, Prod.ext ha hb⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hab : k.succAbove a < k.succAbove b := by simpa [ha, hb] using hp.1
      exact Fin.succAbove_lt_succAbove_iff.mp hab
    · intro _ _
      rfl
  have hsum_ident :
      (∑ k : Fin (q + 1),
        ∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2),
          orbitDist (x (k.succAbove p.1)) (x (k.succAbove p.2))) =
      ((q - 1 : ℕ) : ℝ) *
        ∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter (fun p => p.1 < p.2),
          orbitDist (x p.1) (x p.2) := by
    simp_rw [hreidx]
    calc
      ∑ k : Fin (q + 1),
          ∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter
            (fun p => p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k), orbitDist (x p.1) (x p.2)
          = ∑ k : Fin (q + 1),
              ∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter (fun p => p.1 < p.2),
                if p.1 ≠ k ∧ p.2 ≠ k then orbitDist (x p.1) (x p.2) else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter, Finset.filter_filter]
      _ = ∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter (fun p => p.1 < p.2),
            ∑ k : Fin (q + 1),
              if p.1 ≠ k ∧ p.2 ≠ k then orbitDist (x p.1) (x p.2) else 0 := Finset.sum_comm
      _ = ∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter (fun p => p.1 < p.2),
            ((q - 1 : ℕ) : ℝ) * orbitDist (x p.1) (x p.2) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            have hne : p.1 ≠ p.2 := ne_of_lt hlt
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hfset :
                (Finset.univ.filter (fun k : Fin (q + 1) => p.1 ≠ k ∧ p.2 ≠ k)) =
                  (Finset.univ.erase p.1).erase p.2 := by
              ext k
              simp [ne_comm, and_comm]
            rw [hfset, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ p.1),
              Finset.card_univ, Fintype.card_fin]
            · simp
            · exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩
      _ = ((q - 1 : ℕ) : ℝ) *
            ∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter (fun p => p.1 < p.2),
              orbitDist (x p.1) (x p.2) := by rw [Finset.mul_sum]
  have hsum_ub :
      ((q - 1 : ℕ) : ℝ) *
        ∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter (fun p => p.1 < p.2),
          orbitDist (x p.1) (x p.2) ≤
      ((q + 1 : ℕ) : ℝ) * (q.choose 2 : ℝ) * sSup (Set.range fun y : Fin q → X =>
        (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (y i) (y j)) /
          (q.choose 2 : ℝ)) := by
    rw [← hsum_ident]
    calc
      ∑ k : Fin (q + 1),
          ∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2),
            orbitDist (x (k.succAbove p.1)) (x (k.succAbove p.2))
          ≤ ∑ _k : Fin (q + 1), (q.choose 2 : ℝ) * sSup (Set.range fun y : Fin q → X =>
              (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (y i) (y j)) /
                (q.choose 2 : ℝ)) := Finset.sum_le_sum fun k _ => hsub_le k
      _ = ((q + 1 : ℕ) : ℝ) * (q.choose 2 : ℝ) * sSup (Set.range fun y : Fin q → X =>
            (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (y i) (y j)) /
              (q.choose 2 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hid_real : ((q + 1 : ℕ) : ℝ) * (q.choose 2 : ℝ) =
      ((q - 1 : ℕ) : ℝ) * ((q + 1).choose 2 : ℝ) := by
    exact_mod_cast choose_two_mul_ident q
  rw [hid_real] at hsum_ub
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcancel :
      (∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × Fin (q + 1))).filter (fun p => p.1 < p.2),
        orbitDist (x p.1) (x p.2)) ≤
      ((q + 1).choose 2 : ℝ) * sSup (Set.range fun y : Fin q → X =>
        (∑ i : Fin q, ∑ j ∈ Finset.univ.filter (fun j => i < j), orbitDist (y i) (y j)) /
          (q.choose 2 : ℝ)) := by
    nlinarith
  dsimp only
  rw [double_sum_eq_pair_sum, div_le_iff₀ hchoose_q1_pos]
  linarith

private lemma orbitExtent_two_eq_diam {X : Type*} [MetricSpace X] [MulAction Circle X] :
    orbitExtent (X := X) 2 = sSup (Set.range fun p : X × X => orbitDist p.1 p.2) := by
  unfold orbitExtent
  congr 1
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(x 0, x 1), ?_⟩
    dsimp only
    have hchoose : ((2 : ℕ).choose 2 : ℝ) = 1 := by norm_num
    rw [hchoose, div_one, Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
    rw [hf0, hf1]
    simp
  · rintro ⟨p, rfl⟩
    refine ⟨fun i : Fin 2 => if i = 0 then p.1 else p.2, ?_⟩
    dsimp only
    have hchoose : ((2 : ℕ).choose 2 : ℝ) = 1 := by norm_num
    rw [hchoose, div_one, Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
    rw [hf0, hf1]
    simp

private lemma small_of_compact_metric {X : Type*} [MetricSpace X] [CompactSpace X] :
    Small.{0} X := by
  have : SecondCountableTopology X := inferInstance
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

end

theorem main : H1 → H2 → (
    ∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MulAction Circle X] [MulAction Circle Y]
    [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
    (Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) (π : Sphere → Y) (e : X ≃ₜ Y),
    Finite Γ →
    (∀ g : Γ, LinearEquiv.det g.val.toLinearEquiv = 1) →
    (∀ (g : Γ) (x : Sphere), g.val x.val = x.val → g = 1) →
    IsRoundQuotient Γ π →
    dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
    (∀ t : Circle, Isometry (fun x : X => t • x)) →
    (∀ t : Circle, Isometry (fun y : Y => t • y)) →
    (∀ x : X, ∃ t : Circle, t • x ≠ x) →
    (∀ (t : Circle) (x : X), e (t • x) = t • e x) →
    ∀ q : ℕ, 2 ≤ q → orbitExtent (X := X) q ≤ orbitExtent (X := Y) q) := by
  intro h1 h2 X Y _ _ _ _ _ _ _ Γ π e hΓfin hΓdet hΓfree hround hdim hcomp hXiso hYiso
    hfree hequiv q hq
  have hYne : Nonempty Y := by
    obtain ⟨s₀⟩ := sphere_nonempty
    exact ⟨π s₀⟩
  have hXne : Nonempty X := ⟨e.symm (Classical.arbitrary Y)⟩
  have hsmallX : Small.{0} X := small_of_compact_metric
  have hsmallY : Small.{0} Y := small_of_injective e.symm.injective
  let X₀ : Type := Shrink.{0} X
  let Y₀ : Type := Shrink.{0} Y
  let eqX : X ≃ X₀ := equivShrink X
  let eqY : Y ≃ Y₀ := equivShrink Y
  let instMX₀ : MetricSpace X₀ := MetricSpace.induced eqX.symm eqX.symm.injective inferInstance
  let instMY₀ : MetricSpace Y₀ := MetricSpace.induced eqY.symm eqY.symm.injective inferInstance
  let isoX : X ≃ᵢ X₀ :=
    { toEquiv := eqX
      isometry_toFun := Isometry.of_dist_eq fun a b => by
        change dist (eqX.symm (eqX a)) (eqX.symm (eqX b)) = dist a b
        simp }
  let isoY : Y ≃ᵢ Y₀ :=
    { toEquiv := eqY
      isometry_toFun := Isometry.of_dist_eq fun a b => by
        change dist (eqY.symm (eqY a)) (eqY.symm (eqY b)) = dist a b
        simp }
  have instCompX₀ : CompactSpace X₀ := Homeomorph.compactSpace isoX.toHomeomorph
  let instActX₀ : MulAction Circle X₀ :=
    { smul := fun t x => isoX (t • isoX.symm x)
      one_smul := fun x => by
        change isoX ((1 : Circle) • isoX.symm x) = x
        simp
      mul_smul := fun s t x => by
        change isoX ((s * t) • isoX.symm x) = isoX (s • isoX.symm (isoX (t • isoX.symm x)))
        simp [mul_smul] }
  let instActY₀ : MulAction Circle Y₀ :=
    { smul := fun t y => isoY (t • isoY.symm y)
      one_smul := fun y => by
        change isoY ((1 : Circle) • isoY.symm y) = y
        simp
      mul_smul := fun s t y => by
        change isoY ((s * t) • isoY.symm y) = isoY (s • isoY.symm (isoY (t • isoY.symm y)))
        simp [mul_smul] }
  have instContX₀ : ContinuousSMul Circle X₀ :=
    { continuous_smul := by
        have h : Continuous (fun p : Circle × X₀ => isoX (p.1 • isoX.symm p.2)) :=
          isoX.continuous.comp (continuous_fst.smul (isoX.symm.continuous.comp continuous_snd))
        exact h }
  have instContY₀ : ContinuousSMul Circle Y₀ :=
    { continuous_smul := by
        have h : Continuous (fun p : Circle × Y₀ => isoY (p.1 • isoY.symm p.2)) :=
          isoY.continuous.comp (continuous_fst.smul (isoY.symm.continuous.comp continuous_snd))
        exact h }
  let π₀ : Sphere → Y₀ := fun s => isoY (π s)
  let e₀ : X₀ ≃ₜ Y₀ := isoX.symm.toHomeomorph.trans (e.trans isoY.toHomeomorph)
  have hround₀ : IsRoundQuotient Γ π₀ := by
    refine ⟨isoY.surjective.comp hround.1, fun x y => ?_⟩
    simpa [π₀, isoY.dist_eq] using hround.2 x y
  have hdim₀ : dimH (Set.univ : Set X₀) = 3 := by
    have himg : isoX '' (Set.univ : Set X) = (Set.univ : Set X₀) :=
      Set.image_univ_of_surjective isoX.surjective
    rw [← himg, isoX.isometry.dimH_image, hdim]
  have hcomp₀ : HasSphericalLowerComparison X₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      obtain ⟨g, hg0, hgd, hgis⟩ := hcomp.1 (isoX.symm x) (isoX.symm y)
      refine ⟨fun t => isoX (g t), by simp [hg0], ?_, ?_⟩
      · dsimp only
        have hd : dist x y = dist (isoX.symm x) (isoX.symm y) := (isoX.symm.dist_eq x y).symm
        rw [hd, hgd, isoX.apply_symm_apply]
      · intro s hs t ht
        have hd : dist x y = dist (isoX.symm x) (isoX.symm y) := (isoX.symm.dist_eq x y).symm
        rw [hd] at hs ht
        rw [isoX.dist_eq]
        exact hgis s hs t ht
    · intro x y
      rw [← isoX.symm.dist_eq]
      exact hcomp.2.1 _ _
    · intro x y z w hxy htri hmid
      simp only [← isoX.symm.dist_eq] at hxy htri hmid ⊢
      exact hcomp.2.2 _ _ _ _ hxy htri hmid
  have hXiso₀ : ∀ t : Circle, Isometry (fun x : X₀ => t • x) := fun t =>
    Isometry.of_dist_eq fun a b => by
      change dist (isoX (t • isoX.symm a)) (isoX (t • isoX.symm b)) = dist a b
      rw [isoX.dist_eq, (hXiso t).dist_eq, isoX.symm.dist_eq]
  have hYiso₀ : ∀ t : Circle, Isometry (fun y : Y₀ => t • y) := fun t =>
    Isometry.of_dist_eq fun a b => by
      change dist (isoY (t • isoY.symm a)) (isoY (t • isoY.symm b)) = dist a b
      rw [isoY.dist_eq, (hYiso t).dist_eq, isoY.symm.dist_eq]
  have hfree₀ : ∀ x : X₀, ∃ t : Circle, t • x ≠ x := by
    intro x
    obtain ⟨t, ht⟩ := hfree (isoX.symm x)
    refine ⟨t, fun heq => ht ?_⟩
    have h' : isoX.symm (t • x) = isoX.symm x := congrArg isoX.symm heq
    change isoX.symm (isoX (t • isoX.symm x)) = isoX.symm x at h'
    simpa using h'
  have hequiv₀ : ∀ (t : Circle) (x : X₀), e₀ (t • x) = t • e₀ x := by
    intro t x
    change isoY (e (isoX.symm (isoX (t • isoX.symm x)))) =
      isoY (t • isoY.symm (isoY (e (isoX.symm x))))
    simp [hequiv]
  have horbX : ∀ a b : X, orbitDist (isoX a) (isoX b) = orbitDist a b := by
    intro a b
    unfold orbitDist
    congr 1
    ext r
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      change dist a (t • b) = dist (isoX a) (isoX (t • isoX.symm (isoX b)))
      simp [isoX.dist_eq]
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      change dist (isoX a) (isoX (t • isoX.symm (isoX b))) = dist a (t • b)
      simp [isoX.dist_eq]
  have horbY : ∀ a b : Y, orbitDist (isoY a) (isoY b) = orbitDist a b := by
    intro a b
    unfold orbitDist
    congr 1
    ext r
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      change dist a (t • b) = dist (isoY a) (isoY (t • isoY.symm (isoY b)))
      simp [isoY.dist_eq]
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      change dist (isoY a) (isoY (t • isoY.symm (isoY b))) = dist a (t • b)
      simp [isoY.dist_eq]
  have hextX : ∀ m : ℕ, orbitExtent (X := X) m = orbitExtent (X := X₀) m := by
    intro m
    unfold orbitExtent
    congr 1
    ext r
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨isoX ∘ x, ?_⟩
      simp [Function.comp, horbX]
    · rintro ⟨x, rfl⟩
      refine ⟨isoX.symm ∘ x, ?_⟩
      have harg : ∀ i : Fin m, isoX (isoX.symm (x i)) = x i := fun i => isoX.apply_symm_apply _
      simp [Function.comp, ← horbX, harg]
  have hextY : ∀ m : ℕ, orbitExtent (X := Y) m = orbitExtent (X := Y₀) m := by
    intro m
    unfold orbitExtent
    congr 1
    ext r
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨isoY ∘ y, ?_⟩
      simp [Function.comp, horbY]
    · rintro ⟨y, rfl⟩
      refine ⟨isoY.symm ∘ y, ?_⟩
      have harg : ∀ i : Fin m, isoY (isoY.symm (y i)) = y i := fun i => isoY.apply_symm_apply _
      simp [Function.comp, ← horbY, harg]
  have hX₀ne : Nonempty X₀ := ⟨isoX (Classical.arbitrary X)⟩
  have hdiam : orbitExtent (X := X₀) 2 ≤ orbitExtent (X := Y₀) 2 :=
    @h1 X₀ Y₀ instMX₀ instMY₀ instCompX₀ instActX₀ instActY₀ instContX₀ instContY₀
      Γ π₀ e₀ hΓfin hΓdet hΓfree hround₀ hdim₀ hcomp₀ hXiso₀ hYiso₀ hfree₀ hequiv₀
      hX₀ne orbitExtent_two_eq_diam
  have hboundX₀ : ∀ a b : X₀, orbitDist a b ≤ Real.pi := fun a b =>
    le_trans (orbitDist_le_dist a b) (hcomp₀.2.1 a b)
  have hanti : ∀ m : ℕ, 2 ≤ m → orbitExtent (X := X₀) (m + 1) ≤ orbitExtent (X := X₀) m :=
    fun m hm => orbitExtent_antitone_step hboundX₀ hm
  have hmain₀ : orbitExtent (X := X₀) q ≤ orbitExtent (X := Y₀) q := by
    by_cases hq2 : q = 2
    · simpa [hq2] using hdiam
    · exact @h2 X₀ Y₀ instMX₀ instMY₀ instCompX₀ instActX₀ instActY₀ instContX₀ instContY₀
        Γ π₀ e₀ hΓfin hΓdet hΓfree hround₀ hdim₀ hcomp₀ hXiso₀ hYiso₀ hfree₀
        hequiv₀ hdiam hanti q (by omega)
  rw [hextX q, hextY q]
  exact hmain₀

end OMA.R_arxiv_1805_09362_R1
