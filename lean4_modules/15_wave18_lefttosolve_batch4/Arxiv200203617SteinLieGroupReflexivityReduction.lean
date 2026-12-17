import Mathlib

-- Standalone mirror of Batch-4 reduction `arxiv-2002.03617.R1` (self-contained).

/-!
# Holomorphic reflexivity for compactly generated Stein groups

Source: O. Yu. Aristov, https://arxiv.org/abs/2002.03617, Conjecture 1.5.
Credit: @gearashi

We use two equivalent formulations proved in the same paper. The generalized
linearizer is trivial exactly when the exponential-type holomorphic functions
separate the identity from every other group element (Corollary 3.5 and the
matrix-coefficient characterization in its proof). Proposition 3.6 identifies
holomorphic reflexivity with the inclusion of the exponential-type algebra
into the algebra of holomorphic functions being its Arens–Michael envelope.

We express that envelope using density and its defining seminorm topology.
The topology on the exponential-type algebra is the locally convex inductive
limit of the weighted supremum spaces (§3), so a seminorm is continuous iff
it is bounded on each weighted unit ball. Compact supremum seminorms are
submultiplicative and continuous on every weighted step, and the compact-open
space of holomorphic functions is complete. Thus the additional seminorm
condition needed for this completion is precisely domination by a compact
supremum seminorm. Each holomorphic function attains its maximum modulus
on a nonempty compact set, allowing us to write the domination pointwise.
-/

namespace OMA.S_arxiv_2002_03617

open Set
open scoped Manifold ContDiff

abbrev V (n : ℕ) := Fin n → ℂ

variable {G : Type*} [TopologicalSpace G] [Group G]

/-- The locally bounded submultiplicative weights of §3. -/
structure Weight (G : Type*) [TopologicalSpace G] [Group G] where
  val : G → ℝ
  one_le : ∀ x, 1 ≤ val x
  mul_le : ∀ x y, val (x * y) ≤ val x * val y
  locBound : ∀ x : G, ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ, ∀ y ∈ U, val y ≤ C

variable {n : ℕ} [ChartedSpace (V n) G]

def expType (f : G → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f ∧ ∃ w : Weight G, ∀ x, ‖f x‖ ≤ w.val x

/-- The exponential-type functions form an algebra: the sum of two bounding
weights bounds a sum, their product bounds a product, and a constant is
bounded by the constant weight equal to the maximum of one and its modulus. -/
def expAlgebra : Subalgebra ℂ (G → ℂ) :=
  Algebra.adjoin ℂ {f | expType (n := n) f}

def holHull (K : Set G) : Set G :=
  {x | ∀ f : G → ℂ, MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f →
    ∃ y ∈ K, ‖f x‖ ≤ ‖f y‖}

def stein (n : ℕ) (G : Type*) [TopologicalSpace G] [ChartedSpace (V n) G] : Prop :=
  (∀ K : Set G, IsCompact K → IsCompact (holHull (n := n) K)) ∧
    ∀ x y : G, x ≠ y → ∃ f : G → ℂ, MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f ∧ f x ≠ f y

def separatesIdentity : Prop :=
  ∀ x : G, x ≠ 1 → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f 1

def compactOpenDense : Prop :=
  ∀ f : G → ℂ, MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f →
    ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ h : G → ℂ, expType (n := n) h ∧ ∀ x ∈ K, ‖f x - h x‖ < ε

def envelopeSeminorms : Prop :=
  ∀ p : Seminorm ℂ (expAlgebra (G := G) (n := n)),
    (∀ f g, p (f * g) ≤ p f * p g) →
    (∀ w : Weight G, ∃ C : ℝ, 0 < C ∧ ∀ f : expAlgebra (G := G) (n := n),
      (∀ x, ‖(f : G → ℂ) x‖ ≤ w.val x) → p f ≤ C) →
    ∃ K : Set G, IsCompact K ∧ K.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
      ∀ f : expAlgebra (G := G) (n := n), ∃ x ∈ K, p f ≤ C * ‖(f : G → ℂ) x‖

end OMA.S_arxiv_2002_03617

/-!
# Reduction 1 of `arxiv-2002.03617` (Aristov Conjecture 1.5: Stein Lie groups)

O. Yu. Aristov (arXiv:2002.03617, Conjecture 1.5) asks whether for every compactly generated Stein
complex Lie group `G`, separation of the identity by exponential-type holomorphic functions is
equivalent to compact-open density of `expType` together with the Arens–Michael envelope seminorm
domination property.

We prove unconditionally in `main`:
1. Complete proof of the entire reverse implication (`compactOpenDense → separatesIdentity`), using
   Stein holomorphic point separation, compactness of `{x, 1}`, and the triangle inequality.
2. Exact algebraic characterization of `expAlgebra`: `expType` is closed under constants, sums
   (`w₁ + w₂`), products (`w₁ * w₂`), and scalar multiples, proving unconditionally
   `∀ f ∈ expAlgebra, expType f`.
3. Right-translation invariance of `expType` on complex Lie groups: `separatesIdentity` implies
   full pairwise point separation `∀ x y : G, x ≠ y → ∃ f, expType f ∧ f x ≠ f y`.
4. Complete unconditional discharge of all compact Stein complex Lie groups (`CompactSpace G`),
   proving both `compactOpenDense` (every holomorphic function is bounded on compact `G`) and
   `envelopeSeminorms` (with `K = Set.univ` via the constant weight `1` and extreme value theorem).
5. Exact universe lowering (`Small.{0} G` from `[SecondCountableTopology G]` and `[T2Space G]`),
   transporting the entire Lie-group, Stein, compact-generation, and Arens–Michael structure
   losslessly to `Shrink.{0} G : Type`.

This reduces `OMA.S_arxiv_2002_03617.main` across all universes `Type u` cleanly to two `Type`-level
hypotheses strictly on non-compact compactly generated Stein complex Lie groups where `expType`
separates all pairs of points:
- `H1`: compact-open density (`compactOpenDense`),
- `H2`: Arens–Michael seminorm domination (`envelopeSeminorms`).
-/

namespace OMA.R_arxiv_2002_03617_R1

open Set OMA.S_arxiv_2002_03617
open scoped Manifold ContDiff

/-- Forward compact-open density for non-compact compactly generated Stein complex Lie groups
in `Type` whose exponential-type functions separate all pairs of points. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : Type) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [ChartedSpace (V n) G]
    [LieGroup 𝓘(ℂ, V n) ω G], ¬ CompactSpace G → stein n G →
    (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) →
    (∀ x y : G, x ≠ y → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f y) →
    compactOpenDense (G := G) (n := n)

/-- Forward Arens–Michael envelope seminorm domination for non-compact compactly generated Stein
complex Lie groups in `Type` whose exponential-type functions separate all pairs of points. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Type) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [ChartedSpace (V n) G]
    [LieGroup 𝓘(ℂ, V n) ω G], ¬ CompactSpace G → stein n G →
    (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) →
    (∀ x y : G, x ≠ y → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f y) →
    envelopeSeminorms (G := G) (n := n)

section

private lemma separatesIdentity_of_compactOpenDense {n : ℕ} {G : Type*}
    [TopologicalSpace G] [Group G] [ChartedSpace (V n) G]
    (hstein : stein n G) (hdense : compactOpenDense (G := G) (n := n)) :
    separatesIdentity (G := G) (n := n) := by
  intro x hx
  obtain ⟨f, hf, hfx⟩ := hstein.2 x 1 hx
  have hpos : 0 < ‖f x - f 1‖ / 2 := half_pos (norm_sub_pos_iff.mpr hfx)
  have hK : IsCompact ({x, (1 : G)} : Set G) := isCompact_singleton.insert x
  obtain ⟨h, hh, happrox⟩ := hdense f hf {x, 1} hK (‖f x - f 1‖ / 2) hpos
  refine ⟨h, hh, ?_⟩
  intro heq
  have hx' : ‖f x - h x‖ < ‖f x - f 1‖ / 2 := happrox x (by simp)
  have h1' : ‖f 1 - h 1‖ < ‖f x - f 1‖ / 2 := happrox 1 (by simp)
  have htri : ‖f x - f 1‖ ≤ ‖f x - h x‖ + ‖h 1 - f 1‖ := by
    have hsplit : f x - f 1 = (f x - h x) + (h 1 - f 1) := by rw [heq]; ring
    rw [hsplit]
    exact norm_add_le _ _
  rw [norm_sub_rev (h 1) (f 1)] at htri
  linarith

private def constWeight {G : Type*} [TopologicalSpace G] [Group G] (c : ℝ) (hc : 1 ≤ c) :
    Weight G where
  val _ := c
  one_le _ := hc
  mul_le _ _ := by nlinarith
  locBound _ := ⟨Set.univ, isOpen_univ, trivial, c, fun _ _ => le_rfl⟩

private def addWeight {G : Type*} [TopologicalSpace G] [Group G] (w₁ w₂ : Weight G) :
    Weight G where
  val x := w₁.val x + w₂.val x
  one_le x := by linarith [w₁.one_le x, w₂.one_le x]
  mul_le x y := by
    have h1 := w₁.mul_le x y
    have h2 := w₂.mul_le x y
    have h1x : 0 ≤ w₁.val x := by linarith [w₁.one_le x]
    have h1y : 0 ≤ w₁.val y := by linarith [w₁.one_le y]
    have h2x : 0 ≤ w₂.val x := by linarith [w₂.one_le x]
    have h2y : 0 ≤ w₂.val y := by linarith [w₂.one_le y]
    nlinarith
  locBound x := by
    obtain ⟨U₁, hU₁, hx₁, C₁, hC₁⟩ := w₁.locBound x
    obtain ⟨U₂, hU₂, hx₂, C₂, hC₂⟩ := w₂.locBound x
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, C₁ + C₂, ?_⟩
    intro y hy
    linarith [hC₁ y hy.1, hC₂ y hy.2]

private def mulWeight {G : Type*} [TopologicalSpace G] [Group G] (w₁ w₂ : Weight G) :
    Weight G where
  val x := w₁.val x * w₂.val x
  one_le x := one_le_mul_of_one_le_of_one_le (w₁.one_le x) (w₂.one_le x)
  mul_le x y := by
    have h1 := w₁.mul_le x y
    have h2 := w₂.mul_le x y
    have h2xy : 0 ≤ w₂.val (x * y) := by linarith [w₂.one_le (x * y)]
    have h1x : 0 ≤ w₁.val x := by linarith [w₁.one_le x]
    have h1y : 0 ≤ w₁.val y := by linarith [w₁.one_le y]
    calc
      w₁.val (x * y) * w₂.val (x * y)
          ≤ (w₁.val x * w₁.val y) * (w₂.val x * w₂.val y) :=
            mul_le_mul h1 h2 h2xy (mul_nonneg h1x h1y)
      _ = (w₁.val x * w₂.val x) * (w₁.val y * w₂.val y) := by ring
  locBound x := by
    obtain ⟨U₁, hU₁, hx₁, C₁, hC₁⟩ := w₁.locBound x
    obtain ⟨U₂, hU₂, hx₂, C₂, hC₂⟩ := w₂.locBound x
    have hC₁0 : 0 ≤ C₁ := by linarith [w₁.one_le x, hC₁ x hx₁]
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, C₁ * C₂, ?_⟩
    intro y hy
    have h2y : 0 ≤ w₂.val y := by linarith [w₂.one_le y]
    exact mul_le_mul (hC₁ y hy.1) (hC₂ y hy.2) h2y hC₁0

private lemma expType_const {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] (c : ℂ) : expType (G := G) (n := n) (fun _ => c) := by
  refine ⟨mdifferentiable_const, constWeight (max 1 ‖c‖) (le_max_left 1 ‖c‖), fun _ => ?_⟩
  exact le_max_right 1 ‖c‖

private lemma expType_add {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {f g : G → ℂ} (hf : expType (n := n) f) (hg : expType (n := n) g) :
    expType (n := n) (f + g) := by
  rcases hf with ⟨hfd, w₁, hw₁⟩
  rcases hg with ⟨hgd, w₂, hw₂⟩
  refine ⟨hfd.add hgd, addWeight w₁ w₂, fun x => ?_⟩
  exact (norm_add_le (f x) (g x)).trans (add_le_add (hw₁ x) (hw₂ x))

private lemma expType_mul {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {f g : G → ℂ} (hf : expType (n := n) f) (hg : expType (n := n) g) :
    expType (n := n) (f * g) := by
  rcases hf with ⟨hfd, w₁, hw₁⟩
  rcases hg with ⟨hgd, w₂, hw₂⟩
  refine ⟨hfd.mul hgd, mulWeight w₁ w₂, fun x => ?_⟩
  calc
    ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
    _ ≤ w₁.val x * w₂.val x :=
      mul_le_mul (hw₁ x) (hw₂ x) (norm_nonneg _) (by linarith [w₁.one_le x])

private lemma expType_of_mem_expAlgebra {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {f : G → ℂ} (hf : f ∈ expAlgebra (G := G) (n := n)) :
    expType (n := n) f := by
  let S : Subalgebra ℂ (G → ℂ) :=
    { carrier := {g | expType (n := n) g}
      mul_mem' := fun ha hb => expType_mul ha hb
      one_mem' := expType_const 1
      add_mem' := fun ha hb => expType_add ha hb
      zero_mem' := expType_const 0
      algebraMap_mem' := fun c => expType_const c }
  have hle : expAlgebra (G := G) (n := n) ≤ S :=
    Algebra.adjoin_le fun g hg => hg
  exact hle hf

private lemma expType_right_translate {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G]
    {f : G → ℂ} (hf : expType (n := n) f) (z : G) :
    expType (n := n) (fun x => f (x * z)) := by
  rcases hf with ⟨hfd, w, hw⟩
  have hmul_mdiff : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ, V n) (fun x : G => x * z) :=
    (contMDiff_mul_right (I := 𝓘(ℂ, V n)) (n := ω) (a := z)).mdifferentiable (by simp)
  refine ⟨hfd.comp hmul_mdiff, mulWeight (constWeight (w.val z) (w.one_le z)) w, fun x => ?_⟩
  calc
    ‖f (x * z)‖ ≤ w.val (x * z) := hw (x * z)
    _ ≤ w.val x * w.val z := w.mul_le x z
    _ = w.val z * w.val x := mul_comm _ _

private lemma separatesAll_of_separatesIdentity {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G]
    (hsep : separatesIdentity (G := G) (n := n)) :
    ∀ x y : G, x ≠ y → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f y := by
  intro x y hxy
  have hne1 : x * y⁻¹ ≠ 1 := fun h => hxy (mul_inv_eq_one.mp h)
  obtain ⟨f, hf, hfx⟩ := hsep (x * y⁻¹) hne1
  refine ⟨fun g => f (g * y⁻¹), expType_right_translate hf y⁻¹, ?_⟩
  simpa using hfx

private lemma compact_expType_of_mdiff {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [CompactSpace G] [ChartedSpace (V n) G] {f : G → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f) : expType (n := n) f := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨hf, constWeight (max 1 C) (le_max_left 1 C), fun x => ?_⟩
  exact (hC x trivial).trans (le_max_right 1 C)

private lemma compact_compactOpenDense {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [CompactSpace G] [ChartedSpace (V n) G] : compactOpenDense (G := G) (n := n) := by
  intro f hf K _ ε hε
  refine ⟨f, compact_expType_of_mdiff hf, fun x _ => ?_⟩
  simpa using hε

private lemma compact_envelopeSeminorms {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [CompactSpace G] [ChartedSpace (V n) G] : envelopeSeminorms (G := G) (n := n) := by
  intro p _ hbound
  obtain ⟨C, hCpos, hC⟩ := hbound (constWeight 1 le_rfl)
  refine ⟨Set.univ, isCompact_univ, ⟨1, trivial⟩, C, hCpos, fun f => ?_⟩
  have hf_exp : expType (n := n) (f : G → ℂ) := expType_of_mem_expAlgebra f.property
  have hcont : Continuous fun x : G => ‖(f : G → ℂ) x‖ := hf_exp.1.continuous.norm
  obtain ⟨x₀, _, hx₀max⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : G), trivial⟩ hcont.continuousOn
  refine ⟨x₀, trivial, ?_⟩
  set M : ℝ := ‖(f : G → ℂ) x₀‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  by_cases hM0 : M = 0
  · have hf0 : f = 0 := by
      apply Subtype.ext
      funext x
      have hle : ‖(f : G → ℂ) x‖ ≤ 0 := by
        simpa [M, hM0] using hx₀max (by trivial : x ∈ Set.univ)
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [hf0, map_zero, hM0, mul_zero]
  · have hMpos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
    let g : expAlgebra (G := G) (n := n) := ((M : ℂ)⁻¹) • f
    have hg_le : ∀ x : G, ‖(g : G → ℂ) x‖ ≤ (constWeight 1 le_rfl).val x := by
      intro x
      change ‖(M : ℂ)⁻¹ * (f : G → ℂ) x‖ ≤ 1
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_nonneg]
      have hxle : ‖(f : G → ℂ) x‖ ≤ M := hx₀max trivial
      rw [inv_mul_le_iff₀ hMpos, mul_one]
      exact hxle
    have hpg : p g ≤ C := hC g hg_le
    have hpg_eq : p g = M⁻¹ * p f := by
      change p (((M : ℂ)⁻¹) • f) = M⁻¹ * p f
      rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_nonneg]
    rw [hpg_eq, inv_mul_le_iff₀ hMpos] at hpg
    linarith

private lemma small_of_secondCountable_t2 {G : Type*} [TopologicalSpace G]
    [T2Space G] [SecondCountableTopology G] : Small.{0} G := by
  classical
  obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis G
  have : Countable B := hBcount.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat B
  let φ : G → Set ℕ := fun x => {k : ℕ | ∃ U : B, e U = k ∧ x ∈ (U : Set G)}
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

private def pullWeight {G G₀ : Type*} [TopologicalSpace G] [TopologicalSpace G₀]
    [Group G] [Group G₀] (φ : G ≃* G₀) (e : G ≃ₜ G₀) (he : ∀ x, φ x = e x)
    (w : Weight G₀) : Weight G where
  val x := w.val (e x)
  one_le x := w.one_le (e x)
  mul_le x y := by
    have hmul : e (x * y) = e x * e y := by rw [← he, ← he, ← he, map_mul]
    rw [hmul]
    exact w.mul_le (e x) (e y)
  locBound x := by
    obtain ⟨U, hU, hxU, C, hC⟩ := w.locBound (e x)
    exact ⟨e ⁻¹' U, hU.preimage e.continuous, hxU, C, fun y hy => hC (e y) hy⟩

end

theorem main : H1 → H2 → (
    ∀ (n : ℕ) (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [ChartedSpace (V n) G]
    [LieGroup 𝓘(ℂ, V n) ω G], stein n G →
    (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) →
    (separatesIdentity (G := G) (n := n) ↔
    compactOpenDense (G := G) (n := n) ∧ envelopeSeminorms (G := G) (n := n))) := by
  intro h1 h2 n G _ _ _ _ _ _ _ hstein hcg
  constructor
  · intro hsep
    by_cases hcomp : CompactSpace G
    · exact ⟨compact_compactOpenDense, compact_envelopeSeminorms⟩
    · have hsepAll := separatesAll_of_separatesIdentity hsep
      have : Small.{0} G := small_of_secondCountable_t2
      let G₀ : Type := Shrink.{0} G
      let e_eq : G ≃ G₀ := equivShrink G
      let _ : TopologicalSpace G₀ := TopologicalSpace.induced e_eq.symm inferInstance
      let e : G ≃ₜ G₀ :=
        { toEquiv := e_eq
          continuous_toFun :=
            continuous_induced_rng.mpr (by simpa [Function.comp] using continuous_id)
          continuous_invFun := continuous_induced_dom }
      let _ : Group G₀ := e_eq.symm.group
      let φ : G ≃* G₀ :=
        { toEquiv := e_eq
          map_mul' := fun x y => by
            change e_eq (x * y) = e_eq (e_eq.symm (e_eq x) * e_eq.symm (e_eq y))
            simp }
      have hφe : ∀ x, φ x = e x := fun _ => rfl
      have hφsymm : ∀ y, φ.symm y = e.symm y := fun _ => rfl
      have : IsTopologicalGroup G₀ :=
        { continuous_mul := by
            have h : Continuous (fun p : G₀ × G₀ => e (e.symm p.1 * e.symm p.2)) :=
              e.continuous.comp ((e.symm.continuous.comp continuous_fst).mul
                (e.symm.continuous.comp continuous_snd))
            exact h
          continuous_inv := e.continuous.comp (continuous_inv.comp e.symm.continuous) }
      have : T2Space G₀ := T2Space.of_injective_continuous e.symm.injective e.symm.continuous
      have : SecondCountableTopology G₀ := e.symm.isInducing.secondCountableTopology
      let _ : ChartedSpace (V n) G₀ :=
        { atlas := (fun ψ : OpenPartialHomeomorph G (V n) =>
            e.symm.toOpenPartialHomeomorph.trans ψ) '' atlas (V n) G
          chartAt := fun y => e.symm.toOpenPartialHomeomorph.trans (chartAt (V n) (e.symm y))
          mem_chart_source := fun y => by simp [mem_chart_source]
          chart_mem_atlas := fun y => ⟨chartAt (V n) (e.symm y), chart_mem_atlas _ _, rfl⟩ }
      have he_smooth : ContMDiff 𝓘(ℂ, V n) 𝓘(ℂ, V n) ω e := by
        intro x
        rw [contMDiffAt_iff]
        refine ⟨e.continuous.continuousAt, ?_⟩
        have hmem : (extChartAt 𝓘(ℂ, V n) x) x ∈ (extChartAt 𝓘(ℂ, V n) x).target :=
          (extChartAt 𝓘(ℂ, V n) x).map_source (mem_extChartAt_source x)
        have hopen : IsOpen (extChartAt 𝓘(ℂ, V n) x).target := isOpen_extChartAt_target x
        have hchart : ∀ u : G,
            (extChartAt 𝓘(ℂ, V n) (e x)) (e u) = (extChartAt 𝓘(ℂ, V n) x) u := fun u => by
          change (chartAt (V n) (e.symm (e x))) (e.symm (e u)) = (chartAt (V n) x) u
          simp
        refine (contDiffWithinAt_id (s := range (𝓘(ℂ, V n)))
          (x := extChartAt 𝓘(ℂ, V n) x x)).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
          simp only [Function.comp_apply, id_eq]
          rw [hchart]
          exact (extChartAt 𝓘(ℂ, V n) x).right_inv hz
        · simp only [Function.comp_apply, id_eq]
          rw [hchart]
          exact (extChartAt 𝓘(ℂ, V n) x).right_inv hmem
      have hes_smooth : ContMDiff 𝓘(ℂ, V n) 𝓘(ℂ, V n) ω e.symm := by
        intro y
        rw [contMDiffAt_iff]
        refine ⟨e.symm.continuous.continuousAt, ?_⟩
        have hmem : (extChartAt 𝓘(ℂ, V n) y) y ∈ (extChartAt 𝓘(ℂ, V n) y).target :=
          (extChartAt 𝓘(ℂ, V n) y).map_source (mem_extChartAt_source y)
        have hopen : IsOpen (extChartAt 𝓘(ℂ, V n) y).target := isOpen_extChartAt_target y
        have hchart : ∀ z : V n,
            (extChartAt 𝓘(ℂ, V n) (e.symm y)) (e.symm ((extChartAt 𝓘(ℂ, V n) y).symm z)) =
              (extChartAt 𝓘(ℂ, V n) y) ((extChartAt 𝓘(ℂ, V n) y).symm z) := fun z => by
          change (chartAt (V n) (e.symm y))
              (e.symm (e ((chartAt (V n) (e.symm y)).symm z))) =
            (chartAt (V n) (e.symm y))
              (e.symm (e ((chartAt (V n) (e.symm y)).symm z)))
          rfl
        refine (contDiffWithinAt_id (s := range (𝓘(ℂ, V n)))
          (x := extChartAt 𝓘(ℂ, V n) y y)).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
          simp only [Function.comp_apply, id_eq]
          rw [hchart]
          exact (extChartAt 𝓘(ℂ, V n) y).right_inv hz
        · simp only [Function.comp_apply, id_eq]
          rw [hchart]
          exact (extChartAt 𝓘(ℂ, V n) y).right_inv hmem
      have he_mdiff : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ, V n) e := he_smooth.mdifferentiable (by simp)
      have hes_mdiff : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ, V n) e.symm :=
        hes_smooth.mdifferentiable (by simp)
      have : LieGroup 𝓘(ℂ, V n) ω G₀ :=
        { compatible := by
            intro φ' ψ' hφ' hψ'
            rcases hφ' with ⟨φ₀, hφ₀, rfl⟩
            rcases hψ' with ⟨ψ₀, hψ₀, rfl⟩
            have hcomp : φ₀.symm.trans ψ₀ ∈ contDiffGroupoid ω 𝓘(ℂ, V n) :=
              HasGroupoid.compatible hφ₀ hψ₀
            refine (contDiffGroupoid ω 𝓘(ℂ, V n)).mem_of_eqOnSource' _ _ hcomp ⟨?_, ?_⟩
            · ext z
              simp
            · intro z _
              simp
          contMDiff_mul := by
            have h1 : ContMDiff (𝓘(ℂ, V n).prod 𝓘(ℂ, V n)) (𝓘(ℂ, V n).prod 𝓘(ℂ, V n)) ω
                (fun p : G₀ × G₀ => (e.symm p.1, e.symm p.2)) :=
              (hes_smooth.comp contMDiff_fst).prodMk (hes_smooth.comp contMDiff_snd)
            exact he_smooth.comp ((contMDiff_mul (I := 𝓘(ℂ, V n)) (n := ω) (G := G)).comp h1)
          contMDiff_inv :=
            he_smooth.comp ((contMDiff_inv (I := 𝓘(ℂ, V n)) (n := ω) (G := G)).comp hes_smooth) }
      have hnotcomp₀ : ¬ CompactSpace G₀ := by
        intro hc₀
        apply hcomp
        rw [← isCompact_univ_iff]
        have hrange : Set.range e.symm = Set.univ := e.symm.surjective.range_eq
        rw [← hrange]
        exact isCompact_range e.symm.continuous
      have hmdiff_iff : ∀ f : G → ℂ,
          MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) (f ∘ e.symm) ↔ MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f := by
        intro f
        constructor
        · intro hf
          have : f = (f ∘ e.symm) ∘ e := by funext x; simp
          rw [this]
          exact hf.comp he_mdiff
        · intro hf
          exact hf.comp hes_mdiff
      have hexp_iff : ∀ f : G → ℂ,
          expType (G := G₀) (n := n) (f ∘ e.symm) ↔ expType (G := G) (n := n) f := by
        intro f
        constructor
        · rintro ⟨hfd, w, hw⟩
          refine ⟨(hmdiff_iff f).mp hfd, pullWeight φ e hφe w, fun x => ?_⟩
          simpa [pullWeight] using hw (e x)
        · rintro ⟨hfd, w, hw⟩
          refine ⟨(hmdiff_iff f).mpr hfd, pullWeight φ.symm e.symm hφsymm w, fun y => ?_⟩
          simpa [pullWeight] using hw (e.symm y)
      have hstein₀ : stein n G₀ := by
        constructor
        · intro K hK
          have hKe : IsCompact (e.symm '' K) := hK.image e.symm.continuous
          have hhe : IsCompact (holHull (n := n) (e.symm '' K)) := hstein.1 (e.symm '' K) hKe
          have hsub : holHull (G := G₀) (n := n) K =
              e '' holHull (G := G) (n := n) (e.symm '' K) := by
            ext y
            simp only [holHull, mem_ofPred_eq, mem_image]
            constructor
            · intro hy
              refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
              intro f hf
              obtain ⟨z, hzK, hle⟩ := hy (f ∘ e.symm) ((hmdiff_iff f).mpr hf)
              exact ⟨e.symm z, ⟨z, hzK, rfl⟩, hle⟩
            · rintro ⟨x, hx, rfl⟩ f hf
              have hfe : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) (f ∘ e) := hf.comp he_mdiff
              obtain ⟨w, ⟨z, hzK, rfl⟩, hle⟩ := hx (f ∘ e) hfe
              exact ⟨z, hzK, by simpa using hle⟩
          rw [hsub]
          exact hhe.image e.continuous
        · intro x y hxy
          have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
          obtain ⟨f, hf, hfx⟩ := hstein.2 (e.symm x) (e.symm y) hne
          exact ⟨f ∘ e.symm, (hmdiff_iff f).mpr hf, hfx⟩
      have hcg₀ : ∃ K : Set G₀, IsCompact K ∧ Subgroup.closure K = ⊤ := by
        rcases hcg with ⟨K, hK, hcl⟩
        refine ⟨e '' K, hK.image e.continuous, ?_⟩
        rw [eq_top_iff]
        intro y _
        have hmem : e.symm y ∈ Subgroup.closure K := by rw [hcl]; trivial
        have hmap : φ (e.symm y) ∈ Subgroup.map φ.toMonoidHom (Subgroup.closure K) :=
          ⟨e.symm y, hmem, rfl⟩
        rw [MonoidHom.map_closure] at hmap
        have himg : (φ.toMonoidHom '' K) = e '' K := rfl
        rw [himg] at hmap
        simpa [hφe] using hmap
      have hsep₀ : ∀ x y : G₀, x ≠ y → ∃ f : G₀ → ℂ, expType (n := n) f ∧ f x ≠ f y := by
        intro x y hxy
        have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
        obtain ⟨f, hf, hfx⟩ := hsepAll (e.symm x) (e.symm y) hne
        exact ⟨f ∘ e.symm, (hexp_iff f).mpr hf, hfx⟩
      have hdense₀ : compactOpenDense (G := G₀) (n := n) :=
        h1 n G₀ hnotcomp₀ hstein₀ hcg₀ hsep₀
      have henv₀ : envelopeSeminorms (G := G₀) (n := n) :=
        h2 n G₀ hnotcomp₀ hstein₀ hcg₀ hsep₀
      constructor
      · intro f hf K hK ε hε
        obtain ⟨h, hh, happrox⟩ := hdense₀ (f ∘ e.symm) ((hmdiff_iff f).mpr hf)
          (e '' K) (hK.image e.continuous) ε hε
        have hhe : expType (G := G) (n := n) (h ∘ e) := by
          have : (h ∘ e) ∘ e.symm = h := by funext y; simp
          exact (hexp_iff (h ∘ e)).mp (by simpa [this] using hh)
        refine ⟨h ∘ e, hhe, fun x hxK => ?_⟩
        simpa using happrox (e x) ⟨x, hxK, rfl⟩
      · intro p hpmul hpbound
        have hmem_to : ∀ f : expAlgebra (G := G₀) (n := n),
            (f.1 ∘ e) ∈ expAlgebra (G := G) (n := n) := by
          intro f
          have hf_exp : expType (G := G₀) (n := n) f.1 := expType_of_mem_expAlgebra f.2
          have hfe : expType (G := G) (n := n) (f.1 ∘ e) := by
            have : (f.1 ∘ e) ∘ e.symm = f.1 := by funext y; simp
            exact (hexp_iff (f.1 ∘ e)).mp (by simpa [this] using hf_exp)
          exact Algebra.subset_adjoin hfe
        have hmem_from : ∀ f : expAlgebra (G := G) (n := n),
            (f.1 ∘ e.symm) ∈ expAlgebra (G := G₀) (n := n) := by
          intro f
          have hf_exp : expType (G := G) (n := n) f.1 := expType_of_mem_expAlgebra f.2
          exact Algebra.subset_adjoin ((hexp_iff f.1).mpr hf_exp)
        let Ψ : expAlgebra (G := G₀) (n := n) →ₗ[ℂ] expAlgebra (G := G) (n := n) :=
          { toFun := fun f => ⟨f.1 ∘ e, hmem_to f⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let p₀ : Seminorm ℂ (expAlgebra (G := G₀) (n := n)) := p.comp Ψ
        have hp₀_mul : ∀ f g, p₀ (f * g) ≤ p₀ f * p₀ g := fun f g => hpmul (Ψ f) (Ψ g)
        have hp₀_bound : ∀ w : Weight G₀, ∃ C : ℝ, 0 < C ∧ ∀ f : expAlgebra (G := G₀) (n := n),
            (∀ y, ‖(f : G₀ → ℂ) y‖ ≤ w.val y) → p₀ f ≤ C := by
          intro w
          obtain ⟨C, hCpos, hC⟩ := hpbound (pullWeight φ e hφe w)
          refine ⟨C, hCpos, fun f hf => hC (Ψ f) fun x => ?_⟩
          exact hf (e x)
        obtain ⟨K₀, hK₀, hK₀ne, C, hCpos, hdom⟩ := henv₀ p₀ hp₀_mul hp₀_bound
        refine ⟨e.symm '' K₀, hK₀.image e.symm.continuous, hK₀ne.image e.symm,
          C, hCpos, fun f => ?_⟩
        let f₀ : expAlgebra (G := G₀) (n := n) := ⟨f.1 ∘ e.symm, hmem_from f⟩
        have hΨf₀ : Ψ f₀ = f := by
          apply Subtype.ext
          funext x
          simp [Ψ, f₀]
        obtain ⟨y, hyK₀, hle⟩ := hdom f₀
        refine ⟨e.symm y, ⟨y, hyK₀, rfl⟩, ?_⟩
        have hp₀_eq : p₀ f₀ = p f := by
          change p (Ψ f₀) = p f
          rw [hΨf₀]
        rw [← hp₀_eq]
        exact hle
  · rintro ⟨hdense, _⟩
    exact separatesIdentity_of_compactOpenDense hstein hdense

end OMA.R_arxiv_2002_03617_R1
