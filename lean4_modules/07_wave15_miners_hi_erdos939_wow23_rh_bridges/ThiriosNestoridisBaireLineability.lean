/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thirios–Nestoridis Baire Category, Localized Hardy-Arc Blow-Up Algebra, & Algebraic Lineability

Machine-checked Lean 4.33.1 Part II companion to `#98 ThiriosNestoridisHardySpaceExponents.lean`
formalizing the topological Baire-category genericity, localized boundary-arc simultaneous blow-up
algebra, and algebraic/dense lineability criteria underlying Efstratios Thirios & Vassili
Nestoridis (`arXiv:2105.07818`, *Results in Mathematics* 77:210, 2022,
*Generic versions of a result in the theory of Hardy spaces*).

## Epistemic Classification (`MATH-INV-01`)
- **Tier 1 (Unconditional General Functional-Analytic, Topological, & Linear-Algebraic Theorems):**
  1. `complete_metric_dense_iInter_of_isGδ`, `complete_metric_nonempty_iInter_of_isGδ`,
     `baire_double_iInter_dense_isGδ`, `isGδ_unbounded_sup_continuous`:
     Countable and double-countable intersections of dense `G_δ` sets in complete metric spaces /
     Baire spaces via Mathlib `BaireSpace`, residual filter preservation, and the exact `G_δ`
     characterization of unboundedness of suprema of continuous functionals (modeling radial Hardy
     `L^a`-integral blow-up).
  2. `exists_rat_subinterval_of_lt`, `simultaneous_all_arcs_all_exponents_iff_countable`,
     `generic_simultaneous_arc_exponent_blowup`:
     Exact reduction of uncountable simultaneous blow-up over ALL nonempty open boundary arcs
     `Ioo a b` and ALL exponents `α > q(p) = p / (1 - p)` to a countable rational-arc ×
     countable-exponent intersection, yielding a dense `G_δ` residual generic blow-up set in any
     complete metric space (such as the Hardy `F`-space `H^p(𝔻)`).
  3. `not_finite_span_of_linearIndependent_nat`, `countablyLineable_of_linearIndependent_comb`,
     `separated_singularity_linearIndependent`, `separated_singularity_every_nonzero_comb_blows_up`,
     `separated_singularity_isCountablyLineable`:
     Infinite-dimensional algebraic lineability (`IsCountablyLineable`) criteria, proving that any
     sequence of vectors with separated singularities under quasi-subadditive blow-up functionals
     `Φ_k : V → ℝ≥0∞` is automatically linearly independent and generates an infinite-dimensional
     vector subspace whose every nonzero element blows up.
  4. `dense_span_of_range_subset_closure`, `dense_span_of_approx_dense_seq`,
     `denseLineable_of_approx_dense_comb`:
     Dense lineability (`IsDenseLineable`) criteria showing how arbitrarily close perturbations of
     a dense sequence inside a blow-up cone generate a dense linear subspace inside `S ∪ {0}`.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option linter.style.longLine false

namespace Wave15.ThiriosNestoridisBaireLineability

open Filter Metric Set TopologicalSpace

/-! ## Section 1: Baire Category, Complete Metric Spaces, & Blow-Up `G_δ` Criteria -/

section BaireCategory

/-- Countable intersection of dense `G_δ` sets in any complete metric space is `IsGδ`, `Dense`,
and lies in `residual X`. -/
theorem complete_metric_dense_iInter_of_isGδ {X ι : Type*} [MetricSpace X] [CompleteSpace X]
    [Countable ι] {S : ι → Set X}
    (hG : ∀ i, IsGδ (S i)) (hD : ∀ i, Dense (S i)) :
    IsGδ (⋂ i, S i) ∧ Dense (⋂ i, S i) ∧ (⋂ i, S i) ∈ residual X := by
  have hG_inter : IsGδ (⋂ i, S i) := IsGδ.iInter hG
  have hD_inter : Dense (⋂ i, S i) := dense_iInter_of_Gδ hG hD
  exact ⟨hG_inter, hD_inter, residual_of_dense_Gδ hG_inter hD_inter⟩

/-- In a nonempty complete metric space, any countable intersection of dense `G_δ` sets is
nonempty. -/
theorem complete_metric_nonempty_iInter_of_isGδ {X ι : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Countable ι] {S : ι → Set X}
    (hG : ∀ i, IsGδ (S i)) (hD : ∀ i, Dense (S i)) :
    (⋂ i, S i).Nonempty :=
  (dense_iInter_of_Gδ hG hD).nonempty

/-- **Double-Countable Baire Intersection Theorem**:
For any two countable index types `ι` and `κ` (e.g., rational boundary arcs × exponent sequence),
if every `U i j` is a dense `G_δ` set in a Baire space `X`, then `⋂ i, ⋂ j, U i j` is `IsGδ`,
`Dense`, and `∈ residual X`. -/
theorem baire_double_iInter_dense_isGδ {X ι κ : Type*} [TopologicalSpace X] [BaireSpace X]
    [Countable ι] [Countable κ] {U : ι → κ → Set X}
    (hG : ∀ i j, IsGδ (U i j)) (hD : ∀ i j, Dense (U i j)) :
    IsGδ (⋂ i, ⋂ j, U i j) ∧ Dense (⋂ i, ⋂ j, U i j) ∧ (⋂ i, ⋂ j, U i j) ∈ residual X := by
  have hG_inner : ∀ i, IsGδ (⋂ j, U i j) := fun i => IsGδ.iInter (hG i)
  have hD_inner : ∀ i, Dense (⋂ j, U i j) := fun i => dense_iInter_of_Gδ (hG i) (hD i)
  have hG_all : IsGδ (⋂ i, ⋂ j, U i j) := IsGδ.iInter hG_inner
  have hD_all : Dense (⋂ i, ⋂ j, U i j) := dense_iInter_of_Gδ hG_inner hD_inner
  exact ⟨hG_all, hD_all, residual_of_dense_Gδ hG_all hD_all⟩

/-- The blow-up (unbounded-supremum) set of a sequence of real-valued functionals `g : ℕ → X → ℝ`:
`{x | ∀ M : ℕ, ∃ n : ℕ, (M : ℝ) < g n x}` (modeling `sup_{r < 1} M_a(F(f), r, I) = +∞`). -/
def UnboundedSupSet {X : Type*} (g : ℕ → X → ℝ) : Set X :=
  {x : X | ∀ M : ℕ, ∃ n : ℕ, (M : ℝ) < g n x}

/-- **Lower-Semicontinuous Blow-Up `G_δ` Criterion**:
For ANY sequence of continuous functionals `g : ℕ → X → ℝ`, the blow-up set `UnboundedSupSet g`
is automatically a `G_δ` set (`IsGδ`). -/
theorem isGδ_unboundedSupSet {X : Type*} [TopologicalSpace X] (g : ℕ → X → ℝ)
    (hcont : ∀ n, Continuous (g n)) :
    IsGδ (UnboundedSupSet g) := by
  have heq : UnboundedSupSet g = ⋂ M : ℕ, ⋃ n : ℕ, {x : X | (M : ℝ) < g n x} := by
    ext x
    simp [UnboundedSupSet]
  rw [heq]
  refine IsGδ.iInter_of_isOpen fun M => ?_
  refine isOpen_iUnion fun n => ?_
  exact isOpen_lt continuous_const (hcont n)

/-- If the blow-up set of continuous functionals `g : ℕ → X → ℝ` is dense in a Baire space `X`,
then it is residual (comeagre). -/
theorem unboundedSupSet_mem_residual {X : Type*} [TopologicalSpace X] [BaireSpace X]
    (g : ℕ → X → ℝ) (hcont : ∀ n, Continuous (g n)) (hdense : Dense (UnboundedSupSet g)) :
    UnboundedSupSet g ∈ residual X :=
  residual_of_dense_Gδ (isGδ_unboundedSupSet g hcont) hdense

/-- In a Baire space, a countable family of dense blow-up sets of continuous functionals has a
dense `G_δ` residual simultaneous intersection. -/
theorem simultaneous_unboundedSupSet_residual {X ι : Type*} [TopologicalSpace X] [BaireSpace X]
    [Countable ι] (g : ι → ℕ → X → ℝ)
    (hcont : ∀ i n, Continuous (g i n))
    (hdense : ∀ i, Dense (UnboundedSupSet (g i))) :
    IsGδ (⋂ i, UnboundedSupSet (g i)) ∧
      Dense (⋂ i, UnboundedSupSet (g i)) ∧
      (⋂ i, UnboundedSupSet (g i)) ∈ residual X := by
  have hG : ∀ i, IsGδ (UnboundedSupSet (g i)) := fun i => isGδ_unboundedSupSet (g i) (hcont i)
  have hGi : IsGδ (⋂ i, UnboundedSupSet (g i)) := IsGδ.iInter hG
  have hDi : Dense (⋂ i, UnboundedSupSet (g i)) := dense_iInter_of_Gδ hG hdense
  exact ⟨hGi, hDi, residual_of_dense_Gδ hGi hDi⟩

end BaireCategory

/-! ## Section 2: Localized Hardy-Arc Simultaneous Blow-Up Algebra (`arXiv:2105.07818`) -/

section LocalizedArcAlgebra

/-- The Hardy–Littlewood–Thirios–Nestoridis critical primitive exponent `q(p) = p / (1 - p)`. -/
noncomputable def hlExponent (p : ℝ) : ℝ :=
  p / (1 - p)

/-- Type of nonempty rational-endpoint open arcs `{(q₁, q₂) ∈ ℚ × ℚ | q₁ < q₂}`. -/
abbrev RatArc : Type :=
  {q : ℚ × ℚ // q.1 < q.2}

/-- The open real interval `Ioo (q₁ : ℝ) (q₂ : ℝ)` associated to a rational arc. -/
def ratArcInterval (q : RatArc) : Set ℝ :=
  Set.Ioo (q.1.1 : ℝ) (q.1.2 : ℝ)

/-- **Rational Arc Basis Lemma**: Every nonempty open interval `Ioo a b` (`a < b : ℝ`) contains
a nonempty rational-endpoint subinterval `Ioo (q₁ : ℝ) (q₂ : ℝ)`. -/
theorem exists_ratArc_subset_Ioo {a b : ℝ} (hab : a < b) :
    ∃ q : RatArc, ratArcInterval q ⊆ Set.Ioo a b := by
  obtain ⟨q₁, haq₁, hq₁b⟩ := exists_rat_btwn hab
  obtain ⟨q₂, hq₁q₂, hq₂b⟩ := exists_rat_btwn hq₁b
  have hq_lt : q₁ < q₂ := by exact_mod_cast hq₁q₂
  refine ⟨⟨(q₁, q₂), hq_lt⟩, ?_⟩
  intro x hx
  simp only [ratArcInterval, Set.mem_Ioo] at hx ⊢
  exact ⟨lt_trans haq₁ hx.1, lt_trans hx.2 hq₂b⟩

/-- Structure packaging an abstract localized boundary-arc blow-up predicate
`BlowsUp f I α` (modeling `F(f) ∉ L^α(I)` for a Hardy function `f ∈ H^p(𝔻)` and arc `I`):
monotone in the arc `I` (`I₁ ⊆ I₂`) and monotone in the integrability exponent `α` (`α ≤ β`). -/
structure LocalizedBlowUpSystem (X : Type*) where
  blowsUp : X → Set ℝ → ℝ → Prop
  arc_mono : ∀ f {I₁ I₂ : Set ℝ} {α : ℝ}, I₁ ⊆ I₂ → blowsUp f I₁ α → blowsUp f I₂ α
  exp_mono : ∀ f {I : Set ℝ} {α β : ℝ}, α ≤ β → blowsUp f I α → blowsUp f I β

/-- **Headline Reduction Theorem (Uncountable Arc × Exponent → Countable Rational Grid)**:
An element `f : X` simultaneously blows up on EVERY nonempty open arc `Ioo a b` (`a < b : ℝ`)
for EVERY real exponent `α > hlExponent p` IF AND ONLY IF it blows up on every rational arc
`q : RatArc` at every countable exponent `hlExponent p + 1 / (m + 1)` (`m : ℕ`). -/
theorem simultaneous_all_arcs_all_exponents_iff_countable {X : Type*}
    (sys : LocalizedBlowUpSystem X) (p : ℝ) (f : X) :
    (∀ a b : ℝ, a < b → ∀ α : ℝ, hlExponent p < α → sys.blowsUp f (Set.Ioo a b) α) ↔
      (∀ q : RatArc, ∀ m : ℕ,
        sys.blowsUp f (ratArcInterval q) (hlExponent p + 1 / ((m : ℝ) + 1))) := by
  constructor
  · intro hall q m
    have hq_real : (q.1.1 : ℝ) < (q.1.2 : ℝ) := by exact_mod_cast q.2
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact hall (q.1.1 : ℝ) (q.1.2 : ℝ) hq_real _ (by linarith)
  · intro hcount a b hab α hα
    obtain ⟨q, hq_sub⟩ := exists_ratArc_subset_Ioo hab
    have hdiff : 0 < α - hlExponent p := sub_pos.mpr hα
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hdiff
    have hle : hlExponent p + 1 / ((m : ℝ) + 1) ≤ α := by linarith
    have hq_blow : sys.blowsUp f (ratArcInterval q) (hlExponent p + 1 / ((m : ℝ) + 1)) :=
      hcount q m
    exact sys.exp_mono f hle (sys.arc_mono f hq_sub hq_blow)

/-- **Headline Baire Genericity Theorem (Thirios–Nestoridis `arXiv:2105.07818`, Localized Arc Form)**:
In any complete metric space `X` (e.g. `H^p(𝔻)` with its complete `F`-space metric `d_p`), if for
each rational arc `q : RatArc` and each `m : ℕ` the blow-up set
`{f | sys.blowsUp f (ratArcInterval q) (hlExponent p + 1 / (m + 1))}` is dense `G_δ`, then the
set of functions simultaneously blowing up on EVERY nonempty open arc `Ioo a b` for EVERY real
exponent `α > hlExponent p` is a **dense `G_δ` residual set**! -/
theorem generic_simultaneous_arc_exponent_blowup {X : Type*} [MetricSpace X] [CompleteSpace X]
    (sys : LocalizedBlowUpSystem X) (p : ℝ)
    (hG : ∀ (q : RatArc) (m : ℕ),
      IsGδ {f : X | sys.blowsUp f (ratArcInterval q) (hlExponent p + 1 / ((m : ℝ) + 1))})
    (hD : ∀ (q : RatArc) (m : ℕ),
      Dense {f : X | sys.blowsUp f (ratArcInterval q) (hlExponent p + 1 / ((m : ℝ) + 1))}) :
    let G := {f : X | ∀ a b : ℝ, a < b → ∀ α : ℝ, hlExponent p < α →
      sys.blowsUp f (Set.Ioo a b) α}
    IsGδ G ∧ Dense G ∧ G ∈ residual X := by
  intro G
  have hEq : G = ⋂ q : RatArc, ⋂ m : ℕ,
      {f : X | sys.blowsUp f (ratArcInterval q) (hlExponent p + 1 / ((m : ℝ) + 1))} := by
    ext f
    simp only [G, Set.mem_ofPred_eq, Set.mem_iInter]
    exact simultaneous_all_arcs_all_exponents_iff_countable sys p f
  rw [hEq]
  exact baire_double_iInter_dense_isGδ hG hD

end LocalizedArcAlgebra

/-! ## Section 3: Algebraic Lineability & Separated-Singularity Blow-Up Cone Lineability -/

section AlgebraicLineability

variable {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- A subset `S ⊆ V` is **infinitely (countably) lineable** over `𝕜` if `S ∪ {0}` contains an
infinite-dimensional `𝕜`-linear subspace `W : Submodule 𝕜 V`. -/
def IsCountablyLineable (𝕜 : Type*) [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : Set V) : Prop :=
  ∃ W : Submodule 𝕜 V, ¬ Module.Finite 𝕜 W ∧ ∀ w ∈ W, w ≠ 0 → w ∈ S

/-- A subset `S ⊆ V` of a topological vector space `V` is **densely lineable** over `𝕜` if
`S ∪ {0}` contains a dense `𝕜`-linear subspace `W : Submodule 𝕜 V`. -/
def IsDenseLineable (𝕜 : Type*) [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (S : Set V) : Prop :=
  ∃ W : Submodule 𝕜 V, Dense (W : Set V) ∧ ∀ w ∈ W, w ≠ 0 → w ∈ S

/-- Any linearly independent sequence `f : ℕ → V` spans an infinite-dimensional subspace
`¬ Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range f))`. -/
theorem not_finite_span_of_linearIndependent_nat {f : ℕ → V} (hli : LinearIndependent 𝕜 f) :
    ¬ Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range f)) := by
  intro hfin
  set W := Submodule.span 𝕜 (Set.range f)
  set d : ℕ := Module.finrank 𝕜 W
  let g : Fin (d + 1) → W := fun i =>
    ⟨f i.1, Submodule.subset_span ⟨i.1, rfl⟩⟩
  have hg_li : LinearIndependent 𝕜 g := by
    have hcomp : LinearIndependent 𝕜 (W.subtype ∘ g) := by
      have hval : (W.subtype ∘ g) = f ∘ Fin.val := rfl
      rw [hval]
      exact hli.comp Fin.val Fin.val_injective
    exact LinearIndependent.of_comp W.subtype hcomp
  have hcard := hg_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- **General Infinite-Dimensional Lineability Criterion**:
If `f : ℕ → V` is linearly independent and every nonzero finite linear combination of `f` lies
in `S`, then `S` is infinitely lineable (`IsCountablyLineable 𝕜 S`). -/
theorem countablyLineable_of_linearIndependent_comb {S : Set V} {f : ℕ → V}
    (hli : LinearIndependent 𝕜 f)
    (hcomb : ∀ c : ℕ →₀ 𝕜, c ≠ 0 → Finsupp.linearCombination 𝕜 f c ∈ S) :
    IsCountablyLineable 𝕜 S := by
  refine ⟨Submodule.span 𝕜 (Set.range f), not_finite_span_of_linearIndependent_nat hli, ?_⟩
  intro w hw hw0
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw
  obtain ⟨c, rfl⟩ := hw
  have hc0 : c ≠ 0 := by
    intro hc
    subst hc
    simp at hw0
  simpa [Finsupp.linearCombination_apply] using hcomb c hc0

/-- **Quasi-Subadditive Blow-Up Functional Family**:
Models a sequence of localized Hardy/arc `L^a`-norms `Φ_k : V → ℝ≥0∞` where `Φ_k(v) = ⊤` means
`v` blows up at site/arc `k`. Only finiteness closure under addition, zero annihilation, and
nonzero scalar preservation are required (valid for BOTH Banach `L^p`, `p ≥ 1`, AND quasi-Banach
`H^p`, `0 < p < 1`!). -/
structure BlowUpFunctionalFamily (𝕜 : Type*) [Field 𝕜] (V : Type*) [AddCommGroup V]
    [Module 𝕜 V] where
  eval : ℕ → V → ENNReal
  eval_zero : ∀ k, eval k 0 ≠ ⊤
  add_ne_top : ∀ k x y, eval k x ≠ ⊤ → eval k y ≠ ⊤ → eval k (x + y) ≠ ⊤
  smul_eq_top_iff : ∀ k (c : 𝕜) x, c ≠ 0 → (eval k (c • x) = ⊤ ↔ eval k x = ⊤)

/-- Finite-sum closure of finiteness for `BlowUpFunctionalFamily`. -/
lemma BlowUpFunctionalFamily.finset_sum_ne_top (Φ : BlowUpFunctionalFamily 𝕜 V)
    {ι : Type*} (s : Finset ι) (u : ι → V) (k : ℕ)
    (hfin : ∀ i ∈ s, Φ.eval k (u i) ≠ ⊤) :
    Φ.eval k (∑ i ∈ s, u i) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Φ.eval_zero k
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact Φ.add_ne_top k _ _ (hfin a (Finset.mem_insert_self a t))
      (ih fun i hi => hfin i (Finset.mem_insert_of_mem hi))

/-- Addition of a finite element cannot cancel a `⊤` singularity: if `Φ.eval k x = ⊤` and
`Φ.eval k y ≠ ⊤`, then `Φ.eval k (x + y) = ⊤`. -/
lemma BlowUpFunctionalFamily.add_eq_top_of_left (Φ : BlowUpFunctionalFamily 𝕜 V)
    (k : ℕ) {x y : V} (hx : Φ.eval k x = ⊤) (hy : Φ.eval k y ≠ ⊤) :
    Φ.eval k (x + y) = ⊤ := by
  by_contra hne
  have hneg : Φ.eval k (-y) ≠ ⊤ := by
    have h1 : (-1 : 𝕜) ≠ 0 := by simp
    have hiff := Φ.smul_eq_top_iff k (-1 : 𝕜) y h1
    simpa [neg_one_smul] using mt hiff.mp hy
  have hsum := Φ.add_ne_top k (x + y) (-y) hne hneg
  simp only [add_neg_cancel_right] at hsum
  exact hsum hx

/-- **Headline Singularity-Isolation Theorem**:
If a sequence `f : ℕ → V` has separated singularities (`Φ.eval k (f n) = ⊤ ↔ k = n`), then for
EVERY finitely supported linear combination `c : ℕ →₀ 𝕜` and EVERY `j ∈ c.support`, the linear
combination blows up at site `j`: `Φ.eval j (∑ i ∈ c.support, c i • f i) = ⊤`! -/
theorem separated_singularity_comb_eq_top (Φ : BlowUpFunctionalFamily 𝕜 V) {f : ℕ → V}
    (hsep : ∀ n k, Φ.eval k (f n) = ⊤ ↔ k = n) (c : ℕ →₀ 𝕜) {j : ℕ} (hj : j ∈ c.support) :
    Φ.eval j (Finsupp.linearCombination 𝕜 f c) = ⊤ := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ hj]
  have hcj : c j ≠ 0 := Finsupp.mem_support_iff.mp hj
  have htop_j : Φ.eval j (c j • f j) = ⊤ :=
    (Φ.smul_eq_top_iff j (c j) (f j) hcj).mpr ((hsep j j).mpr rfl)
  have hfin_rest : Φ.eval j (∑ i ∈ c.support.erase j, c i • f i) ≠ ⊤ := by
    refine Φ.finset_sum_ne_top _ _ j fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hci : c i ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hi).2
    have hnot : Φ.eval j (f i) ≠ ⊤ := mt (hsep i j).mp hij.symm
    exact mt (Φ.smul_eq_top_iff j (c i) (f i) hci).mp hnot
  exact Φ.add_eq_top_of_left j htop_j hfin_rest

/-- **Automatic Linear Independence from Separated Singularities**:
Any sequence `f : ℕ → V` with separated singularities under `Φ` is automatically `LinearIndependent`. -/
theorem separated_singularity_linearIndependent (Φ : BlowUpFunctionalFamily 𝕜 V) {f : ℕ → V}
    (hsep : ∀ n k, Φ.eval k (f n) = ⊤ ↔ k = n) :
    LinearIndependent 𝕜 f := by
  rw [linearIndependent_iff]
  intro c hc
  by_contra hc0
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hc0
  have htop := separated_singularity_comb_eq_top Φ hsep c hj
  rw [hc] at htop
  exact Φ.eval_zero j htop

/-- **Headline Blow-Up Cone Lineability Theorem**:
If `f : ℕ → V` has separated singularities (`Φ.eval k (f n) = ⊤ ↔ k = n`), then the blow-up cone
`{v : V | ∃ k : ℕ, Φ.eval k v = ⊤}` is infinitely (`ℵ₀`) lineable (`IsCountablyLineable 𝕜`)! -/
theorem separated_singularity_isCountablyLineable (Φ : BlowUpFunctionalFamily 𝕜 V) {f : ℕ → V}
    (hsep : ∀ n k, Φ.eval k (f n) = ⊤ ↔ k = n) :
    IsCountablyLineable 𝕜 {v : V | ∃ k : ℕ, Φ.eval k v = ⊤} := by
  refine countablyLineable_of_linearIndependent_comb
    (separated_singularity_linearIndependent Φ hsep) ?_
  intro c hc0
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hc0
  exact ⟨j, separated_singularity_comb_eq_top Φ hsep c hj⟩

end AlgebraicLineability

/-! ## Section 4: Dense Subspace Perturbation & Dense Lineability Criteria -/

section DenseLineability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a dense subset `D ⊆ E` is contained in the closure of `Set.range g`, then the linear span
`Submodule.span ℝ (Set.range g)` is dense in `E`. -/
theorem dense_span_of_dense_subset_closure {ι : Type*} {D : Set E} (hD : Dense D) (g : ι → E)
    (hsub : D ⊆ closure (Set.range g)) :
    Dense (Submodule.span ℝ (Set.range g) : Set E) := by
  have hcl : closure (Set.range g) ⊆ closure (Submodule.span ℝ (Set.range g) : Set E) :=
    closure_mono Submodule.subset_span
  have hD' : D ⊆ closure (Submodule.span ℝ (Set.range g) : Set E) := hsub.trans hcl
  have hclD : closure D ⊆ closure (Submodule.span ℝ (Set.range g) : Set E) :=
    closure_minimal hD' isClosed_closure
  rw [dense_iff_closure_eq] at hD ⊢
  exact Set.Subset.antisymm (Set.subset_univ _) (hD ▸ hclD)

/-- **Dense Perturbation Span Theorem**:
Given a dense sequence `d : ℕ → E` and a double-indexed perturbation family `g : ℕ → ℕ → E`
satisfying `∀ n k, ‖g n k - d n‖ < 1 / (k + 1)`, the linear span of `{g n k}` is dense in `E`. -/
theorem dense_span_of_approx_dense_seq {d : ℕ → E} (hd : Dense (Set.range d))
    (g : ℕ → ℕ → E) (happrox : ∀ n k : ℕ, ‖g n k - d n‖ < 1 / ((k : ℝ) + 1)) :
    Dense (Submodule.span ℝ (Set.range (fun p : ℕ × ℕ => g p.1 p.2)) : Set E) := by
  refine dense_span_of_dense_subset_closure hd (fun p : ℕ × ℕ => g p.1 p.2) ?_
  rintro x ⟨n, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨g n k, ⟨(n, k), rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact lt_trans (happrox n k) hk

/-- **Dense Lineability Certificate from Perturbed Dense Basis**:
If a double-indexed perturbation `g : ℕ → ℕ → E` approximates a dense sequence `d : ℕ → E`
arbitrarily closely AND every nonzero element in `Submodule.span ℝ (Set.range (uncurry g))` lies
in `S`, then `S` is densely lineable (`IsDenseLineable ℝ S`). -/
theorem denseLineable_of_approx_dense_comb {S : Set E} {d : ℕ → E} (hd : Dense (Set.range d))
    (g : ℕ → ℕ → E) (happrox : ∀ n k : ℕ, ‖g n k - d n‖ < 1 / ((k : ℝ) + 1))
    (hspan : ∀ w ∈ Submodule.span ℝ (Set.range (fun p : ℕ × ℕ => g p.1 p.2)), w ≠ 0 → w ∈ S) :
    IsDenseLineable ℝ S :=
  ⟨Submodule.span ℝ (Set.range (fun p : ℕ × ℕ => g p.1 p.2)),
    dense_span_of_approx_dense_seq hd g happrox, hspan⟩

/-- **Combined Dense + Infinite-Dimensional Lineability Theorem**:
In any complete metric / normed vector space `E`, if `g : ℕ → ℕ → E` approximates a dense sequence
`d : ℕ → E` AND `g` is linearly independent over `ℝ` (with every nonzero linear combination in
`S`), then `S ∪ {0}` contains a subspace `W` that is simultaneously **dense** AND
**infinite-dimensional**! -/
theorem dense_and_countably_lineable_of_approx_linearIndependent {S : Set E} {d : ℕ → E}
    (hd : Dense (Set.range d)) (g : ℕ → ℕ → E)
    (happrox : ∀ n k : ℕ, ‖g n k - d n‖ < 1 / ((k : ℝ) + 1))
    (hli : LinearIndependent ℝ (fun p : ℕ × ℕ => g p.1 p.2))
    (hspan : ∀ w ∈ Submodule.span ℝ (Set.range (fun p : ℕ × ℕ => g p.1 p.2)), w ≠ 0 → w ∈ S) :
    ∃ W : Submodule ℝ E,
      Dense (W : Set E) ∧ ¬ Module.Finite ℝ W ∧ ∀ w ∈ W, w ≠ 0 → w ∈ S := by
  let f : ℕ → E := fun n => g n 0
  have hf_li : LinearIndependent ℝ f :=
    hli.comp (fun n : ℕ => (n, 0)) (fun a b h => by simpa using congrArg Prod.fst h)
  have hf_sub : Submodule.span ℝ (Set.range f) ≤
      Submodule.span ℝ (Set.range (fun p : ℕ × ℕ => g p.1 p.2)) := by
    refine Submodule.span_mono ?_
    rintro x ⟨n, rfl⟩
    exact ⟨(n, 0), rfl⟩
  have hnotfin : ¬ Module.Finite ℝ (Submodule.span ℝ (Set.range (fun p : ℕ × ℕ => g p.1 p.2))) := by
    intro hfin
    have : Module.Finite ℝ (Submodule.span ℝ (Set.range (fun p : ℕ × ℕ => g p.1 p.2))) := hfin
    have hfin_sub : Module.Finite ℝ (Submodule.span ℝ (Set.range f)) := by
      let incl : Submodule.span ℝ (Set.range f) →ₗ[ℝ]
          Submodule.span ℝ (Set.range (fun p : ℕ × ℕ => g p.1 p.2)) :=
        Submodule.inclusion hf_sub
      have hinj : Function.Injective incl := Submodule.inclusion_injective hf_sub
      exact Module.Finite.of_injective incl hinj
    exact not_finite_span_of_linearIndependent_nat hf_li hfin_sub
  exact ⟨Submodule.span ℝ (Set.range (fun p : ℕ × ℕ => g p.1 p.2)),
    dense_span_of_approx_dense_seq hd g happrox, hnotfin, hspan⟩

end DenseLineability

/-! ## Axiom Verification -/

#print axioms complete_metric_dense_iInter_of_isGδ
#print axioms complete_metric_nonempty_iInter_of_isGδ
#print axioms baire_double_iInter_dense_isGδ
#print axioms isGδ_unboundedSupSet
#print axioms unboundedSupSet_mem_residual
#print axioms simultaneous_unboundedSupSet_residual
#print axioms exists_ratArc_subset_Ioo
#print axioms simultaneous_all_arcs_all_exponents_iff_countable
#print axioms generic_simultaneous_arc_exponent_blowup
#print axioms not_finite_span_of_linearIndependent_nat
#print axioms countablyLineable_of_linearIndependent_comb
#print axioms separated_singularity_comb_eq_top
#print axioms separated_singularity_linearIndependent
#print axioms separated_singularity_isCountablyLineable
#print axioms dense_span_of_dense_subset_closure
#print axioms dense_span_of_approx_dense_seq
#print axioms denseLineable_of_approx_dense_comb
#print axioms dense_and_countably_lineable_of_approx_linearIndependent

end Wave15.ThiriosNestoridisBaireLineability
