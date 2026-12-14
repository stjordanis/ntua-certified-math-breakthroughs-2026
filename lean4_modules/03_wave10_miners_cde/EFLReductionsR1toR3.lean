/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Machine-Checked Erdős–Faber–Lovász (EFL) Reductions R1, R2, R3 (General `n` & `n = 13`)

Formalizes and machine-checks Lemmas R1, R2, and R3 from Stylianos Iordanis's EFL `n = 13`
attack design (`open_research/efl13/DESIGN.md`, Daidalos Proposal WP3) in pure Lean 4.33.1:

- **Lemma R1 (`lemma_R1_linear_space_completion`)**: EFL holds on `n ≥ 1` vertices iff
  `χ'(L(F)) ≤ n` for every pairwise-linear family `F` of subsets of `Fin n` of size `≥ 3`,
  where `L(F) = F ∪ E₂(F)` is the linear-space completion.
- **Lemma R2 (`lemma_R2_minimal_counterexample`)**: If EFL fails at `n ≥ 1`, choosing `F` of
  minimum cardinality with `¬ EdgeColorable (L(F)) n` and `E* ⊆ L(F)` of minimum cardinality
  with `¬ EdgeColorable E* n` yields an `(n + 1)`-edge-colorable, edge-critical linear hypergraph
  with `δ(S(E*)) ≥ n` and `F ⊆ E*`.
- **Lemma R3 (`lemma_R3a_min_vdeg_ge_three`, `lemma_R3b_hereditary_excess_and_deg`,
  `lemma_R3c_odd_bounds`, `lemma_R3_n13`)**: Assuming EFL holds for `n - 1` (refereed L1 for
  `n = 13`: Romero–Alonso-Pecina 2014 / Kirchweger–Peitl–Szeider SAT 2023):
  (a) every vertex has `d_{H*}(v) ≥ 3`;
  (b) exact identity `d_{L(F)}(v) + exc_F(v) = n - 1` and hereditary bounds `exc_{F_r}(v) ≤ n - 4`
      (`≤ 9` at `n = 13`) and `d_{F_r}(v) ≤ (n - 1) / 2` (`≤ 6` at `n = 13`);
  (c) for odd `n ≥ 5` (in particular `n = 13`), `|F| ≥ 1` (via explicit `n`-coloring of `K_n`)
      and `3 ≤ |e| ≤ n - 3` (`3 ≤ |e| ≤ 10` at `n = 13`, via explicit `n`-coloring of `H_{n, n-2}`).

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.EFLReductionsR1toR3

open Finset

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite hypergraph `E` (a finset of vertex subsets) is *linear* if any two distinct edges
intersect in at most one vertex. -/
def IsLinear (E : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- Vertex degree of `v` in hypergraph `E`: number of edges of `E` containing `v`. -/
def vdeg (E : Finset (Finset V)) (v : V) : ℕ :=
  (E.filter fun e => v ∈ e).card

/-- Intersection degree of edge `e` in `E`: number of distinct edges of `E` sharing a vertex
with `e` (i.e., degree of `e` in the intersection graph `S(E)`). -/
def interDeg (E : Finset (Finset V)) (e : Finset V) : ℕ :=
  (E.filter fun f => f ≠ e ∧ (e ∩ f).Nonempty).card

/-- A `k`-coloring `c : Finset V → Fin k` is a proper edge coloring of `E` if any two distinct
intersecting edges of `E` receive distinct colors. -/
def IsProperEdgeColoring (E : Finset (Finset V)) (k : ℕ) (c : Finset V → Fin k) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂

/-- `EdgeColorable E k` states that `χ'(E) ≤ k`. -/
def EdgeColorable (E : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : Finset V → Fin k, IsProperEdgeColoring E k c

/-- A pairwise-linear family of large edges (`|e| ≥ 3`). -/
def IsLargeLinear (F : Finset (Finset V)) : Prop :=
  IsLinear F ∧ ∀ e ∈ F, 3 ≤ e.card

/-- Uncovered 2-edges `E₂(F)`: all 2-element subsets of `V` not contained in any edge of `F`. -/
def E2 (F : Finset (Finset V)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 2).filter fun p => ∀ e ∈ F, ¬ p ⊆ e

/-- Linear-space completion `L(F) = F ∪ E₂(F)`. -/
def linearCompletion (F : Finset (Finset V)) : Finset (Finset V) :=
  F ∪ E2 F

/-- Hereditary vertex excess `exc_F(v) = ∑_{e ∈ F, v ∈ e} (|e| - 2)`. -/
def exc (F : Finset (Finset V)) (v : V) : ℕ :=
  ∑ e ∈ F.filter (fun e => v ∈ e), (e.card - 2)

end Definitions

/-- The Erdős–Faber–Lovász property on `n` vertices. -/
def EFLHolds (n : ℕ) : Prop :=
  ∀ E : Finset (Finset (Fin n)), IsLinear E → EdgeColorable E n

/-! ## Basic Monotonicity, Greedy Extension, and Completion Properties -/

section Basics

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma isLinear_subset {E₁ E₂ : Finset (Finset V)} (hsub : E₁ ⊆ E₂) (hlin : IsLinear E₂) :
    IsLinear E₁ :=
  fun e₁ h₁ e₂ h₂ hne => hlin e₁ (hsub h₁) e₂ (hsub h₂) hne

omit [Fintype V] in
lemma edgeColorable_mono {E₁ E₂ : Finset (Finset V)} {k : ℕ}
    (hsub : E₁ ⊆ E₂) (hcol : EdgeColorable E₂ k) : EdgeColorable E₁ k := by
  rcases hcol with ⟨c, hc⟩
  exact ⟨c, fun e₁ h₁ e₂ h₂ hne hint => hc e₁ (hsub h₁) e₂ (hsub h₂) hne hint⟩

omit [Fintype V] in
lemma edgeColorable_le {E : Finset (Finset V)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hcol : EdgeColorable E k₁) : EdgeColorable E k₂ := by
  rcases hcol with ⟨c, hc⟩
  refine ⟨fun e => Fin.castLE hk (c e), fun e₁ h₁ e₂ h₂ hne hint hEq => ?_⟩
  exact hc e₁ h₁ e₂ h₂ hne hint (Fin.ext (by simpa using congrArg Fin.val hEq))

/-- Greedy extension: if `E \ {e}` is `k`-edge-colorable and `e` intersects fewer than `k`
other edges of `E`, then `E` is `k`-edge-colorable. -/
theorem edgeColorable_of_erase_of_interDeg_lt {V : Type*} [DecidableEq V]
    {E : Finset (Finset V)} {k : ℕ} {e : Finset V}
    (hcol : EdgeColorable (E.erase e) k) (hdeg : interDeg E e < k) :
    EdgeColorable E k := by
  rcases hcol with ⟨c, hc⟩
  let nbrs := E.filter fun f => f ≠ e ∧ (e ∩ f).Nonempty
  have hcard : (nbrs.image c).card < (Finset.univ : Finset (Fin k)).card := by
    calc (nbrs.image c).card ≤ nbrs.card := Finset.card_image_le
      _ = interDeg E e := rfl
      _ < k := hdeg
      _ = (Finset.univ : Finset (Fin k)).card := (Fintype.card_fin k).symm
  have hne : (Finset.univ \ nbrs.image c).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨col, hcol_mem⟩ := hne
  have hcol_free : col ∉ nbrs.image c := (Finset.mem_sdiff.mp hcol_mem).2
  refine ⟨fun f => if f = e then col else c f, ?_⟩
  intro e₁ h₁ e₂ h₂ hne12 hint
  by_cases h1 : e₁ = e
  · subst h1
    have h2 : e₂ ≠ e₁ := hne12.symm
    simp only [ite_true, if_neg h2]
    intro heq
    apply hcol_free
    exact Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr ⟨h₂, h2, hint⟩, heq.symm⟩
  · by_cases h2 : e₂ = e
    · subst h2
      simp only [if_neg h1, ite_true]
      intro heq
      apply hcol_free
      have hint' : (e₂ ∩ e₁).Nonempty := by rwa [Finset.inter_comm]
      exact Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr ⟨h₁, h1, hint'⟩, heq⟩
    · simp only [if_neg h1, if_neg h2]
      exact hc e₁ (Finset.mem_erase.mpr ⟨h1, h₁⟩) e₂ (Finset.mem_erase.mpr ⟨h2, h₂⟩) hne12 hint

/-- In a linear hypergraph `E` where every edge has size `≥ 2`, the sets `e \ {v}` for edges
`e ∈ E` containing `v` are pairwise disjoint nonempty subsets of `univ.erase v`. -/
lemma pairwiseDisjoint_erase_of_isLinear {V : Type*} [DecidableEq V]
    {E : Finset (Finset V)} (hlin : IsLinear E) (v : V) :
    ((E.filter fun e => v ∈ e) : Set (Finset V)).PairwiseDisjoint (fun e => e.erase v) := by
  intro e₁ h₁ e₂ h₂ hne
  have h₁' := Finset.mem_filter.mp h₁
  have h₂' := Finset.mem_filter.mp h₂
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  have hxne : x ≠ v := (Finset.mem_erase.mp hx₁).1
  have hv_mem : v ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr ⟨h₁'.2, h₂'.2⟩
  have hx_mem : x ∈ e₁ ∩ e₂ :=
    Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx₁).2, (Finset.mem_erase.mp hx₂).2⟩
  have htwo : 2 ≤ (e₁ ∩ e₂).card := by
    calc 2 = ({v, x} : Finset V).card := (Finset.card_pair hxne.symm).symm
      _ ≤ (e₁ ∩ e₂).card := Finset.card_le_card (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
  have hle1 := hlin e₁ h₁'.1 e₂ h₂'.1 hne
  omega

/-- Exact vertex-neighborhood sum bound in any linear hypergraph:
`∑_{e ∈ E, v ∈ e} (|e| - 1) ≤ |V| - 1`. -/
theorem sum_card_sub_one_le_of_isLinear {E : Finset (Finset V)} (hlin : IsLinear E) (v : V) :
    ∑ e ∈ E.filter (fun e => v ∈ e), (e.card - 1) ≤ Fintype.card V - 1 := by
  let S := E.filter fun e => v ∈ e
  have hdisj := pairwiseDisjoint_erase_of_isLinear hlin v
  have hsum : ∑ e ∈ S, (e.erase v).card = (S.biUnion fun e => e.erase v).card :=
    (Finset.card_biUnion hdisj).symm
  have hsub : (S.biUnion fun e => e.erase v) ⊆ Finset.univ.erase v := by
    intro x hx
    obtain ⟨e, _, hxe⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxe).1, Finset.mem_univ x⟩
  have hcard_eq : ∀ e ∈ S, (e.erase v).card = e.card - 1 := by
    intro e he
    exact Finset.card_erase_of_mem (Finset.mem_filter.mp he).2
  calc ∑ e ∈ S, (e.card - 1)
      = ∑ e ∈ S, (e.erase v).card := (Finset.sum_congr rfl fun e he => hcard_eq e he).symm
    _ = (S.biUnion fun e => e.erase v).card := hsum
    _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
    _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- In any linear hypergraph of `≥ 2`-edges, `vdeg E v ≤ |V| - 1`. -/
theorem vdeg_le_card_sub_one {E : Finset (Finset V)} (hlin : IsLinear E)
    (hge2 : ∀ e ∈ E, 2 ≤ e.card) (v : V) :
    vdeg E v ≤ Fintype.card V - 1 := by
  have h1 : vdeg E v ≤ ∑ e ∈ E.filter (fun e => v ∈ e), (e.card - 1) := by
    unfold vdeg
    calc (E.filter fun e => v ∈ e).card
        = ∑ _e ∈ E.filter (fun e => v ∈ e), 1 := by simp
      _ ≤ ∑ e ∈ E.filter (fun e => v ∈ e), (e.card - 1) := by
          apply Finset.sum_le_sum
          intro e he
          have := hge2 e (Finset.mem_filter.mp he).1
          omega
  exact h1.trans (sum_card_sub_one_le_of_isLinear hlin v)

/-- For a 2-edge `{u, v}` in a linear hypergraph `E`, its intersection degree satisfies
`interDeg E {u, v} ≤ vdeg E u + vdeg E v - 2` (in fact equality). -/
lemma interDeg_pair_le {V : Type*} [DecidableEq V]
    {E : Finset (Finset V)} {u v : V} (huv : u ≠ v) (hmem : {u, v} ∈ E) :
    interDeg E {u, v} ≤ (vdeg E u - 1) + (vdeg E v - 1) := by
  let A := (E.filter fun f => u ∈ f).erase {u, v}
  let B := (E.filter fun f => v ∈ f).erase {u, v}
  have hsub : (E.filter fun f => f ≠ {u, v} ∧ ({u, v} ∩ f).Nonempty) ⊆ A ∪ B := by
    intro f hf
    obtain ⟨hfE, hfne, ⟨x, hx⟩⟩ := Finset.mem_filter.mp hf
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rw [Finset.mem_union]
    rcases hx1 with rfl | rfl
    · left; exact Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨hfE, hx2⟩⟩
    · right; exact Finset.mem_erase.mpr ⟨hfne, Finset.mem_filter.mpr ⟨hfE, hx2⟩⟩
  have hu_mem : {u, v} ∈ E.filter (fun f => u ∈ f) :=
    Finset.mem_filter.mpr ⟨hmem, by simp⟩
  have hv_mem : {u, v} ∈ E.filter (fun f => v ∈ f) :=
    Finset.mem_filter.mpr ⟨hmem, by simp⟩
  have hA : A.card = vdeg E u - 1 := Finset.card_erase_of_mem hu_mem
  have hB : B.card = vdeg E v - 1 := Finset.card_erase_of_mem hv_mem
  have _ := huv
  calc interDeg E {u, v}
      ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ = (vdeg E u - 1) + (vdeg E v - 1) := by rw [hA, hB]

lemma disjoint_E2 {F : Finset (Finset V)} (hF : IsLargeLinear F) : Disjoint F (E2 F) := by
  rw [Finset.disjoint_left]
  intro e heF he2
  have hcard2 : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he2).1).2
  have hge3 := hF.2 e heF
  omega

lemma linearCompletion_isLinear {F : Finset (Finset V)} (hF : IsLargeLinear F) :
    IsLinear (linearCompletion F) := by
  intro e₁ h₁ e₂ h₂ hne
  rcases Finset.mem_union.mp h₁ with h1F | h1E2 <;>
    rcases Finset.mem_union.mp h₂ with h2F | h2E2
  · exact hF.1 e₁ h1F e₂ h2F hne
  · have h2p := Finset.mem_filter.mp h2E2
    have h2card : e₂.card = 2 := (Finset.mem_powersetCard.mp h2p.1).2
    have hnotSub : ¬ e₂ ⊆ e₁ := h2p.2 e₁ h1F
    have hlt : (e₁ ∩ e₂).card < e₂.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_right, fun heq => hnotSub ?_⟩
      rw [← heq]; exact Finset.inter_subset_left
    omega
  · have h1p := Finset.mem_filter.mp h1E2
    have h1card : e₁.card = 2 := (Finset.mem_powersetCard.mp h1p.1).2
    have hnotSub : ¬ e₁ ⊆ e₂ := h1p.2 e₂ h2F
    have hlt : (e₁ ∩ e₂).card < e₁.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_left, fun heq => hnotSub ?_⟩
      rw [← heq]; exact Finset.inter_subset_right
    omega
  · have h1card : e₁.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1E2).1).2
    have h2card : e₂.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2E2).1).2
    by_contra hgt
    have hge2 : 2 ≤ (e₁ ∩ e₂).card := by omega
    have heq1 : e₁ ∩ e₂ = e₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : e₁ ∩ e₂ = e₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)

lemma linearCompletion_card_ge_two {F : Finset (Finset V)} (hF : IsLargeLinear F)
    {e : Finset V} (he : e ∈ linearCompletion F) : 2 ≤ e.card := by
  rcases Finset.mem_union.mp he with hFmem | hE2mem
  · have := hF.2 e hFmem; omega
  · have h2 : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE2mem).1).2
    omega

/-- Exact vertex-degree partition identity in `L(F)`:
every `u ≠ v` belongs to a unique edge `e ∈ L(F)` containing `v`, hence
`vdeg (linearCompletion F) v + exc F v = |V| - 1`. -/
theorem vdeg_linearCompletion_add_exc {F : Finset (Finset V)} (hF : IsLargeLinear F) (v : V) :
    vdeg (linearCompletion F) v + exc F v = Fintype.card V - 1 := by
  let L := linearCompletion F
  let Sv := L.filter fun e => v ∈ e
  have hlinL : IsLinear L := linearCompletion_isLinear hF
  have hdisj := pairwiseDisjoint_erase_of_isLinear hlinL v
  have hcov : (Sv.biUnion fun e => e.erase v) = Finset.univ.erase v := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨e, _, hxe⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxe).1, Finset.mem_univ x⟩
    · intro x hx
      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
      let p : Finset V := {v, x}
      have hp_card : p.card = 2 := Finset.card_pair hxv.symm
      by_cases hex : ∃ e ∈ F, p ⊆ e
      · obtain ⟨e, heF, hpe⟩ := hex
        refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ heF, hpe (by simp [p])⟩,
          Finset.mem_erase.mpr ⟨hxv, hpe (by simp [p])⟩⟩
      · push Not at hex
        have hpE2 : p ∈ E2 F :=
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ p, hp_card⟩, hex⟩
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ hpE2, by simp [p]⟩,
          Finset.mem_erase.mpr ⟨hxv, by simp [p]⟩⟩
  have hsum_all : ∑ e ∈ Sv, (e.card - 1) = Fintype.card V - 1 := by
    have h1 : ∑ e ∈ Sv, (e.card - 1) = ∑ e ∈ Sv, (e.erase v).card :=
      Finset.sum_congr rfl fun e he => (Finset.card_erase_of_mem (Finset.mem_filter.mp he).2).symm
    rw [h1, ← Finset.card_biUnion hdisj, hcov,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hsplit : ∑ e ∈ Sv, (e.card - 1) = Sv.card + ∑ e ∈ Sv, (e.card - 2) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have hge2 : 2 ≤ e.card := linearCompletion_card_ge_two hF (Finset.mem_filter.mp he).1
    omega
  have hSv_split : Sv = (F.filter fun e => v ∈ e) ∪ (E2 F).filter (fun e => v ∈ e) := by
    ext e; simp [Sv, L, linearCompletion, Finset.mem_filter, Finset.mem_union, or_and_right]
  have hdisj_v : Disjoint (F.filter fun e => v ∈ e) ((E2 F).filter fun e => v ∈ e) :=
    (disjoint_E2 hF).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hexc_eq : ∑ e ∈ Sv, (e.card - 2) = exc F v := by
    rw [hSv_split, Finset.sum_union hdisj_v]
    have hzero : ∑ e ∈ (E2 F).filter (fun e => v ∈ e), (e.card - 2) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have h2 : e.card = 2 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
      omega
    rw [hzero, add_zero]; rfl
  unfold vdeg
  change Sv.card + exc F v = Fintype.card V - 1
  linarith

/-- Hereditary monotonicity of `exc`: if `F₁ ⊆ F₂` then `exc F₁ v ≤ exc F₂ v`. -/
lemma exc_mono {V : Type*} [DecidableEq V]
    {F₁ F₂ : Finset (Finset V)} (hsub : F₁ ⊆ F₂) (v : V) :
    exc F₁ v ≤ exc F₂ v := by
  unfold exc
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ hsub
  · intro _ _ _; exact Nat.zero_le _

/-- Degree of `v` in `F` is at most `⌊(|V| - 1) / 2⌋` for any large linear family `F`. -/
theorem vdeg_large_le_half {F : Finset (Finset V)} (hF : IsLargeLinear F) (v : V) :
    vdeg F v ≤ (Fintype.card V - 1) / 2 := by
  have h2 : 2 * vdeg F v ≤ ∑ e ∈ F.filter (fun e => v ∈ e), (e.card - 1) := by
    unfold vdeg
    calc 2 * (F.filter fun e => v ∈ e).card
        = ∑ _e ∈ F.filter (fun e => v ∈ e), 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ F.filter (fun e => v ∈ e), (e.card - 1) := by
          apply Finset.sum_le_sum
          intro e he
          have := hF.2 e (Finset.mem_filter.mp he).1
          omega
  have hle := h2.trans (sum_card_sub_one_le_of_isLinear hF.1 v)
  omega

end Basics

/-! ## Lemma R1: Linear-Space Completion -/

section LemmaR1

/-- Deleting all edges of size `≤ 1` from a linear hypergraph on `Fin n` preserves
`n`-edge-colorability (for `n ≥ 1`). -/
theorem edgeColorable_of_filter_ge_two {n : ℕ} (hn : 1 ≤ n)
    (E : Finset (Finset (Fin n))) (hlin : IsLinear E)
    (hcol : EdgeColorable (E.filter fun e => 2 ≤ e.card) n) :
    EdgeColorable E n := by
  -- Induct on the number of edges of size ≤ 1 in E
  have hmain : ∀ m : ℕ, ∀ E' : Finset (Finset (Fin n)),
      IsLinear E' →
      (E'.filter fun e => e.card ≤ 1).card = m →
      EdgeColorable (E'.filter fun e => 2 ≤ e.card) n →
      EdgeColorable E' n := by
    intro m
    induction m with
    | zero =>
      intro E' _ hm hcol'
      have heq : E'.filter (fun e => 2 ≤ e.card) = E' := by
        ext e
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro he
        by_contra hlt
        have hle1 : e.card ≤ 1 := by omega
        have hmem : e ∈ E'.filter (fun f => f.card ≤ 1) := Finset.mem_filter.mpr ⟨he, hle1⟩
        have hpos : 0 < (E'.filter fun f => f.card ≤ 1).card := Finset.card_pos.mpr ⟨e, hmem⟩
        omega
      rwa [heq] at hcol'
    | succ m ih =>
      intro E' hlin' hm hcol'
      have hnonempty : (E'.filter fun e => e.card ≤ 1).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨e, he_mem⟩ := hnonempty
      have heE' : e ∈ E' := (Finset.mem_filter.mp he_mem).1
      have he_le1 : e.card ≤ 1 := (Finset.mem_filter.mp he_mem).2
      have hge2_eq : (E'.erase e).filter (fun f => 2 ≤ f.card) =
          E'.filter (fun f => 2 ≤ f.card) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hf⟩, hf2⟩; exact ⟨hf, hf2⟩
        · rintro ⟨hf, hf2⟩; exact ⟨⟨fun hfe => by subst hfe; omega, hf⟩, hf2⟩
      have hsmall_card : ((E'.erase e).filter fun f => f.card ≤ 1).card = m := by
        have : (E'.erase e).filter (fun f => f.card ≤ 1) =
            (E'.filter fun f => f.card ≤ 1).erase e := by
          ext f; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem he_mem, hm]; simp
      have herase_col : EdgeColorable (E'.erase e) n :=
        ih (E'.erase e) (isLinear_subset (Finset.erase_subset _ _) hlin') hsmall_card
          (by rwa [hge2_eq])
      -- Bound interDeg E' e < n
      have hdeg_lt : interDeg E' e < n := by
        by_cases hemp : e.card = 0
        · have he0 : e = ∅ := Finset.card_eq_zero.mp hemp
          have : interDeg E' e = 0 := by
            unfold interDeg
            rw [he0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro f _; simp
          omega
        · have h1 : e.card = 1 := by omega
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
          -- Any f ∈ E' intersecting {v} with f ≠ {v} must contain v and have card ≥ 2
          have hsub : (E'.filter fun f => f ≠ {v} ∧ ({v} ∩ f).Nonempty) ⊆
              (E'.filter fun f => 2 ≤ f.card).filter (fun f => v ∈ f) := by
            intro f hf
            obtain ⟨hfE', hfne, ⟨x, hx⟩⟩ := Finset.mem_filter.mp hf
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            have hxv : x = v := Finset.mem_singleton.mp hx1
            subst hxv
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfE', ?_⟩, hx2⟩
            by_contra hlt2
            have hle1 : f.card ≤ 1 := by omega
            have hpos : 0 < f.card := Finset.card_pos.mpr ⟨x, hx2⟩
            have hf1 : f.card = 1 := by omega
            obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hf1
            have hwx : x = w := Finset.mem_singleton.mp hx2
            subst hwx
            exact hfne rfl
          have hge2_lin : IsLinear (E'.filter fun f => 2 ≤ f.card) :=
            isLinear_subset (Finset.filter_subset _ _) hlin'
          have hvdeg := vdeg_le_card_sub_one hge2_lin
            (fun f hf => (Finset.mem_filter.mp hf).2) v
          rw [Fintype.card_fin] at hvdeg
          have hle : interDeg E' {v} ≤ n - 1 := by
            calc interDeg E' {v}
                ≤ ((E'.filter fun f => 2 ≤ f.card).filter (fun f => v ∈ f)).card :=
                  Finset.card_le_card hsub
              _ = vdeg (E'.filter fun f => 2 ≤ f.card) v := rfl
              _ ≤ n - 1 := hvdeg
          omega
      exact edgeColorable_of_erase_of_interDeg_lt herase_col hdeg_lt
  exact hmain _ E hlin rfl hcol

/-- **Lemma R1 (Linear-space completion; `DESIGN.md` §1)**:
For every `n ≥ 1`, EFL holds on `n` vertices if and only if `L(F) = F ∪ E₂(F)` is
`n`-edge-colorable for every pairwise-linear family `F` of subsets of `Fin n` of size `≥ 3`. -/
theorem lemma_R1_linear_space_completion (n : ℕ) (hn : 1 ≤ n) :
    EFLHolds n ↔
      ∀ F : Finset (Finset (Fin n)), IsLargeLinear F → EdgeColorable (linearCompletion F) n := by
  constructor
  · intro hEFL F hF
    exact hEFL (linearCompletion F) (linearCompletion_isLinear hF)
  · intro hcomp E hlin
    apply edgeColorable_of_filter_ge_two hn E hlin
    let F := E.filter fun e => 3 ≤ e.card
    have hF : IsLargeLinear F :=
      ⟨isLinear_subset (Finset.filter_subset _ _) hlin, fun e he => (Finset.mem_filter.mp he).2⟩
    have hsub : E.filter (fun e => 2 ≤ e.card) ⊆ linearCompletion F := by
      intro e he
      obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
      by_cases he3 : 3 ≤ e.card
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, he3⟩)
      · have hcard2 : e.card = 2 := by omega
        apply Finset.mem_union_right
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hcard2⟩, ?_⟩
        intro f hfF hesub
        have hfE : f ∈ E := (Finset.mem_filter.mp hfF).1
        have hf3 : 3 ≤ f.card := (Finset.mem_filter.mp hfF).2
        have hne : e ≠ f := fun h => by subst h; omega
        have hinter : (e ∩ f).card = 2 := by
          rw [Finset.inter_eq_left.mpr hesub]; exact hcard2
        have := hlin e heE f hfE hne
        omega
    exact edgeColorable_mono hsub (hcomp F hF)

end LemmaR1

/-! ## Lemma R2: Minimal Counterexample and `(n + 1)`-Critical Subhypergraph `H*` -/

section LemmaR2

/-- A minimal counterexample pair `(F, E*)` for EFL at order `n`. -/
structure MinimalEFLCounterexample (n : ℕ) where
  F : Finset (Finset (Fin n))
  Estar : Finset (Finset (Fin n))
  hF_large : IsLargeLinear F
  hEstar_sub : Estar ⊆ linearCompletion F
  hEstar_not_col : ¬ EdgeColorable Estar n
  hEstar_col_succ : EdgeColorable Estar (n + 1)
  hEstar_crit : ∀ e ∈ Estar, EdgeColorable (Estar.erase e) n
  hEstar_min_interDeg : ∀ e ∈ Estar, n ≤ interDeg Estar e
  hF_sub_Estar : F ⊆ Estar

lemma minimal_counterexample_isLinear {n : ℕ} (M : MinimalEFLCounterexample n) :
    IsLinear M.Estar :=
  isLinear_subset M.hEstar_sub (linearCompletion_isLinear M.hF_large)

lemma minimal_counterexample_card_ge_two {n : ℕ} (M : MinimalEFLCounterexample n)
    {e : Finset (Fin n)} (he : e ∈ M.Estar) : 2 ≤ e.card :=
  linearCompletion_card_ge_two M.hF_large (M.hEstar_sub he)

/-- **Lemma R2 (`DESIGN.md` §1)**: If EFL fails at `n ≥ 1`, there exists a minimal
counterexample `(F, E*)` where `|F|` is minimum with `¬ EdgeColorable (L(F)) n`, `E* ⊆ L(F)`
is edge-minimal non-`n`-colorable, `E*` is `(n + 1)`-colorable, `δ(S(E*)) ≥ n`, and `F ⊆ E*`. -/
theorem lemma_R2_minimal_counterexample (n : ℕ) (hn : 1 ≤ n) (hfail : ¬ EFLHolds n) :
    Nonempty (MinimalEFLCounterexample n) := by
  classical
  have hexF : ∃ F : Finset (Finset (Fin n)),
      IsLargeLinear F ∧ ¬ EdgeColorable (linearCompletion F) n := by
    by_contra hall
    push Not at hall
    exact hfail ((lemma_R1_linear_space_completion n hn).mpr hall)
  -- Pick F minimizing F.card among large-linear families with non-n-colorable completion
  let P_F : ℕ → Prop := fun m =>
    ∃ F : Finset (Finset (Fin n)), F.card = m ∧ IsLargeLinear F ∧
      ¬ EdgeColorable (linearCompletion F) n
  have hPF : ∃ m, P_F m := by
    obtain ⟨F, hF1, hF2⟩ := hexF; exact ⟨F.card, F, rfl, hF1, hF2⟩
  let mF := Nat.find hPF
  obtain ⟨F, hFcard, hFlarge, hFnotcol⟩ := Nat.find_spec hPF
  have hFmin : ∀ F' : Finset (Finset (Fin n)), IsLargeLinear F' → F'.card < F.card →
      EdgeColorable (linearCompletion F') n := by
    intro F' hF' hlt
    by_contra hnc
    have : mF ≤ F'.card := Nat.find_min' hPF ⟨F', rfl, hF', hnc⟩
    omega
  -- Pick Estar ⊆ linearCompletion F minimizing Estar.card with ¬ EdgeColorable Estar n
  let P_E : ℕ → Prop := fun m =>
    ∃ E : Finset (Finset (Fin n)), E.card = m ∧ E ⊆ linearCompletion F ∧ ¬ EdgeColorable E n
  have hPE : ∃ m, P_E m := ⟨(linearCompletion F).card, linearCompletion F, rfl, Subset.rfl, hFnotcol⟩
  let mE := Nat.find hPE
  obtain ⟨Estar, hEcard, hEsub, hEnotcol⟩ := Nat.find_spec hPE
  have hEcrit : ∀ e ∈ Estar, EdgeColorable (Estar.erase e) n := by
    intro e he
    by_contra hnc
    have hlt : (Estar.erase e).card < mE := by
      rw [Finset.card_erase_of_mem he, hEcard]
      have hpos : 0 < Estar.card := Finset.card_pos.mpr ⟨e, he⟩
      omega
    exact Nat.find_min hPE hlt ⟨Estar.erase e, rfl, (Finset.erase_subset _ _).trans hEsub, hnc⟩
  have hE_nonempty : Estar.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hEnotcol
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro e₁ h₁; simp [hemp] at h₁
  have hEcol_succ : EdgeColorable Estar (n + 1) := by
    obtain ⟨e₀, he₀⟩ := hE_nonempty
    obtain ⟨c, hc⟩ := hEcrit e₀ he₀
    refine ⟨fun e => if e = e₀ then ⟨n, Nat.lt_succ_self n⟩ else (c e).castSucc, ?_⟩
    intro e₁ h₁ e₂ h₂ hne hint
    by_cases h1 : e₁ = e₀
    · subst h1
      have h2 : e₂ ≠ e₁ := hne.symm
      simp only [ite_true, if_neg h2]
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_castSucc] at hval
      exact Nat.ne_of_gt (c e₂).isLt hval
    · by_cases h2 : e₂ = e₀
      · subst h2
        simp only [if_neg h1, ite_true]
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castSucc] at hval
        exact Nat.ne_of_lt (c e₁).isLt hval
      · simp only [if_neg h1, if_neg h2]
        intro heq
        exact hc e₁ (Finset.mem_erase.mpr ⟨h1, h₁⟩) e₂ (Finset.mem_erase.mpr ⟨h2, h₂⟩) hne hint
          (Fin.castSucc_injective n heq)
  have hEminDeg : ∀ e ∈ Estar, n ≤ interDeg Estar e := by
    intro e he
    by_contra hlt
    exact hEnotcol (edgeColorable_of_erase_of_interDeg_lt (hEcrit e he) (by omega))
  have hF_sub_Estar : F ⊆ Estar := by
    intro e heF
    by_contra heNot
    let F' := F.erase e
    have hF'large : IsLargeLinear F' :=
      ⟨isLinear_subset (Finset.erase_subset _ _) hFlarge.1,
       fun f hf => hFlarge.2 f (Finset.mem_of_mem_erase hf)⟩
    have hsub' : Estar ⊆ linearCompletion F' := by
      intro f hf
      rcases Finset.mem_union.mp (hEsub hf) with hfF | hfE2
      · have hfne : f ≠ e := fun h => heNot (h ▸ hf)
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hfne, hfF⟩)
      · apply Finset.mem_union_right
        have hf2 := Finset.mem_filter.mp hfE2
        exact Finset.mem_filter.mpr
          ⟨hf2.1, fun g hgF' => hf2.2 g (Finset.mem_of_mem_erase hgF')⟩
    have hlt_card : F'.card < F.card := Finset.card_erase_lt_of_mem heF
    exact hEnotcol (edgeColorable_mono hsub' (hFmin F' hF'large hlt_card))
  exact ⟨⟨F, Estar, hFlarge, hEsub, hEnotcol, hEcol_succ, hEcrit, hEminDeg, hF_sub_Estar⟩⟩

end LemmaR2

/-! ## Lemma R3: Minimum Vertex Degree ≥ 3, Hereditary Excess, and `3 ≤ |e| ≤ n - 3` -/

section LemmaR3

/-- **Lemma R3(a) (`DESIGN.md` §1)**: Assuming EFL holds on `n - 1` vertices (`n ≥ 2`),
every vertex `v` in a minimal counterexample `E*` has `d_{E*}(v) ≥ 3`. -/
theorem lemma_R3a_min_vdeg_ge_three {n : ℕ} (hn : 2 ≤ n) (hL1 : EFLHolds (n - 1))
    (M : MinimalEFLCounterexample n) (v : Fin n) :
    3 ≤ vdeg M.Estar v := by
  classical
  have hlin : IsLinear M.Estar := minimal_counterexample_isLinear M
  have hge2 : ∀ e ∈ M.Estar, 2 ≤ e.card := fun e he => minimal_counterexample_card_ge_two M he
  -- Build bijection between {x : Fin n // x ≠ v} and Fin (n - 1)
  have hcard_ne : Fintype.card {x : Fin n // x ≠ v} = n - 1 := by
    have h1 : Fintype.card {x : Fin n // x ≠ v} = Fintype.card (Fin n) - Fintype.card {x : Fin n // x = v} :=
      Fintype.card_subtype_compl (fun x : Fin n => x = v)
    have h2 : Fintype.card {x : Fin n // x = v} = 1 := Fintype.card_unique
    rw [h1, h2, Fintype.card_fin]
  let φ : {x : Fin n // x ≠ v} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard_ne
  -- Map an edge e ⊆ Fin n to its image in Fin (n - 1) after deleting v
  let shrink : Finset (Fin n) → Finset (Fin (n - 1)) := fun e =>
    (e.erase v).attach.image fun x => φ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
  have hshrink_mem : ∀ e (y : Fin (n - 1)),
      y ∈ shrink e ↔ (φ.symm y).1 ∈ e := by
    intro e y
    simp only [shrink, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hya⟩
      have hsub : (⟨a, (Finset.mem_erase.mp ha).1⟩ : {x : Fin n // x ≠ v}) = φ.symm y := by
        rw [← hya, Equiv.symm_apply_apply]
      have ha_eq : a = (φ.symm y).1 := congrArg Subtype.val hsub
      rw [← ha_eq]
      exact (Finset.mem_erase.mp ha).2
    · intro hy
      refine ⟨(φ.symm y).1, Finset.mem_erase.mpr ⟨(φ.symm y).2, hy⟩, ?_⟩
      simp
  have hshrink_card : ∀ e, (shrink e).card = (e.erase v).card := by
    intro e
    unfold shrink
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro a b hab
      have hsub : (⟨a.1, (Finset.mem_erase.mp a.2).1⟩ : {x : Fin n // x ≠ v}) =
          ⟨b.1, (Finset.mem_erase.mp b.2).1⟩ := φ.injective hab
      exact Subtype.ext (congrArg (fun x : {x : Fin n // x ≠ v} => x.1) hsub)
  -- The edges of E* that have at least 2 vertices after deleting v:
  let Ekept := M.Estar.filter fun e => 2 ≤ (e.erase v).card
  let E' : Finset (Finset (Fin (n - 1))) := Ekept.image shrink
  -- Distinct edges in Ekept have distinct shrink images (by linearity of E*):
  have hshrink_inj : ∀ e₁ ∈ Ekept, ∀ e₂ ∈ Ekept, shrink e₁ = shrink e₂ → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 heq
    by_contra hne
    have h1E : e₁ ∈ M.Estar := (Finset.mem_filter.mp h1).1
    have h2E : e₂ ∈ M.Estar := (Finset.mem_filter.mp h2).1
    have h1c : 2 ≤ (e₁.erase v).card := (Finset.mem_filter.mp h1).2
    have hsub : e₁.erase v ⊆ e₁ ∩ e₂ := by
      intro x hx
      have hxne : x ≠ v := (Finset.mem_erase.mp hx).1
      have hxe1 : x ∈ e₁ := (Finset.mem_erase.mp hx).2
      have hmem1 : φ ⟨x, hxne⟩ ∈ shrink e₁ := by
        rw [hshrink_mem]; simp [hxe1]
      rw [heq, hshrink_mem] at hmem1
      simp only [Equiv.symm_apply_apply] at hmem1
      exact Finset.mem_inter.mpr ⟨hxe1, hmem1⟩
    have h2le : 2 ≤ (e₁ ∩ e₂).card := h1c.trans (Finset.card_le_card hsub)
    have hle1 := hlin e₁ h1E e₂ h2E hne
    omega
  -- E' is linear on Fin (n - 1)
  have hE'_lin : IsLinear E' := by
    intro f₁ hf₁ f₂ hf₂ hne
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hf₁
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hf₂
    have hene : e₁ ≠ e₂ := fun h => hne (congrArg shrink h)
    have hmap : (shrink e₁ ∩ shrink e₂).image (fun y => (φ.symm y).1) ⊆ e₁ ∩ e₂ := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_inter.mpr ⟨(hshrink_mem e₁ y).mp hy1, (hshrink_mem e₂ y).mp hy2⟩
    have hinj : Function.Injective (fun y : Fin (n - 1) => (φ.symm y).1) :=
      Subtype.val_injective.comp φ.symm.injective
    calc (shrink e₁ ∩ shrink e₂).card
        = ((shrink e₁ ∩ shrink e₂).image (fun y => (φ.symm y).1)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (e₁ ∩ e₂).card := Finset.card_le_card hmap
      _ ≤ 1 := hlin e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hene
  -- By L1 (EFLHolds (n - 1)), E' admits an (n - 1)-edge-coloring c'
  obtain ⟨c', hc'⟩ := hL1 E' hE'_lin
  -- Helper: two distinct edges in Ekept intersecting at some w ≠ v get distinct colors under c' ∘ shrink
  have hc'_valid_off_v : ∀ e₁ ∈ Ekept, ∀ e₂ ∈ Ekept, e₁ ≠ e₂ →
      (∃ w, w ≠ v ∧ w ∈ e₁ ∧ w ∈ e₂) → c' (shrink e₁) ≠ c' (shrink e₂) := by
    intro e₁ h1 e₂ h2 hne ⟨w, hwv, hw1, hw2⟩
    have hsh_ne : shrink e₁ ≠ shrink e₂ := fun h => hne (hshrink_inj e₁ h1 e₂ h2 h)
    have hint : (shrink e₁ ∩ shrink e₂).Nonempty := by
      refine ⟨φ ⟨w, hwv⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · rw [hshrink_mem]; simp [hw1]
      · rw [hshrink_mem]; simp [hw2]
    exact hc' (shrink e₁) (Finset.mem_image_of_mem _ h1)
      (shrink e₂) (Finset.mem_image_of_mem _ h2) hsh_ne hint
  -- Embed Fin (n - 1) into Fin n as colors 0 .. n - 2, leaving top color topCol = n - 1 free!
  let castCol : Fin (n - 1) → Fin n := fun k => ⟨k.val, by omega⟩
  let topCol : Fin n := ⟨n - 1, by omega⟩
  have hcast_inj : Function.Injective castCol := fun a b h =>
    Fin.ext (by simpa [castCol] using congrArg Fin.val h)
  have hcast_ne_top : ∀ k : Fin (n - 1), castCol k ≠ topCol := fun k h => by
    have := congrArg Fin.val h; simp [castCol, topCol] at this; omega
  -- Notice every edge not containing v lies in Ekept
  have hnot_v_kept : ∀ e ∈ M.Estar, v ∉ e → e ∈ Ekept := by
    intro e he hnv
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    rw [Finset.erase_eq_of_notMem hnv]; exact hge2 e he
  -- Suppose for contradiction that vdeg M.Estar v ≤ 2
  by_contra hlt3
  let Iv := M.Estar.filter fun e => v ∈ e
  have hIv_le2 : Iv.card ≤ 2 := by change vdeg M.Estar v ≤ 2; omega
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hIv_le2) with hle1 | hcard2
  · -- Case d(v) ≤ 1: at most 1 edge contains v! Give that edge (if any) topCol, all others castCol ∘ c' ∘ shrink.
    apply M.hEstar_not_col
    refine ⟨fun e => if v ∈ e then topCol else castCol (c' (shrink e)), ?_⟩
    intro e₁ h1 e₂ h2 hne ⟨w, hw⟩
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    by_cases hv1 : v ∈ e₁ <;> by_cases hv2 : v ∈ e₂
    · -- Both in Iv, contradicting Iv.card ≤ 1
      have h2le : 2 ≤ Iv.card := by
        calc 2 = ({e₁, e₂} : Finset (Finset (Fin n))).card := (Finset.card_pair hne).symm
          _ ≤ Iv.card := Finset.card_le_card (by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨h1, hv1⟩
              · exact Finset.mem_filter.mpr ⟨h2, hv2⟩)
      omega
    · simp only [if_pos hv1, if_neg hv2]; exact (hcast_ne_top _).symm
    · simp only [if_neg hv1, if_pos hv2]; exact hcast_ne_top _
    · simp only [if_neg hv1, if_neg hv2]
      have hwv : w ≠ v := fun h => hv1 (h ▸ hw1)
      intro heq
      exact hc'_valid_off_v e₁ (hnot_v_kept e₁ h1 hv1) e₂ (hnot_v_kept e₂ h2 hv2)
        hne ⟨w, hwv, hw1, hw2⟩ (hcast_inj heq)
  · -- Case d(v) = 2: Iv = {e₁, e₂} with e₁ ≠ e₂
    obtain ⟨e₁, e₂, hne12, hIv_eq⟩ := Finset.card_eq_two.mp hcard2
    have he1_in : e₁ ∈ Iv := by rw [hIv_eq]; simp
    have he2_in : e₂ ∈ Iv := by rw [hIv_eq]; simp
    have he1_mem : e₁ ∈ M.Estar ∧ v ∈ e₁ := Finset.mem_filter.mp he1_in
    have he2_mem : e₂ ∈ M.Estar ∧ v ∈ e₂ := Finset.mem_filter.mp he2_in
    -- Subcase 1: either e₁ or e₂ has size ≥ 3
    by_cases hbig : 3 ≤ e₁.card ∨ 3 ≤ e₂.card
    · -- WLOG a has size ≥ 3 and b is the other edge at v
      have hex_ab : ∃ a b : Finset (Fin n),
          a ≠ b ∧ Iv = {a, b} ∧ a ∈ M.Estar ∧ v ∈ a ∧ 3 ≤ a.card ∧ b ∈ M.Estar ∧ v ∈ b := by
        rcases hbig with h1big | h2big
        · exact ⟨e₁, e₂, hne12, hIv_eq, he1_mem.1, he1_mem.2, h1big, he2_mem.1, he2_mem.2⟩
        · exact ⟨e₂, e₁, hne12.symm, by rw [hIv_eq, Finset.pair_comm],
            he2_mem.1, he2_mem.2, h2big, he1_mem.1, he1_mem.2⟩
      obtain ⟨a, b, hab, hIv_ab, haE, hva, ha3, hbE, hvb⟩ := hex_ab
      have ha_kept : a ∈ Ekept := by
        refine Finset.mem_filter.mpr ⟨haE, ?_⟩
        rw [Finset.card_erase_of_mem hva]; omega
      -- Give b topCol, and every other edge (including a!) castCol (c' (shrink e))
      apply M.hEstar_not_col
      refine ⟨fun e => if e = b then topCol else castCol (c' (shrink e)), ?_⟩
      intro x hx y hy hxy ⟨w, hw⟩
      obtain ⟨hwx, hwy⟩ := Finset.mem_inter.mp hw
      by_cases hxb : x = b
      · subst hxb
        have hyb : y ≠ x := hxy.symm
        simp only [ite_true, if_neg hyb]
        exact (hcast_ne_top _).symm
      · by_cases hyb : y = b
        · subst hyb
          simp only [if_neg hxb, ite_true]
          exact hcast_ne_top _
        · simp only [if_neg hxb, if_neg hyb]
          -- Neither x nor y is b, so at most one of them (namely a) can contain v!
          have hx_kept : x ∈ Ekept := by
            by_cases hvx : v ∈ x
            · have hxIv : x ∈ Iv := Finset.mem_filter.mpr ⟨hx, hvx⟩
              rw [hIv_ab] at hxIv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxIv
              rcases hxIv with rfl | rfl
              · exact ha_kept
              · exact (hxb rfl).elim
            · exact hnot_v_kept x hx hvx
          have hy_kept : y ∈ Ekept := by
            by_cases hvy : v ∈ y
            · have hyIv : y ∈ Iv := Finset.mem_filter.mpr ⟨hy, hvy⟩
              rw [hIv_ab] at hyIv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hyIv
              rcases hyIv with rfl | rfl
              · exact ha_kept
              · exact (hyb rfl).elim
            · exact hnot_v_kept y hy hvy
          have hwv : w ≠ v := by
            intro hwv_eq; subst hwv_eq
            have hxIv : x ∈ Iv := Finset.mem_filter.mpr ⟨hx, hwx⟩
            have hyIv : y ∈ Iv := Finset.mem_filter.mpr ⟨hy, hwy⟩
            rw [hIv_ab] at hxIv hyIv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxIv hyIv
            rcases hxIv with rfl | rfl
            · rcases hyIv with rfl | rfl
              · exact hxy rfl
              · exact hyb rfl
            · exact hxb rfl
          intro heq
          exact hc'_valid_off_v x hx_kept y hy_kept hxy ⟨w, hwv, hwx, hwy⟩ (hcast_inj heq)
    · -- Subcase 2: both e₁ and e₂ are 2-edges! Then e₂ = {v, u} has interDeg ≤ d(v) + d(u) - 2 ≤ n - 1 < n!
      push Not at hbig
      have he2_card : e₂.card = 2 := by have := hge2 e₂ he2_mem.1; omega
      have herase_card : (e₂.erase v).card = 1 := by
        rw [Finset.card_erase_of_mem he2_mem.2, he2_card]
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp herase_card
      have huv : u ≠ v := by
        have : u ∈ e₂.erase v := by rw [hu_eq]; simp
        exact (Finset.mem_erase.mp this).1
      have he2_pair : e₂ = {v, u} := by
        ext x
        by_cases hxv : x = v
        · subst hxv; simp [he2_mem.2]
        · have hx_iff : x ∈ e₂ ↔ x ∈ e₂.erase v := by simp [Finset.mem_erase, hxv]
          rw [hx_iff, hu_eq]; simp [hxv]
      have hdeg_e2 := interDeg_pair_le huv.symm (he2_pair ▸ he2_mem.1)
      have hdu := vdeg_le_card_sub_one hlin hge2 u
      rw [Fintype.card_fin] at hdu
      have hdv : vdeg M.Estar v = 2 := hcard2
      have hmin := M.hEstar_min_interDeg e₂ he2_mem.1
      rw [he2_pair] at hmin
      omega

/-- **Lemma R3(b) (`DESIGN.md` §1)**: Assuming EFL holds for `n - 1` (`n ≥ 4`), in any
minimal counterexample `(F, E*)`, every vertex `v` satisfies the **hereditary** bounds
`exc F_r v ≤ n - 4` and `vdeg F_r v ≤ (n - 1) / 2` for every subset `F_r ⊆ F`. -/
theorem lemma_R3b_hereditary_excess_and_deg {n : ℕ} (hn : 4 ≤ n) (hL1 : EFLHolds (n - 1))
    (M : MinimalEFLCounterexample n) (Fr : Finset (Finset (Fin n))) (hFr : Fr ⊆ M.F) (v : Fin n) :
    exc Fr v ≤ n - 4 ∧ vdeg Fr v ≤ (n - 1) / 2 := by
  have hdv3 : 3 ≤ vdeg M.Estar v := lemma_R3a_min_vdeg_ge_three (by omega) hL1 M v
  have hdv_le : vdeg M.Estar v ≤ vdeg (linearCompletion M.F) v :=
    Finset.card_le_card (Finset.filter_subset_filter _ M.hEstar_sub)
  have hpart := vdeg_linearCompletion_add_exc M.hF_large v
  rw [Fintype.card_fin] at hpart
  have hexc_F : exc M.F v ≤ n - 4 := by omega
  have hexc_Fr : exc Fr v ≤ n - 4 := (exc_mono hFr v).trans hexc_F
  have hFr_large : IsLargeLinear Fr :=
    ⟨isLinear_subset hFr M.hF_large.1, fun e he => M.hF_large.2 e (hFr he)⟩
  have hdeg_Fr : vdeg Fr v ≤ (n - 1) / 2 := by
    simpa [Fintype.card_fin] using vdeg_large_le_half hFr_large v
  exact ⟨hexc_Fr, hdeg_Fr⟩

/-- Explicit `n`-edge-coloring of `K_n = L(∅)` for every `n ≥ 1`:
color `{i, j}` by `(i + j) mod n`. Two distinct edges sharing a vertex `i` have distinct
other endpoints `j₁ ≠ j₂`, hence `i + j₁ ≢ i + j₂ (mod n)`! -/
theorem complete_graph_edgeColorable (n : ℕ) (hn : 1 ≤ n) :
    EdgeColorable (linearCompletion (∅ : Finset (Finset (Fin n)))) n := by
  classical
  let c : Finset (Fin n) → Fin n := fun e => ⟨(∑ x ∈ e, x.val) % n, Nat.mod_lt _ (by omega)⟩
  refine ⟨c, ?_⟩
  intro e₁ h1 e₂ h2 hne ⟨w, hw⟩
  have he1_card : e₁.card = 2 := by
    simp only [linearCompletion, Finset.empty_union, E2, Finset.mem_filter,
      Finset.mem_powersetCard] at h1
    exact h1.1.2
  have he2_card : e₂.card = 2 := by
    simp only [linearCompletion, Finset.empty_union, E2, Finset.mem_filter,
      Finset.mem_powersetCard] at h2
    exact h2.1.2
  obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
  have h1er : (e₁.erase w).card = 1 := by rw [Finset.card_erase_of_mem hw1, he1_card]
  have h2er : (e₂.erase w).card = 1 := by rw [Finset.card_erase_of_mem hw2, he2_card]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1er
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h2er
  have haw : a ≠ w := (Finset.mem_erase.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
  have hbw : b ≠ w := (Finset.mem_erase.mp (hb_eq ▸ Finset.mem_singleton_self b)).1
  have he1_eq : e₁ = {w, a} := by
    ext x; by_cases hxw : x = w
    · subst hxw; simp [hw1]
    · have : x ∈ e₁ ↔ x ∈ e₁.erase w := by simp [Finset.mem_erase, hxw]
      rw [this, ha_eq]; simp [hxw]
  have he2_eq : e₂ = {w, b} := by
    ext x; by_cases hxw : x = w
    · subst hxw; simp [hw2]
    · have : x ∈ e₂ ↔ x ∈ e₂.erase w := by simp [Finset.mem_erase, hxw]
      rw [this, hb_eq]; simp [hxw]
  have hab : a ≠ b := fun h => hne (by rw [he1_eq, he2_eq, h])
  intro hceq
  have hval : (∑ x ∈ e₁, x.val) % n = (∑ x ∈ e₂, x.val) % n := congrArg Fin.val hceq
  rw [he1_eq, he2_eq, Finset.sum_pair haw.symm, Finset.sum_pair hbw.symm] at hval
  -- From (w + a) % n = (w + b) % n with a, b < n, deduce a = b
  have hmod : a.val % n = b.val % n := by
    have h1m : (w.val + a.val) % n = (w.val + b.val) % n := hval
    have hwa : w.val + a.val < 2 * n := by omega
    have hwb : w.val + b.val < 2 * n := by omega
    by_cases hlt1 : w.val + a.val < n <;> by_cases hlt2 : w.val + b.val < n
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1m; omega
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (by omega : n ≤ w.val + b.val),
        Nat.mod_eq_of_lt (by omega)] at h1m
      -- w + a = w + b - n => b = a + n, impossible since b < n
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ w.val + a.val),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt2] at h1m
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ w.val + a.val),
        Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega : n ≤ w.val + b.val),
        Nat.mod_eq_of_lt (by omega)] at h1m
      omega
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
  exact hab (Fin.ext hmod)

/-- Explicit `n`-edge-coloring of `H_{n, n-2} = L({e₀})` for every `n ≥ 5` and `|e₀| = n - 2`:
give color `n - 1` to `e₀` and the disjoint 2-edge `univ \ e₀ = {a, b}`, and properly
`(n - 2)`-edge-color the remaining `K_{n-2, 2}` edges by `i` and `(i + 1) % (n - 2)`. -/
theorem H_n_nminus2_edgeColorable {n : ℕ} (hn : 5 ≤ n) (e₀ : Finset (Fin n))
    (he₀ : e₀.card = n - 2) :
    EdgeColorable (linearCompletion {e₀}) n := by
  classical
  have hcomp_card : (Finset.univ \ e₀).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, he₀]; omega
  obtain ⟨a, b, hab, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp_card
  have ha_in : a ∈ Finset.univ \ e₀ := by rw [hcomp_eq]; simp
  have hb_in : b ∈ Finset.univ \ e₀ := by rw [hcomp_eq]; simp
  have ha_not : a ∉ e₀ := (Finset.mem_sdiff.mp ha_in).2
  have hb_not : b ∉ e₀ := (Finset.mem_sdiff.mp hb_in).2
  have hmem_comp : ∀ x : Fin n, x ∉ e₀ ↔ x = a ∨ x = b := by
    intro x
    have : x ∈ Finset.univ \ e₀ ↔ x ∈ ({a, b} : Finset (Fin n)) := by rw [hcomp_eq]
    simpa [Finset.mem_sdiff] using this
  -- Index e₀ by Fin (n - 2)
  let ψ : {x : Fin n // x ∈ e₀} ≃ Fin (n - 2) :=
    Fintype.equivFinOfCardEq (by simp [he₀])
  -- Define coloring on all edges of L({e₀})
  let topCol : Fin n := ⟨n - 1, by omega⟩
  let c : Finset (Fin n) → Fin n := fun e =>
    if e = e₀ ∨ e = {a, b} then topCol
    else if ha : a ∈ e then
      if hne : (e.erase a).Nonempty then
        let x := hne.choose
        if hx : x ∈ e₀ then ⟨(ψ ⟨x, hx⟩).val, by have := (ψ ⟨x, hx⟩).isLt; omega⟩
        else topCol
      else topCol
    else if hb : b ∈ e then
      if hne : (e.erase b).Nonempty then
        let x := hne.choose
        if hx : x ∈ e₀ then
          ⟨((ψ ⟨x, hx⟩).val + 1) % (n - 2), by have := Nat.mod_lt ((ψ ⟨x, hx⟩).val + 1) (by omega : 0 < n - 2); omega⟩
        else topCol
      else topCol
    else topCol
  -- Classify every edge in linearCompletion {e₀}
  have hclassify : ∀ e ∈ linearCompletion {e₀},
      e = e₀ ∨ e = {a, b} ∨ (∃ x ∈ e₀, e = {a, x}) ∨ (∃ x ∈ e₀, e = {b, x}) := by
    intro e he
    rcases Finset.mem_union.mp he with heF | heE2
    · left; exact Finset.mem_singleton.mp heF
    · right
      have h2 := Finset.mem_filter.mp heE2
      have hcard2 : e.card = 2 := (Finset.mem_powersetCard.mp h2.1).2
      have hnot_sub : ¬ e ⊆ e₀ := h2.2 e₀ (Finset.mem_singleton_self e₀)
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
      by_cases hu : u ∈ e₀ <;> by_cases hv : v ∈ e₀
      · exfalso; apply hnot_sub; intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      · rcases (hmem_comp v).mp hv with rfl | rfl
        · right; left; exact ⟨u, hu, Finset.pair_comm u v⟩
        · right; right; exact ⟨u, hu, Finset.pair_comm u v⟩
      · rcases (hmem_comp u).mp hu with rfl | rfl
        · right; left; exact ⟨v, hv, rfl⟩
        · right; right; exact ⟨v, hv, rfl⟩
      · left
        rcases (hmem_comp u).mp hu with rfl | rfl <;>
          rcases (hmem_comp v).mp hv with rfl | rfl
        · exact (huv rfl).elim
        · rfl
        · exact Finset.pair_comm u v
        · exact (huv rfl).elim
  -- Compute c on {a, x} and {b, x} for x ∈ e₀
  have hc_ax : ∀ x (hx : x ∈ e₀), c {a, x} = ⟨(ψ ⟨x, hx⟩).val, by have := (ψ ⟨x, hx⟩).isLt; omega⟩ := by
    intro x hx
    have hax_ne : a ≠ x := fun h => ha_not (h ▸ hx)
    have hne_e0 : ({a, x} : Finset (Fin n)) ≠ e₀ := fun h => by
      have : a ∈ e₀ := h ▸ by simp
      exact ha_not this
    have hne_ab : ({a, x} : Finset (Fin n)) ≠ {a, b} := fun h => by
      have : x ∈ ({a, b} : Finset (Fin n)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ha_not hx
      · exact hb_not hx
    have ha_in : a ∈ ({a, x} : Finset (Fin n)) := by simp
    have her : ({a, x} : Finset (Fin n)).erase a = {x} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hza, rfl | rfl⟩
        · exact (hza rfl).elim
        · rfl
      · rintro rfl; exact ⟨hax_ne.symm, Or.inr rfl⟩
    have hne_er : (({a, x} : Finset (Fin n)).erase a).Nonempty := ⟨x, by rw [her]; simp⟩
    have hch : hne_er.choose = x := by
      have ⟨hne_a, hmem_pair⟩ := Finset.mem_erase.mp hne_er.choose_spec
      rcases Finset.mem_insert.mp hmem_pair with h | h
      · exact absurd h hne_a
      · exact Finset.mem_singleton.mp h
    simp only [c, hne_e0, hne_ab, or_self, ite_false, dif_pos ha_in, dif_pos hne_er]
    simp only [hch, dif_pos hx]
  have hc_bx : ∀ x (hx : x ∈ e₀),
      c {b, x} = ⟨((ψ ⟨x, hx⟩).val + 1) % (n - 2),
        by have := Nat.mod_lt ((ψ ⟨x, hx⟩).val + 1) (by omega : 0 < n - 2); omega⟩ := by
    intro x hx
    have hbx_ne : b ≠ x := fun h => hb_not (h ▸ hx)
    have hne_e0 : ({b, x} : Finset (Fin n)) ≠ e₀ := fun h => by
      have : b ∈ e₀ := h ▸ by simp
      exact hb_not this
    have hne_ab : ({b, x} : Finset (Fin n)) ≠ {a, b} := fun h => by
      have : x ∈ ({a, b} : Finset (Fin n)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ha_not hx
      · exact hb_not hx
    have ha_not_in : a ∉ ({b, x} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, fun h => ha_not (h ▸ hx)⟩
    have hb_in : b ∈ ({b, x} : Finset (Fin n)) := by simp
    have her : ({b, x} : Finset (Fin n)).erase b = {x} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzb, rfl | rfl⟩
        · exact (hzb rfl).elim
        · rfl
      · rintro rfl; exact ⟨hbx_ne.symm, Or.inr rfl⟩
    have hne_er : (({b, x} : Finset (Fin n)).erase b).Nonempty := ⟨x, by rw [her]; simp⟩
    have hch : hne_er.choose = x := by
      have ⟨hne_b, hmem_pair⟩ := Finset.mem_erase.mp hne_er.choose_spec
      rcases Finset.mem_insert.mp hmem_pair with h | h
      · exact absurd h hne_b
      · exact Finset.mem_singleton.mp h
    simp only [c, hne_e0, hne_ab, or_self, ite_false, dif_neg ha_not_in, dif_pos hb_in, dif_pos hne_er]
    simp only [hch, dif_pos hx]
  have hc_e0 : c e₀ = topCol := by simp [c]
  have hc_ab : c {a, b} = topCol := by simp [c]
  have hc_top_lt : ∀ x (hx : x ∈ e₀), (c {a, x}).val < n - 1 ∧ (c {b, x}).val < n - 1 := by
    intro x hx
    rw [hc_ax x hx, hc_bx x hx]
    constructor
    · change (ψ ⟨x, hx⟩).val < n - 1
      have := (ψ ⟨x, hx⟩).isLt; omega
    · change ((ψ ⟨x, hx⟩).val + 1) % (n - 2) < n - 1
      have := Nat.mod_lt ((ψ ⟨x, hx⟩).val + 1) (by omega : 0 < n - 2); omega
  -- Verify properness across all pairs
  refine ⟨c, ?_⟩
  intro e₁ h1 e₂ h2 hne hint
  rcases hclassify e₁ h1 with rfl | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases hclassify e₂ h2 with rfl | rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact (hne rfl).elim
  · -- e₀ and {a, b} are disjoint!
    obtain ⟨w, hw⟩ := hint
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
    rcases hw2 with rfl | rfl
    · exact (ha_not hw1).elim
    · exact (hb_not hw1).elim
  · have hlt := (hc_top_lt y hy).1
    rw [hc_e0]; intro heq; have hv := congrArg Fin.val heq; simp only [topCol] at hv; omega
  · have hlt := (hc_top_lt y hy).2
    rw [hc_e0]; intro heq; have hv := congrArg Fin.val heq; simp only [topCol] at hv; omega
  · obtain ⟨w, hw⟩ := hint
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    rcases hw1 with rfl | rfl
    · exact (ha_not hw2).elim
    · exact (hb_not hw2).elim
  · exact (hne rfl).elim
  · have hlt := (hc_top_lt y hy).1
    rw [hc_ab]; intro heq; have hv := congrArg Fin.val heq; simp only [topCol] at hv; omega
  · have hlt := (hc_top_lt y hy).2
    rw [hc_ab]; intro heq; have hv := congrArg Fin.val heq; simp only [topCol] at hv; omega
  · have hlt := (hc_top_lt x hx).1
    rw [hc_e0]; intro heq; have hv := congrArg Fin.val heq; simp only [topCol] at hv; omega
  · have hlt := (hc_top_lt x hx).1
    rw [hc_ab]; intro heq; have hv := congrArg Fin.val heq; simp only [topCol] at hv; omega
  · -- {a, x} and {a, y} with x ≠ y: colors are ψ(x) ≠ ψ(y)
    have hxy : x ≠ y := fun h => hne (by rw [h])
    rw [hc_ax x hx, hc_ax y hy]
    intro heq
    have hval := congrArg Fin.val heq
    exact hxy (congrArg Subtype.val (ψ.injective (Fin.ext hval)))
  · -- {a, x} and {b, y} intersect => x = y, and i ≠ (i + 1) % (n - 2) since n - 2 ≥ 3
    obtain ⟨w, hw⟩ := hint
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    have hxy : x = y := by
      rcases hw1 with rfl | rfl
      · rcases hw2 with h2a | h2b
        · exact (hab h2a).elim
        · exact (ha_not (h2b ▸ hy)).elim
      · rcases hw2 with h2a | h2b
        · exact (hb_not (h2a ▸ hx)).elim
        · exact h2b
    subst hxy
    rw [hc_ax x hx, hc_bx x hy]
    intro heq
    have hval : (ψ ⟨x, hx⟩).val = ((ψ ⟨x, hx⟩).val + 1) % (n - 2) := congrArg Fin.val heq
    have hlt := (ψ ⟨x, hx⟩).isLt
    by_cases hlast : (ψ ⟨x, hx⟩).val + 1 < n - 2
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have htop : (ψ ⟨x, hx⟩).val + 1 = n - 2 := by omega
      rw [htop, Nat.mod_self] at hval; omega
  · have hlt := (hc_top_lt x hx).2
    rw [hc_e0]; intro heq; have hv := congrArg Fin.val heq; simp only [topCol] at hv; omega
  · have hlt := (hc_top_lt x hx).2
    rw [hc_ab]; intro heq; have hv := congrArg Fin.val heq; simp only [topCol] at hv; omega
  · -- {b, x} and {a, y} intersect => x = y
    obtain ⟨w, hw⟩ := hint
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    have hxy : x = y := by
      rcases hw1 with rfl | rfl
      · rcases hw2 with h2a | h2b
        · exact (hab.symm h2a).elim
        · exact (hb_not (h2b ▸ hy)).elim
      · rcases hw2 with h2a | h2b
        · exact (ha_not (h2a ▸ hx)).elim
        · exact h2b
    subst hxy
    rw [hc_bx x hx, hc_ax x hy]
    intro heq
    have hval : ((ψ ⟨x, hx⟩).val + 1) % (n - 2) = (ψ ⟨x, hx⟩).val := congrArg Fin.val heq
    have hlt := (ψ ⟨x, hx⟩).isLt
    by_cases hlast : (ψ ⟨x, hx⟩).val + 1 < n - 2
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have htop : (ψ ⟨x, hx⟩).val + 1 = n - 2 := by omega
      rw [htop, Nat.mod_self] at hval; omega
  · -- {b, x} and {b, y} with x ≠ y: (ψ(x) + 1) % (n - 2) ≠ (ψ(y) + 1) % (n - 2)
    have hxy : x ≠ y := fun h => hne (by rw [h])
    rw [hc_bx x hx, hc_bx y hy]
    intro heq
    have hval : ((ψ ⟨x, hx⟩).val + 1) % (n - 2) = ((ψ ⟨y, hy⟩).val + 1) % (n - 2) :=
      congrArg Fin.val heq
    have hxlt := (ψ ⟨x, hx⟩).isLt
    have hylt := (ψ ⟨y, hy⟩).isLt
    have hEqVal : (ψ ⟨x, hx⟩).val = (ψ ⟨y, hy⟩).val := by
      by_cases h1l : (ψ ⟨x, hx⟩).val + 1 < n - 2 <;> by_cases h2l : (ψ ⟨y, hy⟩).val + 1 < n - 2
      · rw [Nat.mod_eq_of_lt h1l, Nat.mod_eq_of_lt h2l] at hval; omega
      · have h2t : (ψ ⟨y, hy⟩).val + 1 = n - 2 := by omega
        rw [Nat.mod_eq_of_lt h1l, h2t, Nat.mod_self] at hval; omega
      · have h1t : (ψ ⟨x, hx⟩).val + 1 = n - 2 := by omega
        rw [h1t, Nat.mod_self, Nat.mod_eq_of_lt h2l] at hval; omega
      · omega
    exact hxy (congrArg Subtype.val (ψ.injective (Fin.ext hEqVal)))

/-- **Lemma R3(c) (`DESIGN.md` §1, general `n ≥ 5`)**: Assuming EFL holds for `n - 1`,
in any minimal counterexample `(F, E*)` at `n ≥ 5`, `|F| ≥ 1` and every `e ∈ F` satisfies
`3 ≤ |e| ≤ n - 3`. -/
theorem lemma_R3c_bounds {n : ℕ} (hn : 5 ≤ n) (hL1 : EFLHolds (n - 1))
    (M : MinimalEFLCounterexample n) :
    1 ≤ M.F.card ∧ ∀ e ∈ M.F, 3 ≤ e.card ∧ e.card ≤ n - 3 := by
  have hF_ne : M.F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcol := complete_graph_edgeColorable n (by omega)
    rw [← hemp] at hcol
    exact M.hEstar_not_col (edgeColorable_mono M.hEstar_sub hcol)
  refine ⟨Finset.card_pos.mpr hF_ne, fun e he => ?_⟩
  have hge3 : 3 ≤ e.card := M.hF_large.2 e he
  refine ⟨hge3, ?_⟩
  -- Pick any v ∈ e; exc M.F v ≤ n - 4 gives e.card - 2 ≤ n - 4, so e.card ≤ n - 2.
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
  have hexc_le : exc M.F v₀ ≤ n - 4 :=
    (lemma_R3b_hereditary_excess_and_deg (by omega) hL1 M M.F Subset.rfl v₀).1
  have hterm : e.card - 2 ≤ exc M.F v₀ := by
    unfold exc
    exact Finset.single_le_sum (f := fun g : Finset (Fin n) => g.card - 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨he, hv₀⟩)
  have hle_nm2 : e.card ≤ n - 2 := by omega
  by_contra hgt
  have hcard_eq : e.card = n - 2 := by omega
  -- If |e| = n - 2, show F = {e}: no other edge f ∈ F can meet e (else exc ≥ (n-4)+1)
  -- and |univ \ e| = 2 forbids disjoint large edges!
  have hF_eq : M.F = {e} := by
    ext f
    simp only [Finset.mem_singleton]
    constructor
    · intro hf
      by_contra hne
      by_cases hmeet : (e ∩ f).Nonempty
      · obtain ⟨v, hv⟩ := hmeet
        obtain ⟨hve, hvf⟩ := Finset.mem_inter.mp hv
        have hexc_v := (lemma_R3b_hereditary_excess_and_deg (by omega) hL1 M M.F Subset.rfl v).1
        have hpair_sub : ({e, f} : Finset (Finset (Fin n))) ⊆ M.F.filter (fun g => v ∈ g) := by
          intro g hg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he, hve⟩
          · exact Finset.mem_filter.mpr ⟨hf, hvf⟩
        have hsum_ge : (e.card - 2) + (f.card - 2) ≤ exc M.F v := by
          unfold exc
          calc (e.card - 2) + (f.card - 2)
              = ∑ g ∈ ({e, f} : Finset (Finset (Fin n))), (g.card - 2) :=
                (Finset.sum_pair (f := fun g : Finset (Fin n) => g.card - 2) (Ne.symm hne)).symm
            _ ≤ ∑ g ∈ M.F.filter (fun g => v ∈ g), (g.card - 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ => Nat.zero_le _)
        have hf3 := M.hF_large.2 f hf
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hmeet
        have hf_sub : f ⊆ Finset.univ \ e := by
          intro x hxf
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxe => ?_⟩
          have : x ∈ e ∩ f := Finset.mem_inter.mpr ⟨hxe, hxf⟩
          simp [hmeet] at this
        have hcomp : (Finset.univ \ e).card = 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_eq]
          omega
        have hf_le2 : f.card ≤ 2 := (Finset.card_le_card hf_sub).trans (le_of_eq hcomp)
        have hf3 := M.hF_large.2 f hf
        omega
    · rintro rfl; exact he
  have hcol := H_n_nminus2_edgeColorable hn e hcard_eq
  rw [← hF_eq] at hcol
  exact M.hEstar_not_col (edgeColorable_mono M.hEstar_sub hcol)

/-- **Corollary: Complete Lemma R3 at `n = 13` (`DESIGN.md` §1)**:
Assuming `EFLHolds 12` (L1), any minimal counterexample `(F, E*)` at `n = 13` satisfies:
`∀ v, 3 ≤ vdeg E* v`, `∀ Fr ⊆ F, ∀ v, exc Fr v ≤ 9 ∧ vdeg Fr v ≤ 6`, `1 ≤ F.card`,
and `∀ e ∈ F, 3 ≤ e.card ∧ e.card ≤ 10`. -/
theorem lemma_R3_n13 (hL1 : EFLHolds 12) (M : MinimalEFLCounterexample 13) :
    (∀ v : Fin 13, 3 ≤ vdeg M.Estar v) ∧
    (∀ Fr ⊆ M.F, ∀ v : Fin 13, exc Fr v ≤ 9 ∧ vdeg Fr v ≤ 6) ∧
    1 ≤ M.F.card ∧
    (∀ e ∈ M.F, 3 ≤ e.card ∧ e.card ≤ 10) := by
  have h1 := fun v => lemma_R3a_min_vdeg_ge_three (n := 13) (by omega) hL1 M v
  have h2 := fun Fr hFr v => lemma_R3b_hereditary_excess_and_deg (n := 13) (by omega) hL1 M Fr hFr v
  have h3 := lemma_R3c_bounds (n := 13) (by omega) hL1 M
  exact ⟨h1, h2, h3.1, h3.2⟩

end LemmaR3

#print axioms lemma_R1_linear_space_completion
#print axioms lemma_R2_minimal_counterexample
#print axioms vdeg_linearCompletion_add_exc
#print axioms lemma_R3a_min_vdeg_ge_three
#print axioms lemma_R3b_hereditary_excess_and_deg
#print axioms lemma_R3c_bounds
#print axioms lemma_R3_n13

end Discoveries2026.EFLReductionsR1toR3
