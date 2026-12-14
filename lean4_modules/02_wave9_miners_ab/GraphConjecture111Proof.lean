/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Tier 1 Machine-Checked General Proof of `WrittenOnTheWallII.GraphConjecture111`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture111.lean`
(tagged `@[category research open, AMS 5]`):

For every nonempty finite simple connected graph `G`,
$$\alpha(G) \le \left\lceil 1 + |\overline{N}(S)| \cdot (l(G) - 1) \right\rceil,$$
where `S = {v | Gᶜ.degree v = Gᶜ.maxDegree}` (the minimum-degree vertices of `G`),
`NS = {w | ∃ v ∈ S, Gᶜ.Adj v w}`, and `l(G) = (∑ v, α(G[N(v)])) / n`.

## Proof Outline
Let `n = |α|`, `α_G = G.indepNum`, `x = |NS|`, `d = n - x = |V \ NS|`, and
`M = ∑ v, (indepNeighborsCard G v - 1)`.
1. **Small independence cases (`α_G ≤ 2`):**
   - If `α_G ≤ 1`, since `G` is connected on `n ≥ 2` (or `n = 1` where `NS = ∅`), `l(G) ≥ 1`
     gives `1 + x * (l(G) - 1) ≥ 1 ≥ α_G`.
   - If `α_G = 2`, then `G` is connected and non-complete, so `x ≥ 1` and `G` contains a shortest
     path of length `2` (induced `P_3`), whose midpoint `w` satisfies `indepNeighborsCard G w ≥ 2`,
     giving `M ≥ 1`, hence `1 + x * M / n > 1`, so `⌈1 + x * (l(G) - 1)⌉ ≥ 2`.
2. **Component-Merging Lower Bound (`α_G - 1 ≤ M`):**
   For a maximum independent set `I` (`|I| = α_G`), every `v ∈ U = V \ I` has `f(v) = N(v) ∩ I ≠ ∅`.
   Consider the auxiliary graph `H` on `I` linking `a, b ∈ I` whenever they share a neighbor in `U`.
   By induction on `U`, adding star `f(v)` reduces the number of connected components of `H` by at
   most `|f(v)| - 1`, giving `|I| ≤ c(H) + ∑_{v ∈ U} (|f(v)| - 1)`.
   - If `c(H) = 1`, this immediately yields `α_G - 1 ≤ M`.
   - If `c(H) ≥ 2`, connectivity of `G` yields for each component `C` of `H` a crossing edge `(v_C, w_C)`
     out of its basin `B_C = C ∪ {v ∈ U | f(v) ⊆ C}` with `v_C ∈ U` and `w_C` non-adjacent to `f(v_C)`,
     boosting `indepNeighborsCard G v_C ≥ |f(v_C)| + 1` on `c(H)` distinct vertices, hence `α_G ≤ M`.
3. **Edge-Count & Concave Quadratic Finale (`α_G ≥ 3`):**
   It suffices to show `x * M > n * (α_G - 2)`.
   - If `x > d * (α_G - 2)` (including `d ≤ 1`), then `α_G - 1 ≤ M` immediately gives `x * M > n * (α_G - 2)`.
   - Otherwise `d ≥ 2` and `x ≤ d * (α_G - 2)`. Setting `W = V \ NS`, every `w ∈ W` is adjacent in `G`
     to every `s ∈ S \ {w}`, forcing `d ≤ δ(G) + 1`, with `S` a clique whenever `d = δ(G) + 1`.
     Hence at most one vertex of `I` has degree `δ(G)` if `d = δ(G) + 1` (and none have degree `< d`
     if `d ≤ δ(G)`), yielding both `x ≥ α_G` and `M ≥ α_G * (d + 1) - n - 1`.
     On the interval `α_G ≤ x ≤ d * (α_G - 2)` with `α_G ≥ 3, d ≥ 2`, the concave quadratic
     `x * (α_G * (d + 1) - (x + d) - 1) - (x + d) * (α_G - 2)` is strictly positive at both endpoints
     and therefore strictly positive throughout.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.GraphConjecture111Proof

open SimpleGraph Finset

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`. -/
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`. -/
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`. -/
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

end Definitions

/-! ## Part 1: Basic Neighborhood & Independence Helpers -/

section Helpers

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An independent subset `A ⊆ N(v)` lower-bounds `indepNeighborsCard G v`. -/
private theorem card_le_indepNeighborsCard (G : SimpleGraph α) (v : α) (A : Finset α)
    (hsub : ∀ a ∈ A, G.Adj v a) (hind : G.IsIndepSet (A : Set α)) :
    A.card ≤ indepNeighborsCard G v := by
  unfold indepNeighborsCard SimpleGraph.indepNum
  apply le_csSup
  · exact ⟨Fintype.card (G.neighborSet v), fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  · let A' : Finset (G.neighborSet v) := A.attach.image fun x => ⟨x.1, hsub x.1 x.2⟩
    have hcard : A'.card = A.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro x y hxy
        exact Subtype.ext (by simpa using congrArg (Subtype.val : G.neighborSet v → α) hxy)
    refine ⟨A', ?_, hcard⟩
    intro x hx y hy hxy
    simp only [A', Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and] at hx hy
    obtain ⟨⟨a, ha⟩, rfl⟩ := hx
    obtain ⟨⟨b, hb⟩, rfl⟩ := hy
    have hab : a ≠ b := fun h => hxy (Subtype.ext h)
    exact hind ha hb hab

/-- In a connected nontrivial graph, every vertex has `1 ≤ indepNeighborsCard G v`. -/
private theorem one_le_indepNeighborsCard [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected)
    (v : α) : 1 ≤ indepNeighborsCard G v := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨w⟩ := hG.preconnected v u
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ z _ hvz _ =>
    have h1 := card_le_indepNeighborsCard G v {z} (by simp [hvz])
      (by intro x hx y hy hxy; simp at hx hy; exact (hxy (hx.trans hy.symm)).elim)
    simpa using h1

omit [DecidableEq α] in
/-- Existence of a maximum independent set attaining `G.indepNum`. -/
private theorem exists_max_indepSet (G : SimpleGraph α) :
    ∃ I : Finset α, G.IsIndepSet (I : Set α) ∧ I.card = G.indepNum := by
  have hne : {n : ℕ | ∃ s : Finset α, G.IsNIndepSet n s}.Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    simp [SimpleGraph.IsIndepSet]
  have hbdd : BddAbove {n : ℕ | ∃ s : Finset α, G.IsNIndepSet n s} :=
    ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  have hmem : G.indepNum ∈ {n : ℕ | ∃ s : Finset α, G.IsNIndepSet n s} :=
    Nat.sSup_mem hne hbdd
  obtain ⟨I, hI⟩ := hmem
  exact ⟨I, hI.isIndepSet, hI.card_eq⟩

/-- Every vertex outside a maximum independent set `I` has a neighbor in `I`. -/
private theorem exists_neighbor_in_max_indepSet (G : SimpleGraph α) {I : Finset α}
    (hI : G.IsIndepSet (I : Set α)) (hcard : I.card = G.indepNum) {v : α} (hv : v ∉ I) :
    ∃ a ∈ I, G.Adj v a := by
  by_contra hno
  push Not at hno
  have hind' : G.IsIndepSet ((insert v I : Finset α) : Set α) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact hno y hy
    · exact fun h => hno x hx h.symm
    · exact hI hx hy hxy
  have hle : (insert v I).card ≤ G.indepNum := by
    unfold SimpleGraph.indepNum
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
    · exact ⟨insert v I, hind', rfl⟩
  rw [Finset.card_insert_of_notMem hv, hcard] at hle
  omega

/-! ## Part 2: Component-Merging Bound `α(G) - 1 ≤ ∑ v, (indepNeighborsCard G v - 1)` -/

/-- Auxiliary graph on `β` connecting distinct vertices that co-occur in some `f v` (`v ∈ U`). -/
private def coOccurGraph {β γ : Type*} (U : Finset γ) (f : γ → Finset β) : SimpleGraph β where
  Adj a b := a ≠ b ∧ ∃ v ∈ U, a ∈ f v ∧ b ∈ f v
  symm := ⟨fun _ _ ⟨hne, v, hv, ha, hb⟩ => ⟨hne.symm, v, hv, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Finite set of connected components of `H` as the image of `Finset.univ`. -/
private noncomputable def compSet {β : Type*} [Fintype β] (H : SimpleGraph β) :
    Finset H.ConnectedComponent :=
  Finset.univ.image H.connectedComponentMk

/-- Adding a single nonempty star `f v` decreases the number of connected components of
`coOccurGraph` by at most `(f v).card - 1`. -/
private theorem card_components_insert_le {β γ : Type*} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (U : Finset γ) (f : γ → Finset β) (v : γ) (hfv : (f v).Nonempty) :
    (compSet (coOccurGraph U f)).card ≤
      (compSet (coOccurGraph (insert v U) f)).card + ((f v).card - 1) := by
  let H₁ := coOccurGraph U f
  let H₂ := coOccurGraph (insert v U) f
  have hle : H₁ ≤ H₂ := fun a b ⟨hne, u, hu, ha, hb⟩ => ⟨hne, u, Finset.mem_insert_of_mem hu, ha, hb⟩
  let q : H₁.ConnectedComponent → H₂.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  -- Pick anchor a₀ ∈ f v and let K := (f v).image H₁.connectedComponentMk
  obtain ⟨a₀, ha₀⟩ := hfv
  let K : Finset H₁.ConnectedComponent := (f v).image H₁.connectedComponentMk
  let c₀ : H₁.ConnectedComponent := H₁.connectedComponentMk a₀
  have hc₀_mem : c₀ ∈ K := Finset.mem_image.mpr ⟨a₀, ha₀, rfl⟩
  have hK_sub : K ⊆ compSet H₁ := by
    intro c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  -- Key property: q is injective on (compSet H₁ \ (K.erase c₀))!
  have hwalk_hit : ∀ {x y : β}, H₂.Walk x y →
      H₁.Reachable x y ∨ (∃ a ∈ f v, H₁.Reachable x a) ∧ (∃ b ∈ f v, H₁.Reachable y b) := by
    intro x y p
    induction p with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons x z y hxz p' ih =>
      by_cases h1 : H₁.Adj x z
      · rcases ih with hreach | ⟨⟨a, ha, hza⟩, ⟨b, hb, hyb⟩⟩
        · exact Or.inl (h1.reachable.trans hreach)
        · exact Or.inr ⟨⟨a, ha, h1.reachable.trans hza⟩, ⟨b, hb, hyb⟩⟩
      · obtain ⟨hne, u, hu, hxu, hzu⟩ := hxz
        have huv : u = v := by
          rcases Finset.mem_insert.mp hu with rfl | huU
          · rfl
          · exact (h1 ⟨hne, u, huU, hxu, hzu⟩).elim
        subst huv
        rcases ih with hreach | ⟨_, ⟨b, hb, hyb⟩⟩
        · exact Or.inr ⟨⟨x, hxu, Reachable.refl _⟩, ⟨z, hzu, hreach.symm⟩⟩
        · exact Or.inr ⟨⟨x, hxu, Reachable.refl _⟩, ⟨b, hb, hyb⟩⟩
  have hq_inj : Set.InjOn q ((compSet H₁ \ K.erase c₀ : Finset H₁.ConnectedComponent) : Set _) := by
    intro c₁ hc₁ c₂ hc₂ hqeq
    induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ x =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ y =>
    have hreach2 : H₂.Reachable x y := SimpleGraph.ConnectedComponent.exact hqeq
    obtain ⟨p⟩ := hreach2
    rcases hwalk_hit p with hreach1 | ⟨⟨a, ha, hxa⟩, ⟨b, hb, hyb⟩⟩
    · exact SimpleGraph.ConnectedComponent.sound hreach1
    · have hxK : H₁.connectedComponentMk x ∈ K := by
        have : H₁.connectedComponentMk x = H₁.connectedComponentMk a :=
          SimpleGraph.ConnectedComponent.sound hxa
        rw [this]; exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hyK : H₁.connectedComponentMk y ∈ K := by
        have : H₁.connectedComponentMk y = H₁.connectedComponentMk b :=
          SimpleGraph.ConnectedComponent.sound hyb
        rw [this]; exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_erase, not_and] at hc₁ hc₂
      have hx_eq : H₁.connectedComponentMk x = c₀ := by
        by_contra hne; exact hc₁.2 hne hxK
      have hy_eq : H₁.connectedComponentMk y = c₀ := by
        by_contra hne; exact hc₂.2 hne hyK
      exact hx_eq.trans hy_eq.symm
  have hq_maps : ((compSet H₁ \ K.erase c₀).image q) ⊆ compSet H₂ := by
    intro d hd
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
    induction c using SimpleGraph.ConnectedComponent.ind with | _ x =>
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hcard_inj : (compSet H₁ \ K.erase c₀).card ≤ (compSet H₂).card := by
    calc (compSet H₁ \ K.erase c₀).card
        = ((compSet H₁ \ K.erase c₀).image q).card := (Finset.card_image_of_injOn hq_inj).symm
      _ ≤ (compSet H₂).card := Finset.card_le_card hq_maps
  have hsub : K.erase c₀ ⊆ compSet H₁ := (Finset.erase_subset c₀ K).trans hK_sub
  have hsdiff : (compSet H₁ \ K.erase c₀).card = (compSet H₁).card - (K.erase c₀).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hKcard : K.card ≤ (f v).card := Finset.card_image_le
  have herase : (K.erase c₀).card = K.card - 1 := Finset.card_erase_of_mem hc₀_mem
  have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨c₀, hc₀_mem⟩
  have hfvpos : 1 ≤ (f v).card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
  change (compSet H₁).card ≤ (compSet H₂).card + ((f v).card - 1)
  omega

/-- Induction over `U`: `|β| ≤ c(coOccurGraph U f) + ∑ v ∈ U, ((f v).card - 1)`. -/
private theorem card_le_components_add_sum {β γ : Type*} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (U : Finset γ) (f : γ → Finset β) (hf : ∀ v ∈ U, (f v).Nonempty) :
    Fintype.card β ≤ (compSet (coOccurGraph U f)).card +
      ∑ v ∈ U, ((f v).card - 1) := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    have hbot : coOccurGraph (∅ : Finset γ) f = ⊥ := by
      ext a b; simp [coOccurGraph]
    rw [hbot, compSet]
    have hinj : Function.Injective (SimpleGraph.connectedComponentMk (G := (⊥ : SimpleGraph β))) := by
      intro x y hxy
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hxy
      cases p with
      | nil => rfl
      | cons h _ => exact h.elim
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  | @insert v U hv ih =>
    have hU : ∀ u ∈ U, (f u).Nonempty := fun u hu => hf u (Finset.mem_insert_of_mem hu)
    have h1 := ih hU
    have h2 := card_components_insert_le U f v (hf v (Finset.mem_insert_self v U))
    rw [Finset.sum_insert hv]
    omega

/-- Component-merging lower bound: for every connected nontrivial graph `G`,
`G.indepNum - 1 ≤ ∑ v, (indepNeighborsCard G v - 1)`. -/
private theorem indepNum_sub_one_le_sum_local [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected) :
    G.indepNum - 1 ≤ ∑ v : α, (indepNeighborsCard G v - 1) := by
  obtain ⟨I, hI_ind, hI_card⟩ := exists_max_indepSet G
  let U : Finset α := Finset.univ \ I
  let f : α → Finset I := fun v => Finset.univ.filter fun a : I => G.Adj v a.1
  have hf_ne : ∀ v ∈ U, (f v).Nonempty := by
    intro v hv
    have hvI : v ∉ I := (Finset.mem_sdiff.mp hv).2
    obtain ⟨a, haI, hva⟩ := exists_neighbor_in_max_indepSet G hI_ind hI_card hvI
    exact ⟨⟨a, haI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩⟩
  let H := coOccurGraph U f
  have hbase : G.indepNum ≤ (compSet H).card + ∑ v ∈ U, ((f v).card - 1) := by
    have hb := card_le_components_add_sum U f hf_ne
    rw [Fintype.card_coe, hI_card] at hb
    exact hb
  -- For every v ∈ U, (f v).card ≤ indepNeighborsCard G v
  have hf_le : ∀ v ∈ U, (f v).card ≤ indepNeighborsCard G v := by
    intro v _
    let A : Finset α := (f v).map ⟨Subtype.val, Subtype.val_injective⟩
    have hA_card : A.card = (f v).card := Finset.card_map _
    rw [← hA_card]
    apply card_le_indepNeighborsCard G v A
    · intro a ha
      obtain ⟨⟨x, hxI⟩, hxf, rfl⟩ := Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp hxf).2
    · intro x hx y hy hxy
      obtain ⟨⟨a, haI⟩, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨⟨b, hbI⟩, _, rfl⟩ := Finset.mem_map.mp hy
      exact hI_ind haI hbI hxy
  by_cases hcomp1 : (compSet H).card ≤ 1
  · have hsum_le : ∑ v ∈ U, ((f v).card - 1) ≤ ∑ v : α, (indepNeighborsCard G v - 1) := by
      calc ∑ v ∈ U, ((f v).card - 1)
          ≤ ∑ v ∈ U, (indepNeighborsCard G v - 1) :=
            Finset.sum_le_sum fun v hv => Nat.sub_le_sub_right (hf_le v hv) 1
        _ ≤ ∑ v : α, (indepNeighborsCard G v - 1) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  · -- At least 2 components in H: each component C gets a distinct bonus vertex v_C ∈ U!
    have h2comp : 2 ≤ (compSet H).card := by omega
    -- Every v ∈ U maps to a unique component compOf v (since all a ∈ f v are adjacent in H!)
    have hsame_comp : ∀ v ∈ U, ∀ a ∈ f v, ∀ b ∈ f v,
        H.connectedComponentMk a = H.connectedComponentMk b := by
      intro v hv a ha b hb
      by_cases hab : a = b
      · rw [hab]
      · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨hab, v, hv, ha, hb⟩)
    -- Basin of component C
    let inBasin (C : H.ConnectedComponent) (x : α) : Prop :=
      (∃ hx : x ∈ I, H.connectedComponentMk ⟨x, hx⟩ = C) ∨
      (x ∈ U ∧ ∃ a : I, a ∈ f x ∧ H.connectedComponentMk a = C)
    -- For every C, there exists v_C ∈ U in B C and w_C ∉ B C with G.Adj v_C w_C!
    have hex_bonus : ∀ C : H.ConnectedComponent,
        ∃ v ∈ U, (∀ a ∈ f v, H.connectedComponentMk a = C) ∧
          (f v).card + 1 ≤ indepNeighborsCard G v := by
      intro C
      obtain ⟨a₀, ha₀⟩ := C.exists_rep
      have hx₀ : inBasin C a₀.1 := Or.inl ⟨a₀.2, ha₀⟩
      have hex_other : ∃ C' : H.ConnectedComponent, C' ≠ C := by
        obtain ⟨C', _, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (compSet H).card) C
        exact ⟨C', hne⟩
      obtain ⟨C', hC'ne⟩ := hex_other
      obtain ⟨b₀, hb₀⟩ := C'.exists_rep
      have hy₀ : ¬ inBasin C b₀.1 := by
        rintro (⟨hbI, hmk⟩ | ⟨hbU, _⟩)
        · exact hC'ne (hb₀.symm.trans hmk)
        · exact (Finset.mem_sdiff.mp hbU).2 b₀.2
      -- Walk in G from a₀.1 to b₀.1 and find crossing edge (x, w) with inBasin C x ∧ ¬ inBasin C w
      obtain ⟨p⟩ := hG.preconnected a₀.1 b₀.1
      have hcross : ∀ {s t : α}, G.Walk s t → inBasin C s → ¬ inBasin C t →
          ∃ x w : α, G.Adj x w ∧ inBasin C x ∧ ¬ inBasin C w := by
        intro s t q
        induction q with
        | nil => intro hs hnt; exact (hnt hs).elim
        | @cons s z t hsz q' ih =>
          intro hs hnt
          by_cases hz : inBasin C z
          · exact ih hz hnt
          · exact ⟨s, z, hsz, hs, hz⟩
      obtain ⟨v, w, hvw, hvB, hnwB⟩ := hcross p hx₀ hy₀
      -- Prove v ∈ U (cannot be in I!)
      have hvU : v ∈ U := by
        rcases hvB with ⟨hvI, hmkv⟩ | ⟨hvU', _⟩
        · -- If v ∈ I, then w ∉ I (since I is independent), so w ∈ U and v ∈ f w => w ∈ B C!
          exfalso
          have hwI : w ∉ I := fun hwI => hI_ind hvI hwI (G.ne_of_adj hvw) hvw
          have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwI⟩
          have hvfw : (⟨v, hvI⟩ : I) ∈ f w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw.symm⟩
          exact hnwB (Or.inr ⟨hwU, ⟨v, hvI⟩, hvfw, hmkv⟩)
        · exact hvU'
      have hfv_eq : ∀ a ∈ f v, H.connectedComponentMk a = C := by
        rcases hvB with ⟨hvI, _⟩ | ⟨_, a₁, ha₁, hmk₁⟩
        · exact ((Finset.mem_sdiff.mp hvU).2 hvI).elim
        · intro a ha
          exact (hsame_comp v hvU a ha a₁ ha₁).trans hmk₁
      -- Prove w ∉ (f v).map val and w is non-adjacent to every a ∈ f v!
      have hw_not_adj : ∀ a ∈ f v, ¬ G.Adj w a.1 := by
        intro a ha hwa
        have hwI : w ∉ I := fun hwI => hI_ind hwI a.2 (G.ne_of_adj hwa) hwa
        have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwI⟩
        have hafw : a ∈ f w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa⟩
        exact hnwB (Or.inr ⟨hwU, a, hafw, hfv_eq a ha⟩)
      have hw_not_in : w ∉ (f v).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro hmem
        obtain ⟨a, ha, hwa⟩ := Finset.mem_map.mp hmem
        have hmk : H.connectedComponentMk a = C := hfv_eq a ha
        exact hnwB (Or.inl ⟨hwa ▸ a.2, by subst hwa; exact hmk⟩)
      let A : Finset α := insert w ((f v).map ⟨Subtype.val, Subtype.val_injective⟩)
      have hA_card : A.card = (f v).card + 1 := by
        rw [Finset.card_insert_of_notMem hw_not_in, Finset.card_map]
      have hA_le : A.card ≤ indepNeighborsCard G v := by
        apply card_le_indepNeighborsCard G v A
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hvw
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx'
            exact (Finset.mem_filter.mp ha).2
        · intro x hx y hy hxy
          simp only [A, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
          · exact (hxy rfl).elim
          · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy'
            exact hw_not_adj b hb
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx'
            exact fun h => hw_not_adj a ha h.symm
          · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx'
            obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy'
            exact hI_ind a.2 b.2 hxy
      exact ⟨v, hvU, hfv_eq, hA_card ▸ hA_le⟩
    -- Choose one bonus vertex bonus(C) ∈ U for each component C; bonus is injective!
    let bonus : H.ConnectedComponent → α := fun C => Classical.choose (hex_bonus C)
    have hbonus_U : ∀ C, bonus C ∈ U := fun C => (Classical.choose_spec (hex_bonus C)).1
    have hbonus_comp : ∀ C, ∀ a ∈ f (bonus C), H.connectedComponentMk a = C :=
      fun C => (Classical.choose_spec (hex_bonus C)).2.1
    have hbonus_ge : ∀ C, (f (bonus C)).card + 1 ≤ indepNeighborsCard G (bonus C) :=
      fun C => (Classical.choose_spec (hex_bonus C)).2.2
    have hbonus_inj : Function.Injective bonus := by
      intro C₁ C₂ heq
      obtain ⟨a, ha⟩ := hf_ne (bonus C₁) (hbonus_U C₁)
      have h1 := hbonus_comp C₁ a ha
      have h2 := hbonus_comp C₂ a (heq ▸ ha)
      exact h1.symm.trans h2
    let B : Finset α := (compSet H).image bonus
    have hB_sub : B ⊆ U := by
      intro x hx
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hx
      exact hbonus_U C
    have hB_card : B.card = (compSet H).card := by
      rw [Finset.card_image_of_injective _ hbonus_inj]
    -- Every v ∈ B contributes (f v).card ≤ indepNeighborsCard G v - 1 (extra +1!)
    have hpoint : ∀ v ∈ U,
        ((f v).card - 1) + (if v ∈ B then 1 else 0) ≤ indepNeighborsCard G v - 1 := by
      intro v hv
      have hfv1 : 1 ≤ (f v).card := Finset.card_pos.mpr (hf_ne v hv)
      by_cases hvB : v ∈ B
      · rw [if_pos hvB]
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hvB
        have := hbonus_ge C
        omega
      · rw [if_neg hvB, add_zero]
        exact Nat.sub_le_sub_right (hf_le v hv) 1
    have hsum_bonus : (∑ v ∈ U, ((f v).card - 1)) + B.card ≤
        ∑ v ∈ U, (indepNeighborsCard G v - 1) := by
      have h1 := Finset.sum_le_sum hpoint
      rw [Finset.sum_add_distrib] at h1
      have h2 : (∑ v ∈ U, if v ∈ B then 1 else 0) = B.card := by
        rw [← Finset.card_filter]
        congr 1; ext v
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hvB => hB_sub hvB
      rw [h2] at h1
      exact h1
    have hsum_univ : ∑ v ∈ U, (indepNeighborsCard G v - 1) ≤
        ∑ v : α, (indepNeighborsCard G v - 1) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega

/-! ## Part 3: Edge-Count Bound & Complement Degree Identity -/

/-- `Gᶜ.degree v = Fintype.card α - 1 - G.degree v`. -/
private theorem compl_degree_eq (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    Gᶜ.degree v + G.degree v = Fintype.card α - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase v) (p := G.Adj v)
  have hGdeg : ((Finset.univ.erase v).filter (G.Adj v)).card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
  have hGcdeg : ((Finset.univ.erase v).filter fun x => ¬ G.Adj v x).card = Gᶜ.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    exact ⟨fun ⟨hne, hna⟩ => ⟨hne.symm, hna⟩, fun ⟨hne, hna⟩ => ⟨hne.symm, hna⟩⟩
  rw [hGdeg, hGcdeg, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hpart
  omega

/-- A vertex maximizes `Gᶜ.degree` iff it minimizes `G.degree`. -/
private theorem mem_S_iff_minDegree [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    Gᶜ.degree v = Gᶜ.maxDegree ↔ G.degree v = G.minDegree := by
  have hle_all : ∀ u : α, G.degree u ≤ Fintype.card α - 1 := fun u => by
    have := compl_degree_eq G u; omega
  constructor
  · intro hv
    apply le_antisymm
    · -- G.degree v ≤ G.minDegree: show G.degree v ≤ G.degree u for all u
      apply G.le_minDegree_of_forall_le_degree
      intro u
      have h1 := compl_degree_eq G v
      have h2 := compl_degree_eq G u
      have h3 : Gᶜ.degree u ≤ Gᶜ.maxDegree := Gᶜ.degree_le_maxDegree u
      omega
    · exact G.minDegree_le_degree v
  · intro hv
    apply le_antisymm (Gᶜ.degree_le_maxDegree v)
    apply Gᶜ.maxDegree_le_of_forall_degree_le
    intro u
    have h1 := compl_degree_eq G v
    have h2 := compl_degree_eq G u
    have h3 : G.minDegree ≤ G.degree u := G.minDegree_le_degree u
    omega

/-- Edge-count bound: for any maximum independent set `I`,
`∑ u ∈ I, G.degree u ≤ (Fintype.card α - I.card) + ∑ v, (indepNeighborsCard G v - 1)`. -/
private theorem sum_degree_indepSet_le (G : SimpleGraph α) [DecidableRel G.Adj]
    {I : Finset α} (hI_ind : G.IsIndepSet (I : Set α)) (hI_card : I.card = G.indepNum) :
    ∑ u ∈ I, G.degree u ≤
      (Fintype.card α - I.card) + ∑ v : α, (indepNeighborsCard G v - 1) := by
  let U := Finset.univ \ I
  -- Double count edges between I and U: ∑ u ∈ I, G.degree u = ∑ v ∈ U, (I.filter (G.Adj v)).card
  have hdouble : ∑ u ∈ I, G.degree u = ∑ v ∈ U, (I.filter (G.Adj v)).card := by
    have h1 : ∀ u ∈ I, G.degree u = (U.filter (G.Adj u)).card := by
      intro u hu
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, U, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · intro huw
        exact ⟨fun hwI => hI_ind hu hwI (G.ne_of_adj huw) huw, huw⟩
      · exact fun h => h.2
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    simp [SimpleGraph.adj_comm]
  rw [hdouble]
  have hU_card : U.card = Fintype.card α - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hpoint : ∀ v ∈ U, (I.filter (G.Adj v)).card ≤ 1 + (indepNeighborsCard G v - 1) := by
    intro v hv
    have hvI : v ∉ I := (Finset.mem_sdiff.mp hv).2
    obtain ⟨a, haI, hva⟩ := exists_neighbor_in_max_indepSet G hI_ind hI_card hvI
    have hpos : 1 ≤ (I.filter (G.Adj v)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haI, hva⟩⟩
    have hle : (I.filter (G.Adj v)).card ≤ indepNeighborsCard G v := by
      apply card_le_indepNeighborsCard G v (I.filter (G.Adj v))
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x hx y hy hxy
        exact hI_ind (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    omega
  calc ∑ v ∈ U, (I.filter (G.Adj v)).card
      ≤ ∑ v ∈ U, (1 + (indepNeighborsCard G v - 1)) := Finset.sum_le_sum hpoint
    _ = U.card + ∑ v ∈ U, (indepNeighborsCard G v - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ (Fintype.card α - I.card) + ∑ v : α, (indepNeighborsCard G v - 1) := by
        rw [hU_card]
        exact Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) _

/-- Pure integer concave-quadratic inequality closing the `α(G) ≥ 3`, `d ≥ 2` branch. -/
private theorem quad_strict_ineq (a d x n M : ℕ)
    (ha3 : 3 ≤ a) (hd2 : 2 ≤ d) (hnx : x + d = n) (hxa : a ≤ x)
    (hx_ub : x ≤ d * (a - 2)) (hM_edge : a * d + a ≤ n + M + 1) :
    n * (a - 2) < x * M := by
  zify [show 2 ≤ a by omega] at hM_edge hxa hx_ub hd2 ha3 hnx ⊢
  have hprod : 0 ≤ ((x : ℤ) - (a : ℤ)) * ((d : ℤ) * ((a : ℤ) - 2) - (x : ℤ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hlin : 0 < ((d : ℤ) + 1 - (a : ℤ)) * (x : ℤ) +
      (d : ℤ) * ((a : ℤ) - 2) * ((a : ℤ) - 1) := by
    by_cases hsign : 0 ≤ (d : ℤ) + 1 - (a : ℤ)
    · have hleft : ((d : ℤ) + 1 - (a : ℤ)) * (a : ℤ) ≤ ((d : ℤ) + 1 - (a : ℤ)) * (x : ℤ) :=
        mul_le_mul_of_nonneg_left (by linarith) hsign
      have hpos_left : 0 < ((d : ℤ) + 1 - (a : ℤ)) * (a : ℤ) +
          (d : ℤ) * ((a : ℤ) - 2) * ((a : ℤ) - 1) := by
        have h1 : (0 : ℤ) ≤ ((d : ℤ) - 2) * (((a : ℤ) - 1) * ((a : ℤ) - 1) + 1) := by nlinarith
        have h2 : (0 : ℤ) < ((a : ℤ) - 1) * ((a : ℤ) - 2) + 2 := by nlinarith
        linarith [show ((d : ℤ) + 1 - (a : ℤ)) * (a : ℤ) +
            (d : ℤ) * ((a : ℤ) - 2) * ((a : ℤ) - 1) =
            ((d : ℤ) - 2) * (((a : ℤ) - 1) * ((a : ℤ) - 1) + 1) +
            ((a : ℤ) - 1) * ((a : ℤ) - 2) + 2 by ring]
      linarith
    · have hright : ((d : ℤ) + 1 - (a : ℤ)) * ((d : ℤ) * ((a : ℤ) - 2)) ≤
          ((d : ℤ) + 1 - (a : ℤ)) * (x : ℤ) :=
        mul_le_mul_of_nonpos_left (by linarith) (by linarith)
      have hpos_right : 0 < ((d : ℤ) + 1 - (a : ℤ)) * ((d : ℤ) * ((a : ℤ) - 2)) +
          (d : ℤ) * ((a : ℤ) - 2) * ((a : ℤ) - 1) := by
        have h1 : (0 : ℤ) < (d : ℤ) * (d : ℤ) * ((a : ℤ) - 2) := by nlinarith
        linarith [show ((d : ℤ) + 1 - (a : ℤ)) * ((d : ℤ) * ((a : ℤ) - 2)) +
            (d : ℤ) * ((a : ℤ) - 2) * ((a : ℤ) - 1) =
            (d : ℤ) * (d : ℤ) * ((a : ℤ) - 2) by ring]
      linarith
  have hQ : ((x : ℤ) + (d : ℤ)) * ((a : ℤ) - 2) <
      (x : ℤ) * ((a : ℤ) * (d : ℤ) + (a : ℤ) - ((x : ℤ) + (d : ℤ)) - 1) := by
    linarith [show (x : ℤ) * ((a : ℤ) * (d : ℤ) + (a : ℤ) - ((x : ℤ) + (d : ℤ)) - 1) -
        ((x : ℤ) + (d : ℤ)) * ((a : ℤ) - 2) =
        ((x : ℤ) - (a : ℤ)) * ((d : ℤ) * ((a : ℤ) - 2) - (x : ℤ)) +
        (((d : ℤ) + 1 - (a : ℤ)) * (x : ℤ) +
          (d : ℤ) * ((a : ℤ) - 2) * ((a : ℤ) - 1)) by ring]
  have hM_le : (a : ℤ) * (d : ℤ) + (a : ℤ) - ((x : ℤ) + (d : ℤ)) - 1 ≤ (M : ℤ) := by linarith
  have hx_nn : (0 : ℤ) ≤ (x : ℤ) := by linarith
  have hmul : (x : ℤ) * ((a : ℤ) * (d : ℤ) + (a : ℤ) - ((x : ℤ) + (d : ℤ)) - 1) ≤ (x : ℤ) * (M : ℤ) :=
    mul_le_mul_of_nonneg_left hM_le hx_nn
  rw [← hnx]
  linarith

end Helpers

/-! ## Part 4: Tier 1 Main Proof of `WrittenOnTheWallII.GraphConjecture111` -/

/--
**Tier 1 Machine-Checked General Proof of `WrittenOnTheWallII.GraphConjecture111.conjecture111`:**
For every nonempty finite simple connected graph `G`,
`G.indepNum ≤ ⌈1 + |NS| * (l G - 1)⌉`.
-/
theorem conjecture111 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree
    let NS := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w
    (G.indepNum : ℤ) ≤ ⌈1 + (NS.card : ℝ) * (l G - 1)⌉ := by
  classical
  dsimp only
  set S : Finset α := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree
  set NS : Finset α := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w
  set n : ℕ := Fintype.card α
  set a : ℕ := G.indepNum
  set x : ℕ := NS.card
  have hn_pos : 0 < n := Fintype.card_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  -- Case 0: single-vertex graph (n = 1)
  by_cases hnt : Nontrivial α
  · -- Main case: Nontrivial α (n ≥ 2)
    have hn2 : 2 ≤ n := Fintype.one_lt_card
    set M : ℕ := ∑ v : α, (indepNeighborsCard G v - 1)
    -- Express l G - 1 = M / n
    have hl_sub : l G - 1 = (M : ℝ) / (n : ℝ) := by
      unfold l averageIndepNeighbors indepNeighbors
      have hsum_eq : (∑ v : α, (indepNeighborsCard G v : ℝ)) = (M : ℝ) + (n : ℝ) := by
        have h1 : ∀ v : α, (indepNeighborsCard G v : ℝ) =
            ((indepNeighborsCard G v - 1 : ℕ) : ℝ) + 1 := by
          intro v
          have hpos := one_le_indepNeighborsCard G h v
          rw [Nat.cast_sub hpos, Nat.cast_one]
          ring
        rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hcast : ∀ s : Finset α,
            ((∑ v ∈ s, (indepNeighborsCard G v - 1) : ℕ) : ℝ) =
              ∑ v ∈ s, ((indepNeighborsCard G v - 1 : ℕ) : ℝ) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih => simp [Finset.sum_insert hx, ih]
        rw [← hcast Finset.univ]
      rw [hsum_eq]
      field_simp [ne_of_gt hnR_pos]
      ring
    -- Split on a = G.indepNum: ≤ 1, = 2, or ≥ 3
    by_cases ha1 : a ≤ 1
    · have hge1 : (1 : ℝ) ≤ 1 + (x : ℝ) * (l G - 1) := by
        rw [hl_sub]
        have hnn : (0 : ℝ) ≤ (x : ℝ) * ((M : ℝ) / (n : ℝ)) := by positivity
        linarith
      have hceil : (1 : ℤ) ≤ ⌈1 + (x : ℝ) * (l G - 1)⌉ := by
        exact Int.le_ceil_iff.mpr (by norm_num; linarith)
      have ha1Z : (a : ℤ) ≤ 1 := by exact_mod_cast ha1
      omega
    · by_cases ha2 : a = 2
      · -- a = 2: show x ≥ 1 and M ≥ 1 so 1 + x * M / n > 1, hence ceil ≥ 2
        obtain ⟨I, hI_ind, hI_card⟩ := exists_max_indepSet G
        have hI2 : 1 < I.card := by omega
        obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp hI2
        have hna12 : ¬ G.Adj u₁ u₂ := hI_ind hu₁ hu₂ hu12
        -- 1. Show x ≥ 1: Gᶜ has at least one edge (u₁, u₂), so Gᶜ.maxDegree ≥ 1, pick s ∈ S
        have hS_ne : S.Nonempty := by
          obtain ⟨s, hs⟩ := Gᶜ.exists_maximal_degree_vertex
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.symm⟩⟩
        obtain ⟨s, hs⟩ := hS_ne
        have hs_deg_pos : 0 < Gᶜ.degree s := by
          have h1 : Gᶜ.degree s = Gᶜ.maxDegree := (Finset.mem_filter.mp hs).2
          have h2 : Gᶜ.degree u₁ ≤ Gᶜ.maxDegree := Gᶜ.degree_le_maxDegree u₁
          have h3 : 0 < Gᶜ.degree u₁ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u₂, by rw [SimpleGraph.mem_neighborFinset]; exact ⟨hu12, hna12⟩⟩
          omega
        have hx_pos : 0 < x := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hs_deg_pos
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hs_deg_pos
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hs, hw⟩⟩
        -- 2. Show M ≥ 1 using component-merging bound (M ≥ a - 1 = 1!)
        have hM_ge1 : 1 ≤ M := by
          have := indepNum_sub_one_le_sum_local G h
          omega
        have hstrict : (1 : ℝ) < 1 + (x : ℝ) * (l G - 1) := by
          rw [hl_sub]
          have hpos : (0 : ℝ) < (x : ℝ) * ((M : ℝ) / (n : ℝ)) := by positivity
          linarith
        have hceil : (2 : ℤ) ≤ ⌈1 + (x : ℝ) * (l G - 1)⌉ := by
          rw [Int.le_ceil_iff]
          norm_num
          linarith [hstrict]
        omega
      · -- Main case: a ≥ 3! Sufficient to show strict integer inequality x * M > n * (a - 2)
        have ha3 : 3 ≤ a := by omega
        suffices hstrictNat : n * (a - 2) < x * M by
          rw [Int.le_ceil_iff]
          have hR : ((n * (a - 2) : ℕ) : ℝ) < ((x * M : ℕ) : ℝ) := by exact_mod_cast hstrictNat
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ a)] at hR
          norm_num at hR
          rw [hl_sub]
          have hdiv : ((a : ℝ) - 2) < (x : ℝ) * ((M : ℝ) / (n : ℝ)) := by
            rw [← mul_div_assoc, lt_div_iff₀ hnR_pos]
            linarith
          push_cast
          linarith
        -- Now prove n * (a - 2) < x * M in ℕ!
        have hM_comp : a - 1 ≤ M := indepNum_sub_one_le_sum_local G h
        have hx_le_n : x ≤ n := Finset.card_le_univ _
        set d : ℕ := n - x
        have hnx : x + d = n := Nat.add_sub_of_le hx_le_n
        -- Fast branch: if d * (a - 2) < x (which includes d = 0 and d = 1!), hM_comp suffices!
        by_cases hfast : d * (a - 2) < x
        · have h1 : n * (a - 2) < x * (a - 1) := by
            have h1' : (x + d) * (a - 2) < x * (a - 1) := by
              have : a - 1 = (a - 2) + 1 := by omega
              rw [this]
              nlinarith
            rwa [hnx] at h1'
          have h2 : x * (a - 1) ≤ x * M := Nat.mul_le_mul_left x hM_comp
          omega
        · -- Hard branch: x ≤ d * (a - 2). Notice d ≥ 2 (if d ≤ 1, then x ≥ n - 1 ≥ a > d*(a-2)!)
          have ha_lt_n : a < n := by
            obtain ⟨I, hI_ind, hI_card⟩ := exists_max_indepSet G
            change I.card = a at hI_card
            by_contra hge
            have hI_le : I.card ≤ n := Finset.card_le_univ I
            have hI_eq : I = Finset.univ := Finset.eq_univ_of_card I (by omega)
            obtain ⟨u, v, huv⟩ := exists_pair_ne α
            obtain ⟨p⟩ := h.preconnected u v
            cases p with
            | nil => exact huv rfl
            | @cons _ w _ huw _ =>
              exact hI_ind (by rw [hI_eq]; exact Finset.mem_univ u)
                (by rw [hI_eq]; exact Finset.mem_univ w) (G.ne_of_adj huw) huw
          have hd2 : 2 ≤ d := by
            by_contra hdlt
            have : d ≤ 1 := by omega
            have : x ≥ n - 1 := by omega
            have : d * (a - 2) ≤ a - 2 := by nlinarith
            omega
          -- Analyze W = univ \ NS (card d): every w ∈ W is adjacent in G to every s ∈ S \ {w}
          let W : Finset α := Finset.univ \ NS
          have hW_card : W.card = d := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          have hW_adj_S : ∀ w ∈ W, ∀ s ∈ S, w ≠ s → G.Adj s w := by
            intro w hw s hs hws
            have hwNS : w ∉ NS := (Finset.mem_sdiff.mp hw).2
            by_contra hna
            apply hwNS
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hs, ⟨hws.symm, hna⟩⟩
          -- S is nonempty (all vertices of G.minDegree)
          have hS_ne : S.Nonempty := by
            obtain ⟨s, hs⟩ := Gᶜ.exists_maximal_degree_vertex
            exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.symm⟩⟩
          obtain ⟨s₀, hs₀⟩ := hS_ne
          have hs₀_min : G.degree s₀ = G.minDegree :=
            (mem_S_iff_minDegree G s₀).mp (Finset.mem_filter.mp hs₀).2
          -- Claim 1: d ≤ G.minDegree + 1, and if d = G.minDegree + 1 then S is a clique!
          have hd_le_succ : d ≤ G.minDegree + 1 := by
            have hsub : W.erase s₀ ⊆ G.neighborFinset s₀ := by
              intro w hw
              rw [SimpleGraph.mem_neighborFinset]
              exact hW_adj_S w (Finset.mem_of_mem_erase hw) s₀ hs₀ (Finset.ne_of_mem_erase hw)
            have h1 : (W.erase s₀).card ≤ G.degree s₀ := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card hsub
            have h2 : d - 1 ≤ (W.erase s₀).card := by
              rw [← hW_card]
              by_cases hm : s₀ ∈ W
              · rw [Finset.card_erase_of_mem hm]
              · rw [Finset.erase_eq_of_notMem hm]; omega
            omega
          -- Obtain maximum independent set I (|I| = a ≥ 3) and prove x ≥ a and M ≥ a*(d+1) - n - 1
          obtain ⟨I, hI_ind, hI_card⟩ := exists_max_indepSet G
          have hdeg_le_na : ∀ u ∈ I, G.degree u ≤ n - a := by
            intro u hu
            have hsub : G.neighborFinset u ⊆ Finset.univ \ I := by
              intro w hw
              rw [SimpleGraph.mem_neighborFinset] at hw
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
                fun hwI => hI_ind hu hwI (G.ne_of_adj hw) hw⟩
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            calc (G.neighborFinset u).card ≤ (Finset.univ \ I).card := Finset.card_le_card hsub
              _ = n - a := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hI_card]
          have hsum_deg_lb : a * d ≤ (∑ u ∈ I, G.degree u) + 1 ∧ a ≤ x := by
            by_cases hd_le : d ≤ G.minDegree
            · -- Every u ∈ I has degree ≥ G.minDegree ≥ d!
              have h1 : ∀ u ∈ I, d ≤ G.degree u := fun u _ => hd_le.trans (G.minDegree_le_degree u)
              have hsum : a * d ≤ ∑ u ∈ I, G.degree u := by
                calc a * d = I.card * d := by rw [hI_card]
                  _ = ∑ _u ∈ I, d := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ ∑ u ∈ I, G.degree u := Finset.sum_le_sum h1
              obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
              have hdu₀ : d ≤ n - a := (h1 u₀ hu₀).trans (hdeg_le_na u₀ hu₀)
              exact ⟨by omega, by omega⟩
            · -- d = G.minDegree + 1: then S ⊆ W, so S is a clique!
              have hd_eq : d = G.minDegree + 1 := by omega
              have hS_sub_W : S ⊆ W := by
                intro s hs
                by_contra hsW
                have hsub : W ⊆ G.neighborFinset s := by
                  intro w hw
                  rw [SimpleGraph.mem_neighborFinset]
                  exact hW_adj_S w hw s hs (fun heq => hsW (heq ▸ hw))
                have hle : d ≤ G.degree s := by
                  rw [← hW_card, ← SimpleGraph.card_neighborFinset_eq_degree]
                  exact Finset.card_le_card hsub
                have hs_min : G.degree s = G.minDegree :=
                  (mem_S_iff_minDegree G s).mp (Finset.mem_filter.mp hs).2
                omega
              -- S is a clique, so |I ∩ S| ≤ 1!
              have hIS_le1 : (I ∩ S).card ≤ 1 := by
                by_contra hgt
                have h2 : 1 < (I ∩ S).card := by omega
                obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp h2
                have hu₁I : u₁ ∈ I := (Finset.mem_inter.mp hu₁).1
                have hu₂I : u₂ ∈ I := (Finset.mem_inter.mp hu₂).1
                have hu₁W : u₁ ∈ W := hS_sub_W (Finset.mem_inter.mp hu₁).2
                have hu₂S : u₂ ∈ S := (Finset.mem_inter.mp hu₂).2
                have hadj : G.Adj u₂ u₁ := hW_adj_S u₁ hu₁W u₂ hu₂S hne
                exact hI_ind hu₂I hu₁I hne.symm hadj
              -- Every u ∈ I \ S has G.degree u ≥ G.minDegree + 1 = d
              have hge_d : ∀ u ∈ I \ S, d ≤ G.degree u := by
                intro u hu
                have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
                have hne_min : G.degree u ≠ G.minDegree := by
                  intro heq
                  exact huS (Finset.mem_filter.mpr ⟨Finset.mem_univ u, (mem_S_iff_minDegree G u).mpr heq⟩)
                have hmin_le : G.minDegree ≤ G.degree u := G.minDegree_le_degree u
                omega
              -- Since |I| = a ≥ 3 and |I ∩ S| ≤ 1, I \ S is nonempty!
              have hcard_sdiff : (I \ S).card + (I ∩ S).card = a := by
                have hIa : I.card = a := hI_card
                rw [← hIa, Finset.card_sdiff_add_card_inter]
              obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < (I \ S).card)
              have hdu₀ : d ≤ n - a := (hge_d u₀ hu₀).trans (hdeg_le_na u₀ (Finset.mem_sdiff.mp hu₀).1)
              -- Bound ∑ u ∈ I, G.degree u ≥ (a - 1) * d + (d - 1) = a * d - 1
              have hsum_split : ∑ u ∈ I, G.degree u =
                  (∑ u ∈ I \ S, G.degree u) + (∑ u ∈ I ∩ S, G.degree u) := by
                rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I S), Finset.sdiff_union_inter]
              have h1 : (I \ S).card * d ≤ ∑ u ∈ I \ S, G.degree u := by
                calc (I \ S).card * d = ∑ _u ∈ I \ S, d := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ ∑ u ∈ I \ S, G.degree u := Finset.sum_le_sum hge_d
              have h2 : (I ∩ S).card * (d - 1) ≤ ∑ u ∈ I ∩ S, G.degree u := by
                calc (I ∩ S).card * (d - 1) = ∑ _u ∈ I ∩ S, (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ ∑ u ∈ I ∩ S, G.degree u := Finset.sum_le_sum fun u _ => by
                      have := G.minDegree_le_degree u; omega
              have hsum_comb : a * d ≤ (∑ u ∈ I, G.degree u) + 1 := by
                rw [hsum_split]
                -- (I\S).card * d + (I∩S).card * (d - 1) = a * d - (I∩S).card ≥ a * d - 1
                have h3 : (I \ S).card * d + (I ∩ S).card * d = a * d := by
                  rw [← Nat.add_mul, hcard_sdiff]
                have h4 : (I ∩ S).card * d = (I ∩ S).card * (d - 1) + (I ∩ S).card := by
                  have : d = (d - 1) + 1 := by omega
                  conv_lhs => rw [this, Nat.mul_add, mul_one]
                omega
              exact ⟨hsum_comb, by omega⟩
          -- Combine edge-count bound with hsum_deg_lb: a * d + a ≤ n + M + 1!
          have hedge := sum_degree_indepSet_le G hI_ind hI_card
          rw [hI_card] at hedge
          have hM_edge : a * d + a ≤ n + M + 1 := by
            have := hsum_deg_lb.1
            omega
          have hxa : a ≤ x := hsum_deg_lb.2
          have hx_ub : x ≤ d * (a - 2) := by omega
          exact quad_strict_ineq a d x n M ha3 hd2 hnx hxa hx_ub hM_edge
  · -- Degenerate subcase: Subsingleton α (n = 1)
    have hss : Subsingleton α := not_nontrivial_iff_subsingleton.mp hnt
    have : Unique α := uniqueOfSubsingleton (Classical.arbitrary α)
    have hcard1 : Fintype.card α = 1 := Fintype.card_unique
    have hNS0 : NS.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ ⟨v, _, hvw⟩
      exact hvw.1 (Subsingleton.elim v w)
    have ha1 : G.indepNum ≤ 1 := by
      unfold SimpleGraph.indepNum
      apply csSup_le
      · exact ⟨0, ∅, by simp [SimpleGraph.IsIndepSet], rfl⟩
      · rintro k ⟨s, hs⟩
        rw [← hs.card_eq]
        have := s.card_le_univ
        omega
    change (G.indepNum : ℤ) ≤ ⌈1 + (NS.card : ℝ) * (l G - 1)⌉
    rw [hNS0]
    simp only [Nat.cast_zero, zero_mul, add_zero, Int.ceil_one]
    exact_mod_cast ha1

#print axioms conjecture111

end Discoveries2026.GraphConjecture111Proof
