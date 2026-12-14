/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat

/-!
# Tier 2 Structural Lemma for `WrittenOnTheWallII.GraphConjecture418b`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture418b.lean`
(tagged `@[category research open, AMS 5]`):
For a simple connected graph `G` on `n > 3` vertices,
$$i(G) \le \alpha(G[V \setminus A]) + |E(G[N(A)])| \cdot p(G),$$
where `A = {v | G.degree v = G.minDegree}`, `N(A) = {v | ∃ u ∈ A, G.Adj u v}`,
`i(G)` is `indepDominationNumber G`, `α(G[V \ A])` is `(G.induce (↑Aᶜ : Set α)).indepNum`,
and `p(G)` is `pathCoverNumber G`.

## Tier 2 Structural Result Proved Here (`conjecture418b_of_no_internalEdges`)
We prove unconditionally for ALL finite connected graphs `G` on `n > 3` vertices that in the
tightest boundary regime `|E(G[N(A)])| = 0` (where the correction term `|E(G[N(A)])| · p(G)`
vanishes completely), `conjecture418b` holds:
$$i(G) \le \alpha(G[V \setminus A]).$$

### Proof Idea
1. If `(internalEdges G (N A)).card = 0`, then `N A` is an independent set of `G`.
2. Moreover, `A` and `N A` are disjoint: if `u ∈ A` were adjacent to `v ∈ A`, then both `u, v ∈ N A`,
   creating an edge of `G` inside `N A`, contradiction! Hence `N A ⊆ Aᶜ`.
3. Choose an independent set `J ⊆ Aᶜ` of maximum cardinality containing `N A` (by finite
   maximality on `{J : Finset α | N A ⊆ J ∧ J ⊆ Aᶜ ∧ G.IsIndepSet J}`).
4. Since `G` is connected on `n > 3` vertices, every `a ∈ A` has a neighbor `w ∈ N A ⊆ J`, so `J`
   dominates `A`. Every `v ∈ Aᶜ \ J` has a neighbor in `J` by maximality of `J` in `Aᶜ`, so `J`
   dominates `Aᶜ`. Thus `J` is an independent dominating set of `G`, yielding
   `i(G) ≤ |J| ≤ α(G[Aᶜ])`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.GraphConjecture418bZeroEdgesLemma

open SimpleGraph Finset

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : IsDominating G D
  card_eq : D.card = n

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNIndepDominatingSet G n D}

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover`. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

end Definitions

/-- **Tier 2 Structural Lemma:** Whenever `|E(G[N(A)])| = 0`, `GraphConjecture418b` holds for `G`:
`indepDominationNumber G ≤ (G.induce (↑Aᶜ : Set α)).indepNum`. -/
theorem conjecture418b_of_no_internalEdges {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α)
    (hzero :
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
      (internalEdges G (N A)).card = 0) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    indepDominationNumber G ≤
      (G.induce (↑Aᶜ : Set α)).indepNum + (internalEdges G (N A)).card * pathCoverNumber G := by
  classical
  dsimp only at hzero ⊢
  set A : Finset α := Finset.univ.filter fun v => G.degree v = G.minDegree
  set NA : Finset α := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
  rw [hzero, Nat.zero_mul, Nat.add_zero]
  -- 1. NA is an independent set of G (no internal edges in NA)
  have hNA_ind : G.IsIndepSet (NA : Set α) := by
    intro u hu v hv huv hadj
    have he_mem : s(u, v) ∈ internalEdges G NA := by
      unfold internalEdges
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      intro x hx
      rw [Sym2.mem_toFinset] at hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hu
      · exact hv
    have hpos : 0 < (internalEdges G NA).card := Finset.card_pos.mpr ⟨s(u, v), he_mem⟩
    omega
  -- 2. NA ⊆ Aᶜ (if u ∈ NA ∩ A, then ∃ a ∈ A with G.Adj a u, so a ∈ NA and u ∈ NA, contradicting hNA_ind!)
  have hNA_sub : NA ⊆ Aᶜ := by
    intro u huNA
    rw [Finset.mem_compl]
    intro huA
    obtain ⟨a, haA, hau⟩ := (Finset.mem_filter.mp huNA).2
    have haNA : a ∈ NA := Finset.mem_filter.mpr ⟨Finset.mem_univ a, u, huA, hau.symm⟩
    exact hNA_ind haNA huNA (G.ne_of_adj hau) hau
  -- 3. Pick a maximum-cardinality independent subset J of Aᶜ containing NA
  let Cands : Finset (Finset α) :=
    Finset.univ.powerset.filter fun J => NA ⊆ J ∧ J ⊆ Aᶜ ∧ G.IsIndepSet (J : Set α)
  have hCands_ne : Cands.Nonempty :=
    ⟨NA, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.Subset.refl _, hNA_sub, hNA_ind⟩⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image Cands Finset.card hCands_ne
  obtain ⟨_, hNA_J, hJ_sub, hJ_ind⟩ := Finset.mem_filter.mp hJ_mem
  -- 4. J dominates all of α!
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hJ_dom : IsDominating G (J : Set α) := by
    intro v
    by_cases hvJ : v ∈ J
    · exact Or.inl hvJ
    · right
      by_cases hvA : v ∈ A
      · -- Since G is connected on > 3 vertices, v has a neighbor w ∈ NA ⊆ J
        obtain ⟨u, huv⟩ := exists_ne v
        obtain ⟨p⟩ := h.preconnected v u
        cases p with
        | nil => exact (huv rfl).elim
        | @cons _ w _ hvw _ =>
          have hwNA : w ∈ NA := Finset.mem_filter.mpr ⟨Finset.mem_univ w, v, hvA, hvw⟩
          exact ⟨w, hNA_J hwNA, hvw⟩
      · -- v ∈ Aᶜ \ J: by maximality of J, insert v J is NOT independent, so v has a neighbor in J!
        have hvAc : v ∈ Aᶜ := Finset.mem_compl.mpr hvA
        by_contra hno
        push Not at hno
        have hJ'_ind : G.IsIndepSet ((insert v J : Finset α) : Set α) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact hno y hy
          · exact fun hadj => hno x hx hadj.symm
          · exact hJ_ind hx hy hxy
        have hJ'_mem : insert v J ∈ Cands :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            hNA_J.trans (Finset.subset_insert v J),
            Finset.insert_subset_iff.mpr ⟨hvAc, hJ_sub⟩, hJ'_ind⟩
        have hle := hJ_max (insert v J) hJ'_mem
        rw [Finset.card_insert_of_notMem hvJ] at hle
        omega
  -- 5. Therefore indepDominationNumber G ≤ J.card ≤ (G.induce (↑Aᶜ : Set α)).indepNum!
  have hi_le : indepDominationNumber G ≤ J.card :=
    Nat.sInf_le ⟨J, hJ_ind, hJ_dom, rfl⟩
  have hJ_le_alpha : J.card ≤ (G.induce (↑Aᶜ : Set α)).indepNum := by
    unfold SimpleGraph.indepNum
    apply le_csSup
    · exact ⟨Fintype.card (↑Aᶜ : Set α), fun k ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
    · let J' : Finset (↑Aᶜ : Set α) := J.attach.image fun x => ⟨x.1, hJ_sub x.2⟩
      have hcard : J'.card = J.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro x y hxy
          exact Subtype.ext (by simpa using congrArg (Subtype.val : (↑Aᶜ : Set α) → α) hxy)
      refine ⟨J', ?_, hcard⟩
      intro x hx y hy hxy
      simp only [J', Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and] at hx hy
      obtain ⟨⟨a, ha⟩, rfl⟩ := hx
      obtain ⟨⟨b, hb⟩, rfl⟩ := hy
      exact hJ_ind ha hb (fun h => hxy (Subtype.ext h))
  exact hi_le.trans hJ_le_alpha

#print axioms conjecture418b_of_no_internalEdges

end Discoveries2026.GraphConjecture418bZeroEdgesLemma
