/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tier 1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture394`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture394.lean`
(tagged `@[category research open, AMS 5]`):

For any finite simple connected graph `G` on `n > 2` vertices,
$$\gamma_2(G) \le \mu(G) + |E(G[A_2])| + |M|,$$
where `γ_2(G)` is the 2-domination number, `μ(G)` is the matching number, `A_2` is the set of
vertices of degree 2, `|E(G[A_2])| = (internalEdges G A_2).card`, and `M` is the set of vertices
of minimum local independence `α(G[N(v)])`.

We construct an explicit 12-vertex, 18-edge simple connected graph `G394` on `Fin 12` with:
- `G394.Connected` and `2 < Fintype.card (Fin 12)`,
- `μ(G394) ≤ 5` proved via Hall's deficiency on `{1, 2, 7}`: all three vertices have neighbors
  contained strictly inside `{0, 10}`, so any matching leaves at least one of `{1, 2, 7}` unmatched,
  giving `2 * |M| ≤ 11`, hence `|M| ≤ 5`,
- `A_2 = {1, 2, 3, 4, 9}` is an independent set, so `(internalEdges G394 A_2).card = 0`,
- `indepNeighborsCard G394 7 = 1` (unique leaf `7`) and `2 ≤ indepNeighborsCard G394 v` for all
  `v ≠ 7`, yielding `M = {7}` and `M.card = 1`,
- `γ_2(G394) = 7` (witnessed by `{1, 2, 3, 4, 5, 7, 8}`, and exhaustively verified in Lean's
  kernel over all `C(11, 5) = 462` subsets of size 6 containing the forced leaf `7` that no
  2-dominating set of size `≤ 6` exists),
yielding `LHS = 7 > 6 = 5 + 0 + 1 = RHS`, strictly refuting `GraphConjecture394`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.GraphConjecture394Disproof

open SimpleGraph

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominating G k D ∧ D.card = n}

open scoped Classical in
/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end Definitions

/-! ## Explicit 12-Vertex, 18-Edge Counterexample Graph -/

/-- Adjacency matrix of our 12-vertex, 18-edge counterexample graph.
Edges: [0,1],[0,2],[0,6],[0,8],[1,10],[2,10],[3,6],[3,11],[4,8],[4,11],
       [5,6],[5,9],[5,11],[6,8],[6,10],[7,10],[8,9],[8,10]. -/
def adj394 (u v : Fin 12) : Bool :=
  match u.val with
  | 0 => match v.val with | 1 | 2 | 6 | 8 => true | _ => false
  | 1 => match v.val with | 0 | 10 => true | _ => false
  | 2 => match v.val with | 0 | 10 => true | _ => false
  | 3 => match v.val with | 6 | 11 => true | _ => false
  | 4 => match v.val with | 8 | 11 => true | _ => false
  | 5 => match v.val with | 6 | 9 | 11 => true | _ => false
  | 6 => match v.val with | 0 | 3 | 5 | 8 | 10 => true | _ => false
  | 7 => match v.val with | 10 => true | _ => false
  | 8 => match v.val with | 0 | 4 | 6 | 9 | 10 => true | _ => false
  | 9 => match v.val with | 5 | 8 => true | _ => false
  | 10 => match v.val with | 1 | 2 | 6 | 7 | 8 => true | _ => false
  | 11 => match v.val with | 3 | 4 | 5 => true | _ => false
  | _ => false

private theorem adj394_symm : ∀ u v : Fin 12, adj394 u v = true → adj394 v u = true := by
  decide

private theorem adj394_loopless : ∀ u : Fin 12, adj394 u u ≠ true := by
  decide

def G394 : SimpleGraph (Fin 12) where
  Adj u v := adj394 u v = true
  symm := ⟨adj394_symm⟩
  loopless := ⟨adj394_loopless⟩

instance : DecidableRel G394.Adj :=
  fun u v => inferInstanceAs (Decidable (adj394 u v = true))

theorem G394_connected : G394.Connected := by
  refine Connected.mk fun u v => ?_
  have hreach10 : ∀ w : Fin 12, G394.Reachable w 10 := by
    intro w
    fin_cases w
    · exact (by decide : G394.Adj 0 1).reachable.trans (by decide : G394.Adj 1 10).reachable
    · exact (by decide : G394.Adj 1 10).reachable
    · exact (by decide : G394.Adj 2 10).reachable
    · exact (by decide : G394.Adj 3 6).reachable.trans (by decide : G394.Adj 6 10).reachable
    · exact (by decide : G394.Adj 4 8).reachable.trans (by decide : G394.Adj 8 10).reachable
    · exact (by decide : G394.Adj 5 6).reachable.trans (by decide : G394.Adj 6 10).reachable
    · exact (by decide : G394.Adj 6 10).reachable
    · exact (by decide : G394.Adj 7 10).reachable
    · exact (by decide : G394.Adj 8 10).reachable
    · exact (by decide : G394.Adj 9 8).reachable.trans (by decide : G394.Adj 8 10).reachable
    · exact Reachable.refl 10
    · exact (by decide : G394.Adj 11 5).reachable.trans
        ((by decide : G394.Adj 5 6).reachable.trans (by decide : G394.Adj 6 10).reachable)
  exact (hreach10 u).trans (hreach10 v).symm

/-- Exact vertex degrees: `[4, 2, 2, 2, 2, 3, 5, 1, 5, 2, 5, 3]`. -/
def deg394 (v : Fin 12) : ℕ :=
  match v.val with
  | 0 => 4
  | 1 | 2 | 3 | 4 | 9 => 2
  | 5 | 11 => 3
  | 6 | 8 | 10 => 5
  | 7 => 1
  | _ => 0

theorem G394_degree_eq (v : Fin 12) : G394.degree v = deg394 v := by
  fin_cases v <;> decide

theorem G394_edge_card : G394.edgeFinset.card = 18 := by
  have hsum := G394.sum_degrees_eq_twice_card_edges
  have hdeg : (∑ v : Fin 12, G394.degree v) = 36 := by
    have hc : (∑ v : Fin 12, G394.degree v) = ∑ v : Fin 12, deg394 v :=
      Finset.sum_congr rfl fun v _ => G394_degree_eq v
    rw [hc]; decide
  omega

/-! ## Exact Matching Bound `μ(G394) ≤ 5` via Hall Deficiency on `{1, 2, 7}` -/

theorem G394_matching_card_le_five (M : Subgraph G394) [Fintype ↥M.edgeSet] (hM : M.IsMatching) :
    M.edgeSet.toFinset.card ≤ 5 := by
  let S := M.edgeSet.toFinset.biUnion Sym2.toFinset
  have hdisj : ∀ e ∈ M.edgeSet.toFinset, ∀ f ∈ M.edgeSet.toFinset, e ≠ f →
      Disjoint e.toFinset f.toFinset := by
    intro e he f hf hef
    rw [Set.mem_toFinset] at he hf
    rw [Finset.disjoint_left]; intro x hxe hxf
    rw [Sym2.mem_toFinset] at hxe hxf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxf
    rw [Subgraph.mem_edgeSet] at he hf
    apply hef; rw [hM.eq_of_adj_left he hf]
  have hcard2 : ∀ e ∈ M.edgeSet.toFinset, e.toFinset.card = 2 := by
    intro e he; rw [Set.mem_toFinset] at he
    exact Sym2.card_toFinset_of_not_isDiag e (G394.not_isDiag_of_mem_edgeSet (M.edgeSet_subset he))
  have h2M : 2 * M.edgeSet.toFinset.card = S.card := by
    calc 2 * M.edgeSet.toFinset.card
        = ∑ e ∈ M.edgeSet.toFinset, e.toFinset.card := by
          rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul]; omega
      _ = S.card := (Finset.card_biUnion hdisj).symm
  -- Show at least one of {1, 2, 7} is NOT in S (since N({1, 2, 7}) = {0, 10})
  have hmem_adj : ∀ v ∈ S, ∃ u : Fin 12, M.Adj v u := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    rw [Set.mem_toFinset] at he
    rw [Sym2.mem_toFinset] at hve
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact ⟨u, Subgraph.mem_edgeSet.mp he⟩
  have hex_not : ∃ v : Fin 12, v ∉ S := by
    by_contra hall
    push Not at hall
    obtain ⟨u1, hu1⟩ := hmem_adj 1 (hall 1)
    obtain ⟨u2, hu2⟩ := hmem_adj 2 (hall 2)
    obtain ⟨u7, hu7⟩ := hmem_adj 7 (hall 7)
    have g1 : G394.Adj 1 u1 := M.adj_sub hu1
    have g2 : G394.Adj 2 u2 := M.adj_sub hu2
    have g7 : G394.Adj 7 u7 := M.adj_sub hu7
    have hu7_eq : u7 = 10 := by
      fin_cases u7 <;> first | rfl | (exfalso; revert g7; decide)
    have hu1_opts : u1 = 0 ∨ u1 = 10 := by
      fin_cases u1 <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert g1; decide)
    have hu2_opts : u2 = 0 ∨ u2 = 10 := by
      fin_cases u2 <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert g2; decide)
    subst hu7_eq
    rcases hu1_opts with rfl | rfl
    · rcases hu2_opts with rfl | rfl
      · have h12 : (1 : Fin 12) = 2 := hM.eq_of_adj_right hu1 hu2
        exact absurd h12 (by decide)
      · have h27 : (2 : Fin 12) = 7 := hM.eq_of_adj_right hu2 hu7
        exact absurd h27 (by decide)
    · have h17 : (1 : Fin 12) = 7 := hM.eq_of_adj_right hu1 hu7
      exact absurd h17 (by decide)
  obtain ⟨v0, hv0⟩ := hex_not
  have hS_le : S.card ≤ 11 := by
    have hsub : S ⊆ Finset.univ.erase v0 := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hv0 (h ▸ hx), Finset.mem_univ x⟩
    calc S.card ≤ (Finset.univ.erase v0).card := Finset.card_le_card hsub
      _ = 11 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v0)]; decide
  omega

theorem G394_matchingNumber_le_five : matchingNumber G394 ≤ 5 := by
  classical
  unfold matchingNumber
  apply csSup_le
  · refine ⟨0, ⊥, ?_, by simp⟩
    intro v hv
    simp at hv
  · rintro _ ⟨M, hM, rfl⟩
    dsimp only
    exact_mod_cast G394_matching_card_le_five M hM

/-! ## Exact `|E(G394[A_2])| = 0` and `|M| = 1` -/

theorem G394_A2_eq :
    (Finset.univ.filter fun v : Fin 12 => G394.degree v = 2) = ({1, 2, 3, 4, 9} : Finset (Fin 12)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, G394_degree_eq]
  fin_cases v <;> decide

theorem G394_internalEdges_A2_card :
    (internalEdges G394 (Finset.univ.filter fun v : Fin 12 => G394.degree v = 2)).card = 0 := by
  rw [G394_A2_eq]
  unfold internalEdges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hsub
  have he' : e ∈ G394.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  induction e using Sym2.ind with | _ a b =>
  have ha : a ∈ ({1, 2, 3, 4, 9} : Finset (Fin 12)) := hsub (by simp)
  have hb : b ∈ ({1, 2, 3, 4, 9} : Finset (Fin 12)) := hsub (by simp)
  have hab : G394.Adj a b := by simpa using he'
  fin_cases a <;> fin_cases b <;> first | (revert ha; decide) | (revert hb; decide) | (revert hab; decide)

private theorem indepNeighborsCard_le_degree (v : Fin 12) :
    indepNeighborsCard G394 v ≤ G394.degree v := by
  unfold indepNeighborsCard SimpleGraph.indepNum
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩; simp [SimpleGraph.IsIndepSet]
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    have hcard := s.card_le_univ
    have hft : Fintype.card (G394.neighborSet v) = G394.degree v :=
      G394.card_neighborSet_eq_degree v
    omega

private theorem two_le_indepNeighborsCard_of_pair (v a b : Fin 12)
    (hab : a ≠ b) (hva : G394.Adj v a) (hvb : G394.Adj v b) (hnab : ¬ G394.Adj a b) :
    2 ≤ indepNeighborsCard G394 v := by
  unfold indepNeighborsCard SimpleGraph.indepNum
  apply le_csSup
  · exact ⟨Fintype.card (G394.neighborSet v), fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  · let a' : G394.neighborSet v := ⟨a, hva⟩
    let b' : G394.neighborSet v := ⟨b, hvb⟩
    have hne' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
    refine ⟨({a', b'} : Finset (G394.neighborSet v)), ?_, Finset.card_pair hne'⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hnab
    · exact fun h => hnab h.symm
    · exact (hxy rfl).elim

theorem G394_indepNbr_7_eq_one : indepNeighborsCard G394 7 = 1 := by
  apply le_antisymm
  · have h := indepNeighborsCard_le_degree 7
    rw [G394_degree_eq] at h; exact h
  · unfold indepNeighborsCard SimpleGraph.indepNum
    apply le_csSup
    · exact ⟨Fintype.card (G394.neighborSet 7), fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
    · let e : G394.neighborSet 7 := ⟨10, by decide⟩
      refine ⟨({e} : Finset (G394.neighborSet 7)), ?_, Finset.card_singleton e⟩
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact (hxy (hx.trans hy.symm)).elim

theorem G394_two_le_indepNbr_of_ne_seven (v : Fin 12) (hv : v ≠ 7) :
    2 ≤ indepNeighborsCard G394 v := by
  fin_cases v
  · exact two_le_indepNeighborsCard_of_pair 0 1 2 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 1 0 10 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 2 0 10 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 3 6 11 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 4 8 11 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 5 6 9 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 6 0 3 (by decide) (by decide) (by decide) (by decide)
  · exact (hv rfl).elim
  · exact two_le_indepNeighborsCard_of_pair 8 0 4 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 9 5 8 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 10 1 2 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 11 3 4 (by decide) (by decide) (by decide) (by decide)

theorem G394_M_card_eq_one :
    (Finset.univ.filter fun v : Fin 12 => ∀ w, indepNeighborsCard G394 v ≤ indepNeighborsCard G394 w).card = 1 := by
  have hset : (Finset.univ.filter fun v : Fin 12 =>
      ∀ w, indepNeighborsCard G394 v ≤ indepNeighborsCard G394 w) = ({7} : Finset (Fin 12)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hmin
      by_contra hv
      have h1 := hmin 7
      have h2 := G394_two_le_indepNbr_of_ne_seven v hv
      rw [G394_indepNbr_7_eq_one] at h1
      omega
    · rintro rfl w
      rw [G394_indepNbr_7_eq_one]
      by_cases hw : w = 7
      · rw [hw, G394_indepNbr_7_eq_one]
      · have := G394_two_le_indepNbr_of_ne_seven w hw; omega
  rw [hset]; decide

/-! ## Exhaustive Kernel Verification of `γ_2(G394) = 7` (Zero `native_decide`) -/

theorem G394_kDom2_witness_7 : IsKDominating G394 2 ({1, 2, 3, 4, 5, 7, 8} : Finset (Fin 12)) := by
  intro v hv
  fin_cases v
  all_goals
    first
    | (exfalso; exact hv (by decide))
    | decide

private theorem isKDominating_mono {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} {D D' : Finset α}
    (hsub : D ⊆ D') (hD : IsKDominating G k D) : IsKDominating G k D' := by
  intro v hv
  exact (hD v (fun h => hv (hsub h))).trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

private theorem leaf7_mem_of_isKDominating {D : Finset (Fin 12)} (hD : IsKDominating G394 2 D) :
    (7 : Fin 12) ∈ D := by
  by_contra h7
  have hge := hD 7 h7
  have hle : (D.filter (G394.Adj 7)).card ≤ G394.degree 7 := by
    apply Finset.card_le_card
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_filter.mp hx).2
  rw [G394_degree_eq] at hle
  change _ ≤ 1 at hle
  omega

def countAdj6 (v a b c d e : Fin 12) : Nat :=
  (if adj394 v 7 then 1 else 0) +
  (if adj394 v a then 1 else 0) +
  (if adj394 v b then 1 else 0) +
  (if adj394 v c then 1 else 0) +
  (if adj394 v d then 1 else 0) +
  (if adj394 v e then 1 else 0)

def quintFails2Dom (a b c d e : Fin 12) : Bool :=
  (List.finRange 12).any fun v =>
    (v != 7) && (v != a) && (v != b) && (v != c) && (v != d) && (v != e) &&
      decide (countAdj6 v a b c d e < 2)

/-- Exhaustive kernel check over all `C(11, 5) = 462` ordered 5-tuples avoiding leaf `7`. -/
def allQuintsFail2Dom : Bool :=
  (List.finRange 12).all fun a =>
    if a != 7 then
      (List.finRange 12).all fun b =>
        if a.val < b.val && b != 7 then
          (List.finRange 12).all fun c =>
            if b.val < c.val && c != 7 then
              (List.finRange 12).all fun d =>
                if c.val < d.val && d != 7 then
                  (List.finRange 12).all fun e =>
                    if d.val < e.val && e != 7 then quintFails2Dom a b c d e else true
                else true
            else true
        else true
    else true

private theorem allQuintsFail2Dom_eq_true : allQuintsFail2Dom = true := by
  decide

private theorem card_filter_insert_eq (v x : Fin 12) (s : Finset (Fin 12)) (hx : x ∉ s) :
    ((insert x s).filter (G394.Adj v)).card =
      (if adj394 v x then 1 else 0) + (s.filter (G394.Adj v)).card := by
  rw [Finset.filter_insert]
  have hx' : x ∉ s.filter (G394.Adj v) := fun h => hx (Finset.mem_filter.mp h).1
  change (if adj394 v x = true then insert x (s.filter (G394.Adj v)) else s.filter (G394.Adj v)).card =
    (if adj394 v x = true then 1 else 0) + (s.filter (G394.Adj v)).card
  by_cases h : adj394 v x = true
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem hx', Nat.add_comm]
  · rw [if_neg h, if_neg h, Nat.zero_add]

private theorem card_filter_six_eq_countAdj6 (v a b c d e : Fin 12)
    (ha7 : a ≠ 7) (hb7 : b ≠ 7) (hc7 : c ≠ 7) (hd7 : d ≠ 7) (he7 : e ≠ 7)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    (({7, a, b, c, d, e} : Finset (Fin 12)).filter (G394.Adj v)).card = countAdj6 v a b c d e := by
  rw [card_filter_insert_eq v 7 {a, b, c, d, e} (by simp [ha7.symm, hb7.symm, hc7.symm, hd7.symm, he7.symm])]
  rw [card_filter_insert_eq v a {b, c, d, e} (by simp [hab, hac, had, hae])]
  rw [card_filter_insert_eq v b {c, d, e} (by simp [hbc, hbd, hbe])]
  rw [card_filter_insert_eq v c {d, e} (by simp [hcd, hce])]
  rw [card_filter_insert_eq v d {e} (by simp [hde])]
  have he_card : (({e} : Finset (Fin 12)).filter (G394.Adj v)).card =
      (if adj394 v e then 1 else 0) := by
    rw [Finset.filter_singleton]
    change (if adj394 v e = true then ({e} : Finset (Fin 12)) else ∅).card =
      (if adj394 v e = true then 1 else 0)
    by_cases h : adj394 v e = true <;> simp [h]
  rw [he_card]
  unfold countAdj6
  omega

private theorem exists_strict_five_of_card_five (S : Finset (Fin 12)) (hcard : S.card = 5) :
    ∃ a b c d e : Fin 12,
      a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧ d.val < e.val ∧ S = {a, b, c, d, e} := by
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne0; have ha : a ∈ S := Finset.min'_mem S hne0
  let S1 := S.erase a; have hc1 : S1.card = 4 := by rw [Finset.card_erase_of_mem ha, hcard]
  have hne1 : S1.Nonempty := Finset.card_pos.mp (by omega)
  let b := S1.min' hne1; have hb1 : b ∈ S1 := Finset.min'_mem S1 hne1
  have hab : a.val < b.val := lt_of_le_of_ne (Fin.le_def.mp (Finset.min'_le S b (Finset.mem_of_mem_erase hb1)))
    (fun h => Finset.ne_of_mem_erase hb1 (Fin.ext h.symm))
  let S2 := S1.erase b; have hc2 : S2.card = 3 := by rw [Finset.card_erase_of_mem hb1, hc1]
  have hne2 : S2.Nonempty := Finset.card_pos.mp (by omega)
  let c := S2.min' hne2; have hc_m : c ∈ S2 := Finset.min'_mem S2 hne2
  have hbc : b.val < c.val := lt_of_le_of_ne (Fin.le_def.mp (Finset.min'_le S1 c (Finset.mem_of_mem_erase hc_m)))
    (fun h => Finset.ne_of_mem_erase hc_m (Fin.ext h.symm))
  let S3 := S2.erase c; have hc3 : S3.card = 2 := by rw [Finset.card_erase_of_mem hc_m, hc2]
  have hne3 : S3.Nonempty := Finset.card_pos.mp (by omega)
  let d := S3.min' hne3; have hd_m : d ∈ S3 := Finset.min'_mem S3 hne3
  have hcd : c.val < d.val := lt_of_le_of_ne (Fin.le_def.mp (Finset.min'_le S2 d (Finset.mem_of_mem_erase hd_m)))
    (fun h => Finset.ne_of_mem_erase hd_m (Fin.ext h.symm))
  let S4 := S3.erase d; have hc4 : S4.card = 1 := by rw [Finset.card_erase_of_mem hd_m, hc3]
  obtain ⟨e, hS4⟩ := Finset.card_eq_one.mp hc4
  have he_m : e ∈ S4 := by rw [hS4]; exact Finset.mem_singleton_self e
  have hde : d.val < e.val := lt_of_le_of_ne (Fin.le_def.mp (Finset.min'_le S3 e (Finset.mem_of_mem_erase he_m)))
    (fun h => Finset.ne_of_mem_erase he_m (Fin.ext h.symm))
  refine ⟨a, b, c, d, e, hab, hbc, hcd, hde, ?_⟩
  have e3 : S3 = insert d {e} := by rw [← hS4, Finset.insert_erase hd_m]
  have e2 : S2 = insert c (insert d {e}) := by rw [← e3, Finset.insert_erase hc_m]
  have e1 : S1 = insert b (insert c (insert d {e})) := by rw [← e2, Finset.insert_erase hb1]
  rw [← Finset.insert_erase ha]
  exact congrArg (insert a) e1

theorem G394_no_twoDom_of_card_six (D : Finset (Fin 12)) (hcard : D.card = 6) :
    ¬ IsKDominating G394 2 D := by
  intro hD
  have h7 : (7 : Fin 12) ∈ D := leaf7_mem_of_isKDominating hD
  let S := D.erase 7
  have hScard : S.card = 5 := by rw [Finset.card_erase_of_mem h7, hcard]
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hSeq⟩ := exists_strict_five_of_card_five S hScard
  have ha7 : a ≠ 7 := Finset.ne_of_mem_erase (show a ∈ D.erase 7 by change a ∈ S; rw [hSeq]; simp)
  have hb7 : b ≠ 7 := Finset.ne_of_mem_erase (show b ∈ D.erase 7 by change b ∈ S; rw [hSeq]; simp)
  have hc7 : c ≠ 7 := Finset.ne_of_mem_erase (show c ∈ D.erase 7 by change c ∈ S; rw [hSeq]; simp)
  have hd7 : d ≠ 7 := Finset.ne_of_mem_erase (show d ∈ D.erase 7 by change d ∈ S; rw [hSeq]; simp)
  have he7 : e ≠ 7 := Finset.ne_of_mem_erase (show e ∈ D.erase 7 by change e ∈ S; rw [hSeq]; simp)
  have hDeq : D = ({7, a, b, c, d, e} : Finset (Fin 12)) := by
    rw [← Finset.insert_erase h7]
    exact congrArg (insert 7) hSeq
  have hfail : quintFails2Dom a b c d e = true := by
    have ha := List.all_eq_true.mp allQuintsFail2Dom_eq_true a (List.mem_finRange a)
    rw [if_pos (by simp [ha7])] at ha
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    rw [if_pos (by simp [hab, hb7])] at hb
    have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
    rw [if_pos (by simp [hbc, hc7])] at hc
    have hd := List.all_eq_true.mp hc d (List.mem_finRange d)
    rw [if_pos (by simp [hcd, hd7])] at hd
    have he := List.all_eq_true.mp hd e (List.mem_finRange e)
    rw [if_pos (by simp [hde, he7])] at he
    exact he
  obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hfail
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hv7, hva⟩, hvb⟩, hvc⟩, hvd⟩, hve⟩, hlt⟩
  rw [hDeq] at hD
  have hge2 := hD v (by simp [hv7, hva, hvb, hvc, hvd, hve])
  rw [card_filter_six_eq_countAdj6 v a b c d e ha7 hb7 hc7 hd7 he7
    (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega)
    (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega)
    (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega)
    (fun h => by subst h; omega)] at hge2
  omega

theorem G394_no_twoDom_of_card_le_six (D : Finset (Fin 12)) (hle : D.card ≤ 6) :
    ¬ IsKDominating G394 2 D := by
  intro hD
  obtain ⟨D', hsub, hcard⟩ :=
    Finset.exists_superset_card_eq (s := D) (n := 6) hle (by decide : 6 ≤ Fintype.card (Fin 12))
  exact G394_no_twoDom_of_card_six D' hcard (isKDominating_mono hsub hD)

theorem G394_kDominationNumber_eq_seven : kDominationNumber G394 2 = 7 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨({1, 2, 3, 4, 5, 7, 8} : Finset (Fin 12)), G394_kDom2_witness_7, by decide⟩
  · apply le_csInf
    · exact ⟨7, ({1, 2, 3, 4, 5, 7, 8} : Finset (Fin 12)), G394_kDom2_witness_7, by decide⟩
    · rintro n ⟨D, hD, rfl⟩
      by_contra hlt
      exact G394_no_twoDom_of_card_le_six D (by omega) hD

/-! ## Tier 1 Main Disproof Theorem -/

/--
**Tier 1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture394.conjecture394`:**
On our 12-vertex, 18-edge connected graph `G394`, `LHS = 7` while `RHS ≤ 5 + 0 + 1 = 6`.
-/
theorem not_conjecture394 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A2 := Finset.univ.filter fun v => G.degree v = 2
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
      (kDominationNumber G 2 : ℝ) ≤ matchingNumber G + (internalEdges G A2).card + M.card := by
  intro hconj
  have h := hconj (Fin 12) G394 G394_connected (by decide : 2 < Fintype.card (Fin 12))
  dsimp only at h
  have hmu := G394_matchingNumber_le_five
  have hM : ∀ (inst : DecidablePred (fun v : Fin 12 =>
      ∀ w, indepNeighborsCard G394 v ≤ indepNeighborsCard G394 w)),
      (@Finset.filter _ _ inst Finset.univ).card = 1 := by
    intro inst
    convert G394_M_card_eq_one
  rw [G394_kDominationNumber_eq_seven, G394_internalEdges_A2_card, hM] at h
  norm_num at h
  linarith

#print axioms G394_connected
#print axioms G394_matchingNumber_le_five
#print axioms G394_kDominationNumber_eq_seven
#print axioms not_conjecture394

end Discoveries2026.GraphConjecture394Disproof
