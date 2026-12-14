/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Tier 1 Machine-Checked General Proof of `WrittenOnTheWallII.GraphConjecture157`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture157.lean`
(tagged `@[category research open, AMS 5]`):

For every nonempty finite simple connected graph `G`,
$$f_1(G) + \sqrt{2 \max \{ |E(R(v))| : v \text{ a center of } G \}} \le L_s(G),$$
where `f_1(G) = (pendantVertices G).card` is the number of degree-1 vertices, `R(v)` is the set
of vertices at distance `G.radius` from `v`, `E(R(v)) = internalEdges G (R v)` is the set of edges
of `G` with both endpoints in `R(v)`, and `Ls G` is the maximum number of leaves of a spanning tree.

## Proof Outline
1. If `Fintype.card α ≤ 1`, both `pendantVertices G` and `maxE` are `0`, while `0 ≤ Ls G`.
2. If `2 ≤ Fintype.card α`, pick a center `v₀` (`G.eccent v₀ = G.radius`) maximizing
   `|internalEdges G (R v₀)|` and form the BFS spanning tree `T = bfsSubgraph G h v₀` rooted at `v₀`.
3. Let `W ⊆ R v₀` be the endpoints of edges in `internalEdges G (R v₀)`:
   - Every `u ∈ pendantVertices G` has `1 ≤ T.degree u ≤ G.degree u = 1`, so `u` is a leaf of `T`.
   - Every `w ∈ W` has `w ≠ v₀` (since `w` has a neighbor in `R v₀`, forcing `G.radius > 0`) and
     has no children in `T` (any child would lie at distance `G.eccent v₀ + 1 > G.eccent v₀` from `v₀`),
     so `T.degree w = 1`, i.e., `w` is a leaf of `T`.
   - `pendantVertices G` and `W` are disjoint: every `w ∈ W` has two distinct neighbors in `G` —
     its BFS parent (strictly closer to `v₀`, hence outside `R v₀`) and its neighbor inside `R v₀` —
     so `G.degree w ≥ 2`.
4. Every edge in `internalEdges G (R v₀)` maps injectively via `Sym2.toFinset` into `W.powersetCard 2`,
   yielding `2 * maxE ≤ 2 * W.card.choose 2 ≤ W.card ^ 2`, hence `√(2 * maxE) ≤ W.card`.
5. Combining disjoint leaf subsets gives `|pendantVertices G| + √(2 * maxE) ≤ |L(T)| ≤ Ls G`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.GraphConjecture157Proof

open SimpleGraph Finset

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SpanningTree`. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated`. -/
noncomputable def pendantVertices (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter (fun v => G.degree v = 1)

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

end Definitions

/-! ## Part 1: Self-Contained BFS Spanning Tree Construction -/

section BFSTree

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private theorem exists_bfs_parent (G : SimpleGraph α) (hG : G.Connected) (r : α)
    {x : α} (hx : x ≠ r) :
    ∃ y : α, G.Adj x y ∧ G.dist r y + 1 = G.dist r x := by
  obtain ⟨p, hp⟩ := (hG.preconnected r x).exists_walk_length_eq_dist
  cases hrev : p.reverse with
  | nil => exact (hx rfl).elim
  | @cons _ y _ hxy q =>
    refine ⟨y, hxy, ?_⟩
    have hq_len : q.length + 1 = G.dist r x := by
      have := congrArg Walk.length hrev
      simp only [Walk.length_reverse, Walk.length_cons] at this
      omega
    have hle1 : G.dist r y ≤ q.length := by
      simpa [Walk.length_reverse] using G.dist_le q.reverse
    have hle2 : G.dist r x ≤ G.dist r y + 1 := by
      obtain ⟨py, hpy⟩ := (hG.preconnected r y).exists_walk_length_eq_dist
      have hwx : G.dist r x ≤ (py.append (Walk.cons hxy.symm Walk.nil)).length := G.dist_le _
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hpy] at hwx
      exact hwx
    omega

private noncomputable def bfsParent (G : SimpleGraph α) (hG : G.Connected) (r : α) (x : α) : α :=
  if hx : x = r then r else Classical.choose (exists_bfs_parent G hG r hx)

omit [Fintype α] in
private theorem bfsParent_adj (G : SimpleGraph α) (hG : G.Connected) (r : α) {x : α} (hx : x ≠ r) :
    G.Adj x (bfsParent G hG r x) := by
  simp only [bfsParent, dif_neg hx]
  exact (Classical.choose_spec (exists_bfs_parent G hG r hx)).1

omit [Fintype α] in
private theorem bfsParent_dist (G : SimpleGraph α) (hG : G.Connected) (r : α) {x : α} (hx : x ≠ r) :
    G.dist r (bfsParent G hG r x) + 1 = G.dist r x := by
  simp only [bfsParent, dif_neg hx]
  exact (Classical.choose_spec (exists_bfs_parent G hG r hx)).2

private noncomputable def bfsSubgraph (G : SimpleGraph α) (hG : G.Connected) (r : α) : Subgraph G where
  verts := Set.univ
  Adj u v := (u ≠ r ∧ bfsParent G hG r u = v) ∨ (v ≠ r ∧ bfsParent G hG r v = u)
  adj_sub := by
    rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · exact bfsParent_adj G hG r hu
    · exact (bfsParent_adj G hG r hv).symm
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => h.symm⟩

omit [Fintype α] in
private theorem bfsSubgraph_isSpanning (G : SimpleGraph α) (hG : G.Connected) (r : α) :
    (bfsSubgraph G hG r).IsSpanning :=
  fun _ => Set.mem_univ _

omit [Fintype α] in
private theorem bfsSubgraph_reachable_root (G : SimpleGraph α) (hG : G.Connected) (r : α) :
    ∀ d : ℕ, ∀ x : α, G.dist r x = d →
      (bfsSubgraph G hG r).coe.Reachable ⟨r, Set.mem_univ r⟩ ⟨x, Set.mem_univ x⟩ := by
  intro d
  induction d with
  | zero =>
    intro x hx
    have hxr : r = x :=
      (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hx).resolve_right
        (fun hnr => hnr (hG.preconnected r x))
    subst hxr
    exact Reachable.refl _
  | succ k ih =>
    intro x hx
    have hxr : x ≠ r := by
      intro heq; subst heq; simp [SimpleGraph.dist_self] at hx
    have hpd : G.dist r (bfsParent G hG r x) = k := by
      have := bfsParent_dist G hG r hxr; omega
    have hreach := ih (bfsParent G hG r x) hpd
    have hadj : (bfsSubgraph G hG r).coe.Adj
        ⟨bfsParent G hG r x, Set.mem_univ _⟩ ⟨x, Set.mem_univ _⟩ :=
      Or.inr ⟨hxr, rfl⟩
    exact hreach.trans hadj.reachable

private theorem bfsSubgraph_connected (G : SimpleGraph α) (hG : G.Connected) (r : α) :
    (bfsSubgraph G hG r).coe.Connected := by
  have : Nonempty ↑(bfsSubgraph G hG r).verts := ⟨⟨r, Set.mem_univ r⟩⟩
  refine Connected.mk fun u v => ?_
  exact (bfsSubgraph_reachable_root G hG r (G.dist r u.1) u.1 rfl).symm.trans
    (bfsSubgraph_reachable_root G hG r (G.dist r v.1) v.1 rfl)

private theorem cycle_two_distinct_neighbors {V : Type*} {H : SimpleGraph V}
    {u : V} (c : H.Walk u u) (hc : c.IsCycle) :
    ∃ a b : V, a ≠ b ∧ H.Adj u a ∧ H.Adj u b ∧ a ∈ c.support ∧ b ∈ c.support := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ a _ hua p =>
    cases hrev : p.reverse with
    | nil => exact (H.loopless.irrefl u hua).elim
    | @cons _ b _ hub q =>
      have hrev_len : (Walk.cons hua p).length = q.length + 2 := by
        have := congrArg Walk.length hrev
        simp only [Walk.length_reverse, Walk.length_cons] at this
        simp only [Walk.length_cons]; omega
      have h3 : 3 ≤ (Walk.cons hua p).length := hc.three_le_length
      have hq_pos : 1 ≤ q.length := by omega
      have hnodup : p.support.Nodup := hc.support_nodup
      have ha_mem : a ∈ (Walk.cons hua p).support := by simp [Walk.support_cons]
      have hb_in_p : b ∈ p.support := by
        have hb_rev : b ∈ p.reverse.support := by rw [hrev]; simp [Walk.support_cons]
        simpa [Walk.support_reverse] using hb_rev
      have hb_mem : b ∈ (Walk.cons hua p).support := by simp [Walk.support_cons, hb_in_p]
      have hab : a ≠ b := by
        intro heq; subst heq
        have hnodup_rev : p.reverse.support.Nodup := by
          rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hnodup
        rw [hrev, Walk.support_cons] at hnodup_rev
        have hq_nodup : q.support.Nodup := (List.nodup_cons.mp hnodup_rev).2
        cases q with
        | nil => simp at hq_pos
        | @cons _ w _ haw q' =>
          rw [Walk.support_cons] at hq_nodup
          exact (List.nodup_cons.mp hq_nodup).1 (Walk.end_mem_support q')
      exact ⟨a, b, hab, hua, hub, ha_mem, hb_mem⟩

omit [Fintype α] in
private theorem bfsSubgraph_isAcyclic (G : SimpleGraph α) (hG : G.Connected) (r : α) :
    (bfsSubgraph G hG r).coe.IsAcyclic := by
  intro v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr (Walk.start_mem_support c)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset (fun x => G.dist r x.1) hne
  have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
  let c' := c.rotate m hm_supp
  have hc' : c'.IsCycle := hc.rotate hm_supp
  obtain ⟨a, b, hab, hma, hmb, ha_supp, hb_supp⟩ := cycle_two_distinct_neighbors c' hc'
  have hda : G.dist r a.1 ≤ G.dist r m.1 :=
    hm_max a (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c m hm_supp).mp ha_supp))
  have hdb : G.dist r b.1 ≤ G.dist r m.1 :=
    hm_max b (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c m hm_supp).mp hb_supp))
  have ha_eq : a.1 = bfsParent G hG r m.1 := by
    rcases hma with ⟨_, hpa⟩ | ⟨har, hpm⟩
    · exact hpa.symm
    · have := bfsParent_dist G hG r har; rw [hpm] at this; omega
  have hb_eq : b.1 = bfsParent G hG r m.1 := by
    rcases hmb with ⟨_, hpb⟩ | ⟨hbr, hpm⟩
    · exact hpb.symm
    · have := bfsParent_dist G hG r hbr; rw [hpm] at this; omega
  exact hab (Subtype.ext (ha_eq.trans hb_eq.symm))

private theorem bfsSubgraph_isTree (G : SimpleGraph α) (hG : G.Connected) (r : α) :
    IsTree (bfsSubgraph G hG r).coe :=
  ⟨bfsSubgraph_connected G hG r, bfsSubgraph_isAcyclic G hG r⟩

private theorem bfsSubgraph_degree_eq (G : SimpleGraph α) (hG : G.Connected) (r : α) (u : α) :
    (bfsSubgraph G hG r).degree u =
      (if u = r then 0 else 1) +
        ((Finset.univ.erase r).filter fun x => bfsParent G hG r x = u).card := by
  let T := bfsSubgraph G hG r
  have hdeg : T.degree u = (Finset.univ.filter fun x => T.Adj u x).card := by
    rw [Subgraph.degree, ← Set.toFinset_card]
    congr 1; ext x; simp [Subgraph.mem_neighborSet]
  change T.degree u = _
  rw [hdeg]
  let children := (Finset.univ.erase r).filter fun x => bfsParent G hG r x = u
  by_cases hur : u = r
  · subst hur
    rw [if_pos rfl, Nat.zero_add]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    constructor
    · rintro (⟨hrr, _⟩ | ⟨hxr, hpx⟩)
      · exact (hrr rfl).elim
      · exact ⟨⟨hxr, trivial⟩, hpx⟩
    · rintro ⟨⟨hxr, _⟩, hpx⟩
      exact Or.inr ⟨hxr, hpx⟩
  · rw [if_neg hur]
    let p := bfsParent G hG r u
    have hp_not_child : p ∉ children := by
      simp only [children, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, not_and]
      intro hpr hpp
      have h1 : G.dist r p + 1 = G.dist r u := bfsParent_dist G hG r hur
      have h2 : G.dist r (bfsParent G hG r p) + 1 = G.dist r p := bfsParent_dist G hG r hpr
      rw [hpp] at h2
      omega
    have heq_set : (Finset.univ.filter fun x => T.Adj u x) = insert p children := by
      ext x
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, and_true]
      constructor
      · rintro (⟨_, hpx⟩ | ⟨hxr, hpx⟩)
        · exact Or.inl hpx.symm
        · exact Or.inr ⟨hxr, hpx⟩
      · rintro (rfl | ⟨hxr, hpx⟩)
        · exact Or.inl ⟨hur, rfl⟩
        · exact Or.inr ⟨hxr, hpx⟩
    rw [heq_set, Finset.card_insert_of_notMem hp_not_child, Nat.add_comm]

private theorem bfsSubgraph_degree_pos [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected) (r : α)
    (u : α) : 1 ≤ (bfsSubgraph G hG r).degree u := by
  obtain ⟨v, hvu⟩ := exists_ne u
  obtain ⟨w⟩ := (bfsSubgraph_connected G hG r).preconnected ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩
  cases w with
  | nil => exact (hvu rfl).elim
  | @cons _ z _ huz _ =>
    rw [Subgraph.degree, ← Set.toFinset_card]
    exact Finset.card_pos.mpr ⟨z.1, Set.mem_toFinset.mpr huz⟩

private theorem bfsSubgraph_degree_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (r : α) (u : α) :
    (bfsSubgraph G hG r).degree u ≤ G.degree u := by
  rw [Subgraph.degree, ← Set.toFinset_card, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro x hx
  rw [SimpleGraph.mem_neighborFinset]
  have hmem : x ∈ (bfsSubgraph G hG r).neighborSet u := Set.mem_toFinset.mp hx
  exact (bfsSubgraph G hG r).adj_sub hmem

private theorem bfsSubgraph_leaves_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (r : α) :
    (((bfsSubgraph G hG r).verts.toFinset.filter fun v =>
      (bfsSubgraph G hG r).degree v = 1).card : ℝ) ≤ Ls G := by
  unfold Ls
  apply le_csSup
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨T, _, rfl⟩
    dsimp only
    exact_mod_cast (Finset.card_le_univ (T.verts.toFinset.filter fun v => T.degree v = 1))
  · exact ⟨bfsSubgraph G hG r, ⟨bfsSubgraph_isSpanning G hG r, bfsSubgraph_isTree G hG r⟩, rfl⟩

end BFSTree

/-! ## Part 2: Disjoint Leaf Subsets & Edge-Count Bound -/

/-- For any finite simple graph `G` and vertex subset `S`, letting `W` be the subset of vertices
in `S` that have at least one neighbor in `S`, we have `2 * |internalEdges G S| ≤ |W|^2`. -/
private theorem two_mul_internalEdges_le_sq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    let W := S.filter fun w => ∃ w' ∈ S, G.Adj w w'
    2 * (internalEdges G S).card ≤ W.card * W.card := by
  intro W
  have hle_choose : (internalEdges G S).card ≤ (W.powersetCard 2).card := by
    refine Finset.card_le_card_of_injOn Sym2.toFinset ?_ ?_
    · intro e he
      have hhe := Finset.mem_filter.mp he
      have he_edge : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hhe.1
      have he_sub : e.toFinset ⊆ S := hhe.2
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨?_, Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet he_edge)⟩
      intro x hx
      rw [Sym2.mem_toFinset] at hx
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
      have hxy : G.Adj x y := by simpa using he_edge
      have hxS : x ∈ S := he_sub (by simp)
      have hyS : y ∈ S := he_sub (by simp)
      exact Finset.mem_filter.mpr ⟨hxS, y, hyS, hxy⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 : e₁ ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1
      have h2 : e₂ ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₂).1
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
      have hab : a ≠ b := G.ne_of_adj (by simpa using h1)
      have hcd : c ≠ d := G.ne_of_adj (by simpa using h2)
      have hset : ({a, b} : Finset α) = {c, d} := by simpa [Sym2.toFinset_mk_eq] using heq
      have ha : a ∈ ({c, d} : Finset α) := by rw [← hset]; simp
      have hb : b ∈ ({c, d} : Finset α) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hab rfl).elim
  rw [Finset.card_powersetCard] at hle_choose
  have h2c : 2 * W.card.choose 2 ≤ W.card * W.card := by
    rw [Nat.choose_two_right]
    have hdiv : 2 * (W.card * (W.card - 1) / 2) ≤ W.card * (W.card - 1) :=
      Nat.mul_div_le _ 2
    have hmul : W.card * (W.card - 1) ≤ W.card * W.card :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  omega

/-! ## Part 3: Tier 1 Main Proof of `WrittenOnTheWallII.GraphConjecture157` -/

/--
**Tier 1 Machine-Checked General Proof of `WrittenOnTheWallII.GraphConjecture157.conjecture157`:**
For every nonempty finite simple connected graph `G`,
`|pendantVertices G| + √(2 * maxE) ≤ Ls G`.
-/
theorem conjecture157 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let R (v : α) := Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
    let maxE := (Finset.univ.filter fun v => G.eccent v = G.radius).sup
      fun v => (internalEdges G (R v)).card
    ((pendantVertices G).card : ℝ) + Real.sqrt (2 * maxE) ≤ Ls G := by
  classical
  dsimp only
  set R : α → Finset α := fun v => Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
  set C : Finset α := Finset.univ.filter fun v => G.eccent v = G.radius
  set maxE : ℕ := C.sup fun v => (internalEdges G (R v)).card
  -- Pick a center v₀ maximizing (internalEdges G (R v)).card
  have hC_ne : C.Nonempty := by
    obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Finset.exists_mem_eq_sup C hC_ne (fun v => (internalEdges G (R v)).card)
  have hv₀_center : G.eccent v₀ = G.radius := (Finset.mem_filter.mp hv₀_mem).2
  -- Subcase 1: single-vertex graph (Fintype.card α ≤ 1)
  by_cases hnt : Nontrivial α
  · -- Main case: Nontrivial α (n ≥ 2)
    let T := bfsSubgraph G h v₀
    let L := T.verts.toFinset.filter fun u => T.degree u = 1
    let P := pendantVertices G
    let W := (R v₀).filter fun w => ∃ w' ∈ R v₀, G.Adj w w'
    -- 1. P ⊆ L
    have hPL : P ⊆ L := by
      intro u hu
      have hdeg1 : G.degree u = 1 := (Finset.mem_filter.mp hu).2
      have hpos : 1 ≤ T.degree u := bfsSubgraph_degree_pos G h v₀ u
      have hle : T.degree u ≤ G.degree u := bfsSubgraph_degree_le G h v₀ u
      exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Set.mem_univ u), by omega⟩
    -- 2. Every w ∈ W satisfies w ≠ v₀
    have hW_ne : ∀ w ∈ W, w ≠ v₀ := by
      intro w hw heq
      rcases Finset.mem_filter.mp hw with ⟨hwR, w', hw'R, hww'⟩
      have hrad0 : G.radius = 0 := by
        have h1 := (Finset.mem_filter.mp hwR).2
        rw [heq] at h1
        simp [SimpleGraph.dist_self] at h1
        exact h1.symm
      have hw'0 : G.dist v₀ w' = 0 := by
        have h2 := (Finset.mem_filter.mp hw'R).2
        rw [hrad0] at h2
        exact_mod_cast h2
      have hEq : v₀ = w' :=
        (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hw'0).resolve_right
          (fun hnr => hnr (h.preconnected v₀ w'))
      rw [heq, ← hEq] at hww'
      exact G.loopless.irrefl v₀ hww'
    -- 3. W ⊆ L (every w ∈ W has no children in T, hence T.degree w = 1)
    have hWL : W ⊆ L := by
      intro w hw
      have hne : w ≠ v₀ := hW_ne w hw
      have hwR : (G.dist v₀ w : ℕ∞) = G.radius := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      have hno_child : ((Finset.univ.erase v₀).filter fun x => bfsParent G h v₀ x = w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hpx
        have hxv₀ : x ≠ v₀ := Finset.ne_of_mem_erase hx
        have hdist_x : G.dist v₀ w + 1 = G.dist v₀ x := by
          have := bfsParent_dist G h v₀ hxv₀
          rwa [hpx] at this
        have hed_le : G.edist v₀ x ≤ G.eccent v₀ := G.edist_le_eccent
        have hed_eq : (G.dist v₀ x : ℕ∞) = G.edist v₀ x :=
          (h.preconnected v₀ x).coe_dist_eq_edist
        rw [← hed_eq, hv₀_center, ← hwR, ← hdist_x] at hed_le
        have hnat : G.dist v₀ w + 1 ≤ G.dist v₀ w := by exact_mod_cast hed_le
        omega
      have hdegT : T.degree w = 1 := by
        have := bfsSubgraph_degree_eq G h v₀ w
        rw [if_neg hne, hno_child, Finset.card_empty] at this
        exact this
      exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Set.mem_univ w), hdegT⟩
    -- 4. Disjoint P W (every w ∈ W has ≥ 2 neighbors in G: its BFS parent outside R v₀ and w' ∈ R v₀)
    have hdisj : Disjoint P W := by
      rw [Finset.disjoint_left]
      intro w hwP hwW
      have hdeg1 : G.degree w = 1 := (Finset.mem_filter.mp hwP).2
      have hne : w ≠ v₀ := hW_ne w hwW
      rcases Finset.mem_filter.mp hwW with ⟨hwR, w', hw'R, hww'⟩
      let p := bfsParent G h v₀ w
      have hwp : G.Adj w p := bfsParent_adj G h v₀ hne
      have hp_ne_w' : p ≠ w' := by
        intro heq
        have hd_p : G.dist v₀ p + 1 = G.dist v₀ w := bfsParent_dist G h v₀ hne
        have h1 : (G.dist v₀ w : ℕ∞) = G.radius := (Finset.mem_filter.mp hwR).2
        have h2 : (G.dist v₀ w' : ℕ∞) = G.radius := (Finset.mem_filter.mp hw'R).2
        rw [← heq] at h2
        have hEqD : G.dist v₀ p = G.dist v₀ w := by exact_mod_cast (h2.trans h1.symm)
        omega
      have h2le : 2 ≤ G.degree w := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ({p, w'} : Finset α) ⊆ G.neighborFinset w := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl
          · exact hwp
          · exact hww'
        calc 2 = ({p, w'} : Finset α).card := (Finset.card_pair hp_ne_w').symm
          _ ≤ (G.neighborFinset w).card := Finset.card_le_card hsub
      omega
    -- 5. Combine: P.card + W.card ≤ L.card ≤ Ls G, and √(2 * maxE) ≤ W.card
    have hcard_le : P.card + W.card ≤ L.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hPL hWL)
    have hsqrt_le : Real.sqrt (2 * (maxE : ℝ)) ≤ (W.card : ℝ) := by
      have h2e : 2 * maxE ≤ W.card * W.card := by
        dsimp only [maxE]
        rw [hv₀_eq]
        exact two_mul_internalEdges_le_sq G (R v₀)
      have h2eR : 2 * (maxE : ℝ) ≤ (W.card : ℝ) ^ 2 := by
        have : (2 * maxE : ℝ) ≤ ((W.card * W.card : ℕ) : ℝ) := by exact_mod_cast h2e
        push_cast at this
        nlinarith
      calc Real.sqrt (2 * (maxE : ℝ)) ≤ Real.sqrt ((W.card : ℝ) ^ 2) := Real.sqrt_le_sqrt h2eR
        _ = (W.card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    have hL_le : (L.card : ℝ) ≤ Ls G := bfsSubgraph_leaves_le_Ls G h v₀
    have hcard_leR : (P.card : ℝ) + (W.card : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  · -- Degenerate subcase: Subsingleton α (|α| = 1)
    have hss : Subsingleton α := not_nontrivial_iff_subsingleton.mp hnt
    have hP0 : (pendantVertices G).card = 0 := by
      unfold pendantVertices
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hdeg1
      have hne : (G.neighborFinset u).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hemp] at hdeg1
        simp at hdeg1
      obtain ⟨w, hw⟩ := hne
      have hadj : G.Adj u w := by rw [SimpleGraph.mem_neighborFinset] at hw; exact hw
      exact G.loopless.irrefl u (Subsingleton.elim u w ▸ hadj)
    have hE0 : maxE = 0 := by
      dsimp only [maxE]
      rw [hv₀_eq, Finset.card_eq_zero]
      unfold internalEdges
      rw [Finset.filter_eq_empty_iff]
      intro e he _
      have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := he'
      exact G.loopless.irrefl a (Subsingleton.elim a b ▸ hab)
    have hLs0 : (0 : ℝ) ≤ Ls G := by
      have hle := bfsSubgraph_leaves_le_Ls G h v₀
      linarith [Nat.cast_nonneg (α := ℝ) (((bfsSubgraph G h v₀).verts.toFinset.filter fun v =>
        (bfsSubgraph G h v₀).degree v = 1).card)]
    rw [hP0, hE0]
    simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, add_zero]
    exact hLs0

#print axioms conjecture157

end Discoveries2026.GraphConjecture157Proof
