/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Tier 1 Machine-Checked General Proof of `WrittenOnTheWallII.GraphConjecture169`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture169.lean`
(tagged `@[category research open, AMS 5]`):

For every nontrivial finite simple connected graph `G`,
$$1 + \max_v \operatorname{dist}_{\mathrm{even}}(v) - \min_v \operatorname{dist}_{\mathrm{even}}(v) \le L_s(G),$$
where `Ls G` is the maximum number of leaves of a spanning tree of `G` and
`distEven G v` is the number of vertices at even distance from `v`.

## Proof Outline
For any root `r : α`, construct a BFS spanning tree `T_r` of `G` where every `x ≠ r` connects to a
parent `p(x)` with `G.Adj x (p x)` and `G.dist r (p x) + 1 = G.dist r x`.
1. `T_r` is a spanning tree (`IsSpanning ∧ IsTree T_r.coe`): connected by induction on `G.dist r x`,
   and acyclic because a maximum-distance vertex on any cycle would have two distinct neighbors on
   the cycle, both forced to equal its unique parent.
2. Every tree edge flips the parity of `G.dist r ·`, so partitioning `V` into
   `E_r = {w | Even (G.dist r w)}` and `O_r = {w | ¬ Even (G.dist r w)}` yields by fiber counting:
   `∑ u ∈ E_r, T_r.degree u = n - 1` and `∑ u ∈ O_r, T_r.degree u = n - 1`.
3. Since `n ≥ 2` and `T_r` is connected, `1 ≤ T_r.degree u` for all `u`, and `2 ≤ T_r.degree u` for
   every non-leaf `u`. Summing over `E_r` gives `2 * |E_r| ≤ (n - 1) + L(T_r) ≤ (n - 1) + Ls G`,
   and summing over `O_r` gives `2 * |O_r| ≤ (n - 1) + L(T_r) ≤ (n - 1) + Ls G`.
4. Applying the `E_r` bound at a maximizer `u` of `distEven G` (`|E_u| = maxDistEven`) and the
   `O_r` bound at a minimizer `w` (`|O_w| = n - minDistEven`), then adding and dividing by `2`:
   `1 + maxDistEven - minDistEven ≤ Ls G`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.GraphConjecture169Proof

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

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

end Definitions

/-! ## Part 1: BFS Spanning Tree Construction -/

section BFSTree

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Every vertex `x ≠ r` in a connected graph has a neighbor closer to `r` by exactly `1`. -/
private theorem exists_bfs_parent (G : SimpleGraph α) (hG : G.Connected) (r : α)
    {x : α} (hx : x ≠ r) :
    ∃ y : α, G.Adj x y ∧ G.dist r y + 1 = G.dist r x := by
  obtain ⟨p, hp⟩ := (hG.preconnected r x).exists_walk_length_eq_dist
  cases hrev : p.reverse with
  | nil =>
    exact (hx rfl).elim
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

/-- Chosen BFS parent function rooted at `r` (maps `r` to `r`). -/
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

/-- The BFS spanning subgraph rooted at `r`. -/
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
    have hxr : r = x := by
      have h0 := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp hx
      exact h0.resolve_right (fun hnr => hnr (hG.preconnected r x))
    subst hxr
    exact Reachable.refl _
  | succ k ih =>
    intro x hx
    have hxr : x ≠ r := by
      intro heq
      subst heq
      simp [SimpleGraph.dist_self] at hx
    have hpd : G.dist r (bfsParent G hG r x) = k := by
      have := bfsParent_dist G hG r hxr
      omega
    have hreach := ih (bfsParent G hG r x) hpd
    have hadj : (bfsSubgraph G hG r).coe.Adj
        ⟨bfsParent G hG r x, Set.mem_univ _⟩ ⟨x, Set.mem_univ _⟩ :=
      Or.inr ⟨hxr, rfl⟩
    exact hreach.trans hadj.reachable

private theorem bfsSubgraph_connected (G : SimpleGraph α) (hG : G.Connected) (r : α) :
    (bfsSubgraph G hG r).coe.Connected := by
  have : Nonempty ↑(bfsSubgraph G hG r).verts := ⟨⟨r, Set.mem_univ r⟩⟩
  refine Connected.mk fun u v => ?_
  have hu := bfsSubgraph_reachable_root G hG r (G.dist r u.1) u.1 rfl
  have hv := bfsSubgraph_reachable_root G hG r (G.dist r v.1) v.1 rfl
  exact hu.symm.trans hv

/-- Helper: in any cycle `c` based at `u`, the first vertex after `u` and the last vertex before `u`
are distinct neighbors of `u` belonging to `c.support`. -/
private theorem cycle_two_distinct_neighbors {V : Type*} {H : SimpleGraph V}
    {u : V} (c : H.Walk u u) (hc : c.IsCycle) :
    ∃ a b : V, a ≠ b ∧ H.Adj u a ∧ H.Adj u b ∧ a ∈ c.support ∧ b ∈ c.support := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ a _ hua p =>
    cases hrev : p.reverse with
    | nil =>
      exact (H.loopless.irrefl u hua).elim
    | @cons _ b _ hub q =>
      have hrev_len : (Walk.cons hua p).length = q.length + 2 := by
        have := congrArg Walk.length hrev
        simp only [Walk.length_reverse, Walk.length_cons] at this
        simp only [Walk.length_cons]
        omega
      have h3 : 3 ≤ (Walk.cons hua p).length := hc.three_le_length
      have hq_pos : 1 ≤ q.length := by omega
      -- Both a and b are in support; show a ≠ b using hc.support_nodup : p.support.Nodup
      have hnodup : p.support.Nodup := hc.support_nodup
      have ha_mem : a ∈ (Walk.cons hua p).support := by
        simp [Walk.support_cons]
      have hb_in_p : b ∈ p.support := by
        have hb_rev : b ∈ p.reverse.support := by
          rw [hrev]
          simp [Walk.support_cons]
        simpa [Walk.support_reverse] using hb_rev
      have hb_mem : b ∈ (Walk.cons hua p).support := by
        simp [Walk.support_cons, hb_in_p]
      -- In p.reverse = cons hub q, p.support = q.reverse.support ++ [u]
      -- More directly: p.reverse.support = u :: b :: q.support.tail, length = q.length + 2 ≥ 3.
      -- Since p.support.Nodup, p.reverse.support.Nodup!
      -- The first element of p.reverse.support is u, the second is b, and the last is a!
      have hab : a ≠ b := by
        intro heq
        subst heq
        -- p.reverse : Walk u a starts with step u -> a (hub) followed by q : Walk a a
        -- Wait: q is a walk from a to a of length ≥ 1, so p.reverse.support = u :: q.support
        -- and q.support has head a AND last a with q.length ≥ 1!
        have hnodup_rev : p.reverse.support.Nodup := by
          rw [Walk.support_reverse]
          exact List.nodup_reverse.mpr hnodup
        rw [hrev, Walk.support_cons] at hnodup_rev
        have hq_nodup : q.support.Nodup := (List.nodup_cons.mp hnodup_rev).2
        -- q : Walk a a with q.length ≥ 1 cannot have Nodup support!
        cases q with
        | nil => simp at hq_pos
        | @cons _ w _ haw q' =>
          rw [Walk.support_cons] at hq_nodup
          have ha_in_q' : a ∈ q'.support := Walk.end_mem_support q'
          exact (List.nodup_cons.mp hq_nodup).1 ha_in_q'
      exact ⟨a, b, hab, hua, hub, ha_mem, hb_mem⟩

omit [Fintype α] in
private theorem bfsSubgraph_isAcyclic (G : SimpleGraph α) (hG : G.Connected) (r : α) :
    (bfsSubgraph G hG r).coe.IsAcyclic := by
  intro v c hc
  -- Pick vertex m ∈ c.support maximizing G.dist r m.1
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr (Walk.start_mem_support c)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset (fun x => G.dist r x.1) hne
  have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
  let c' := c.rotate m hm_supp
  have hc' : c'.IsCycle := hc.rotate hm_supp
  obtain ⟨a, b, hab, hma, hmb, ha_supp, hb_supp⟩ := cycle_two_distinct_neighbors c' hc'
  have ha_orig : a ∈ c.support := (Walk.mem_support_rotate_iff c m hm_supp).mp ha_supp
  have hb_orig : b ∈ c.support := (Walk.mem_support_rotate_iff c m hm_supp).mp hb_supp
  have hda : G.dist r a.1 ≤ G.dist r m.1 := hm_max a (List.mem_toFinset.mpr ha_orig)
  have hdb : G.dist r b.1 ≤ G.dist r m.1 := hm_max b (List.mem_toFinset.mpr hb_orig)
  have ha_eq : a.1 = bfsParent G hG r m.1 := by
    rcases hma with ⟨hmr, hpa⟩ | ⟨har, hpm⟩
    · exact hpa.symm
    · have := bfsParent_dist G hG r har
      rw [hpm] at this
      omega
  have hb_eq : b.1 = bfsParent G hG r m.1 := by
    rcases hmb with ⟨hmr, hpb⟩ | ⟨hbr, hpm⟩
    · exact hpb.symm
    · have := bfsParent_dist G hG r hbr
      rw [hpm] at this
      omega
  exact hab (Subtype.ext (ha_eq.trans hb_eq.symm))

private theorem bfsSubgraph_isTree (G : SimpleGraph α) (hG : G.Connected) (r : α) :
    IsTree (bfsSubgraph G hG r).coe :=
  ⟨bfsSubgraph_connected G hG r, bfsSubgraph_isAcyclic G hG r⟩

/-! ## Part 2: Parity Degree-Sum Identity on the BFS Spanning Tree -/

/-- Exact degree formula in `bfsSubgraph`: `degree u = (if u = r then 0 else 1) + #children(u)`. -/
private theorem bfsSubgraph_degree_eq (G : SimpleGraph α) (hG : G.Connected) (r : α) (u : α) :
    (bfsSubgraph G hG r).degree u =
      (if u = r then 0 else 1) +
        ((Finset.univ.erase r).filter fun x => bfsParent G hG r x = u).card := by
  let T := bfsSubgraph G hG r
  have hdeg : T.degree u = (Finset.univ.filter fun x => T.Adj u x).card := by
    rw [Subgraph.degree, ← Set.toFinset_card]
    congr 1
    ext x
    simp [Subgraph.mem_neighborSet]
  change T.degree u = _
  rw [hdeg]
  let children := (Finset.univ.erase r).filter fun x => bfsParent G hG r x = u
  by_cases hur : u = r
  · subst hur
    rw [if_pos rfl, Nat.zero_add]
    congr 1
    ext x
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

omit [Fintype α] in
/-- Every non-root vertex has opposite `dist r ·` parity from its BFS parent. -/
private theorem bfsParent_parity_flip (G : SimpleGraph α) (hG : G.Connected) (r : α)
    {x : α} (hx : x ≠ r) :
    Even (G.dist r (bfsParent G hG r x)) ↔ ¬ Even (G.dist r x) := by
  have hd := bfsParent_dist G hG r hx
  rw [← hd, Nat.even_add_one, not_not]

/-- In a nontrivial graph, every vertex has degree ≥ 1 in `bfsSubgraph`. -/
private theorem bfsSubgraph_degree_pos [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected) (r : α)
    (u : α) :
    1 ≤ (bfsSubgraph G hG r).degree u := by
  obtain ⟨v, hvu⟩ := exists_ne u
  obtain ⟨w⟩ := (bfsSubgraph_connected G hG r).preconnected ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩
  cases w with
  | nil => exact (hvu rfl).elim
  | @cons _ z _ huz _ =>
    rw [Subgraph.degree, ← Set.toFinset_card]
    exact Finset.card_pos.mpr ⟨z.1, Set.mem_toFinset.mpr huz⟩

/-- Core fiber-sum identity on any parity side `S` of `bfsSubgraph`:
`∑ u ∈ E_r, degree u = n - 1` and `∑ u ∈ O_r, degree u = n - 1`. -/
private theorem bfsSubgraph_sum_degree_even (G : SimpleGraph α) (hG : G.Connected) (r : α) :
    let E_r := Finset.univ.filter fun w => Even (G.dist r w)
    (∑ u ∈ E_r, (bfsSubgraph G hG r).degree u) = Fintype.card α - 1 := by
  intro E_r
  let O_r := Finset.univ.filter fun w => ¬ Even (G.dist r w)
  have hcongr : (∑ u ∈ E_r, (bfsSubgraph G hG r).degree u) =
      ∑ u ∈ E_r, ((if u = r then 0 else 1) +
        ((Finset.univ.erase r).filter fun x => bfsParent G hG r x = u).card) :=
    Finset.sum_congr rfl fun u _ => bfsSubgraph_degree_eq G hG r u
  rw [hcongr, Finset.sum_add_distrib]
  -- First sum: |E_r| - 1 (since r ∈ E_r)
  have hr_mem : r ∈ E_r := by
    simp [E_r, SimpleGraph.dist_self]
  have hsum1 : (∑ u ∈ E_r, if u = r then 0 else 1) = E_r.card - 1 := by
    rw [← Finset.add_sum_erase _ _ hr_mem]
    simp only [↓reduceIte, zero_add]
    have h1 : ∀ u ∈ E_r.erase r, (if u = r then 0 else 1) = 1 := by
      intro u hu
      rw [if_neg (Finset.ne_of_mem_erase hu)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hr_mem]
  -- Second sum: ∑ u ∈ E_r, #{x ≠ r | parent x = u} = |O_r|
  have hsum2 : (∑ u ∈ E_r, ((Finset.univ.erase r).filter fun x => bfsParent G hG r x = u).card) =
      O_r.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, E_r, O_r, true_and]
      constructor
      · rintro ⟨u, hu_ev, hxr, hpx⟩
        rw [← hpx] at hu_ev
        exact (bfsParent_parity_flip G hG r hxr).mp hu_ev
      · intro hx_odd
        have hxr : x ≠ r := by
          intro heq; subst heq; exact hx_odd (by simp [SimpleGraph.dist_self])
        exact ⟨bfsParent G hG r x, (bfsParent_parity_flip G hG r hxr).mpr hx_odd, hxr, rfl⟩
    · intro u _ v _ huv
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact huv (hx1.2.symm.trans hx2.2)
  rw [hsum1, hsum2]
  have hpart : E_r.card + O_r.card = Fintype.card α := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (p := fun w : α => Even (G.dist r w))
    simpa [E_r, O_r] using this
  have hEpos : 1 ≤ E_r.card := Finset.card_pos.mpr ⟨r, hr_mem⟩
  omega

private theorem bfsSubgraph_sum_degree_odd (G : SimpleGraph α) (hG : G.Connected) (r : α) :
    let O_r := Finset.univ.filter fun w => ¬ Even (G.dist r w)
    (∑ u ∈ O_r, (bfsSubgraph G hG r).degree u) = Fintype.card α - 1 := by
  intro O_r
  let E_r := Finset.univ.filter fun w => Even (G.dist r w)
  have hcongr : (∑ u ∈ O_r, (bfsSubgraph G hG r).degree u) =
      ∑ u ∈ O_r, ((if u = r then 0 else 1) +
        ((Finset.univ.erase r).filter fun x => bfsParent G hG r x = u).card) :=
    Finset.sum_congr rfl fun u _ => bfsSubgraph_degree_eq G hG r u
  rw [hcongr, Finset.sum_add_distrib]
  -- First sum: |O_r| (since r ∉ O_r)
  have hsum1 : (∑ u ∈ O_r, if u = r then 0 else 1) = O_r.card := by
    have h1 : ∀ u ∈ O_r, (if u = r then 0 else 1) = 1 := by
      intro u hu
      have hur : u ≠ r := by
        intro heq; subst heq
        simp only [O_r, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.dist_self] at hu
        exact hu ⟨0, rfl⟩
      rw [if_neg hur]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  -- Second sum: |E_r.erase r| = |E_r| - 1
  have hr_mem : r ∈ E_r := by simp [E_r, SimpleGraph.dist_self]
  have hsum2 : (∑ u ∈ O_r, ((Finset.univ.erase r).filter fun x => bfsParent G hG r x = u).card) =
      E_r.card - 1 := by
    rw [← Finset.card_erase_of_mem hr_mem, ← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, E_r, O_r, true_and]
      constructor
      · rintro ⟨u, hu_odd, hxr, hpx⟩
        rw [← hpx] at hu_odd
        have hnot := (bfsParent_parity_flip G hG r hxr).not.mp hu_odd
        exact ⟨hxr, not_not.mp hnot⟩
      · rintro ⟨hxr, hx_ev⟩
        refine ⟨bfsParent G hG r x, ?_, hxr, rfl⟩
        intro hp_ev
        exact ((bfsParent_parity_flip G hG r hxr).mp hp_ev) hx_ev
    · intro u _ v _ huv
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact huv (hx1.2.symm.trans hx2.2)
  rw [hsum1, hsum2]
  have hpart : E_r.card + O_r.card = Fintype.card α := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (p := fun w : α => Even (G.dist r w))
    simpa [E_r, O_r] using this
  have hEpos : 1 ≤ E_r.card := Finset.card_pos.mpr ⟨r, hr_mem⟩
  omega

/-- Leaf lower bound from any subset `S` whose BFS-tree degree sum is `n - 1`:
`2 * S.card ≤ (n - 1) + #leaves(bfsSubgraph)`. -/
private theorem two_mul_card_le_add_leaves [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected)
    (r : α) (S : Finset α)
    (hsum : (∑ u ∈ S, (bfsSubgraph G hG r).degree u) = Fintype.card α - 1) :
    2 * S.card ≤ (Fintype.card α - 1) +
      ((bfsSubgraph G hG r).verts.toFinset.filter fun v => (bfsSubgraph G hG r).degree v = 1).card := by
  let T := bfsSubgraph G hG r
  let L := T.verts.toFinset.filter fun v => T.degree v = 1
  have hpoint : ∀ u ∈ S, 2 ≤ T.degree u + if u ∈ L then 1 else 0 := by
    intro u _
    have hpos : 1 ≤ T.degree u := bfsSubgraph_degree_pos G hG r u
    by_cases h1 : T.degree u = 1
    · have huL : u ∈ L := by
        refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (Set.mem_univ u), h1⟩
      rw [if_pos huL]
      omega
    · have huL : u ∉ L := by
        intro hmem
        exact h1 (Finset.mem_filter.mp hmem).2
      rw [if_neg huL]
      omega
  have hle1 : ∑ _u ∈ S, 2 ≤ ∑ u ∈ S, (T.degree u + if u ∈ L then 1 else 0) :=
    Finset.sum_le_sum hpoint
  rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib] at hle1
  have hle_L : (∑ u ∈ S, if u ∈ L then 1 else 0) ≤ L.card := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
  change (∑ u ∈ S, T.degree u) = Fintype.card α - 1 at hsum
  change 2 * S.card ≤ (Fintype.card α - 1) + L.card
  omega

/-- Every spanning tree leaf count lower-bounds `Ls G`. -/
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

/-! ## Part 3: Tier 1 Main Proof of `WrittenOnTheWallII.GraphConjecture169` -/

/--
**Tier 1 Machine-Checked General Proof of `WrittenOnTheWallII.GraphConjecture169.conjecture169`:**
For every nontrivial finite simple connected graph `G`,
`1 + max_v distEven(v) - min_v distEven(v) ≤ Ls G`.
-/
theorem conjecture169 {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G := by
  classical
  dsimp only
  set maxD := (Finset.univ.image (distEven G)).max' (by simp)
  set minD := (Finset.univ.image (distEven G)).min' (by simp)
  -- Pick maximizer u and minimizer w of distEven G
  have hmax_mem : maxD ∈ Finset.univ.image (distEven G) := Finset.max'_mem _ _
  obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hmax_mem
  have hmin_mem : minD ∈ Finset.univ.image (distEven G) := Finset.min'_mem _ _
  obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hmin_mem
  -- Bound 1 from BFS tree rooted at u (even side): 2 * maxD ≤ (n - 1) + Ls G
  have hE_u := two_mul_card_le_add_leaves G h u
    (Finset.univ.filter fun x => Even (G.dist u x))
    (bfsSubgraph_sum_degree_even G h u)
  have hL_u := bfsSubgraph_leaves_le_Ls G h u
  have h1 : (2 * maxD : ℝ) ≤ (Fintype.card α : ℝ) - 1 + Ls G := by
    have hcard : (Finset.univ.filter fun x => Even (G.dist u x)).card = maxD := by
      simpa [distEven] using hu
    rw [hcard] at hE_u
    have hnpos : 1 ≤ Fintype.card α := Fintype.card_pos
    have hE_uR : (2 * maxD : ℝ) ≤ ((Fintype.card α - 1 : ℕ) : ℝ) +
        (((bfsSubgraph G h u).verts.toFinset.filter fun v =>
          (bfsSubgraph G h u).degree v = 1).card : ℝ) := by
      exact_mod_cast hE_u
    rw [Nat.cast_sub hnpos, Nat.cast_one] at hE_uR
    linarith
  -- Bound 2 from BFS tree rooted at w (odd side): 2 * (n - minD) ≤ (n - 1) + Ls G
  have hO_w := two_mul_card_le_add_leaves G h w
    (Finset.univ.filter fun x => ¬ Even (G.dist w x))
    (bfsSubgraph_sum_degree_odd G h w)
  have hL_w := bfsSubgraph_leaves_le_Ls G h w
  have h2 : (2 * ((Fintype.card α : ℝ) - minD) : ℝ) ≤ (Fintype.card α : ℝ) - 1 + Ls G := by
    have hpart : (Finset.univ.filter fun x => Even (G.dist w x)).card +
        (Finset.univ.filter fun x => ¬ Even (G.dist w x)).card = Fintype.card α := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (p := fun x : α => Even (G.dist w x))
      simpa using this
    have hcard_ev : (Finset.univ.filter fun x => Even (G.dist w x)).card = minD := by
      simpa [distEven] using hw
    have hmin_le : minD ≤ Fintype.card α := by omega
    have hcard_odd : (Finset.univ.filter fun x => ¬ Even (G.dist w x)).card =
        Fintype.card α - minD := by omega
    rw [hcard_odd] at hO_w
    have hnpos : 1 ≤ Fintype.card α := Fintype.card_pos
    have hO_wR : (2 * ((Fintype.card α - minD : ℕ) : ℝ)) ≤ ((Fintype.card α - 1 : ℕ) : ℝ) +
        (((bfsSubgraph G h w).verts.toFinset.filter fun v =>
          (bfsSubgraph G h w).degree v = 1).card : ℝ) := by
      exact_mod_cast hO_w
    rw [Nat.cast_sub hmin_le, Nat.cast_sub hnpos, Nat.cast_one] at hO_wR
    linarith
  -- Average Bound 1 and Bound 2!
  linarith

#print axioms conjecture169

end Discoveries2026.GraphConjecture169Proof
