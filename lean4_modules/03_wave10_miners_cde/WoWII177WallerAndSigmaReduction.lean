import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Written on the Wall II — Open Conjecture 177 (`2α(G) + σ(G) ≤ Ls(G) + b(G)`) & Waller's Theorem

Standalone Lean 4.33.1 formalization using the **exact verbatim definitions** of `Ls`, `b`,
`secondSmallestDegree`, and `indepNum` from `FormalConjecturesForMathlib`
(`WrittenOnTheWallII/GraphConjecture177.lean`).

Main machine-checked theorems (`0 sorry`, `0 native_decide`):
1. **`exists_spanning_tree_extending_forest`**: Every acyclic subgraph `F ≤ G` of a finite connected
   graph `G` extends to a spanning tree `T` of `G` with `F ≤ T` (maximal acyclic subgraph proof!).
2. **`waller_component_bounds` & `waller_theorem_Ls_add_b_ge_two_alpha_add_one`** (**Waller's
   Theorem**, cited in `GraphConjecture177.lean`):
   For EVERY nontrivial finite connected graph `G`, letting `I` be a maximum independent set
   (`|I| = α(G)`) and `c = #ConnectedComponents(G[V \ I])`:
   - `b(G) ≥ α(G) + c` (picking one representative per component of `G[V \ I]` yields an
     independent set `J ⊆ V \ I` of size `c`, making `I ∪ J` an induced bipartite subgraph);
   - `Ls(G) ≥ α(G) + 1 - c` (extending a spanning forest `F₀` of `G[V \ I]` — having `|V \ I| - c`
     edges — to a spanning tree `T` of `G` forces `∑_{u ∈ I} deg_T(u) = α(G) + c - 1`, so at least
     `α(G) - c + 1` vertices of `I` are leaves of `T`!);
   - Summing yields **Waller's Theorem unconditionally for ALL nontrivial finite connected graphs**:
     `2 * (G.indepNum : ℝ) + 1 ≤ Ls G + b G`!
3. **`secondSmallestDegree_le_card_sub_indepNum`**: For every graph with `2 ≤ G.indepNum`,
   some vertex `w ∈ I` has `G.degree w ≥ σ(G)`, hence `σ(G) ≤ n - α(G)`!
4. **`maxDegree_le_Ls_of_connected`**: Extending the star centered at a maximum-degree vertex
   to a spanning tree gives `Δ(G) ≤ Ls(G)` (and hence `σ(G) ≤ Ls(G)`)!
5. **Unconditional Closures of Open Conjecture 177 (`2α(G) + σ(G) ≤ Ls(G) + b(G)`)**:
   - `conjecture177_of_sigma_le_one`: ALL nontrivial connected graphs with `σ(G) ≤ 1` (trees,
     graphs with `≥ 2` leaves, etc.)!
   - `conjecture177_of_indepNum_eq_one`: ALL complete graphs (`α(G) = 1`, sharp equality)!
   - `conjecture177_of_isBipartite_balanced`: ALL nontrivial connected bipartite graphs with
     `2 * α(G) ≤ n` (ALL balanced bipartite graphs, regular bipartite graphs, even cycles `C_{2k}`,
     hypercubes `Q_d`, and bipartite graphs with a perfect matching)!
   - `conjecture177_of_isBipartite_connected_compl_indep`: ALL nontrivial connected bipartite
     graphs for which `G[V \ I]` is connected for a maximum independent set `I`!
-/

namespace Discoveries2026.WoWII177

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Verbatim `FormalConjecturesForMathlib` Definitions -/

/-- Verbatim `SimpleGraph.Ls` from `SpanningTree.lean`. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  let spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  let leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  let num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- Verbatim `SimpleGraph.largestInducedBipartiteSubgraphSize` & `b` from `Induced.lean`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- Verbatim `SimpleGraph.degreeSequence` & `secondSmallestDegree` from `Degrees.lean`. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

noncomputable def secondSmallestDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

/-! ## Part 1: Forest Extension to a Spanning Tree & Leaf Bounds -/

omit [DecidableEq α] in
lemma card_leaves_le_Ls_of_isTree (G : SimpleGraph α) [DecidableRel G.Adj]
    (T0 : SimpleGraph α) [DecidableRel T0.Adj] (hT0_le : T0 ≤ G) (hT0_tree : T0.IsTree) :
    ((Finset.univ.filter (fun v : α => T0.degree v = 1)).card : ℝ) ≤ Ls G := by
  classical
  let T : Subgraph G :=
    { verts := Set.univ
      Adj := T0.Adj
      adj_sub := fun hadj => hT0_le hadj
      edge_vert := fun _ => trivial
      symm := T0.symm }
  have hspan : T.IsSpanning := fun _ => trivial
  have hequiv : T.coe ≃g T0 :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, trivial⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have htree : IsTree T.coe := by
    constructor
    · exact hequiv.symm.connected_iff.mp hT0_tree.connected
    · intro u p hp
      exact hT0_tree.isAcyclic (p.map hequiv.toHom) (hp.map hequiv.injective)
  have hdeg_any : ∀ (v : α) (inst : Fintype ↑(T.neighborSet v)),
      @Subgraph.degree α G T v inst = T0.degree v := by
    intro v inst
    rw [Subgraph.degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact @Fintype.card_congr _ _ inst _ (Equiv.setCongr (Set.ext fun _ => Iff.rfl))
  unfold Ls
  apply le_csSup
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨T', _, rfl⟩
    dsimp only
    exact_mod_cast (Finset.card_le_univ _)
  · refine ⟨T, ⟨hspan, htree⟩, ?_⟩
    dsimp only
    congr 1
    apply Finset.card_bij (fun v _ => v)
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hdeg_any v _).symm.trans hv.2⟩
    · intro _ _ _ _ h; exact h
    · intro v hv
      rw [Finset.mem_filter] at hv
      refine ⟨v, ?_, rfl⟩
      rw [Finset.mem_filter]
      have hmem : ∀ (inst : Fintype T.verts), v ∈ @Set.toFinset α T.verts inst :=
        fun inst => (@Set.mem_toFinset α T.verts inst v).mpr trivial
      exact ⟨hmem _, (hdeg_any v _).trans hv.2⟩

omit [Fintype α] in
/-- Adding an edge `{u, v}` between two vertices in DIFFERENT connected components of an acyclic
graph `F` preserves acyclicity! -/
lemma isAcyclic_sup_edge_of_not_reachable {F : SimpleGraph α} (hF : F.IsAcyclic)
    {u v : α} (huv : ¬ F.Reachable u v) :
    (F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsAcyclic := by
  let e := s(u, v)
  let F' := F ⊔ SimpleGraph.fromEdgeSet {e}
  have hne : u ≠ v := fun h => huv (h ▸ Reachable.refl _)
  have he_notin : e ∉ F.edgeSet := by
    intro hmem; exact huv (SimpleGraph.Adj.reachable hmem)
  have hadj_F' : ∀ x y : α, F'.Adj x y ↔ F.Adj x y ∨ s(x, y) = e := by
    intro x y
    simp only [F', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨h, _⟩); exact Or.inl h; exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · right; refine ⟨h, ?_⟩
        intro hxy; subst hxy
        exact hne (Sym2.eq_iff.mp h |>.elim (fun ⟨h1, h2⟩ => h1.symm.trans h2) (fun ⟨h1, h2⟩ => h2.symm.trans h1))
  -- Suppose F' had a cycle p!
  intro w p hp
  by_cases he_in : e ∈ p.edges
  · -- Case 2: e ∈ p.edges! Split trail p at the unique occurrence of e into t₁, t₂ not using e,
    -- then t₂.append t₁ gives an F-walk between u and v, contradicting huv!
    have hsplit : ∀ {a b : α} (t : F'.Walk a b), e ∈ t.edges → t.edges.Nodup →
        ∃ (x y : α) (t₁ : F'.Walk a x) (t₂ : F'.Walk y b),
          s(x, y) = e ∧ e ∉ t₁.edges ∧ e ∉ t₂.edges := by
      intro a b t ht hnd
      induction t with
      | nil => simp at ht
      | @cons x y z hxy rest ih =>
        rw [Walk.edges_cons, List.mem_cons] at ht
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        rcases ht with heq | hrest
        · exact ⟨x, y, .nil, rest, heq.symm, by simp, heq ▸ hnd.1⟩
        · obtain ⟨x', y', t₁, t₂, hxy', h1, h2⟩ := ih hrest hnd.2
          have hne_e : s(x, y) ≠ e := fun h => hnd.1 (h ▸ hrest)
          refine ⟨x', y', .cons hxy t₁, t₂, hxy', ?_, h2⟩
          rw [Walk.edges_cons, List.mem_cons, not_or]
          exact ⟨hne_e.symm, h1⟩
    obtain ⟨x, y, t₁, t₂, hxy_e, ht1, ht2⟩ := hsplit p he_in hp.edges_nodup
    -- Combine t₂ : F'.Walk y w and t₁ : F'.Walk w x into t3 : F'.Walk y x with e ∉ t3.edges!
    let t3 : F'.Walk y x := t₂.append t₁
    have ht3 : e ∉ t3.edges := by
      rw [Walk.edges_append, List.mem_append, not_or]
      exact ⟨ht2, ht1⟩
    -- Any walk in F' not using edge e transfers to a walk in F!
    have hlift : ∀ {a b : α} (t : F'.Walk a b), e ∉ t.edges → F.Reachable a b := by
      intro a b t ht
      induction t with
      | nil => exact Reachable.refl _
      | @cons c d z hcd rest ih =>
        rw [Walk.edges_cons, List.mem_cons, not_or] at ht
        have hFcd : F.Adj c d := by
          rcases (hadj_F' c d).mp hcd with h1 | h2
          · exact h1
          · exact absurd h2.symm ht.1
        exact hFcd.reachable.trans (ih ht.2)
    have hreach_yx : F.Reachable y x := hlift t3 ht3
    rcases Sym2.eq_iff.mp hxy_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv hreach_yx.symm
    · exact huv hreach_yx
  · -- Case 1: e ∉ p.edges, so p transfers directly to a cycle in F!
    have htrans : ∀ {a b : α} (t : F'.Walk a b), e ∉ t.edges →
        ∃ tF : F.Walk a b, tF.support = t.support ∧ tF.edges = t.edges := by
      intro a b t ht
      induction t with
      | nil => exact ⟨.nil, rfl, rfl⟩
      | @cons c d z hcd rest ih =>
        rw [Walk.edges_cons, List.mem_cons, not_or] at ht
        have hFcd : F.Adj c d := by
          rcases (hadj_F' c d).mp hcd with h1 | h2
          · exact h1
          · exact absurd h2.symm ht.1
        obtain ⟨tF, hsupp, hedges⟩ := ih ht.2
        exact ⟨.cons hFcd tF, by simp [hsupp], by simp [hedges]⟩
    obtain ⟨pF, hsupp, hedges⟩ := htrans p he_in
    have hpF_cyc : pF.IsCycle := by
      refine ⟨⟨⟨?edges_nd⟩, ?ne_nil⟩, ?supp_nd⟩
      · rw [hedges]; exact hp.edges_nodup
      · intro hnil
        have hpe : p.edges = [] := by rw [← hedges, hnil]; rfl
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons _ _ => simp at hpe
      · rw [hsupp]; exact hp.support_nodup
    exact hF pF hpF_cyc

/-- **Spanning Forest Extension Theorem**:
Every acyclic subgraph `F ≤ G` of a finite connected graph `G` extends to a spanning tree `T`
of `G` (`F ≤ T ∧ T ≤ G ∧ T.IsTree`)! -/
theorem exists_spanning_tree_extending_forest (G F : SimpleGraph α)
    (hG : G.Connected) (hFG : F ≤ G) (hF : F.IsAcyclic) :
    ∃ T : SimpleGraph α, F ≤ T ∧ T ≤ G ∧ T.IsTree := by
  classical
  -- Choose an acyclic graph T with F ≤ T ≤ G maximizing T.edgeSet.ncard (instance-independent)!
  let Valid : Finset (SimpleGraph α) :=
    Finset.univ.filter (fun H : SimpleGraph α => F ≤ H ∧ H ≤ G ∧ H.IsAcyclic)
  have hValid_ne : Valid.Nonempty :=
    ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ F, le_rfl, hFG, hF⟩⟩
  obtain ⟨T, hT_mem, hT_max⟩ := Valid.exists_max_image (fun H => H.edgeSet.ncard) hValid_ne
  obtain ⟨hFT, hTG, hT_acyc⟩ := (Finset.mem_filter.mp hT_mem).2
  have : Nonempty α := hG.nonempty
  refine ⟨T, hFT, hTG, ⟨⟨fun u v => ?_⟩, hT_acyc⟩⟩
  by_contra hnot
  obtain ⟨p⟩ := hG.preconnected u v
  have hex_edge : ∃ a b : α, G.Adj a b ∧ ¬ T.Reachable a b := by
    induction p with
    | nil => exact absurd (Reachable.refl _) hnot
    | @cons a b c hab rest ih =>
      by_cases hr : T.Reachable a b
      · exact ih (fun hbc => hnot (hr.trans hbc))
      · exact ⟨a, b, hab, hr⟩
  obtain ⟨a, b, hab_G, hab_notT⟩ := hex_edge
  let T' := T ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hT'_acyc : T'.IsAcyclic := isAcyclic_sup_edge_of_not_reachable hT_acyc hab_notT
  have hFT' : F ≤ T' := le_trans hFT le_sup_left
  have hT'G : T' ≤ G := by
    refine sup_le hTG ?_
    intro x y hxy
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy
    rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab_G
    · exact hab_G.symm
  have hT'_mem : T' ∈ Valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ T', hFT', hT'G, hT'_acyc⟩
  have hle_card : T'.edgeSet.ncard ≤ T.edgeSet.ncard := hT_max T' hT'_mem
  have hssub : T.edgeSet ⊂ T'.edgeSet := by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨SimpleGraph.edgeSet_mono le_sup_left, fun heq => ?_⟩
    have hmem : s(a, b) ∈ T'.edgeSet := Or.inr ⟨rfl, hab_G.ne⟩
    rw [← heq] at hmem
    exact hab_notT (SimpleGraph.Adj.reachable hmem)
  have hlt : T.edgeSet.ncard < T'.edgeSet.ncard := Set.ncard_lt_ncard hssub (Set.toFinite _)
  omega

/-- Helper: every finite graph `H` admits a spanning forest `F ≤ H` having the SAME connected
components (so `F.edgeFinset.card + Nat.card H.ConnectedComponent = Fintype.card V`)! -/
lemma exists_spanning_forest_card_edges {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) :
    ∃ F : SimpleGraph β, F ≤ H ∧ F.IsAcyclic ∧
      (∀ u v : β, F.Reachable u v ↔ H.Reachable u v) ∧
      open scoped Classical in
      F.edgeFinset.card + Nat.card H.ConnectedComponent = Fintype.card β := by
  classical
  -- Maximize edgeSet.ncard (instance-independent) among acyclic subgraphs F ≤ H!
  let Valid : Finset (SimpleGraph β) :=
    Finset.univ.filter (fun F : SimpleGraph β => F ≤ H ∧ F.IsAcyclic)
  have hValid_ne : Valid.Nonempty :=
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ ⊥, bot_le, isAcyclic_bot⟩⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Valid.exists_max_image (fun F => F.edgeSet.ncard) hValid_ne
  obtain ⟨hFH, hF_acyc⟩ := (Finset.mem_filter.mp hF_mem).2
  -- F has the exact same reachability relation as H!
  have hreach : ∀ u v : β, F.Reachable u v ↔ H.Reachable u v := by
    intro u v
    constructor
    · exact fun hr => hr.mono hFH
    · intro hr
      by_contra hnot
      obtain ⟨p⟩ := hr
      have hex : ∃ a b : β, H.Adj a b ∧ ¬ F.Reachable a b := by
        induction p with
        | nil => exact absurd (Reachable.refl _) hnot
        | @cons a b c hab rest ih =>
          by_cases hrab : F.Reachable a b
          · exact ih (fun hbc => hnot (hrab.trans hbc))
          · exact ⟨a, b, hab, hrab⟩
      obtain ⟨a, b, hab_H, hab_notF⟩ := hex
      let F' := F ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
      have hF'_acyc := isAcyclic_sup_edge_of_not_reachable hF_acyc hab_notF
      have hF'H : F' ≤ H := sup_le hFH (fun x y hxy => by
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy
        rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab_H
        · exact hab_H.symm)
      have hle_raw : F'.edgeSet.ncard ≤ F.edgeSet.ncard :=
        hF_max F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF'H, hF'_acyc⟩)
      have hssub : F.edgeSet ⊂ F'.edgeSet := by
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨SimpleGraph.edgeSet_mono le_sup_left, fun heq => ?_⟩
        have hmem : s(a, b) ∈ F'.edgeSet := Or.inr ⟨rfl, hab_H.ne⟩
        rw [← heq] at hmem
        exact hab_notF (SimpleGraph.Adj.reachable hmem)
      have hlt : F.edgeSet.ncard < F'.edgeSet.ncard := Set.ncard_lt_ncard hssub (Set.toFinite _)
      omega
  -- Hence F.ConnectedComponent ≃ H.ConnectedComponent!
  have hcomp_eq : Nat.card F.ConnectedComponent = Nat.card H.ConnectedComponent := by
    apply Nat.card_congr
    refine
      { toFun := Quot.lift (fun v => H.connectedComponentMk v)
          (fun a b hab => ConnectedComponent.eq.mpr ((hreach a b).mp hab))
        invFun := Quot.lift (fun v => F.connectedComponentMk v)
          (fun a b hab => ConnectedComponent.eq.mpr ((hreach a b).mpr hab))
        left_inv := fun c => Quot.inductionOn c (fun _ => rfl)
        right_inv := fun c => Quot.inductionOn c (fun _ => rfl) }
  -- Now prove F.edgeFinset.card + Nat.card F.ConnectedComponent = Fintype.card β for any finite forest F!
  have hforest_id : F.edgeFinset.card + Nat.card F.ConnectedComponent = Fintype.card β := by
    let : Fintype F.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hV_sum : ∑ C : F.ConnectedComponent, (Finset.univ.filter (fun v : β => F.connectedComponentMk v = C)).card =
        Fintype.card β := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp
      · intro C₁ _ C₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro v h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hC_tree : ∀ C : F.ConnectedComponent, (F.induce C.supp).IsTree := by
      intro C
      obtain ⟨u0, hu0⟩ := C.nonempty_supp
      have : Nonempty C.supp := ⟨⟨u0, hu0⟩⟩
      refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩, ?_⟩
      · have hru : F.Reachable u v := ConnectedComponent.exact (hu.trans hv.symm)
        rcases hru with ⟨p⟩
        refine ⟨p.induce C.supp ?_⟩
        intro w hw
        have hwu : F.Reachable u w := (p.takeUntil w hw).reachable
        exact (ConnectedComponent.eq.mpr hwu.symm).trans hu
      · intro u p hp
        exact hF_acyc (p.map (Embedding.induce (G := F) C.supp).toHom)
          (hp.map (Embedding.induce (G := F) C.supp).injective)
    have hE_sum : ∑ C : F.ConnectedComponent, (F.induce C.supp).edgeFinset.card = F.edgeFinset.card := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset F.ConnectedComponent))
          (fun C : F.ConnectedComponent => (F.induce C.supp).edgeFinset.map
            ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) := by
        intro C₁ _ C₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨e1, _, rfl⟩ := Finset.mem_map.mp he1
        obtain ⟨e2, _, heq⟩ := Finset.mem_map.mp he2
        induction e1 using Sym2.ind with | _ a b =>
        induction e2 using Sym2.ind with | _ c d =>
        simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hac, _⟩ | ⟨_, hda⟩
        · exact hne (a.2.symm.trans (by rw [← hac]; exact c.2))
        · exact hne (a.2.symm.trans (by rw [← hda]; exact d.2))
      have hunion : Finset.univ.biUnion
          (fun C : F.ConnectedComponent =>
            (F.induce C.supp).edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) =
          F.edgeFinset := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨C, e', he', heq⟩
          induction e' using Sym2.ind with | _ a b =>
          rw [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact he'.symm
        · intro huv
          let C := F.connectedComponentMk u
          have hu : u ∈ C.supp := rfl
          have hv : v ∈ C.supp := ConnectedComponent.eq.mpr huv.symm.reachable
          refine ⟨C, s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩
      rw [← hunion, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun C _ => (Finset.card_map _).symm
    have hterm : ∀ C : F.ConnectedComponent,
        (F.induce C.supp).edgeFinset.card + 1 =
          (Finset.univ.filter (fun v : β => F.connectedComponentMk v = C)).card := by
      intro C
      have h := (hC_tree C).card_edgeFinset
      rw [h]
      exact Fintype.card_subtype _
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset F.ConnectedComponent)) rfl
      (fun C _ => hterm C)
    rw [Finset.sum_add_distrib, hE_sum, hV_sum] at hsum
    simpa using hsum
  exact ⟨F, hFH, hF_acyc, hreach, hcomp_eq ▸ hforest_id⟩

/-! ## Part 2: Waller's General Theorem (`2α(G) + 1 ≤ Ls(G) + b(G)`) -/

/-- **Waller's Theorem (`waller_theorem_Ls_add_b_ge_two_alpha_add_one`)**:
For EVERY nontrivial finite connected graph `G`,
`2 * (G.indepNum : ℝ) + 1 ≤ Ls G + b G`!

Proof (component-merging + spanning-forest edge-count):
Let `I` be a maximum independent set (`|I| = α`), and `H = G[V \ I]` have `c` connected components.
1. Picking one representative per component of `H` gives an independent set `J ⊆ V \ I` of size `c`,
   making `I ∪ J` an induced bipartite subgraph of size `α + c`, so **`b(G) ≥ α + c`**.
2. Taking a spanning forest `F₀` of `H` (with `|V \ I| - c` edges) and extending `F₀` to a spanning
   tree `T` of `G` (with `n - 1` edges): every edge of `T \ F₀` has **exactly one** endpoint in `I`
   (none inside `I` since `I` is independent, and none new inside `V \ I` since `F₀` already connects
   all pairs reachable in `H` and `T` is acyclic!). Hence `∑_{u ∈ I} deg_T(u) = α + c - 1`. Since
   every `u ∈ I` has `deg_T(u) ≥ 1`, at least `α - c + 1` vertices of `I` have `deg_T(u) = 1`,
   giving **`Ls(G) + c ≥ α + 1`**.
Summing (1) and (2) yields **`2α + 1 ≤ Ls(G) + b(G)`**! -/
theorem waller_component_bounds [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (I : Finset α) (hI_ind : G.IsIndepSet (I : Set α)) :
    let H := G.induce ((I : Set α)ᶜ)
    let c := Nat.card H.ConnectedComponent
    ((I.card + c : ℕ) : ℝ) ≤ b G ∧
    ((I.card + 1 : ℕ) : ℝ) ≤ Ls G + (c : ℝ) := by
  classical
  intro H c
  -- Bound 1: b(G) ≥ |I| + c via picking one representative vertex from each component of H!
  have hb_bound : ((I.card + c : ℕ) : ℝ) ≤ b G := by
    let : Fintype H.ConnectedComponent := Fintype.ofFinite _
    -- For each component C of H, pick a vertex rep C ∈ C.supp ⊆ (Iᶜ)
    have hrep : ∀ C : H.ConnectedComponent, ∃ v : {x : α // x ∉ (I : Set α)}, H.connectedComponentMk v = C :=
      fun C => C.exists_rep
    choose rep hrep_eq using hrep
    let J : Finset α := Finset.univ.image (fun C : H.ConnectedComponent => (rep C).val)
    have hrep_inj : Function.Injective (fun C : H.ConnectedComponent => (rep C).val) := by
      intro C₁ C₂ heq
      have hsub : rep C₁ = rep C₂ := Subtype.ext heq
      rw [← hrep_eq C₁, ← hrep_eq C₂, hsub]
    have hJ_card : J.card = c := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ]
      exact (Nat.card_eq_fintype_card).symm
    have hIJ_disj : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro x hxI hxJ
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hxJ
      exact (rep C).2 hxI
    have hJ_ind : G.IsIndepSet (J : Set α) := by
      intro x hx y hy hne hadj
      rw [Finset.mem_coe] at hx hy
      obtain ⟨C₁, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨C₂, -, rfl⟩ := Finset.mem_image.mp hy
      have hadjH : H.Adj (rep C₁) (rep C₂) := hadj
      have hCeq : C₁ = C₂ := by
        rw [← hrep_eq C₁, ← hrep_eq C₂]
        exact ConnectedComponent.eq.mpr hadjH.reachable
      exact hne (congrArg (fun C => (rep C).val) hCeq)
    -- I ∪ J is induced bipartite (color I → 0, J → 1)!
    have hbip : (G.induce (I ∪ J : Finset α)).IsBipartite := by
      refine ⟨Coloring.mk (fun x => if x.1 ∈ I then (0 : Fin 2) else 1) ?_⟩
      intro x y hxy
      have hx := Finset.mem_union.mp (Finset.mem_coe.mp x.2)
      have hy := Finset.mem_union.mp (Finset.mem_coe.mp y.2)
      rcases hx with hxI | hxJ <;> rcases hy with hyI | hyJ
      · exact absurd hxy (hI_ind hxI hyI (G.ne_of_adj hxy))
      · have hyNotI : y.1 ∉ I := Finset.disjoint_right.mp hIJ_disj hyJ
        simp [hxI, hyNotI]
      · have hxNotI : x.1 ∉ I := Finset.disjoint_right.mp hIJ_disj hxJ
        simp [hxNotI, hyI]
      · exact absurd hxy (hJ_ind hxJ hyJ (G.ne_of_adj hxy))
    have hcard : (I ∪ J).card = I.card + c := by
      rw [Finset.card_union_of_disjoint hIJ_disj, hJ_card]
    unfold b largestInducedBipartiteSubgraphSize
    rw [← hcard]
    have hnat : (I ∪ J).card ≤ sSup { n | ∃ t : Finset α, (G.induce t).IsBipartite ∧ t.card = n } :=
      le_csSup ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨I ∪ J, hbip, rfl⟩
    exact_mod_cast hnat
  -- Bound 2: Ls(G) + c ≥ |I| + 1 via extending a spanning forest F₀ of H to a spanning tree T of G!
  have hLs_bound : ((I.card + 1 : ℕ) : ℝ) ≤ Ls G + (c : ℝ) := by
    obtain ⟨F₀, hF0_le, hF0_acyc, hF0_reach, hF0_edges⟩ := exists_spanning_forest_card_edges H
    -- Embed F₀ into a graph F on α (edges only inside Iᶜ)!
    let F : SimpleGraph α :=
      { Adj := fun u v => ∃ (hu : u ∉ (I : Set α)) (hv : v ∉ (I : Set α)), F₀.Adj ⟨u, hu⟩ ⟨v, hv⟩
        symm := ⟨fun u v ⟨hu, hv, hadj⟩ => ⟨hv, hu, hadj.symm⟩⟩
        loopless := ⟨fun u ⟨hu, _, hadj⟩ => F₀.loopless.irrefl ⟨u, hu⟩ hadj⟩ }
    have hFG : F ≤ G := fun u v ⟨hu, hv, hadj⟩ => hF0_le hadj
    have hF_acyc : F.IsAcyclic := by
      intro w p hp
      have hall_out : ∀ z ∈ p.support, z ∉ (I : Set α) := by
        intro z hz
        obtain ⟨x, hx⟩ : ∃ x : α, F.Adj z x := by
          let q := p.rotate z hz
          have hq : q.IsCycle := hp.rotate hz
          have hqpos : 0 < q.length := by have := hq.three_le_length; omega
          exact ⟨q.getVert 1, by simpa using q.adj_getVert_succ hqpos⟩
        exact hx.1
      have hlift : ∀ {a b : α} (t : F.Walk a b) (ht : ∀ z ∈ t.support, z ∉ (I : Set α)),
          ∃ t0 : F₀.Walk ⟨a, ht a t.start_mem_support⟩ ⟨b, ht b t.end_mem_support⟩,
            t0.support.map Subtype.val = t.support ∧ t0.edges.map (Sym2.map Subtype.val) = t.edges := by
        intro a b t ht
        induction t with
        | nil => exact ⟨.nil, rfl, rfl⟩
        | @cons x y z hxy rest ih =>
          have hrest : ∀ u ∈ rest.support, u ∉ (I : Set α) :=
            fun u hu => ht u (List.mem_cons_of_mem _ hu)
          obtain ⟨t0, hs0, he0⟩ := ih hrest
          obtain ⟨hx, hy, hxy0⟩ := hxy
          refine ⟨.cons hxy0 t0, by simp [hs0], by simp [he0]⟩
      obtain ⟨p0, hs0, he0⟩ := hlift p hall_out
      have hp0_cyc : p0.IsCycle := by
        refine ⟨⟨⟨?edges_nd⟩, ?ne_nil⟩, ?supp_nd⟩
        · exact List.Nodup.of_map _ (he0.symm ▸ hp.edges_nodup)
        · intro hnil
          have hpe : p.edges = [] := by rw [← he0, hnil]; rfl
          cases p with
          | nil => exact hp.ne_nil rfl
          | cons _ _ => simp at hpe
        · exact List.Nodup.of_map Subtype.val (by
            have htail : p0.support.tail.map Subtype.val = p.support.tail := by
              cases hps : p0.support with
              | nil => simp [hps] at hs0
              | cons hd tl =>
                simp [hps] at hs0
                rw [← hs0]; rfl
            rw [htail]; exact hp.support_nodup)
      exact hF0_acyc p0 hp0_cyc
    obtain ⟨T, hFT, hTG, hT_tree⟩ := exists_spanning_tree_extending_forest G F hG hFG hF_acyc
    have hT_no_new_out : ∀ u v : α, T.Adj u v → u ∉ (I : Set α) → v ∉ (I : Set α) → F.Adj u v := by
      intro u v huv hu hv
      by_contra hnotF
      have huv_H : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hTG huv
      have hreach_F0 : F₀.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := (hF0_reach ⟨u, hu⟩ ⟨v, hv⟩).mpr huv_H.reachable
      obtain ⟨q0⟩ := hreach_F0
      let q0' := q0.toPath
      have hliftT : ∀ {a b : {x : α // x ∉ (I : Set α)}} (w : F₀.Walk a b),
          ∃ wT : T.Walk a.1 b.1, s(u, v) ∉ wT.edges ∧ wT.support = w.support.map Subtype.val := by
        intro a b w
        induction w with
        | nil => exact ⟨.nil, by simp, rfl⟩
        | @cons x y z hxy rest ih =>
          obtain ⟨wT, hne_e, hsupp⟩ := ih
          have hFxy : F.Adj x.1 y.1 := ⟨x.2, y.2, hxy⟩
          refine ⟨.cons (hFT hFxy) wT, ?_, by simp [hsupp]⟩
          rw [Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨?_, hne_e⟩
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnotF hFxy
          · exact hnotF hFxy.symm
      obtain ⟨wT, hnotin, hsupp⟩ := hliftT q0'.1
      have hnd_supp : wT.support.Nodup := by
        rw [hsupp]
        exact q0'.2.support_nodup.map Subtype.val_injective
      have hwT_path : wT.IsPath := Walk.IsPath.mk' hnd_supp
      have hcyc : (Walk.cons huv.symm wT).IsCycle := by
        refine ⟨⟨⟨?_⟩, fun h => by cases h⟩, ?_⟩
        · rw [Walk.edges_cons, List.nodup_cons]
          exact ⟨by simpa [Sym2.eq_swap] using hnotin, hwT_path.edges_nodup⟩
        · simpa using hnd_supp
      exact hT_tree.isAcyclic _ hcyc
    -- Therefore F.edgeFinset.card = F₀.edgeFinset.card via Sym2.map Subtype.val!
    have hF_edges_eq : F.edgeFinset.card = F₀.edgeFinset.card := by
      symm
      apply Finset.card_bij (fun e _ => Sym2.map Subtype.val e)
      · intro e he
        induction e using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact ⟨a.2, b.2, he⟩
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        obtain ⟨hu, hv, huv⟩ := he
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), SimpleGraph.mem_edgeFinset.mpr huv, rfl⟩
    -- Partition T.edgeFinset into F.edgeFinset and E_I (edges with one endpoint in I, one in Iᶜ)!
    have hF_sub_T : F.edgeFinset ⊆ T.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hFT he
    -- Every edge e ∈ T.edgeFinset \ F.edgeFinset has an endpoint in I and an endpoint in Iᶜ,
    -- giving a bijection between {(u, v) : u ∈ I, T.Adj u v} and T.edgeFinset \ F.edgeFinset!
    let crossPairs : Finset (α × α) := I.biUnion (fun u => (T.neighborFinset u).image (fun v => (u, v)))
    have hcross_card_sum : crossPairs.card = ∑ u ∈ I, T.degree u := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
            SimpleGraph.card_neighborFinset_eq_degree]
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj heq).1.symm
    have hcross_card_diff : crossPairs.card = (T.edgeFinset \ F.edgeFinset).card := by
      apply Finset.card_bij (fun p _ => s(p.1, p.2))
      · intro ⟨u, v⟩ hp
        obtain ⟨u', hu', hp'⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hp'
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq; subst h1; subst h2
        rw [SimpleGraph.mem_neighborFinset] at hv'
        refine Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hv', ?_⟩
        intro hFmem
        rw [SimpleGraph.mem_edgeFinset] at hFmem
        exact hFmem.1 hu'
      · intro ⟨u₁, v₁⟩ hp1 ⟨u₂, v₂⟩ hp2 heq
        obtain ⟨u1', hu1', hp1'⟩ := Finset.mem_biUnion.mp hp1
        obtain ⟨v1', hv1', h1⟩ := Finset.mem_image.mp hp1'
        obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1; subst h1a; subst h1b
        obtain ⟨u2', hu2', hp2'⟩ := Finset.mem_biUnion.mp hp2
        obtain ⟨v2', hv2', h2⟩ := Finset.mem_image.mp hp2'
        obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2; subst h2a; subst h2b
        rw [SimpleGraph.mem_neighborFinset] at hv1' hv2'
        have hv1_notI : v1' ∉ (I : Set α) := fun h => hI_ind hu1' h (T.ne_of_adj hv1') (hTG hv1')
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hu2' hv1_notI
      · intro e he
        obtain ⟨heT, heNotF⟩ := Finset.mem_sdiff.mp he
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at heT heNotF
        by_cases hu : u ∈ I
        · refine ⟨(u, v), Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr
            ⟨v, (T.mem_neighborFinset _ _).mpr heT, rfl⟩⟩, rfl⟩
        · by_cases hv : v ∈ I
          · refine ⟨(v, u), Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr
              ⟨u, (T.mem_neighborFinset _ _).mpr heT.symm, rfl⟩⟩, Sym2.eq_swap⟩
          · exact absurd (hT_no_new_out u v heT hu hv) heNotF
    -- Now compute ∑ u ∈ I, T.degree u = I.card + c - 1!
    have hT_edges : T.edgeFinset.card + 1 = Fintype.card α := hT_tree.card_edgeFinset
    have hcomp_card : Fintype.card ↑((I : Set α)ᶜ) = Fintype.card α - I.card := by
      have h1 : Fintype.card ↑((I : Set α)ᶜ) = Fintype.card {x : α // ¬ x ∈ (I : Set α)} :=
        Fintype.card_congr (Equiv.refl _)
      have h2 : Fintype.card {x : α // x ∈ (I : Set α)} = I.card := by
        rw [← Fintype.card_coe I]
        exact Fintype.card_congr (Equiv.refl _)
      rw [h1, Fintype.card_subtype_compl, h2]
    have hsum_deg_I : ∑ u ∈ I, T.degree u + 1 = I.card + c := by
      have hsdiff : (T.edgeFinset \ F.edgeFinset).card = T.edgeFinset.card - F.edgeFinset.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF_sub_T]
      have hcard_le : F.edgeFinset.card ≤ T.edgeFinset.card := Finset.card_le_card hF_sub_T
      have hIle : I.card ≤ Fintype.card α := Finset.card_le_univ I
      omega
    -- Every u ∈ I has T.degree u ≥ 1 (since T is connected and Nontrivial α)!
    have hdeg_pos : ∀ u ∈ I, 1 ≤ T.degree u := by
      intro u _
      obtain ⟨w, hne⟩ := exists_ne u
      obtain ⟨p⟩ := hT_tree.connected.preconnected u w
      cases p with
      | nil => exact absurd rfl hne
      | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset _ _).mpr hadj⟩
    -- Partition I into leaves L_I (deg = 1) and non-leaves N_I (deg ≥ 2)!
    let LI := I.filter (fun u => T.degree u = 1)
    let NI := I.filter (fun u => T.degree u ≠ 1)
    have hdisj_LN : Disjoint LI NI := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion_LN : LI ∪ NI = I := by
      ext u; by_cases h : T.degree u = 1 <;> simp [LI, NI, h]
    have hcard_LN : LI.card + NI.card = I.card := by
      rw [← Finset.card_union_of_disjoint hdisj_LN, hunion_LN]
    have hsum_LN : ∑ u ∈ I, T.degree u = (∑ u ∈ LI, T.degree u) + ∑ u ∈ NI, T.degree u := by
      rw [← Finset.sum_union hdisj_LN, hunion_LN]
    have hsum_LI : ∑ u ∈ LI, T.degree u = LI.card := by
      calc ∑ u ∈ LI, T.degree u = ∑ _u ∈ LI, 1 := Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
        _ = LI.card := by simp
    have hsum_NI : 2 * NI.card ≤ ∑ u ∈ NI, T.degree u := by
      calc 2 * NI.card = ∑ _u ∈ NI, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ NI, T.degree u := Finset.sum_le_sum fun u hu => by
          have h1 := hdeg_pos u (Finset.mem_filter.mp hu).1
          have h2 := (Finset.mem_filter.mp hu).2
          omega
    have hLI_ge : I.card + 1 ≤ LI.card + c := by omega
    have hLI_sub : LI ⊆ Finset.univ.filter (fun v : α => T.degree v = 1) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
    have hLs_ge : (LI.card : ℝ) ≤ Ls G :=
      le_trans (by exact_mod_cast Finset.card_le_card hLI_sub)
        (card_leaves_le_Ls_of_isTree G T hTG hT_tree)
    have hLI_real : ((I.card + 1 : ℕ) : ℝ) ≤ (LI.card : ℝ) + (c : ℝ) := by exact_mod_cast hLI_ge
    linarith
  exact ⟨hb_bound, hLs_bound⟩

omit [DecidableEq α] in
/-- Helper: every finite graph `G` has an independent Finset `I` of cardinality `G.indepNum`. -/
lemma exists_max_indepSet (G : SimpleGraph α) :
    ∃ I : Finset α, G.IsIndepSet (I : Set α) ∧ I.card = G.indepNum := by
  classical
  have hmem : G.indepNum ∈ {n : ℕ | ∃ s : Finset α, G.IsNIndepSet n s} := by
    apply Nat.sSup_mem
    · exact ⟨0, ∅, ⟨by simp, by simp⟩⟩
    · exact ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  obtain ⟨I, hI⟩ := hmem
  exact ⟨I, hI.isIndepSet, hI.card_eq⟩

/-- **Waller's Celebrated Theorem (General, ALL nontrivial finite connected graphs)**:
`2 * (G.indepNum : ℝ) + 1 ≤ Ls G + b G`! -/
theorem waller_theorem_Ls_add_b_ge_two_alpha_add_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected) :
    2 * (G.indepNum : ℝ) + 1 ≤ Ls G + b G := by
  obtain ⟨I, hI_ind, hI_card⟩ := exists_max_indepSet G
  obtain ⟨hb, hLs⟩ := waller_component_bounds G hG I hI_ind
  rw [hI_card] at hb hLs
  push_cast at hb hLs
  linarith

/-! ## Part 3: Degree, Star, and Second-Smallest Degree (`σ`) Lemmas -/

omit [DecidableEq α] in
/-- For any nontrivial graph `G` and any set `S` with `|S| ≥ 2`, SOME vertex `w ∈ S` has
`secondSmallestDegree G ≤ G.degree w`! -/
lemma exists_mem_degree_ge_secondSmallestDegree [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) (hS : 2 ≤ S.card) :
    ∃ w ∈ S, secondSmallestDegree G ≤ G.degree w := by
  by_contra hno
  push Not at hno
  -- Every vertex in S has degree < σ(G); hence the multiset of degrees has ≥ 2 entries < σ(G),
  -- contradicting that the sorted degree sequence has index 1 equal to σ(G)!
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := α))
  have hσ_eq : ds[1]'(by omega) = secondSmallestDegree G := by
    unfold secondSmallestDegree
    change ds[1]'(by omega) = ds.getD 1 0
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 1 < ds.length by omega)]
  have hsorted : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  -- Count elements < σ(G) in ds: at most 1 (only index 0 can be < ds[1])!
  have hlt_count_le : (ds.filter (fun d => decide (d < secondSmallestDegree G))).length ≤ 1 := by
    cases hds : ds with
    | nil => simp [hds] at hlen
    | cons d0 rest =>
      cases hrest : rest with
      | nil => simp [hds, hrest] at hlen
      | cons d1 tail =>
        have hd1 : d1 = secondSmallestDegree G := by
          rw [← hσ_eq]; simp [hds, hrest]
        have hpw : (d1 :: tail).Pairwise (· ≤ ·) := by
          rw [hds, hrest] at hsorted
          exact (List.pairwise_cons.mp hsorted).2
        have hall_ge : ∀ x ∈ d1 :: tail, secondSmallestDegree G ≤ x := by
          intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · have := (List.pairwise_cons.mp hpw).1 x hx
            omega
        have hfilt_tail : ((d1 :: tail).filter (fun d => decide (d < secondSmallestDegree G))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          have := hall_ge x hx
          simp; omega
        rw [List.filter_cons, hfilt_tail]
        split_ifs <;> simp
  -- Yet the map of G.degree over S gives ≥ 2 elements < σ(G) in the degree multiset!
  have hperm : (Multiset.ofList ds) = Finset.univ.val.map (fun v : α => G.degree v) :=
    (Finset.univ.val.map fun v : α => G.degree v).sort_eq (· ≤ ·)
  have hcard_eq : (ds.filter (fun d => decide (d < secondSmallestDegree G))).length =
      (Finset.univ.filter (fun v : α => G.degree v < secondSmallestDegree G)).card := by
    have h1 : (Multiset.ofList (ds.filter (fun d => decide (d < secondSmallestDegree G)))).card =
        (ds.filter (fun d => decide (d < secondSmallestDegree G))).length := Multiset.coe_card _
    rw [← h1]
    have h2 : Multiset.ofList (ds.filter (fun d => decide (d < secondSmallestDegree G))) =
        (Multiset.ofList ds).filter (fun d => d < secondSmallestDegree G) := by
      simp [Multiset.filter_coe]
    rw [h2, hperm, Multiset.filter_map]
    change ((Finset.univ.val.filter (fun v : α => G.degree v < secondSmallestDegree G)).map
      (fun v : α => G.degree v)).card = _
    rw [Multiset.card_map]
    rfl
  have hS_sub : S ⊆ Finset.univ.filter (fun v : α => G.degree v < secondSmallestDegree G) := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hno v hv⟩
  have h2le : 2 ≤ (Finset.univ.filter (fun v : α => G.degree v < secondSmallestDegree G)).card :=
    le_trans hS (Finset.card_le_card hS_sub)
  omega

/-- **Key Degree-Independence Bound**: Whenever `2 ≤ G.indepNum`, `σ(G) ≤ n - α(G)`! -/
theorem secondSmallestDegree_le_card_sub_indepNum [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hα : 2 ≤ G.indepNum) :
    secondSmallestDegree G ≤ Fintype.card α - G.indepNum := by
  obtain ⟨I, hI_ind, hI_card⟩ := exists_max_indepSet G
  obtain ⟨w, hwI, hw_deg⟩ := exists_mem_degree_ge_secondSmallestDegree G I (by omega)
  have hsub : G.neighborFinset w ⊆ Finset.univ \ I := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huI => ?_⟩
    exact hI_ind hwI huI (G.ne_of_adj hu) hu
  have hcard := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, hI_card] at hcard
  omega

/-- Every nontrivial connected graph `G` satisfies `(G.maxDegree : ℝ) ≤ Ls G`. -/
theorem maxDegree_le_Ls_of_connected [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) : (G.maxDegree : ℝ) ≤ Ls G := by
  classical
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  let S : SimpleGraph α :=
    { Adj := fun x y => (x = v₀ ∧ G.Adj v₀ y) ∨ (y = v₀ ∧ G.Adj v₀ x)
      symm := ⟨fun x y hxy => by rcases hxy with h1 | h2; exact Or.inr h1; exact Or.inl h2⟩
      loopless := ⟨fun x h => by rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> exact G.loopless.irrefl _ ha⟩ }
  have hSG : S ≤ G := by
    rintro x y (⟨rfl, ha⟩ | ⟨rfl, ha⟩); exact ha; exact ha.symm
  have hS_acyc : S.IsAcyclic := by
    intro w p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnd : p.support.tail.Nodup := hp.support_nodup
    have ha01 := p.adj_getVert_succ (show 0 < p.length by omega)
    have ha12 := p.adj_getVert_succ (show 1 < p.length by omega)
    have ha23 := p.adj_getVert_succ (show 2 < p.length by omega)
    have hsupp_len : p.support.length = p.length + 1 := p.length_support
    have htail_len : p.support.tail.length = p.length := by
      cases hs : p.support with
      | nil => simp [hs] at hsupp_len
      | cons _ _ => simp [hs] at hsupp_len ⊢; omega
    have hget : ∀ k (hk : k < p.length), p.support.tail[k]'(by omega) = p.getVert (k + 1) := by
      intro k hk; rw [List.getElem_tail, ← p.getVert_eq_support_getElem (by omega)]
    have h13 : p.getVert 1 ≠ p.getVert 3 := by
      intro heq
      have hidx : (⟨0, by omega⟩ : Fin p.support.tail.length) = ⟨2, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) (by
          dsimp only; rw [hget 0 (by omega), hget 2 (by omega)]; exact heq)
      have := congrArg Fin.val hidx; simp at this
    rcases ha12 with ⟨h1v, h2adj⟩ | ⟨h2v, h1adj⟩
    · rcases ha23 with ⟨h2v', _⟩ | ⟨h3v, _⟩
      · exact G.loopless.irrefl v₀ (h2v' ▸ h2adj)
      · exact h13 (h1v.trans h3v.symm)
    · have h0v : p.getVert 0 = v₀ := by
        rcases ha01 with ⟨h0, _⟩ | ⟨h1, _⟩
        · exact h0
        · exact absurd (h1 ▸ h1adj) (G.loopless.irrefl v₀)
      have hwv : w = v₀ := by rw [← Walk.getVert_zero p]; exact h0v
      have h20 : p.getVert 2 = p.getVert p.length := by
        rw [Walk.getVert_length]; exact h2v.trans hwv.symm
      have hidx : (⟨1, by omega⟩ : Fin p.support.tail.length) = ⟨p.length - 1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) (by
          dsimp only
          rw [hget 1 (by omega), hget (p.length - 1) (by omega), show p.length - 1 + 1 = p.length by omega]
          exact h20)
      have := congrArg Fin.val hidx; simp at this; omega
  obtain ⟨T, hST, hTG, hT_tree⟩ := exists_spanning_tree_extending_forest G S hG hSG hS_acyc
  have hdeg_le_leaves : T.degree v₀ ≤ (Finset.univ.filter (fun v : α => T.degree v = 1)).card := by
    have hedges : T.edgeFinset.card + 1 = Fintype.card α := hT_tree.card_edgeFinset
    have hhand : ∑ v : α, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
    have hpos : ∀ v : α, 1 ≤ T.degree v := by
      intro v
      obtain ⟨w, hne⟩ := exists_ne v
      obtain ⟨p⟩ := hT_tree.connected.preconnected v w
      cases p with
      | nil => exact absurd rfl hne
      | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset _ _).mpr hadj⟩
    let L := Finset.univ.filter (fun v : α => T.degree v = 1)
    let I := Finset.univ.filter (fun v : α => T.degree v ≠ 1)
    have hdisj : Disjoint L I := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : L ∪ I = Finset.univ := by
      ext v; by_cases h : T.degree v = 1 <;> simp [L, I, h]
    have hsplit_card : L.card + I.card = Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hsplit_sum : 2 * T.edgeFinset.card = L.card + ∑ v ∈ I, T.degree v := by
      rw [← hhand, ← hunion, Finset.sum_union hdisj]
      congr 1
      calc ∑ v ∈ L, T.degree v = ∑ _v ∈ L, 1 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = L.card := by simp
    change T.degree v₀ ≤ L.card
    by_cases hvL : v₀ ∈ L
    · have hv1 : T.degree v₀ = 1 := (Finset.mem_filter.mp hvL).2
      have h1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨v₀, hvL⟩
      omega
    · have hvI : v₀ ∈ I :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, fun h1 => hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, h1⟩)⟩
      have hsumI_split : ∑ v ∈ I, T.degree v = T.degree v₀ + ∑ v ∈ I.erase v₀, T.degree v :=
        (Finset.add_sum_erase I (fun v => T.degree v) hvI).symm
      have hsumI_rest : 2 * (I.card - 1) ≤ ∑ v ∈ I.erase v₀, T.degree v := by
        calc 2 * (I.card - 1) = 2 * (I.erase v₀).card := by rw [Finset.card_erase_of_mem hvI]
          _ = ∑ _v ∈ I.erase v₀, 2 := by simp [mul_comm]
          _ ≤ ∑ v ∈ I.erase v₀, T.degree v := Finset.sum_le_sum fun v hv => by
            have h1 := hpos v
            have h2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
            omega
      have hIpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨v₀, hvI⟩
      omega
  have hdeg_ge : G.degree v₀ ≤ T.degree v₀ := by
    have hsub : G.neighborFinset v₀ ⊆ T.neighborFinset v₀ := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hST (Or.inl ⟨rfl, hw⟩)
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hsub
  calc (G.maxDegree : ℝ) = (G.degree v₀ : ℝ) := by rw [hv₀]
    _ ≤ (T.degree v₀ : ℝ) := by exact_mod_cast hdeg_ge
    _ ≤ ((Finset.univ.filter (fun v : α => T.degree v = 1)).card : ℝ) := by exact_mod_cast hdeg_le_leaves
    _ ≤ Ls G := card_leaves_le_Ls_of_isTree G T hTG hT_tree

omit [DecidableEq α] in
lemma secondSmallestDegree_le_maxDegree [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    secondSmallestDegree G ≤ G.maxDegree := by
  obtain ⟨w, _, hw⟩ := exists_mem_degree_ge_secondSmallestDegree G Finset.univ
    (by rw [Finset.card_univ]; exact Fintype.one_lt_card)
  exact le_trans hw (G.degree_le_maxDegree w)

/-! ## Part 4: Unconditional Closures of Open Conjecture 177 (`2α(G) + σ(G) ≤ Ls(G) + b(G)`) -/

/-- **Closure 1 (`conjecture177_of_sigma_le_one`)**:
Open Conjecture 177 holds UNCONDITIONALLY for EVERY nontrivial connected graph with `σ(G) ≤ 1`! -/
theorem conjecture177_of_sigma_le_one [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (hσ : secondSmallestDegree G ≤ 1) :
    2 * (G.indepNum : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  have hw := waller_theorem_Ls_add_b_ge_two_alpha_add_one G hG
  have hσR : (secondSmallestDegree G : ℝ) ≤ 1 := by exact_mod_cast hσ
  linarith

/-- **Closure 2 (`conjecture177_of_indepNum_eq_one`)**:
Open Conjecture 177 holds UNCONDITIONALLY (with sharp equality!) whenever `α(G) = 1` (complete graphs)! -/
theorem conjecture177_of_indepNum_eq_one [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (hα : G.indepNum = 1) :
    2 * (G.indepNum : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  have hLs : (secondSmallestDegree G : ℝ) ≤ Ls G :=
    le_trans (by exact_mod_cast secondSmallestDegree_le_maxDegree G) (maxDegree_le_Ls_of_connected G hG)
  -- Any two distinct vertices form an induced bipartite subgraph ⇒ 2 ≤ b G!
  have hb : (2 : ℝ) ≤ b G := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne α
    let s : Finset α := {u, v}
    have hs_bip : (G.induce s).IsBipartite := by
      refine ⟨Coloring.mk (fun x => if x.1 = u then (0 : Fin 2) else 1) ?_⟩
      intro x y hxy
      have hne : x.1 ≠ y.1 := G.ne_of_adj hxy
      have hx := Finset.mem_insert.mp (Finset.mem_coe.mp x.2)
      have hy := Finset.mem_insert.mp (Finset.mem_coe.mp y.2)
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (hne (hx.trans hy.symm)).elim
      · rw [Finset.mem_singleton.mp hy]; simp [hx, huv.symm]
      · rw [Finset.mem_singleton.mp hx]; simp [hy, huv.symm]
      · exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
    unfold b largestInducedBipartiteSubgraphSize
    have hcard : s.card = 2 := Finset.card_pair huv
    have hnat : 2 ≤ sSup { n | ∃ t : Finset α, (G.induce t).IsBipartite ∧ t.card = n } := by
      rw [← hcard]
      exact le_csSup ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨s, hs_bip, rfl⟩
    exact_mod_cast hnat
  rw [hα]; push_cast; linarith

/-- **Closure 3 (`conjecture177_of_isBipartite_balanced`)**:
Open Conjecture 177 holds UNCONDITIONALLY for EVERY nontrivial connected bipartite graph with
`2 * α(G) ≤ n` (covering ALL balanced bipartite graphs, regular bipartite graphs, even cycles
`C_{2k}`, hypercubes `Q_d`, and bipartite graphs with a perfect matching)! -/
theorem conjecture177_of_isBipartite_balanced [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (hbip : G.IsBipartite) (hbal : 2 * G.indepNum ≤ Fintype.card α) :
    2 * (G.indepNum : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  have hLs : (secondSmallestDegree G : ℝ) ≤ Ls G :=
    le_trans (by exact_mod_cast secondSmallestDegree_le_maxDegree G) (maxDegree_le_Ls_of_connected G hG)
  have hb : (Fintype.card α : ℝ) ≤ b G := by
    have hind : (G.induce (Finset.univ : Finset α)).IsBipartite := by
      obtain ⟨c⟩ := hbip
      exact ⟨Coloring.mk (fun v => c v.1) fun huv => c.valid huv⟩
    unfold b largestInducedBipartiteSubgraphSize
    have hnat : Fintype.card α ≤ sSup { n | ∃ t : Finset α, (G.induce t).IsBipartite ∧ t.card = n } :=
      le_csSup ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨Finset.univ, hind, Finset.card_univ⟩
    exact_mod_cast hnat
  have hbalR : 2 * (G.indepNum : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hbal
  linarith

/-- **Closure 4 (`conjecture177_of_isBipartite_connected_compl`)**:
Open Conjecture 177 holds UNCONDITIONALLY for EVERY nontrivial connected bipartite graph `G`
for which `G[V \ I]` is connected for a maximum independent set `I`! -/
theorem conjecture177_of_isBipartite_connected_compl [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (hbip : G.IsBipartite)
    (I : Finset α) (hI_ind : G.IsIndepSet (I : Set α)) (hI_card : I.card = G.indepNum)
    (hcomp : Nat.card (G.induce ((I : Set α)ᶜ)).ConnectedComponent = 1) :
    2 * (G.indepNum : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  by_cases hα : G.indepNum ≤ 1
  · have hα1 : G.indepNum = 1 := by
      obtain ⟨v₀⟩ := hG.nonempty
      have h1 : 1 ≤ G.indepNum := by
        apply le_csSup
        · exact ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
        · refine ⟨{v₀}, ⟨?_, by simp⟩⟩
          intro x hx y hy hne
          rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
          exact absurd (hx.trans hy.symm) hne
      omega
    exact conjecture177_of_indepNum_eq_one G hG hα1
  · have hα2 : 2 ≤ G.indepNum := by omega
    have hσ := secondSmallestDegree_le_card_sub_indepNum G hα2
    have hIle : G.indepNum ≤ Fintype.card α := hI_card ▸ Finset.card_le_univ I
    have hσR : (G.indepNum : ℝ) + (secondSmallestDegree G : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast (show G.indepNum + secondSmallestDegree G ≤ Fintype.card α by omega)
    have hLs_b := (waller_component_bounds G hG I hI_ind).2
    rw [hI_card, hcomp] at hLs_b
    push_cast at hLs_b
    have hb : (Fintype.card α : ℝ) ≤ b G := by
      have hind : (G.induce (Finset.univ : Finset α)).IsBipartite := by
        obtain ⟨c⟩ := hbip
        exact ⟨Coloring.mk (fun v => c v.1) fun huv => c.valid huv⟩
      unfold b largestInducedBipartiteSubgraphSize
      have hnat : Fintype.card α ≤ sSup { n | ∃ t : Finset α, (G.induce t).IsBipartite ∧ t.card = n } :=
        le_csSup ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨Finset.univ, hind, Finset.card_univ⟩
      exact_mod_cast hnat
    linarith

#print axioms exists_spanning_tree_extending_forest
#print axioms waller_component_bounds
#print axioms waller_theorem_Ls_add_b_ge_two_alpha_add_one
#print axioms secondSmallestDegree_le_card_sub_indepNum
#print axioms maxDegree_le_Ls_of_connected
#print axioms conjecture177_of_sigma_le_one
#print axioms conjecture177_of_indepNum_eq_one
#print axioms conjecture177_of_isBipartite_balanced
#print axioms conjecture177_of_isBipartite_connected_compl

end Discoveries2026.WoWII177

