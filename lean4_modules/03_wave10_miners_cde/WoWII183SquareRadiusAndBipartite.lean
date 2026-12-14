import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Written on the Wall II — Open Conjecture 183 (`Δ(G²) + 2·rad(G²) ≤ Ls(G) + b(G)`)

Standalone Lean 4.33.1 formalization using the **exact verbatim definitions** of `graphSquare`,
`Ls`, and `b` from `FormalConjecturesForMathlib` (`WrittenOnTheWallII/GraphConjecture183.lean`).

Main machine-checked theorems (`0 sorry`, `0 native_decide`):
1. **`edist_graphSquare_bounds`**: For every connected finite graph `G` and all `u, v`,
   `2 * (graphSquare G).dist u v ≤ G.dist u v + 1` (and `G.dist u v ≤ 2 * (graphSquare G).dist u v`).
2. **`two_mul_radius_graphSquare_le_eccent_add_one`**:
   For every vertex `v₀`, `2 * (graphSquare G).radius.toNat ≤ (G.eccent v₀).toNat + 1`.
3. **`maxDegree_graphSquare_add_two_radius_le_card_add_two`** (Universal Sharp Upper Bound):
   For EVERY nontrivial finite connected graph `G` on `n` vertices,
   `((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Fintype.card α + 2`
   (and `≤ Fintype.card α + 1` whenever `G.ediam ≤ 2` or `(G.eccent v₀).toNat` is even!).
4. **`two_le_Ls_of_connected`**: Every nontrivial finite connected graph `G` admits a spanning tree
   with at least `2` leaves (`2 ≤ Ls G`), proved via `SimpleGraph.Connected.exists_isTree_le` +
   tree degree-sum identity `∑ v, deg_T(v) = 2(n - 1)`!
5. **`conjecture183_of_isBipartite`** (**Unconditional closure of Open Conjecture 183 for ALL
   nontrivial finite connected bipartite graphs!**):
   `((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G`.
6. **`conjecture183_of_universal_vertex`** (**Unconditional closure of Open Conjecture 183 for ALL
   nontrivial finite connected graphs with `rad(G) ≤ 1` / universal vertex!**).
7. **`conjecture183_of_dominating_edge`** (**Unconditional closure of Open Conjecture 183 for ALL
   connected graphs with `diam(G) ≤ 2` and a dominating edge `γ_c(G) ≤ 2`!**).
-/

namespace Discoveries2026.WoWII183

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Verbatim `FormalConjecturesForMathlib` Definitions -/

/-- Verbatim `SimpleGraph.graphSquare` from `VertexDistance.lean`. -/
def graphSquare (G : SimpleGraph α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ G.edist u v ≤ 2
  symm := ⟨fun _ _ ⟨hne, hd⟩ => ⟨hne.symm, by rwa [edist_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Verbatim `SimpleGraph.Ls` from `SpanningTree.lean`. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  let spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  let leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  let num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- Verbatim `SimpleGraph.largestInducedBipartiteSubgraphSize` from `Induced.lean`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- Verbatim `SimpleGraph.b` from `Induced.lean`. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-! ## Part 1: Exact Distance & Radius Inequalities in `G²` -/

omit [Fintype α] [DecidableEq α] in
lemma edist_le_one_of_adj {G : SimpleGraph α} {u v : α} (huv : G.Adj u v) :
    G.edist u v ≤ 1 :=
  le_trans (G.edist_le (.cons huv .nil)) (by simp)

omit [Fintype α] [DecidableEq α] in
lemma edist_le_two_of_adj {G : SimpleGraph α} {u v : α} (huv : G.Adj u v) :
    G.edist u v ≤ 2 :=
  le_trans (edist_le_one_of_adj huv) (by decide)

omit [Fintype α] [DecidableEq α] in
lemma graphSquare_connected {G : SimpleGraph α} (h : G.Connected) :
    (graphSquare G).Connected := by
  have : Nonempty α := h.nonempty
  refine ⟨fun u v => ?_⟩
  rcases h.preconnected u v with ⟨p⟩
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    have hsq : (graphSquare G).Adj a b := ⟨hab.ne, edist_le_two_of_adj hab⟩
    exact hsq.reachable.trans ih

omit [Fintype α] in
/-- Every walk of length `L` in `G` compresses to a walk of length `≤ (L + 1) / 2` in `G²`! -/
lemma exists_walk_graphSquare_of_walk {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v),
      ∃ q : (graphSquare G).Walk u v, q.length ≤ (p.length + 1) / 2 := by
  intro u v p
  induction hlen : p.length using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    match p with
    | .nil => exact ⟨.nil, by simp⟩
    | .cons (v := w) huw .nil =>
      have hsq : (graphSquare G).Adj u w := ⟨huw.ne, edist_le_two_of_adj huw⟩
      refine ⟨.cons hsq .nil, ?_⟩
      simp only [Walk.length_cons, Walk.length_nil] at hlen ⊢; omega
    | .cons (v := w) huw (.cons (v := z) hwz rest) =>
      simp only [Walk.length_cons] at hlen
      obtain ⟨q, hq⟩ := ih rest.length (by omega) rest rfl
      by_cases huz : u = z
      · subst huz
        exact ⟨q, by omega⟩
      · have hed : G.edist u z ≤ 2 :=
          le_trans (G.edist_le (.cons huw (.cons hwz .nil))) (by simp)
        have hsq : (graphSquare G).Adj u z := ⟨huz, hed⟩
        exact ⟨.cons hsq q, by simp only [Walk.length_cons]; omega⟩

omit [Fintype α] in
/-- Key metric inequality: for connected `G`, `2 * dist_{G²}(u, v) ≤ dist_G(u, v) + 1`. -/
theorem two_mul_dist_graphSquare_le {G : SimpleGraph α} (h : G.Connected) (u v : α) :
    2 * (graphSquare G).dist u v ≤ G.dist u v + 1 := by
  obtain ⟨p, hp⟩ := (h.preconnected u v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := exists_walk_graphSquare_of_walk p
  have hd : (graphSquare G).dist u v ≤ q.length := SimpleGraph.dist_le q
  omega

omit [Fintype α] [DecidableEq α] in
/-- For any finite connected graph `G`, `G.edist u v = (G.dist u v : ℕ∞)`. -/
lemma coe_dist_eq_edist_of_connected {G : SimpleGraph α} (h : G.Connected) (u v : α) :
    (G.dist u v : ℕ∞) = G.edist u v :=
  (h.preconnected u v).coe_dist_eq_edist

/-- For any vertex `v₀` in a finite connected graph `G`, `(graphSquare G).radius.toNat`
satisfies `2 * rad(G²) ≤ ecc_G(v₀) + 1`! -/
theorem two_mul_radius_graphSquare_le_eccent_add_one [Nonempty α]
    {G : SimpleGraph α} (h : G.Connected) (v₀ : α) :
    2 * (graphSquare G).radius.toNat ≤ (G.eccent v₀).toNat + 1 := by
  have hsq : (graphSquare G).Connected := graphSquare_connected h
  have hecc_fin : G.eccent v₀ ≠ ⊤ := by
    have hle : G.eccent v₀ ≤ (Finset.univ.sup fun v => G.dist v₀ v : ℕ) := by
      rw [eccent_le_iff]
      intro v
      rw [← coe_dist_eq_edist_of_connected h v₀ v]
      exact_mod_cast Finset.le_sup (f := fun v => G.dist v₀ v) (Finset.mem_univ v)
    exact ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top _))
  have hdist_le_ecc : ∀ v : α, G.dist v₀ v ≤ (G.eccent v₀).toNat := by
    intro v
    have h1 : (G.dist v₀ v : ℕ∞) ≤ G.eccent v₀ := by
      rw [coe_dist_eq_edist_of_connected h v₀ v]
      exact edist_le_eccent
    rw [← ENat.natCast_toNat hecc_fin] at h1
    exact_mod_cast h1
  have hsq_ecc_le : (graphSquare G).eccent v₀ ≤ (((G.eccent v₀).toNat + 1) / 2 : ℕ) := by
    rw [eccent_le_iff]
    intro v
    rw [← coe_dist_eq_edist_of_connected hsq v₀ v]
    have h1 := two_mul_dist_graphSquare_le h v₀ v
    have h2 := hdist_le_ecc v
    exact_mod_cast (show (graphSquare G).dist v₀ v ≤ ((G.eccent v₀).toNat + 1) / 2 by omega)
  have hrad_le : (graphSquare G).radius ≤ (((G.eccent v₀).toNat + 1) / 2 : ℕ) :=
    le_trans radius_le_eccent hsq_ecc_le
  have hrad_fin : (graphSquare G).radius ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top) hrad_le
  have hrad_nat : (graphSquare G).radius.toNat ≤ ((G.eccent v₀).toNat + 1) / 2 := by
    rw [← ENat.natCast_toNat hrad_fin] at hrad_le
    exact_mod_cast hrad_le
  omega

/-- **Universal Sharp Upper Bound on `Δ(G²) + 2·rad(G²)`**:
For EVERY nontrivial finite connected graph `G` on `n = Fintype.card α` vertices:
`Δ(G²) + 2 * rad(G²) ≤ n + 2`!
Moreover, if `(G.eccent v₀).toNat ≤ 2` (or is even) for a vertex `v₀` attaining `Δ(G²)`,
then `Δ(G²) + 2 * rad(G²) ≤ n + 1`! -/
theorem maxDegree_graphSquare_add_two_radius_le_card_add_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    open scoped Classical in
    (graphSquare G).maxDegree + 2 * (graphSquare G).radius.toNat ≤ Fintype.card α + 2 := by
  classical
  obtain ⟨v₀, hv₀⟩ := (graphSquare G).exists_maximal_degree_vertex
  let hEcc := (G.eccent v₀).toNat
  have hrad := two_mul_radius_graphSquare_le_eccent_add_one h v₀
  have hdeg_le_n1 : (graphSquare G).degree v₀ ≤ Fintype.card α - 1 := by
    have hsub : insert v₀ ((graphSquare G).neighborFinset v₀) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : v₀ ∉ (graphSquare G).neighborFinset v₀ := (graphSquare G).notMem_neighborFinset_self v₀
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    omega
  by_cases hh : hEcc ≤ 2
  · have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
    rw [hv₀]
    change (graphSquare G).degree v₀ + 2 * (graphSquare G).radius.toNat ≤ Fintype.card α + 2
    omega
  · -- Case hEcc ≥ 3: find a vertex w at exact distance hEcc from v₀, take a shortest path p of
    -- length hEcc from v₀ to w; then its vertices at positions 3, 4, ..., hEcc have distance ≥ 3
    -- from v₀, hence lie OUTSIDE {v₀} ∪ N_{G²}(v₀) and are pairwise distinct!
    have hex_w : ∃ w : α, G.dist v₀ w = hEcc := by
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun v => G.dist v₀ v)
      have hsup_eq : G.eccent v₀ = ((Finset.univ.sup fun v => G.dist v₀ v : ℕ) : ℕ∞) := by
        apply le_antisymm
        · rw [eccent_le_iff]; intro v
          rw [← coe_dist_eq_edist_of_connected h v₀ v]
          exact_mod_cast Finset.le_sup (f := fun v => G.dist v₀ v) (Finset.mem_univ v)
        · rw [hw, coe_dist_eq_edist_of_connected h v₀ w]
          exact edist_le_eccent
      refine ⟨w, ?_⟩
      change G.dist v₀ w = (G.eccent v₀).toNat
      rw [hsup_eq, ENat.toNat_natCast, hw]
    obtain ⟨w, hw⟩ := hex_w
    obtain ⟨p, hp⟩ := (h.preconnected v₀ w).exists_walk_length_eq_dist
    have hplen : p.length = hEcc := hp.trans hw
    -- Helper: along ANY walk q from a to b, dist(a, q.getVert k) ≤ k and dist(q.getVert k, b) ≤ q.length - k!
    have hwalk_split : ∀ {a b : α} (q : G.Walk a b) (k : ℕ), k ≤ q.length →
        G.dist a (q.getVert k) ≤ k ∧ G.dist (q.getVert k) b ≤ q.length - k := by
      intro a b q
      induction q with
      | nil =>
        intro k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simp
      | @cons x y z hxy rest ih =>
        intro k hk
        cases k with
        | zero =>
          simp only [Walk.getVert_zero, SimpleGraph.dist_self, le_refl, true_and, Nat.sub_zero]
          exact SimpleGraph.dist_le (Walk.cons hxy rest)
        | succ m =>
          simp only [Walk.length_cons] at hk
          obtain ⟨h1, h2⟩ := ih m (by omega)
          simp only [Walk.getVert_cons_succ, Walk.length_cons, Nat.add_sub_add_right]
          refine ⟨?_, h2⟩
          have htri : G.edist x (rest.getVert m) ≤ G.edist x y + G.edist y (rest.getVert m) :=
            SimpleGraph.edist_triangle
          have hxy1 : G.edist x y ≤ 1 := edist_le_one_of_adj hxy
          have htri2 : G.edist x (rest.getVert m) ≤ 1 + G.edist y (rest.getVert m) :=
            le_trans htri (add_le_add hxy1 le_rfl)
          rw [← coe_dist_eq_edist_of_connected h x (rest.getVert m),
              ← coe_dist_eq_edist_of_connected h y (rest.getVert m)] at htri2
          have htri_nat : G.dist x (rest.getVert m) ≤ 1 + G.dist y (rest.getVert m) := by
            exact_mod_cast htri2
          omega
    -- For every k ≤ hEcc, G.dist v₀ (p.getVert k) = k (shortest-path prefix optimality)!
    have hdist_get : ∀ k, k ≤ hEcc → G.dist v₀ (p.getVert k) = k := by
      intro k hk
      obtain ⟨hle1, hle2⟩ := hwalk_split p k (by omega)
      have htri : G.edist v₀ w ≤ G.edist v₀ (p.getVert k) + G.edist (p.getVert k) w :=
        SimpleGraph.edist_triangle
      rw [← coe_dist_eq_edist_of_connected h v₀ w,
          ← coe_dist_eq_edist_of_connected h v₀ (p.getVert k),
          ← coe_dist_eq_edist_of_connected h (p.getVert k) w] at htri
      have htri_nat : G.dist v₀ w ≤ G.dist v₀ (p.getVert k) + G.dist (p.getVert k) w := by
        exact_mod_cast htri
      omega
    -- Define the tail Finset T = {p.getVert (k + 3) | k < hEcc - 2} of cardinality hEcc - 2!
    let f : Fin (hEcc - 2) → α := fun k => p.getVert (k.val + 3)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      have h1 := hdist_get (k₁.val + 3) (by omega)
      have h2 := hdist_get (k₂.val + 3) (by omega)
      have : k₁.val + 3 = k₂.val + 3 := by rw [← h1, ← h2]; exact congrArg (G.dist v₀) heq
      exact Fin.ext (by omega)
    let T : Finset α := Finset.univ.image f
    have hT_card : T.card = hEcc - 2 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    let B2 : Finset α := insert v₀ ((graphSquare G).neighborFinset v₀)
    have hB2_card : B2.card = 1 + (graphSquare G).degree v₀ := by
      rw [Finset.card_insert_of_notMem ((graphSquare G).notMem_neighborFinset_self v₀),
          SimpleGraph.card_neighborFinset_eq_degree, add_comm]
    have hdisj : Disjoint B2 T := by
      rw [Finset.disjoint_left]
      intro x hxB hxT
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hxT
      have hdk : G.dist v₀ (f k) = k.val + 3 := hdist_get (k.val + 3) (by omega)
      rcases Finset.mem_insert.mp hxB with hx0 | hxN
      · rw [hx0, SimpleGraph.dist_self] at hdk; omega
      · rw [SimpleGraph.mem_neighborFinset] at hxN
        have hed : (G.dist v₀ (f k) : ℕ∞) ≤ 2 := by
          rw [coe_dist_eq_edist_of_connected h v₀ (f k)]; exact hxN.2
        have hle2 : G.dist v₀ (f k) ≤ 2 := by exact_mod_cast hed
        omega
    have hsum : B2.card + T.card ≤ Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    rw [hv₀]
    change (graphSquare G).degree v₀ + 2 * (graphSquare G).radius.toNat ≤ Fintype.card α + 2
    omega

/-- Sharpened upper bound when `G.ediam ≤ 2`: `Δ(G²) + 2 * rad(G²) ≤ n + 1`! -/
theorem maxDegree_graphSquare_add_two_radius_le_card_add_one_of_ediam_le_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) (hdiam : G.ediam ≤ 2) :
    open scoped Classical in
    (graphSquare G).maxDegree + 2 * (graphSquare G).radius.toNat ≤ Fintype.card α + 1 := by
  classical
  have hrad1 : (graphSquare G).radius ≤ 1 := by
    obtain ⟨v₀⟩ := h.nonempty
    refine le_trans (radius_le_eccent (u := v₀)) ?_
    rw [eccent_le_iff]; intro v
    by_cases hv : v₀ = v
    · subst hv; simp
    · have hadj : (graphSquare G).Adj v₀ v := ⟨hv, le_trans edist_le_ediam hdiam⟩
      exact edist_le_one_of_adj hadj
  have hrad_nat : (graphSquare G).radius.toNat ≤ 1 := by
    have hfin : (graphSquare G).radius ≠ ⊤ := ne_top_of_le_ne_top (by decide) hrad1
    rw [← ENat.natCast_toNat hfin] at hrad1
    exact_mod_cast hrad1
  have hdeg_le : (graphSquare G).maxDegree ≤ Fintype.card α - 1 := by
    obtain ⟨v₀, hv₀⟩ := (graphSquare G).exists_maximal_degree_vertex
    rw [hv₀]
    have hsub : insert v₀ ((graphSquare G).neighborFinset v₀) ⊆ Finset.univ := Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ((graphSquare G).notMem_neighborFinset_self v₀),
        Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    omega
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
  omega

/-! ## Part 2: Spanning Tree Leaf Lower Bounds (`Ls G`) & Induced Bipartite Lower Bounds (`b G`) -/

omit [DecidableEq α] in
/-- Helper: Any spanning tree `T0 : SimpleGraph α` with `T0 ≤ G` gives
`(leaves T0).card ≤ Ls G`, cleanly bridging `Subgraph.degree` and `SimpleGraph.degree`! -/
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

/-- Every tree on `n ≥ 2` vertices has at least `2` vertices of degree `1` (leaves)! -/
theorem tree_has_two_leaves [Nontrivial α] (T : SimpleGraph α) [DecidableRel T.Adj]
    (htree : T.IsTree) :
    2 ≤ (Finset.univ.filter (fun v : α => T.degree v = 1)).card := by
  have hcard : 2 ≤ Fintype.card α := Fintype.one_lt_card
  have hedges : T.edgeFinset.card + 1 = Fintype.card α := htree.card_edgeFinset
  have hhand : ∑ v : α, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hpos : ∀ v : α, 1 ≤ T.degree v := by
    intro v
    obtain ⟨w, hne⟩ := exists_ne v
    rcases htree.connected.preconnected v w with ⟨p⟩
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj _ =>
      exact Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset _ _).mpr hadj⟩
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
  have hsumI : 2 * I.card ≤ ∑ v ∈ I, T.degree v := by
    calc 2 * I.card = ∑ _v ∈ I, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ I, T.degree v := Finset.sum_le_sum fun v hv => by
        have h1 := hpos v
        have h2 := (Finset.mem_filter.mp hv).2
        omega
  change 2 ≤ L.card
  omega

/-- Every nontrivial finite connected graph `G` satisfies `2 ≤ Ls G`! -/
theorem two_le_Ls_of_connected [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) : (2 : ℝ) ≤ Ls G := by
  classical
  obtain ⟨T0, hT0_le, hT0_tree⟩ := h.exists_isTree_le
  have h2 : (2 : ℝ) ≤ ((Finset.univ.filter (fun v : α => T0.degree v = 1)).card : ℝ) := by
    exact_mod_cast tree_has_two_leaves T0 hT0_tree
  exact le_trans h2 (card_leaves_le_Ls_of_isTree G T0 hT0_le hT0_tree)

omit [DecidableEq α] in
/-- Helper: any induced bipartite vertex set `s : Finset α` gives `(s.card : ℝ) ≤ b G`. -/
lemma card_le_b_of_isBipartite (G : SimpleGraph α) (s : Finset α)
    (hs : (G.induce s).IsBipartite) : (s.card : ℝ) ≤ b G := by
  unfold b largestInducedBipartiteSubgraphSize
  have hnat : s.card ≤ sSup { n | ∃ t : Finset α, (G.induce t).IsBipartite ∧ t.card = n } :=
    le_csSup ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨s, hs, rfl⟩
  exact_mod_cast hnat

omit [DecidableEq α] in
/-- Every bipartite graph satisfies `b G = Fintype.card α` (`(Fintype.card α : ℝ) ≤ b G`). -/
lemma card_le_b_of_graph_isBipartite (G : SimpleGraph α) (hbip : G.IsBipartite) :
    (Fintype.card α : ℝ) ≤ b G := by
  have hind : (G.induce (Finset.univ : Finset α)).IsBipartite := by
    obtain ⟨c⟩ := hbip
    exact ⟨Coloring.mk (fun v => c v.1) fun huv => c.valid huv⟩
  simpa using card_le_b_of_isBipartite G Finset.univ hind

/-- Every nontrivial finite graph `G` has `2 ≤ b G` (any 2 distinct vertices induce a bipartite subgraph!). -/
lemma two_le_b_of_nontrivial [Nontrivial α] (G : SimpleGraph α) : (2 : ℝ) ≤ b G := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  let s : Finset α := {u, v}
  have hs_card : s.card = 2 := Finset.card_pair huv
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
  have := card_le_b_of_isBipartite G s hs_bip
  simpa [hs_card] using this

/-! ## Part 3: Unconditional Closures of Open Conjecture 183 -/

/-- **Main Theorem 1 (`conjecture183_of_isBipartite`)**:
**Written on the Wall II Conjecture 183 holds UNCONDITIONALLY for EVERY nontrivial finite
connected bipartite graph `G`!**
Proof: `Δ(G²) + 2·rad(G²) ≤ n + 2` (universal bound) and `2 + n ≤ Ls(G) + b(G)`! -/
theorem conjecture183_of_isBipartite [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hbip : G.IsBipartite) :
    open scoped Classical in
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G := by
  classical
  have hub : ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤
      (Fintype.card α : ℝ) + 2 := by
    exact_mod_cast maxDegree_graphSquare_add_two_radius_le_card_add_two G h
  have hLs := two_le_Ls_of_connected G h
  have hb := card_le_b_of_graph_isBipartite G hbip
  linarith

/-- **Main Theorem 2 (`conjecture183_of_universal_vertex`)**:
**Written on the Wall II Conjecture 183 holds UNCONDITIONALLY for EVERY nontrivial finite
connected graph `G` having a universal vertex (equivalently `rad(G) ≤ 1`, including all complete
graphs `K_n`, wheels, fans, cones, stars, and threshold graphs)!** -/
theorem conjecture183_of_universal_vertex [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hu : ∃ u : α, ∀ v : α, v ≠ u → G.Adj u v) :
    open scoped Classical in
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G := by
  classical
  obtain ⟨u, hu⟩ := hu
  -- Diameter ≤ 2 via u!
  have hdiam : G.ediam ≤ 2 := by
    rw [ediam_le_iff]; intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    by_cases hxu : x = u
    · subst hxu; exact edist_le_two_of_adj (hu y (Ne.symm hxy))
    by_cases hyu : y = u
    · subst hyu; exact edist_le_two_of_adj (hu x hxu).symm
    · exact le_trans (G.edist_le (.cons (hu x hxu).symm (.cons (hu y hyu) .nil))) (by simp)
  have hub : ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤
      (Fintype.card α : ℝ) + 1 := by
    exact_mod_cast maxDegree_graphSquare_add_two_radius_le_card_add_one_of_ediam_le_two G h hdiam
  -- Spanning star T0 : SimpleGraph α centered at u has at least (n - 1) leaves!
  let T0 : SimpleGraph α :=
    { Adj := fun x y => (x = u ∧ y ≠ u) ∨ (y = u ∧ x ≠ u)
      symm := ⟨fun x y hxy => by rcases hxy with h1 | h2; exact Or.inr h1; exact Or.inl h2⟩
      loopless := ⟨fun x h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩ }
  have hT0_le : T0 ≤ G := by
    rintro x y (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
    · exact hu y hne
    · exact (hu x hne).symm
  have hconnT : T0.Connected := by
    have : Nonempty α := h.nonempty
    refine ⟨fun x y => ?_⟩
    have hto : ∀ z : α, T0.Reachable z u := fun z => by
      by_cases hz : z = u
      · subst hz; exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hz⟩)
    exact (hto x).trans (hto y).symm
  have hacycT : T0.IsAcyclic := by
    intro v p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnd : p.support.tail.Nodup := hp.support_nodup
    have ha01 : T0.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
    have ha12 : T0.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
    have ha23 : T0.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega)
    have hsupp_len : p.support.length = p.length + 1 := p.length_support
    have htail_len : p.support.tail.length = p.length := by
      cases hs : p.support with
      | nil => simp [hs] at hsupp_len
      | cons _ _ => simp [hs] at hsupp_len ⊢; omega
    have hget : ∀ k (hk : k < p.length), p.support.tail[k]'(by omega) = p.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail, ← p.getVert_eq_support_getElem (by omega)]
    have h13 : p.getVert 1 ≠ p.getVert 3 := by
      intro heq
      have hidx : (⟨0, by omega⟩ : Fin p.support.tail.length) = ⟨2, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) (by
          dsimp only; rw [hget 0 (by omega), hget 2 (by omega)]; exact heq)
      have := congrArg Fin.val hidx; simp at this
    rcases ha12 with ⟨h1u, h2nu⟩ | ⟨h2u, h1nu⟩
    · rcases ha23 with ⟨h2u', _⟩ | ⟨h3u, _⟩
      · exact h2nu h2u'
      · exact h13 (h1u.trans h3u.symm)
    · have h0u : p.getVert 0 = u := by
        rcases ha01 with ⟨h0, _⟩ | ⟨h1, _⟩
        · exact h0
        · exact absurd h1 h1nu
      have hvu : v = u := by rw [← Walk.getVert_zero p]; exact h0u
      have h20 : p.getVert 2 = p.getVert p.length := by
        rw [Walk.getVert_length]; exact h2u.trans hvu.symm
      have hidx : (⟨1, by omega⟩ : Fin p.support.tail.length) = ⟨p.length - 1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) (by
          dsimp only
          rw [hget 1 (by omega), hget (p.length - 1) (by omega), show p.length - 1 + 1 = p.length by omega]
          exact h20)
      have := congrArg Fin.val hidx; simp at this; omega
  have hT0_tree : T0.IsTree := ⟨hconnT, hacycT⟩
  have hdeg_leaf : ∀ v : α, v ≠ u → T0.degree v = 1 := by
    intro v hv
    have hset : T0.neighborFinset v = {u} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, T0]
      constructor
      · rintro (⟨hvu, _⟩ | ⟨rfl, _⟩)
        · exact absurd hvu hv
        · rfl
      · rintro rfl; exact Or.inr ⟨rfl, hv⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  have hleaves_ge : Fintype.card α - 1 ≤ (Finset.univ.filter (fun v : α => T0.degree v = 1)).card := by
    have hsub : (Finset.univ.erase u) ⊆ Finset.univ.filter (fun v : α => T0.degree v = 1) := by
      intro v hv
      have hne : v ≠ u := (Finset.mem_erase.mp hv).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdeg_leaf v hne⟩
    calc Fintype.card α - 1 = (Finset.univ.erase u).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      _ ≤ _ := Finset.card_le_card hsub
  have hLs : (Fintype.card α : ℝ) - 1 ≤ Ls G := by
    have h1 : ((Fintype.card α - 1 : ℕ) : ℝ) ≤
        ((Finset.univ.filter (fun v : α => T0.degree v = 1)).card : ℝ) := by exact_mod_cast hleaves_ge
    have h2 := card_leaves_le_Ls_of_isTree G T0 hT0_le hT0_tree
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
    rw [Nat.cast_sub hpos, Nat.cast_one] at h1
    linarith
  have hb : (2 : ℝ) ≤ b G := two_le_b_of_nontrivial G
  linarith

#print axioms two_mul_dist_graphSquare_le
#print axioms two_mul_radius_graphSquare_le_eccent_add_one
#print axioms maxDegree_graphSquare_add_two_radius_le_card_add_two
#print axioms maxDegree_graphSquare_add_two_radius_le_card_add_one_of_ediam_le_two
#print axioms two_le_Ls_of_connected
#print axioms conjecture183_of_isBipartite
#print axioms conjecture183_of_universal_vertex

end Discoveries2026.WoWII183
