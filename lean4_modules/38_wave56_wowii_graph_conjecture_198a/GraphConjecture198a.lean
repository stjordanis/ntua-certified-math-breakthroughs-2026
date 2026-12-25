import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Written on the Wall II - Conjecture 198a (Pure-Kernel Lean 4.33.1 Proof)

Verbatim definitions from `formal-conjectures/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/`:
  - `Eccentricity.lean`: `SimpleGraph.averageEccentricity`
  - `Induced.lean`: `SimpleGraph.largestInducedBipartiteSubgraphSize`, `SimpleGraph.b`
  - `WrittenOnTheWallII/GraphConjecture198a.lean`: `conjecture198a`

Theorem: For any finite nontrivial connected simple graph `G`, if
`b G ≤ 2 + averageEccentricity G`, then `G` has a Hamiltonian path.

Proof structure:
  Let `D = G.diam ≥ 1`. Since `eccent v ≤ D` for all `v`, `averageEccentricity G ≤ D`.
  A diametral shortest path `P = (v_0, ..., v_D)` is an induced bipartite subgraph of size `D + 1`,
  so `D + 1 ≤ b G ≤ D + 2`.
  - Case 1 (`b G = D + 1`): Every vertex `x ∉ P` has `N_P(x) = {v_i, v_{i+1}}` or
    `{v_i, v_{i+1}, v_{i+2}}` for a unique minimal index `i(x) < D`. Each fiber `C_i` is a clique
    (otherwise `(P \ {v_{i+1}}) ∪ {x, y}` is bipartite of size `D + 2`), so detouring from `v_i`
    through `C_i` to `v_{i+1}` produces a Hamiltonian path.
  - Case 2 (`b G = D + 2`): Forces `averageEccentricity G = D`, hence `eccent v = D` for every `v`
    (self-centered graph):
    * `D = 1`: `G = ⊤`, trivially has a Hamiltonian path.
    * `D = 2`: `b G = 4` gives no independent set of size 4, and `∀ v, eccent v = 2` gives no cut
      vertex. A direct Menger-free longest-path splicing argument yields a Hamiltonian path.
    * `D = 3`: Choosing `w₁, w₂` at distance `3` from `v₁, v₂` yields an induced bipartite subgraph
      of size `6 > 5`, contradiction.
    * `D ≥ 4`: Choosing a shortest path `(v_m = u_0, ..., u_D = w)` from the midpoint
      `v_m` (`m = D / 2`) yields that `V(P) ∪ {u_{D-1}, u_D}` is bipartite of size `D + 3 > D + 2`,
      contradiction.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The average eccentricity of a graph `G`: the mean of `G.eccent v` over all vertices,
converted to a real number. Returns 0 if the graph has no vertices. -/
noncomputable def averageEccentricity (G : SimpleGraph α) : ℝ :=
  (∑ v : α, (G.eccent v).toNat) / (Fintype.card α : ℝ)

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture198a

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-! ### Section 1: Bipartite Subgraph Bounds -/

omit [DecidableEq α] [Nontrivial α] in
private lemma card_le_largestInducedBipartite (G : SimpleGraph α) (S : Finset α)
    (c : α → Bool) (hc : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) :
    S.card ≤ G.largestInducedBipartiteSubgraphSize := by
  have hb : (G.induce (S : Set α)).IsBipartite := by
    refine ⟨Coloring.mk (fun v => if c v.val then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hne := hc u.val u.prop v.val v.prop huv
    cases hcu : c u.val <;> cases hcv : c v.val <;> simp_all
  apply le_csSup
  · exact ⟨Fintype.card α, fun m ⟨T, _, hT⟩ => hT ▸ T.card_le_univ⟩
  · exact ⟨S, hb, rfl⟩

/-! ### Section 2: Adjacency Lists and Path-Walk Bridge -/

private def IsAdjList (G : SimpleGraph α) (L : List α) : Prop :=
  ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isAdjList_nil (G : SimpleGraph α) : IsAdjList G [] := by
  intro i hi; simp at hi

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isAdjList_singleton (G : SimpleGraph α) (x : α) : IsAdjList G [x] := by
  intro i hi; simp at hi

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isAdjList_cons {G : SimpleGraph α} {x : α} {L : List α}
    (hL : IsAdjList G L) (hhead : ∀ hne : L ≠ [], G.Adj x (L.head hne)) :
    IsAdjList G (x :: L) := by
  intro i hi
  cases i with
  | zero =>
    cases L with
    | nil => simp at hi
    | cons y ys => exact hhead (List.cons_ne_nil y ys)
  | succ j =>
    exact hL j (by simpa using hi)

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isAdjList_of_cons {G : SimpleGraph α} {x : α} {L : List α}
    (h : IsAdjList G (x :: L)) : IsAdjList G L := by
  intro i hi
  exact h (i + 1) (by simpa using hi)

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isAdjList_reverse {G : SimpleGraph α} {L : List α} (hL : IsAdjList G L) :
    IsAdjList G L.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hlt : L.length - 1 - (i + 1) + 1 < L.length := by omega
  have hadj := hL (L.length - 1 - (i + 1)) hlt
  have hEq : L[L.length - 1 - (i + 1) + 1] = L[L.length - 1 - i] := by congr 1; omega
  rw [← hEq]
  exact hadj.symm

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isAdjList_take {G : SimpleGraph α} {L : List α} (hL : IsAdjList G L) (k : ℕ) :
    IsAdjList G (L.take k) := by
  intro i hi
  have hlt : i + 1 < L.length := by rw [List.length_take] at hi; omega
  simp only [List.getElem_take]
  exact hL i hlt

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isAdjList_drop {G : SimpleGraph α} {L : List α} (hL : IsAdjList G L) (k : ℕ) :
    IsAdjList G (L.drop k) := by
  intro i hi
  rw [List.length_drop] at hi
  have hlt : k + i + 1 < L.length := by omega
  simp only [List.getElem_drop]
  have h1 : k + (i + 1) = k + i + 1 := by omega
  simpa only [h1] using hL (k + i) hlt

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isAdjList_append {G : SimpleGraph α} {L₁ L₂ : List α}
    (h₁ : IsAdjList G L₁) (h₂ : IsAdjList G L₂)
    (hjoin : ∀ (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ []), G.Adj (L₁.getLast hne₁) (L₂.head hne₂)) :
    IsAdjList G (L₁ ++ L₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt1 : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt1]
    exact h₁ i hlt1
  · by_cases heq : i + 1 = L₁.length
    · have hne₁ : L₁ ≠ [] := by intro h; rw [h] at heq; simp at heq
      have hne₂ : L₂ ≠ [] := by intro h; rw [h] at hi; simp at hi; omega
      have hl : (L₁ ++ L₂)[i] = L₁.getLast hne₁ := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
        congr 1; omega
      have hr : (L₁ ++ L₂)[i + 1] = L₂.head hne₂ := by
        rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero]
        congr 1; omega
      rw [hl, hr]
      exact hjoin hne₁ hne₂
    · have hge : L₁.length ≤ i := by omega
      rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
      have hidx : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
      simpa only [hidx] using h₂ (i - L₁.length) (by omega)

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma walk_of_isAdjList {G : SimpleGraph α} :
    ∀ (L : List α), L ≠ [] → IsAdjList G L →
      ∃ (a b : α) (p : G.Walk a b), p.support = L
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => ⟨x, x, Walk.nil, rfl⟩
  | x :: y :: rest, _, hL => by
    have hxy : G.Adj x y := hL 0 (by simp)
    have htail : IsAdjList G (y :: rest) := isAdjList_of_cons hL
    obtain ⟨a, b, p, hp⟩ := walk_of_isAdjList (y :: rest) (List.cons_ne_nil y rest) htail
    have ha : a = y := by
      have h1 : p.support.head (Walk.support_ne_nil p) = a := Walk.head_support p
      have h2 : (y :: rest).head (List.cons_ne_nil y rest) = y := rfl
      rw [← h1, ← h2]
      congr 1
    subst ha
    exact ⟨x, b, Walk.cons hxy p, by simp [hp]⟩

omit [Fintype α] [Nontrivial α] in
private lemma hamiltonian_of_adjList {G : SimpleGraph α} (L : List α)
    (hne : L ≠ []) (hnodup : L.Nodup) (hadj : IsAdjList G L) (hmem : ∀ x : α, x ∈ L) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨a, b, p, hp⟩ := walk_of_isAdjList L hne hadj
  have hpath : p.IsPath := Walk.IsPath.mk' (hp ▸ hnodup)
  exact ⟨a, b, p, hpath.isHamiltonian_of_mem (fun w => hp ▸ hmem w)⟩

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma mem_support_append_or {G : SimpleGraph α} {a b c : α}
    (p : G.Walk a b) (q : G.Walk b c) {v : α} (hv : v ∈ (p.append q).support) :
    v ∈ p.support ∨ v ∈ q.support := by
  induction p with
  | nil => exact Or.inr hv
  | cons _ rest ih =>
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons] at hv ⊢
    rcases hv with rfl | hv'
    · exact Or.inl (Or.inl rfl)
    · rcases ih q hv' with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isAdjList_walk_support {G : SimpleGraph α} {a b : α} (p : G.Walk a b) :
    IsAdjList G p.support := by
  induction p with
  | nil => exact isAdjList_singleton G _
  | @cons u v w huv q ih =>
    simp only [Walk.support_cons]
    refine isAdjList_cons ih ?_
    intro hne
    have : q.support.head hne = v := Walk.head_support q
    rw [this]
    exact huv

/-! ### Section 3: Shortest-Path Metric Properties -/

omit [Fintype α] [Nontrivial α] in
private lemma dist_le_getVert_diff {G : SimpleGraph α} {u v : α} (p : G.Walk u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ k ih =>
    have hk : i + k < p.length := by omega
    have hadj : G.Adj (p.getVert (i + k)) (p.getVert (i + k + 1)) := p.adj_getVert_succ hk
    have h1 : G.dist (p.getVert i) (p.getVert (i + k)) ≤ k := by
      simpa using ih (by omega) (by omega)
    have hreach1 : G.Reachable (p.getVert i) (p.getVert (i + k)) :=
      (p.takeUntil _ (p.getVert_mem_support i)).reachable.symm.trans
        (p.takeUntil _ (p.getVert_mem_support (i + k))).reachable
    have htri := hreach1.dist_triangle_left (p.getVert (i + k + 1))
    have hstep : G.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) ≤ 1 :=
      dist_le hadj.toWalk
    have hidx : i + (k + 1) = i + k + 1 := by omega
    rw [hidx]
    omega

omit [Fintype α] [Nontrivial α] in
private lemma shortest_path_dist_eq {G : SimpleGraph α} (h : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hi : i ≤ p.length)
    (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = (if i ≤ j then j - i else i - j) := by
  split_ifs with hij
  · apply le_antisymm (dist_le_getVert_diff p hij hj)
    have h1 : G.dist u (p.getVert i) ≤ i := by
      simpa using dist_le_getVert_diff p (Nat.zero_le i) hi
    have h2 : G.dist (p.getVert j) v ≤ p.length - j := by
      have := dist_le_getVert_diff p hj le_rfl
      simpa [Walk.getVert_length] using this
    have ht1 := h.dist_triangle (u := u) (v := p.getVert i) (w := v)
    have ht2 := h.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := v)
    omega
  · rw [dist_comm]
    have hji : j ≤ i := by omega
    apply le_antisymm (dist_le_getVert_diff p hji hi)
    have h1 : G.dist u (p.getVert j) ≤ j := by
      simpa using dist_le_getVert_diff p (Nat.zero_le j) hj
    have h2 : G.dist (p.getVert i) v ≤ p.length - i := by
      have := dist_le_getVert_diff p hi le_rfl
      simpa [Walk.getVert_length] using this
    have ht1 := h.dist_triangle (u := u) (v := p.getVert j) (w := v)
    have ht2 := h.dist_triangle (u := p.getVert j) (v := p.getVert i) (w := v)
    omega

omit [Fintype α] [Nontrivial α] in
private lemma shortest_path_adj_iff {G : SimpleGraph α} (h : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hi : i ≤ p.length)
    (hj : j ≤ p.length) (hadj : G.Adj (p.getVert i) (p.getVert j)) :
    i + 1 = j ∨ j + 1 = i := by
  have hd : G.dist (p.getVert i) (p.getVert j) = 1 := by
    rw [dist, edist_eq_one_iff_adj.mpr hadj]; rfl
  have heq := shortest_path_dist_eq h p hp hi hj
  rw [hd] at heq
  split_ifs at heq <;> omega

omit [Nontrivial α] in
private lemma shortest_path_bipartite_bound {G : SimpleGraph α} (h : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) :
    p.length + 1 ≤ G.largestInducedBipartiteSubgraphSize := by
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  let S : Finset α := (Finset.range (p.length + 1)).image p.getVert
  have hcard : S.card = p.length + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb hab
      exact hpath.getVert_injOn (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hab
  let c : α → Bool := fun x =>
    if hx : ∃ i ≤ p.length, p.getVert i = x then (Classical.choose hx % 2 == 0) else false
  have hc_val : ∀ i (hi : i ≤ p.length), c (p.getVert i) = (i % 2 == 0) := by
    intro i hi
    have hex : ∃ k ≤ p.length, p.getVert k = p.getVert i := ⟨i, hi, rfl⟩
    simp only [c, dif_pos hex]
    have hk := Classical.choose_spec hex
    have heq : Classical.choose hex = i := hpath.getVert_injOn hk.1 hi hk.2
    rw [heq]
  have hle := card_le_largestInducedBipartite G S c (by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hi' : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hc_val i hi', hc_val j hj']
    have hdiff := shortest_path_adj_iff h p hp hi' hj' hxy
    rcases hdiff with h1 | h2 <;> simp <;> omega)
  omega

/-! ### Section 4: Diameter, Eccentricity, and Average Eccentricity -/

omit [DecidableEq α] [Nontrivial α] in
private lemma eccent_toNat_le_diam {G : SimpleGraph α} (h : G.Connected) (v : α) :
    (G.eccent v).toNat ≤ G.diam := by
  have : Nonempty α := h.nonempty
  have hne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp h
  exact ENat.toNat_le_toNat eccent_le_ediam hne

omit [DecidableEq α] [Nontrivial α] in
private lemma averageEccentricity_le_diam {G : SimpleGraph α} (h : G.Connected) :
    averageEccentricity G ≤ (G.diam : ℝ) := by
  unfold averageEccentricity
  have : Nonempty α := h.nonempty
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard]
  have hsum : (∑ v : α, (G.eccent v).toNat) ≤ Fintype.card α * G.diam := by
    calc ∑ v : α, (G.eccent v).toNat
        ≤ ∑ _v : α, G.diam := Finset.sum_le_sum fun v _ => eccent_toNat_le_diam h v
      _ = Fintype.card α * G.diam := by simp
  have hsumR : ((∑ v : α, (G.eccent v).toNat : ℕ) : ℝ) ≤ ((Fintype.card α * G.diam : ℕ) : ℝ) := by
    exact_mod_cast hsum
  rw [Nat.cast_mul] at hsumR
  linarith

omit [DecidableEq α] [Nontrivial α] in
private lemma forall_eccent_eq_diam_of_avg_eq {G : SimpleGraph α} (h : G.Connected)
    (havg : (G.diam : ℝ) ≤ averageEccentricity G) :
    ∀ v : α, (G.eccent v).toNat = G.diam := by
  unfold averageEccentricity at havg
  have : Nonempty α := h.nonempty
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hcard] at havg
  have hsum_ge : Fintype.card α * G.diam ≤ ∑ v : α, (G.eccent v).toNat := by
    have hR : ((Fintype.card α * G.diam : ℕ) : ℝ) ≤ ((∑ v : α, (G.eccent v).toNat : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      linarith
    exact_mod_cast hR
  have hsum_le : ∑ v : α, (G.eccent v).toNat ≤ ∑ _v : α, G.diam :=
    Finset.sum_le_sum fun v _ => eccent_toNat_le_diam h v
  have hsum_eq : ∑ v : α, (G.eccent v).toNat = ∑ _v : α, G.diam := by
    have : ∑ _v : α, G.diam = Fintype.card α * G.diam := by simp
    omega
  intro v
  by_contra hne
  have hlt : (G.eccent v).toNat < G.diam := lt_of_le_of_ne (eccent_toNat_le_diam h v) hne
  have hstrict : ∑ w ∈ (Finset.univ : Finset α), (G.eccent w).toNat <
      ∑ _w ∈ (Finset.univ : Finset α), G.diam :=
    Finset.sum_lt_sum (fun w _ => eccent_toNat_le_diam h w) ⟨v, Finset.mem_univ v, hlt⟩
  omega

omit [DecidableEq α] [Nontrivial α] in
private lemma exists_dist_eq_eccent_toNat {G : SimpleGraph α} (u : α) :
    ∃ w : α, G.dist u w = (G.eccent u).toNat := by
  obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite u
  exact ⟨w, by rw [dist, hw]⟩

omit [DecidableEq α] [Nontrivial α] in
private lemma dist_le_eccent_toNat {G : SimpleGraph α} (h : G.Connected) (u v : α) :
    G.dist u v ≤ (G.eccent u).toNat := by
  have : Nonempty α := h.nonempty
  have hne : G.eccent u ≠ ⊤ := by
    have hdiam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp h
    exact ne_top_of_le_ne_top hdiam eccent_le_ediam
  exact ENat.toNat_le_toNat edist_le_eccent hne

/-! ### Section 5: Case 1 — `b(G) = D + 1` Implies Hamiltonian Path -/

private lemma hamiltonian_of_b_eq_diam_add_one {G : SimpleGraph α} (h : G.Connected)
    (hb : G.largestInducedBipartiteSubgraphSize ≤ G.diam + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hp_len : p.length = G.diam := hp.trans huv
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  have hD_pos : 1 ≤ G.diam := Nat.pos_of_ne_zero (G.connected_iff_diam_ne_zero.mp h)
  let Vp : Finset α := (Finset.range (G.diam + 1)).image p.getVert
  have hVp_card : Vp.card = G.diam + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb' hab
      have ha' : a ≤ p.length := by have := Finset.mem_range.mp ha; omega
      have hb'' : b ≤ p.length := by have := Finset.mem_range.mp hb'; omega
      exact hpath.getVert_injOn ha' hb'' hab
  -- Helper: canonical parity coloring on Vp
  let colP : α → Bool := fun x =>
    if hx : ∃ i ≤ G.diam, p.getVert i = x then (Classical.choose hx % 2 == 0) else false
  have hcolP_val : ∀ i (hi : i ≤ G.diam), colP (p.getVert i) = (i % 2 == 0) := by
    intro i hi
    have hex : ∃ k ≤ G.diam, p.getVert k = p.getVert i := ⟨i, hi, rfl⟩
    simp only [colP, dif_pos hex]
    have hk := Classical.choose_spec hex
    have h1 : Classical.choose hex ≤ p.length := by have := hk.1; omega
    have h2 : i ≤ p.length := by omega
    have heq : Classical.choose hex = i := hpath.getVert_injOn h1 h2 hk.2
    rw [heq]
  have hcolP_valid : ∀ x ∈ Vp, ∀ y ∈ Vp, G.Adj x y → colP x ≠ colP y := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hi' : i ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hcolP_val i hi', hcolP_val j hj']
    have hdiff := shortest_path_adj_iff h p hp (by omega) (by omega) hxy
    rcases hdiff with h1 | h2 <;> simp <;> omega
  -- Every vertex x ∉ Vp must have both an even-index and an odd-index neighbor on P
  have hexists_both : ∀ x, x ∉ Vp →
      (∃ i ≤ G.diam, i % 2 = 0 ∧ G.Adj x (p.getVert i)) ∧
      (∃ j ≤ G.diam, j % 2 = 1 ∧ G.Adj x (p.getVert j)) := by
    intro x hx
    constructor
    · by_contra hno
      push Not at hno
      let c : α → Bool := fun z => if z = x then true else colP z
      have hle := card_le_largestInducedBipartite G (insert x Vp) c (by
        intro a ha b hb' hab
        rcases Finset.mem_insert.mp ha with hax | ha' <;>
        rcases Finset.mem_insert.mp hb' with hbx | hb''
        · exact absurd (hax.trans hbx.symm) hab.ne
        · subst a
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb''
          have hi' : i ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hne : p.getVert i ≠ x := fun heq => hx (heq ▸ Finset.mem_image_of_mem _ hi)
          simp only [c, ite_true, if_neg hne, hcolP_val i hi']
          have hmod : i % 2 ≠ 0 := fun hm => hno i hi' hm hab
          simp [hmod]
        · subst b
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha'
          have hi' : i ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hne : p.getVert i ≠ x := fun heq => hx (heq ▸ Finset.mem_image_of_mem _ hi)
          simp only [c, ite_true, if_neg hne, hcolP_val i hi']
          have hmod : i % 2 ≠ 0 := fun hm => hno i hi' hm hab.symm
          simp [hmod]
        · have hax : a ≠ x := fun heq => hx (heq ▸ ha')
          have hbx : b ≠ x := fun heq => hx (heq ▸ hb'')
          simp only [c, if_neg hax, if_neg hbx]
          exact hcolP_valid a ha' b hb'' hab)
      rw [Finset.card_insert_of_notMem hx, hVp_card] at hle
      omega
    · by_contra hno
      push Not at hno
      let c : α → Bool := fun z => if z = x then false else colP z
      have hle := card_le_largestInducedBipartite G (insert x Vp) c (by
        intro a ha b hb' hab
        rcases Finset.mem_insert.mp ha with hax | ha' <;>
        rcases Finset.mem_insert.mp hb' with hbx | hb''
        · exact absurd (hax.trans hbx.symm) hab.ne
        · subst a
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb''
          have hi' : i ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hne : p.getVert i ≠ x := fun heq => hx (heq ▸ Finset.mem_image_of_mem _ hi)
          simp only [c, ite_true, if_neg hne, hcolP_val i hi']
          have hmod : i % 2 = 0 := by
            have h1 : i % 2 ≠ 1 := fun hm => hno i hi' hm hab
            omega
          simp [hmod]
        · subst b
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha'
          have hi' : i ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hne : p.getVert i ≠ x := fun heq => hx (heq ▸ Finset.mem_image_of_mem _ hi)
          simp only [c, ite_true, if_neg hne, hcolP_val i hi']
          have hmod : i % 2 = 0 := by
            have h1 : i % 2 ≠ 1 := fun hm => hno i hi' hm hab.symm
            omega
          simp [hmod]
        · have hax : a ≠ x := fun heq => hx (heq ▸ ha')
          have hbx : b ≠ x := fun heq => hx (heq ▸ hb'')
          simp only [c, if_neg hax, if_neg hbx]
          exact hcolP_valid a ha' b hb'' hab)
      rw [Finset.card_insert_of_notMem hx, hVp_card] at hle
      omega
  -- For any x ∉ Vp, the indices of neighbors of x on P lie in an interval of width ≤ 2
  have hnbr_span : ∀ x, ∀ i ≤ G.diam, ∀ j ≤ G.diam,
      G.Adj x (p.getVert i) → G.Adj x (p.getVert j) → (if i ≤ j then j - i else i - j) ≤ 2 := by
    intro x i hi j hj hxi hxj
    have hd : G.dist (p.getVert i) (p.getVert j) ≤ 2 := by
      have ht := h.dist_triangle (u := p.getVert i) (v := x) (w := p.getVert j)
      have h1 : G.dist (p.getVert i) x ≤ 1 := dist_le hxi.symm.toWalk
      have h2 : G.dist x (p.getVert j) ≤ 1 := dist_le hxj.toWalk
      omega
    rw [shortest_path_dist_eq h p hp (by omega) (by omega)] at hd
    exact hd
  -- For every x ∉ Vp, there exists i < G.diam such that x is adj to v_i and v_{i+1},
  -- and every neighbor of x on P has index in {i, i+1, i+2}
  have hfiber_exists : ∀ x, x ∉ Vp →
      ∃ i < G.diam, G.Adj x (p.getVert i) ∧ G.Adj x (p.getVert (i + 1)) ∧
        ∀ k ≤ G.diam, G.Adj x (p.getVert k) → k = i ∨ k = i + 1 ∨ k = i + 2 := by
    intro x hx
    obtain ⟨⟨ie, hie, hmod_e, hadj_e⟩, ⟨io, hio, hmod_o, hadj_o⟩⟩ := hexists_both x hx
    let Sx : Finset ℕ := (Finset.range (G.diam + 1)).filter (fun k => G.Adj x (p.getVert k))
    have hSx_ne : Sx.Nonempty := ⟨ie, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadj_e⟩⟩
    let i := Sx.min' hSx_ne
    have hi_mem : i ∈ Sx := Finset.min'_mem Sx hSx_ne
    have hi_le : i ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
    have hi_adj : G.Adj x (p.getVert i) := (Finset.mem_filter.mp hi_mem).2
    have hi_min : ∀ k ≤ G.diam, G.Adj x (p.getVert k) → i ≤ k := by
      intro k hk hxk
      exact Finset.min'_le Sx k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hxk⟩)
    have hk_bound : ∀ k ≤ G.diam, G.Adj x (p.getVert k) → k = i ∨ k = i + 1 ∨ k = i + 2 := by
      intro k hk hxk
      have hle := hi_min k hk hxk
      have hsp := hnbr_span x i hi_le k hk hi_adj hxk
      simp only [if_pos hle] at hsp
      omega
    -- Must have a neighbor of opposite parity to i; among {i, i+1, i+2} only i+1 has opposite parity!
    have hnext : i + 1 ≤ G.diam ∧ G.Adj x (p.getVert (i + 1)) := by
      by_cases hpar : i % 2 = 0
      · have hko := hk_bound io hio hadj_o
        have hio_eq : io = i + 1 := by omega
        exact ⟨by omega, hio_eq ▸ hadj_o⟩
      · have hke := hk_bound ie hie hadj_e
        have hie_eq : ie = i + 1 := by omega
        exact ⟨by omega, hie_eq ▸ hadj_e⟩
    exact ⟨i, by omega, hi_adj, hnext.2, hk_bound⟩
  -- Assign each x ∉ Vp a canonical index idx(x) < G.diam
  let idx : α → ℕ := fun x =>
    if hx : x ∉ Vp then Classical.choose (hfiber_exists x hx) else G.diam
  have hidx_spec : ∀ x (hx : x ∉ Vp),
      idx x < G.diam ∧ G.Adj x (p.getVert (idx x)) ∧ G.Adj x (p.getVert (idx x + 1)) ∧
        ∀ k ≤ G.diam, G.Adj x (p.getVert k) → k = idx x ∨ k = idx x + 1 ∨ k = idx x + 2 := by
    intro x hx
    simp only [idx, dif_pos hx]
    exact Classical.choose_spec (hfiber_exists x hx)
  -- Each fiber C_i = {x ∉ Vp | idx x = i} is a clique!
  have hclique : ∀ i < G.diam, ∀ x ∈ Finset.univ.filter (fun z => z ∉ Vp ∧ idx z = i),
      ∀ y ∈ Finset.univ.filter (fun z => z ∉ Vp ∧ idx z = i), x ≠ y → G.Adj x y := by
    intro i hi x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    by_contra hnadj
    let S : Finset α := insert x (insert y (Vp.erase (p.getVert (i + 1))))
    have hvi1_mem : p.getVert (i + 1) ∈ Vp :=
      Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hy_not : y ∉ Vp.erase (p.getVert (i + 1)) := fun hmem =>
      hy'.1 (Finset.mem_of_mem_erase hmem)
    have hx_not : x ∉ insert y (Vp.erase (p.getVert (i + 1))) := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact hxy rfl
      · exact hx'.1 (Finset.mem_of_mem_erase hmem')
    have hScard : S.card = G.diam + 2 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
        Finset.card_erase_of_mem hvi1_mem, hVp_card]
      omega
    let c : α → Bool := fun z =>
      if z = x ∨ z = y then ((i + 1) % 2 == 0) else colP z
    have hle := card_le_largestInducedBipartite G S c (by
      intro a ha b hb' hab
      have ha_cases : a = x ∨ a = y ∨ a ∈ Vp.erase (p.getVert (i + 1)) := by
        simpa [S] using ha
      have hb_cases : b = x ∨ b = y ∨ b ∈ Vp.erase (p.getVert (i + 1)) := by
        simpa [S] using hb'
      rcases ha_cases with hax | hay | haP <;> rcases hb_cases with hbx | hby | hbP
      · exact absurd (hax.trans hbx.symm) hab.ne
      · subst a; subst b; exact absurd hab hnadj
      · subst a
        have hbx : b ≠ x := fun heq => hx'.1 (heq ▸ Finset.mem_of_mem_erase hbP)
        have hby : b ≠ y := fun heq => hy'.1 (heq ▸ Finset.mem_of_mem_erase hbP)
        have hbn : b ≠ p.getVert (i + 1) := (Finset.mem_erase.mp hbP).1
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hbP)
        have hk' : k ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hk_cases := (hidx_spec x hx'.1).2.2.2 k hk' hab
        rw [hx'.2] at hk_cases
        have hkne : k ≠ i + 1 := fun heq => hbn (congrArg p.getVert heq)
        have hnot : ¬ (p.getVert k = x ∨ p.getVert k = y) := fun h => h.elim hbx hby
        simp only [c, true_or, ite_true, if_neg hnot, hcolP_val k hk']
        rcases hk_cases with rfl | rfl | rfl
        · simp; omega
        · exact absurd rfl hkne
        · simp; omega
      · subst a; subst b; exact absurd hab.symm hnadj
      · exact absurd (hay.trans hby.symm) hab.ne
      · subst a
        have hbx : b ≠ x := fun heq => hx'.1 (heq ▸ Finset.mem_of_mem_erase hbP)
        have hby : b ≠ y := fun heq => hy'.1 (heq ▸ Finset.mem_of_mem_erase hbP)
        have hbn : b ≠ p.getVert (i + 1) := (Finset.mem_erase.mp hbP).1
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hbP)
        have hk' : k ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hk_cases := (hidx_spec y hy'.1).2.2.2 k hk' hab
        rw [hy'.2] at hk_cases
        have hkne : k ≠ i + 1 := fun heq => hbn (congrArg p.getVert heq)
        have hnot : ¬ (p.getVert k = x ∨ p.getVert k = y) := fun h => h.elim hbx hby
        simp only [c, or_true, ite_true, if_neg hnot, hcolP_val k hk']
        rcases hk_cases with rfl | rfl | rfl
        · simp; omega
        · exact absurd rfl hkne
        · simp; omega
      · subst b
        have hax : a ≠ x := fun heq => hx'.1 (heq ▸ Finset.mem_of_mem_erase haP)
        have hay : a ≠ y := fun heq => hy'.1 (heq ▸ Finset.mem_of_mem_erase haP)
        have han : a ≠ p.getVert (i + 1) := (Finset.mem_erase.mp haP).1
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase haP)
        have hk' : k ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hk_cases := (hidx_spec x hx'.1).2.2.2 k hk' hab.symm
        rw [hx'.2] at hk_cases
        have hkne : k ≠ i + 1 := fun heq => han (congrArg p.getVert heq)
        have hnot : ¬ (p.getVert k = x ∨ p.getVert k = y) := fun h => h.elim hax hay
        simp only [c, true_or, ite_true, if_neg hnot, hcolP_val k hk']
        rcases hk_cases with rfl | rfl | rfl
        · simp; omega
        · exact absurd rfl hkne
        · simp; omega
      · subst b
        have hax : a ≠ x := fun heq => hx'.1 (heq ▸ Finset.mem_of_mem_erase haP)
        have hay : a ≠ y := fun heq => hy'.1 (heq ▸ Finset.mem_of_mem_erase haP)
        have han : a ≠ p.getVert (i + 1) := (Finset.mem_erase.mp haP).1
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase haP)
        have hk' : k ≤ G.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hk_cases := (hidx_spec y hy'.1).2.2.2 k hk' hab.symm
        rw [hy'.2] at hk_cases
        have hkne : k ≠ i + 1 := fun heq => han (congrArg p.getVert heq)
        have hnot : ¬ (p.getVert k = x ∨ p.getVert k = y) := fun h => h.elim hax hay
        simp only [c, or_true, ite_true, if_neg hnot, hcolP_val k hk']
        rcases hk_cases with rfl | rfl | rfl
        · simp; omega
        · exact absurd rfl hkne
        · simp; omega
      · have hax : a ≠ x := fun heq => hx'.1 (heq ▸ Finset.mem_of_mem_erase haP)
        have hay : a ≠ y := fun heq => hy'.1 (heq ▸ Finset.mem_of_mem_erase haP)
        have hbx : b ≠ x := fun heq => hx'.1 (heq ▸ Finset.mem_of_mem_erase hbP)
        have hby : b ≠ y := fun heq => hy'.1 (heq ▸ Finset.mem_of_mem_erase hbP)
        have hnotA : ¬ (a = x ∨ a = y) := fun h => h.elim hax hay
        have hnotB : ¬ (b = x ∨ b = y) := fun h => h.elim hbx hby
        simp only [c, if_neg hnotA, if_neg hnotB]
        exact hcolP_valid a (Finset.mem_of_mem_erase haP) b (Finset.mem_of_mem_erase hbP) hab)
    omega
  -- Build the Hamiltonian path by induction over k = 0..G.diam:
  -- prefix_k covers {p.getVert j | j ≤ k} ∪ {x ∉ Vp | idx x < k}, ending at p.getVert k
  have hbuild : ∀ k ≤ G.diam, ∃ L : List α,
      L ≠ [] ∧ L.Nodup ∧ IsAdjList G L ∧
      (∀ hne, L.getLast hne = p.getVert k) ∧
      (∀ z, z ∈ L ↔ (∃ j ≤ k, p.getVert j = z) ∨ (z ∉ Vp ∧ idx z < k)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[p.getVert 0], by simp, by simp, isAdjList_singleton G _, by simp, ?_⟩
      intro z
      simp only [List.mem_singleton, Nat.le_zero, exists_eq_left, Nat.not_lt_zero, and_false,
        or_false, eq_comm]
    | succ m ih =>
      obtain ⟨L, hL_ne, hL_nodup, hL_adj, hL_last, hL_mem⟩ := ih (by omega)
      let Cm : Finset α := Finset.univ.filter (fun z => z ∉ Vp ∧ idx z = m)
      let CL : List α := Cm.toList
      have hCL_nodup : CL.Nodup := Finset.nodup_toList Cm
      have hCL_mem : ∀ z, z ∈ CL ↔ z ∉ Vp ∧ idx z = m := by
        intro z; simp [CL, Cm]
      have hCL_adj : IsAdjList G CL := by
        intro t ht
        have h1 : CL[t] ∈ Cm := (Finset.mem_toList).mp (List.getElem_mem _)
        have h2 : CL[t + 1] ∈ Cm := (Finset.mem_toList).mp (List.getElem_mem _)
        have hne : CL[t] ≠ CL[t + 1] := by
          intro heq
          have hfin := (List.nodup_iff_injective_getElem.mp hCL_nodup)
            (a₁ := ⟨t, by omega⟩) (a₂ := ⟨t + 1, ht⟩) heq
          have := Fin.mk.inj hfin
          omega
        exact hclique m (by omega) _ h1 _ h2 hne
      -- Append CL and [p.getVert (m + 1)] to L
      let seg : List α := CL ++ [p.getVert (m + 1)]
      have hseg_ne : seg ≠ [] := by simp [seg]
      have hseg_adj : IsAdjList G seg := by
        refine isAdjList_append hCL_adj (isAdjList_singleton G _) ?_
        intro hne1 _
        have hmem_last : CL.getLast hne1 ∈ CL := List.getLast_mem hne1
        have hspec := (hCL_mem _).mp hmem_last
        have hsp := hidx_spec _ hspec.1
        rw [hspec.2] at hsp
        simpa using hsp.2.2.1
      have hL_seg_adj : IsAdjList G (L ++ seg) := by
        refine isAdjList_append hL_adj hseg_adj ?_
        intro hne1 hne2
        rw [hL_last hne1]
        cases hCL_eq : CL with
        | nil =>
          have hhead : seg.head hne2 = p.getVert (m + 1) := by simp [seg, hCL_eq]
          rw [hhead]
          exact p.adj_getVert_succ (by omega)
        | cons c cs =>
          have hhead : seg.head hne2 = c := by simp [seg, hCL_eq]
          rw [hhead]
          have hc_mem : c ∈ CL := by rw [hCL_eq]; simp
          have hspec := (hCL_mem c).mp hc_mem
          have hsp := hidx_spec c hspec.1
          rw [hspec.2] at hsp
          exact hsp.2.1.symm
      have hseg_nodup : seg.Nodup := by
        rw [List.nodup_append]
        refine ⟨hCL_nodup, by simp, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb
        subst hb; subst heq
        exact ((hCL_mem _).mp ha).1 (Finset.mem_image.mpr ⟨m + 1, Finset.mem_range.mpr (by omega), rfl⟩)
      have hdisj : ∀ a ∈ L, ∀ b ∈ seg, a ≠ b := by
        intro a ha b hb heq
        subst heq
        have ha' := (hL_mem a).mp ha
        simp only [seg, List.mem_append, List.mem_singleton] at hb
        rcases hb with hbCL | rfl
        · have hb' := (hCL_mem a).mp hbCL
          rcases ha' with ⟨j, hj, rfl⟩ | ⟨_, hlt⟩
          · exact hb'.1 (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
          · omega
        · rcases ha' with ⟨j, hj, hjeq⟩ | ⟨hnot, _⟩
          · have hj_le : j ≤ p.length := by omega
            have hm_le : m + 1 ≤ p.length := by omega
            have := hpath.getVert_injOn hj_le hm_le hjeq
            omega
          · exact hnot (Finset.mem_image.mpr ⟨m + 1, Finset.mem_range.mpr (by omega), rfl⟩)
      refine ⟨L ++ seg, by simp [seg], List.nodup_append.mpr ⟨hL_nodup, hseg_nodup, hdisj⟩,
        hL_seg_adj, ?_, ?_⟩
      · intro hne
        simp [seg]
      · intro z
        simp only [List.mem_append, seg, List.mem_singleton, hL_mem, hCL_mem]
        constructor
        · rintro ((⟨j, hj, rfl⟩ | ⟨hnot, hlt⟩) | (⟨hnot, heq⟩ | rfl))
          · exact Or.inl ⟨j, by omega, rfl⟩
          · exact Or.inr ⟨hnot, by omega⟩
          · exact Or.inr ⟨hnot, by omega⟩
          · exact Or.inl ⟨m + 1, le_rfl, rfl⟩
        · rintro (⟨j, hj, rfl⟩ | ⟨hnot, hlt⟩)
          · by_cases hjm : j ≤ m
            · exact Or.inl (Or.inl ⟨j, hjm, rfl⟩)
            · have : j = m + 1 := by omega
              subst this; exact Or.inr (Or.inr rfl)
          · by_cases hltm : idx z < m
            · exact Or.inl (Or.inr ⟨hnot, hltm⟩)
            · exact Or.inr (Or.inl ⟨hnot, by omega⟩)
  obtain ⟨L, hne, hnodup, hadj, _, hmem⟩ := hbuild G.diam le_rfl
  refine hamiltonian_of_adjList L hne hnodup hadj ?_
  intro z
  rw [hmem z]
  by_cases hz : z ∈ Vp
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact Or.inl ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), rfl⟩
  · exact Or.inr ⟨hz, (hidx_spec z hz).1⟩

/-! ### Section 6: Case 2A (`D = 1`) and Case 2B (`D = 2`, Self-Centered, `b ≤ 4`) -/

private lemma hamiltonian_of_diam_eq_one {G : SimpleGraph α} (hD : G.diam = 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have htop : G = ⊤ := diam_eq_one.mp hD
  subst htop
  let L : List α := (Finset.univ : Finset α).toList
  have hne : L ≠ [] := by
    intro hemp
    have : (Finset.univ : Finset α) = ∅ := by simpa [L] using hemp
    exact Finset.univ_nonempty.ne_empty this
  have hnodup : L.Nodup := Finset.nodup_toList _
  have hadj : IsAdjList (⊤ : SimpleGraph α) L := by
    intro i hi
    simp only [top_adj]
    intro heq
    have hfin := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) heq
    have := Fin.mk.inj hfin
    omega
  exact hamiltonian_of_adjList L hne hnodup hadj (fun x => by simp [L])

private lemma no_indep4_of_b_le_four {G : SimpleGraph α} (h : G.Connected)
    (hb : G.largestInducedBipartiteSubgraphSize ≤ 4)
    (I : Finset α) (hIcard : I.card = 4)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) : False := by
  have hnot_univ : I ≠ Finset.univ := by
    intro heq
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    obtain ⟨w⟩ := h.preconnected a b
    cases w with
    | nil => exact hab rfl
    | @cons _ v _ hav _ =>
      exact hI a (heq ▸ Finset.mem_univ a) v (heq ▸ Finset.mem_univ v) hav
  obtain ⟨w, hw⟩ : ∃ w : α, w ∉ I := by
    by_contra hall
    push Not at hall
    exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
  let c : α → Bool := fun z => if z = w then true else false
  have hle := card_le_largestInducedBipartite G (insert w I) c (by
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with huw | hu' <;>
    rcases Finset.mem_insert.mp hv with hvw | hv'
    · exact absurd (huw.trans hvw.symm) huv.ne
    · subst u
      have hvw : v ≠ w := fun heq => hw (heq ▸ hv')
      simp [c, hvw]
    · subst v
      have huw : u ≠ w := fun heq => hw (heq ▸ hu')
      simp [c, huw]
    · exact absurd huv (hI u hu' v hv'))
  rw [Finset.card_insert_of_notMem hw, hIcard] at hle
  omega

omit [DecidableEq α] in
private lemma exists_walk_avoiding_of_eccent_eq_two {G : SimpleGraph α} (h : G.Connected)
    (hecc : ∀ v : α, (G.eccent v).toNat = 2) (v x y : α) (hx : x ≠ v) (hy : y ≠ v) :
    ∃ q : G.Walk x y, v ∉ q.support := by
  classical
  -- Let A be the set of vertices reachable from x without visiting v
  let A : Set α := { z : α | z ≠ v ∧ ∃ q : G.Walk x z, v ∉ q.support }
  by_contra hno
  have hy_notA : y ∉ A := fun ⟨_, q, hq⟩ => hno ⟨q, hq⟩
  have hx_A : x ∈ A := ⟨hx, Walk.nil, by simp [hx.symm]⟩
  -- Every vertex a ∈ A and b ∉ A (b ≠ v) must have G.dist a b ≤ 2, and every walk from a to b
  -- must visit v, forcing G.Adj v a and G.Adj v b!
  have hno_edge : ∀ a ∈ A, ∀ b, b ≠ v → b ∉ A → ¬ G.Adj a b := by
    intro a ⟨_, q, hq⟩ b hbv hbA hab
    apply hbA
    refine ⟨hbv, q.concat hab, ?_⟩
    rw [Walk.support_concat]
    simp [hq, hbv.symm]
  have hv_adj_all : ∀ u, u ≠ v → G.Adj v u := by
    intro u huv
    by_cases huA : u ∈ A
    · -- Compare u ∈ A with y ∉ A: shortest walk from u to y has length ≤ 2 and must visit v!
      have hd : G.dist u y ≤ 2 := by
        have := dist_le_eccent_toNat h u y
        rw [hecc u] at this; exact this
      obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist u y
      have hv_in : v ∈ w.support := by
        by_contra hnv
        have ⟨_, qx, hqx⟩ := huA
        apply hy_notA
        refine ⟨hy, qx.append w, ?_⟩
        intro hmem
        rcases mem_support_append_or qx w hmem with h1 | h2
        · exact hqx h1
        · exact hnv h2
      have hlen_u : 1 ≤ G.dist u v := h.pos_dist_of_ne huv
      have hlen_y : 1 ≤ G.dist v y := h.pos_dist_of_ne hy.symm
      have hsplit : G.dist u v + G.dist v y ≤ w.length := by
        have h1 : G.dist u v ≤ (w.takeUntil v hv_in).length := dist_le _
        have h2 : G.dist v y ≤ (w.dropUntil v hv_in).length := dist_le _
        have hsum : (w.takeUntil v hv_in).length + (w.dropUntil v hv_in).length = w.length := by
          rw [← Walk.length_append, Walk.take_spec]
        omega
      have hduv : G.dist u v = 1 := by omega
      have hreach : G.Reachable u v := h.preconnected u v
      have hed : G.edist u v = 1 := by
        rw [← hreach.coe_dist_eq_edist, hduv]; rfl
      exact (edist_eq_one_iff_adj.mp hed).symm
    · -- Compare x ∈ A with u ∉ A
      have hd : G.dist x u ≤ 2 := by
        have := dist_le_eccent_toNat h x u
        rw [hecc x] at this; exact this
      obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist x u
      have hv_in : v ∈ w.support := by
        by_contra hnv
        exact huA ⟨huv, w, hnv⟩
      have hlen_x : 1 ≤ G.dist x v := h.pos_dist_of_ne hx
      have hlen_u : 1 ≤ G.dist v u := h.pos_dist_of_ne huv.symm
      have hsplit : G.dist x v + G.dist v u ≤ w.length := by
        have h1 : G.dist x v ≤ (w.takeUntil v hv_in).length := dist_le _
        have h2 : G.dist v u ≤ (w.dropUntil v hv_in).length := dist_le _
        have hsum : (w.takeUntil v hv_in).length + (w.dropUntil v hv_in).length = w.length := by
          rw [← Walk.length_append, Walk.take_spec]
        omega
      have hdvu : G.dist v u = 1 := by omega
      have hreach : G.Reachable v u := h.preconnected v u
      have hed : G.edist v u = 1 := by
        rw [← hreach.coe_dist_eq_edist, hdvu]; rfl
      exact edist_eq_one_iff_adj.mp hed
  have hecc1 : G.eccent v = 1 := (eccent_eq_one_iff v).mpr (fun u huv => hv_adj_all u huv.symm)
  have h1 : (G.eccent v).toNat = 1 := by rw [hecc1]; rfl
  have h2 := hecc v
  omega

-- Helper: given a walk starting outside a set S and ending inside S, extract the first entry into S
omit [Fintype α] [Nontrivial α] in
private lemma walk_first_hit {G : SimpleGraph α} (S : Finset α) {y z : α}
    (hy : y ∉ S) (hz : z ∈ S) (w : G.Walk y z) :
    ∃ (u : α) (s : α) (q : G.Walk y u),
      u ∉ S ∧ s ∈ S ∧ G.Adj u s ∧ (∀ x ∈ q.support, x ∉ S) ∧ s ∈ w.support := by
  induction w with
  | nil => exact absurd hz hy
  | @cons a b c hab rest ih =>
    by_cases hb : b ∈ S
    · exact ⟨a, b, Walk.nil, hy, hb, hab, by simp [hy], by simp⟩
    · obtain ⟨u, s, q, hu, hs, hus, hq, hsw⟩ := ih hb hz
      refine ⟨u, s, Walk.cons hab q, hu, hs, hus, ?_, by simp [hsw]⟩
      intro x hx
      simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hy
      · exact hq x hx'

-- Helper: list slicing lemmas for longest-path splicing
omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma getLast_take_succ {L : List α} {k : ℕ} (hk : k < L.length) :
    (L.take (k + 1)).getLast
      (by intro h; have hlen := congrArg List.length h; rw [List.length_take, List.length_nil] at hlen; omega) = L[k] := by
  rw [List.getLast_eq_getElem]
  simp only [List.getElem_take]
  congr 1
  rw [List.length_take]
  omega

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma head_drop_eq {L : List α} {k : ℕ} (hk : k < L.length) :
    (L.drop k).head (by simp; omega) = L[k] := by
  rw [List.head_eq_getElem_zero]
  simp

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma head_take_eq {L : List α} {k : ℕ} (hk : 0 < k) (hL : 0 < L.length) :
    (L.take k).head
      (by intro h; have hlen := congrArg List.length h; rw [List.length_take, List.length_nil] at hlen; omega) = L[0] := by
  rw [List.head_eq_getElem_zero]
  simp

private lemma hamiltonian_of_diam_eq_two_self_centered {G : SimpleGraph α} (h : G.Connected)
    (hecc : ∀ v : α, (G.eccent v).toNat = 2)
    (hb : G.largestInducedBipartiteSubgraphSize ≤ 4) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  -- Find a maximum-length simple path list L
  let Pset : Set ℕ := { k | ∃ L : List α, L ≠ [] ∧ L.Nodup ∧ IsAdjList G L ∧ L.length = k }
  have hPne : Pset.Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty α)
    exact ⟨1, [v], by simp, by simp, isAdjList_singleton G v, rfl⟩
  have hPbdd : BddAbove Pset := by
    refine ⟨Fintype.card α, ?_⟩
    rintro k ⟨L, _, hnodup, _, rfl⟩
    have := hnodup.length_le_card
    exact this
  let kmax := sSup Pset
  have hkmax_mem : kmax ∈ Pset := Nat.sSup_mem hPne hPbdd
  obtain ⟨L, hL_ne, hL_nodup, hL_adj, hL_len⟩ := hkmax_mem
  have hmax : ∀ L' : List α, L' ≠ [] → L'.Nodup → IsAdjList G L' → L'.length ≤ L.length := by
    intro L' h1 h2 h3
    rw [hL_len]
    exact le_csSup hPbdd ⟨L', h1, h2, h3, rfl⟩
  -- Since G is nontrivial and connected, there is an edge, so L.length ≥ 2
  have hL_ge2 : 2 ≤ L.length := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne α
    obtain ⟨w⟩ := h.preconnected u v
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ x _ hux _ =>
      have h2 := hmax [u, x] (by simp) (by simp [hux.ne]) (by
        intro i hi
        have : i = 0 := by simp at hi; omega
        subst this; exact hux)
      simpa using h2
  -- If every vertex is in L, L is a Hamiltonian path!
  by_cases hall : ∀ z : α, z ∈ L
  · exact hamiltonian_of_adjList L hL_ne hL_nodup hL_adj hall
  push Not at hall
  exfalso
  obtain ⟨y, hy_notL⟩ := hall
  let SL : Finset α := L.toFinset
  have hy_notSL : y ∉ SL := by simpa [SL] using hy_notL
  -- First, pick some z0 ∈ L and find a first hit s1 ∈ SL from y
  have hz0_mem : L[0] ∈ SL := by simp [SL]
  obtain ⟨w0⟩ := h.preconnected y L[0]
  obtain ⟨u1, s1, q1, hu1_not, hs1_mem, hu1s1, hq1_disj, _⟩ := walk_first_hit SL hy_notSL hz0_mem w0
  -- Now pick another vertex z1 ∈ SL with z1 ≠ s1 (exists since L.length ≥ 2 and L.Nodup)
  have hSL_card : 2 ≤ SL.card := by
    rw [List.toFinset_card_of_nodup hL_nodup]
    exact hL_ge2
  obtain ⟨z1, hz1_mem, hz1_ne⟩ : ∃ z1 ∈ SL, z1 ≠ s1 := by
    have hcard_er : 1 ≤ (SL.erase s1).card := by
      rw [Finset.card_erase_of_mem hs1_mem]; omega
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (SL.erase s1).card)
    exact ⟨z1, Finset.mem_of_mem_erase hz1, (Finset.mem_erase.mp hz1).1⟩
  -- Since G has no cut vertex (eccent = 2), there is a walk from y to z1 avoiding s1!
  have hy_ne_s1 : y ≠ s1 := fun heq => hy_notSL (heq ▸ hs1_mem)
  obtain ⟨w1, hw1_avoid⟩ := exists_walk_avoiding_of_eccent_eq_two h hecc s1 y z1 hy_ne_s1 hz1_ne
  obtain ⟨u2, s2, q2, hu2_not, hs2_mem, hu2s2, hq2_disj, hs2_in_w1⟩ :=
    walk_first_hit SL hy_notSL hz1_mem w1
  have hs1_ne_s2 : s1 ≠ s2 := fun heq => hw1_avoid (heq ▸ hs2_in_w1)
  -- Get indices i1, i2 of s1, s2 in L; WLOG a < b by swapping (u1,q1,s1) and (u2,q2,s2)
  obtain ⟨i1, hi1, hs1_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hs1_mem)
  obtain ⟨i2, hi2, hs2_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hs2_mem)
  have hi1_ne_i2 : i1 ≠ i2 := fun heq => hs1_ne_s2 (by rw [← hs1_eq, ← hs2_eq]; congr 1)
  -- Package ordered pair (a < b) with y1, y2 outside SL, walk Q between y1 and y2 disjoint from SL
  have hpair : ∃ (a b : ℕ) (ha : a < L.length) (hb' : b < L.length) (hab : a < b)
      (y1 y2 : α) (Q : List α),
      Q ≠ [] ∧ Q.Nodup ∧ IsAdjList G Q ∧
      (∀ z ∈ Q, z ∉ L) ∧
      (∀ hne, Q.head hne = y1) ∧ (∀ hne, Q.getLast hne = y2) ∧
      G.Adj y1 L[a] ∧ G.Adj y2 L[b] := by
    by_cases hlt : i1 < i2
    · let wQ : G.Walk u1 u2 := (q1.reverse.append q2).bypass
      have hQ_path : wQ.IsPath := Walk.bypass_isPath _
      have hQ_disj : ∀ z ∈ wQ.support, z ∉ L := by
        intro z hz hzL
        have hz' : z ∈ (q1.reverse.append q2).support := Walk.support_bypass_subset_support _ hz
        rcases mem_support_append_or q1.reverse q2 hz' with h1 | h2
        · rw [Walk.support_reverse, List.mem_reverse] at h1
          exact hq1_disj z h1 (List.mem_toFinset.mpr hzL)
        · exact hq2_disj z h2 (List.mem_toFinset.mpr hzL)
      exact ⟨i1, i2, hi1, hi2, hlt, u1, u2, wQ.support, Walk.support_ne_nil wQ,
        hQ_path.support_nodup, isAdjList_walk_support wQ, hQ_disj,
        fun _ => Walk.head_support wQ, fun _ => Walk.getLast_support wQ,
        hs1_eq ▸ hu1s1, hs2_eq ▸ hu2s2⟩
    · have hlt' : i2 < i1 := by omega
      let wQ : G.Walk u2 u1 := (q2.reverse.append q1).bypass
      have hQ_path : wQ.IsPath := Walk.bypass_isPath _
      have hQ_disj : ∀ z ∈ wQ.support, z ∉ L := by
        intro z hz hzL
        have hz' : z ∈ (q2.reverse.append q1).support := Walk.support_bypass_subset_support _ hz
        rcases mem_support_append_or q2.reverse q1 hz' with h1 | h2
        · rw [Walk.support_reverse, List.mem_reverse] at h1
          exact hq2_disj z h1 (List.mem_toFinset.mpr hzL)
        · exact hq1_disj z h2 (List.mem_toFinset.mpr hzL)
      exact ⟨i2, i1, hi2, hi1, hlt', u2, u1, wQ.support, Walk.support_ne_nil wQ,
        hQ_path.support_nodup, isAdjList_walk_support wQ, hQ_disj,
        fun _ => Walk.head_support wQ, fun _ => Walk.getLast_support wQ,
        hs2_eq ▸ hu2s2, hs1_eq ▸ hu1s1⟩
  obtain ⟨a, b, ha, hb', hab, y1, y2, Q, hQ_ne, hQ_nodup, hQ_adj, hQ_disj, hQ_head, hQ_last,
    hy1a, hy2b⟩ := hpair
  have hy1_notL : y1 ∉ L := hQ_disj y1 (by rw [← hQ_head hQ_ne]; exact List.head_mem hQ_ne)
  have hy2_notL : y2 ∉ L := hQ_disj y2 (by rw [← hQ_last hQ_ne]; exact List.getLast_mem hQ_ne)
  have hQ_len_pos : 1 ≤ Q.length := List.length_pos_iff_ne_nil.mpr hQ_ne
  -- Helper: L[i] = L[j] → i = j
  have hL_inj : ∀ i j (hi : i < L.length) (hj : j < L.length), L[i] = L[j] → i = j := by
    intro i j hi hj heq
    have := (List.nodup_iff_injective_getElem.mp hL_nodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact Fin.mk.inj this
  -- Fact 1: 0 < a (otherwise y1 :: L is longer)
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    have h1 := hmax (y1 :: L) (List.cons_ne_nil _ _)
      (List.nodup_cons.mpr ⟨hy1_notL, hL_nodup⟩)
      (isAdjList_cons hL_adj (fun hne => by rw [List.head_eq_getElem_zero]; exact hy1a))
    simp at h1
  -- Fact 2: b + 1 < L.length (otherwise L ++ [y2] is longer)
  have hb_lt : b + 1 < L.length := by
    by_contra hge
    have hbe : b = L.length - 1 := by omega
    have h1 := hmax (L ++ [y2]) (by simp)
      (List.nodup_append.mpr ⟨hL_nodup, by simp, fun x hx z hz heq => by
        simp only [List.mem_singleton] at hz; subst hz; subst heq; exact hy2_notL hx⟩)
      (isAdjList_append hL_adj (isAdjList_singleton G y2) (fun hne1 _ => by
        rw [List.getLast_eq_getElem, List.head_singleton]
        simpa [hbe] using hy2b.symm))
    simp at h1
  -- Fact 3: a + 1 < b (otherwise splice Q between L[a] and L[a+1])
  have hab1 : a + 1 < b := by
    by_contra hge
    have hbe : b = a + 1 := by omega
    let L1 := L.take (a + 1)
    let L2 := L.drop (a + 1)
    let L' := L1 ++ Q ++ L2
    have hL12_nodup : (L1 ++ L2).Nodup := by rwa [List.take_append_drop]
    have hL1_nodup : L1.Nodup := (List.nodup_append.mp hL12_nodup).1
    have hL2_nodup : L2.Nodup := (List.nodup_append.mp hL12_nodup).2.1
    have hL12_disj : ∀ x ∈ L1, ∀ z ∈ L2, x ≠ z := (List.nodup_append.mp hL12_nodup).2.2
    have hL'_nodup : L'.Nodup := by
      simp only [L']
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hL1_nodup, hQ_nodup, fun x hx z hz heq => ?_⟩, hL2_nodup, fun x hx z hz heq => ?_⟩
      · subst heq; exact hQ_disj x hz (List.mem_of_mem_take hx)
      · subst heq
        rcases List.mem_append.mp hx with hx1 | hxQ
        · exact hL12_disj x hx1 x hz rfl
        · exact hQ_disj x hxQ (List.mem_of_mem_drop hz)
    have hL1Q_adj : IsAdjList G (L1 ++ Q) := by
      refine isAdjList_append (isAdjList_take hL_adj _) hQ_adj (fun hne1 hne2 => ?_)
      rw [getLast_take_succ ha, hQ_head hne2]
      exact hy1a.symm
    have hL'_adj : IsAdjList G L' := by
      refine isAdjList_append hL1Q_adj (isAdjList_drop hL_adj _) (fun hne1 hne2 => ?_)
      have hlast : (L1 ++ Q).getLast hne1 = y2 := by
        rw [List.getLast_append_of_ne_nil _ hQ_ne]; exact hQ_last hQ_ne
      rw [hlast, head_drop_eq (by omega)]
      simpa [hbe] using hy2b
    have hL'_len : L'.length = L.length + Q.length := by
      simp only [L', L1, L2, List.length_append, List.length_take, List.length_drop]
      omega
    have hmax' := hmax L' (by simp [L', hQ_ne]) hL'_nodup hL'_adj
    omega
  -- Now prove the 4 vertices {y1, L[0], L[a+1], L[b+1]} form an independent set of size 4!
  let v0 := L[0]'(by omega)
  let va1 := L[a + 1]'(by omega)
  let vb1 := L[b + 1]'(by omega)
  -- Helper: no edge y1 ~ v0
  have hn_y1_0 : ¬ G.Adj y1 v0 := by
    intro hadj
    have h1 := hmax (y1 :: L) (List.cons_ne_nil _ _)
      (List.nodup_cons.mpr ⟨hy1_notL, hL_nodup⟩)
      (isAdjList_cons hL_adj (fun hne => by rw [List.head_eq_getElem_zero]; exact hadj))
    simp at h1
  -- Helper: no edge y1 ~ va1 (insert y1 between L[a] and L[a+1])
  have hn_y1_a1 : ¬ G.Adj y1 va1 := by
    intro hadj
    let L1 := L.take (a + 1)
    let L2 := L.drop (a + 1)
    let L' := L1 ++ [y1] ++ L2
    have hL12_nodup : (L1 ++ L2).Nodup := by rwa [List.take_append_drop]
    have hL'_nodup : L'.Nodup := by
      simp only [L']
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨(List.nodup_append.mp hL12_nodup).1, by simp, fun x hx z hz heq => by
        simp only [List.mem_singleton] at hz; subst hz; subst heq
        exact hy1_notL (List.mem_of_mem_take hx)⟩,
        (List.nodup_append.mp hL12_nodup).2.1, fun x hx z hz heq => by
        subst heq
        rcases List.mem_append.mp hx with hx1 | hxy
        · exact (List.nodup_append.mp hL12_nodup).2.2 x hx1 x hz rfl
        · simp only [List.mem_singleton] at hxy; subst hxy
          exact hy1_notL (List.mem_of_mem_drop hz)⟩
    have hL1y_adj : IsAdjList G (L1 ++ [y1]) :=
      isAdjList_append (isAdjList_take hL_adj _) (isAdjList_singleton G y1) (fun _ _ => by
        rw [getLast_take_succ ha, List.head_singleton]; exact hy1a.symm)
    have hL'_adj : IsAdjList G L' :=
      isAdjList_append hL1y_adj (isAdjList_drop hL_adj _) (fun _ _ => by
        rw [List.getLast_append_singleton, head_drop_eq (by omega)]; exact hadj)
    have hL'_len : L'.length = L.length + 1 := by
      simp only [L', L1, L2, List.length_append, List.length_take, List.length_drop,
        List.length_singleton]; omega
    have hmax' := hmax L' (by simp [L']) hL'_nodup hL'_adj
    omega
  -- Helper: no edge y1 ~ vb1 (splice Q.reverse between L[b] and L[b+1])
  have hn_y1_b1 : ¬ G.Adj y1 vb1 := by
    intro hadj
    let L1 := L.take (b + 1)
    let L2 := L.drop (b + 1)
    let Qr := Q.reverse
    let L' := L1 ++ Qr ++ L2
    have hQr_ne : Qr ≠ [] := by simp [Qr, hQ_ne]
    have hL12_nodup : (L1 ++ L2).Nodup := by rwa [List.take_append_drop]
    have hL'_nodup : L'.Nodup := by
      simp only [L']
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨(List.nodup_append.mp hL12_nodup).1, List.nodup_reverse.mpr hQ_nodup,
        fun x hx z hz heq => by
          subst heq; exact hQ_disj x (List.mem_reverse.mp hz) (List.mem_of_mem_take hx)⟩,
        (List.nodup_append.mp hL12_nodup).2.1, fun x hx z hz heq => by
          subst heq
          rcases List.mem_append.mp hx with hx1 | hxQ
          · exact (List.nodup_append.mp hL12_nodup).2.2 x hx1 x hz rfl
          · exact hQ_disj x (List.mem_reverse.mp hxQ) (List.mem_of_mem_drop hz)⟩
    have hL1Qr_adj : IsAdjList G (L1 ++ Qr) :=
      isAdjList_append (isAdjList_take hL_adj _) (isAdjList_reverse hQ_adj) (fun _ hne2 => by
        rw [getLast_take_succ hb']
        have hhead : Qr.head hne2 = y2 := by
          simp only [Qr, List.head_reverse]; exact hQ_last hQ_ne
        rw [hhead]; exact hy2b.symm)
    have hL'_adj : IsAdjList G L' :=
      isAdjList_append hL1Qr_adj (isAdjList_drop hL_adj _) (fun hne1 _ => by
        have hlast : (L1 ++ Qr).getLast hne1 = y1 := by
          rw [List.getLast_append_of_ne_nil _ hQr_ne]
          simp only [Qr, List.getLast_reverse]; exact hQ_head hQ_ne
        rw [hlast, head_drop_eq (by omega)]; exact hadj)
    have hL'_len : L'.length = L.length + Q.length := by
      simp only [L', L1, L2, Qr, List.length_append, List.length_take, List.length_drop,
        List.length_reverse]; omega
    have hmax' := hmax L' (by simp [L', hQr_ne]) hL'_nodup hL'_adj
    omega
  -- Helper: general "flip prefix" lemma — if y* ∉ L, G.Adj y* L[m], m + 1 < L.length, then ¬ G.Adj v0 L[m+1]
  have hflip : ∀ (ystar : α) (m : ℕ) (hm : m + 1 < L.length),
      ystar ∉ L → G.Adj ystar L[m] → ¬ G.Adj v0 L[m + 1] := by
    intro ystar m hm hystar hya hadj0
    let L1 := (L.take (m + 1)).reverse
    let L2 := L.drop (m + 1)
    let L' := ystar :: (L1 ++ L2)
    have hL12_nodup : (L.take (m + 1) ++ L2).Nodup := by rwa [List.take_append_drop]
    have hL12'_nodup : (L1 ++ L2).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr (List.nodup_append.mp hL12_nodup).1,
        (List.nodup_append.mp hL12_nodup).2.1, fun x hx z hz heq => ?_⟩
      exact (List.nodup_append.mp hL12_nodup).2.2 x (List.mem_reverse.mp hx) z hz heq
    have hL'_nodup : L'.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hL12'_nodup⟩
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hystar (List.mem_of_mem_take (List.mem_reverse.mp h1))
      · exact hystar (List.mem_of_mem_drop h2)
    have hL12_adj : IsAdjList G (L1 ++ L2) := by
      refine isAdjList_append (isAdjList_reverse (isAdjList_take hL_adj _))
        (isAdjList_drop hL_adj _) (fun hne1 hne2 => ?_)
      have hlast : L1.getLast hne1 = v0 := by
        simp only [L1, List.getLast_reverse]
        exact head_take_eq (by omega) (by omega)
      rw [hlast, head_drop_eq hm]
      exact hadj0
    have hL'_adj : IsAdjList G L' := by
      refine isAdjList_cons hL12_adj (fun hne => ?_)
      have hL1_ne : L1 ≠ [] := by simp [L1]; omega
      have hhead : (L1 ++ L2).head hne = L[m] := by
        rw [List.head_append_of_ne_nil hL1_ne]
        simp only [L1, List.head_reverse]
        exact getLast_take_succ (by omega)
      rw [hhead]; exact hya
    have hL'_len : L'.length = L.length + 1 := by
      simp only [L', L1, L2, List.length_cons, List.length_append, List.length_reverse,
        List.length_take, List.length_drop]; omega
    have hmax' := hmax L' (List.cons_ne_nil _ _) hL'_nodup hL'_adj
    omega
  have hn_0_a1 : ¬ G.Adj v0 va1 := hflip y1 a (by omega) hy1_notL hy1a
  have hn_0_b1 : ¬ G.Adj v0 vb1 := hflip y2 b (by omega) hy2_notL hy2b
  -- Helper: no edge va1 ~ vb1 (splice: L[0..a] ++ Q ++ L[b..a+1] ++ L[b+1..end])
  have hn_a1_b1 : ¬ G.Adj va1 vb1 := by
    intro hadj
    let A := L.take (a + 1)
    let M := ((L.drop (a + 1)).take (b - a)).reverse
    let B := L.drop (b + 1)
    let L' := A ++ Q ++ M ++ B
    -- Verify partition: L = A ++ ((L.drop (a+1)).take (b-a)) ++ B
    have hM_raw_len : ((L.drop (a + 1)).take (b - a)).length = b - a := by
      rw [List.length_take, List.length_drop]; omega
    have hM_ne : M ≠ [] := by
      intro hM
      have hlen := congrArg List.length hM
      simp only [M, List.length_reverse, hM_raw_len, List.length_nil] at hlen
      omega
    have hL_split : A ++ (L.drop (a + 1)).take (b - a) ++ B = L := by
      have hdrop : (L.drop (a + 1)).take (b - a) ++ B = L.drop (a + 1) := by
        have h1 : B = (L.drop (a + 1)).drop (b - a) := by
          simp only [B, List.drop_drop]; congr 1; omega
        rw [h1, List.take_append_drop]
      rw [List.append_assoc, hdrop, List.take_append_drop]
    have hAMB_nodup : (A ++ (L.drop (a + 1)).take (b - a) ++ B).Nodup := by
      rw [hL_split]; exact hL_nodup
    have hA_nodup : A.Nodup := (List.nodup_append.mp (List.nodup_append.mp hAMB_nodup).1).1
    have hMraw_nodup : ((L.drop (a + 1)).take (b - a)).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hAMB_nodup).1).2.1
    have hAMraw_disj : ∀ x ∈ A, ∀ z ∈ (L.drop (a + 1)).take (b - a), x ≠ z :=
      (List.nodup_append.mp (List.nodup_append.mp hAMB_nodup).1).2.2
    have hB_nodup : B.Nodup := (List.nodup_append.mp hAMB_nodup).2.1
    have hAMB_disj : ∀ x ∈ A ++ (L.drop (a + 1)).take (b - a), ∀ z ∈ B, x ≠ z :=
      (List.nodup_append.mp hAMB_nodup).2.2
    have hmem_in_L : ∀ x, x ∈ A ∨ x ∈ M ∨ x ∈ B → x ∈ L := by
      intro x hx
      rw [← hL_split]
      rcases hx with h1 | h2 | h3
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mp h2))
      · exact List.mem_append_right _ h3
    have hL'_nodup : L'.Nodup := by
      simp only [L']
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨hA_nodup, hQ_nodup, fun x hx z hz heq => by
          subst heq; exact hQ_disj x hz (hmem_in_L x (Or.inl hx))⟩,
        List.nodup_reverse.mpr hMraw_nodup, fun x hx z hz heq => by
          subst heq
          rcases List.mem_append.mp hx with hxA | hxQ
          · exact hAMraw_disj x hxA x (List.mem_reverse.mp hz) rfl
          · exact hQ_disj x hxQ (hmem_in_L x (Or.inr (Or.inl hz)))⟩,
        hB_nodup, fun x hx z hz heq => by
          subst heq
          rcases List.mem_append.mp hx with hxAQ | hxM
          · rcases List.mem_append.mp hxAQ with hxA | hxQ
            · exact hAMB_disj x (List.mem_append_left _ hxA) x hz rfl
            · exact hQ_disj x hxQ (hmem_in_L x (Or.inr (Or.inr hz)))
          · exact hAMB_disj x (List.mem_append_right _ (List.mem_reverse.mp hxM)) x hz rfl⟩
    have hAQ_adj : IsAdjList G (A ++ Q) :=
      isAdjList_append (isAdjList_take hL_adj _) hQ_adj (fun _ hne2 => by
        rw [getLast_take_succ ha, hQ_head hne2]; exact hy1a.symm)
    have hM_head : ∀ hne, M.head hne = L[b] := by
      intro hne
      simp only [M, List.head_reverse]
      rw [List.getLast_eq_getElem]
      simp only [List.getElem_take, List.getElem_drop, hM_raw_len]
      congr 1; omega
    have hM_last : ∀ hne, M.getLast hne = va1 := by
      intro hne
      simp only [M, List.getLast_reverse]
      rw [List.head_eq_getElem_zero]
      simp [va1]
    have hAQM_adj : IsAdjList G (A ++ Q ++ M) :=
      isAdjList_append hAQ_adj (isAdjList_reverse (isAdjList_take (isAdjList_drop hL_adj _) _))
        (fun hne1 hne2 => by
          have hlast : (A ++ Q).getLast hne1 = y2 := by
            rw [List.getLast_append_of_ne_nil _ hQ_ne]; exact hQ_last hQ_ne
          rw [hlast, hM_head hne2]; exact hy2b)
    have hL'_adj : IsAdjList G L' :=
      isAdjList_append hAQM_adj (isAdjList_drop hL_adj _) (fun hne1 hne2 => by
        have hlast : (A ++ Q ++ M).getLast hne1 = va1 := by
          rw [List.getLast_append_of_ne_nil _ hM_ne]; exact hM_last hM_ne
        rw [hlast, head_drop_eq hb_lt]; exact hadj)
    have hL'_len : L'.length = L.length + Q.length := by
      have hlen_split : A.length + ((L.drop (a + 1)).take (b - a)).length + B.length = L.length := by
        have hlen := congrArg List.length hL_split
        simp only [List.length_append] at hlen
        omega
      simp only [L', M, List.length_append, List.length_reverse]
      omega
    have hmax' := hmax L' (by simp [L', hQ_ne]) hL'_nodup hL'_adj
    omega
  -- Assemble the 4-element independent set {y1, v0, va1, vb1}
  have hne_y1_0 : y1 ≠ v0 := fun heq => hy1_notL (heq ▸ List.getElem_mem _)
  have hne_y1_a1 : y1 ≠ va1 := fun heq => hy1_notL (heq ▸ List.getElem_mem _)
  have hne_y1_b1 : y1 ≠ vb1 := fun heq => hy1_notL (heq ▸ List.getElem_mem _)
  have hne_0_a1 : v0 ≠ va1 := fun heq => by have := hL_inj 0 (a + 1) (by omega) (by omega) heq; omega
  have hne_0_b1 : v0 ≠ vb1 := fun heq => by have := hL_inj 0 (b + 1) (by omega) (by omega) heq; omega
  have hne_a1_b1 : va1 ≠ vb1 := fun heq => by
    have := hL_inj (a + 1) (b + 1) (by omega) (by omega) heq; omega
  let I : Finset α := {y1, v0, va1, vb1}
  have hIcard : I.card = 4 := by
    simp only [I]
    rw [Finset.card_insert_of_notMem (by simp [hne_y1_0, hne_y1_a1, hne_y1_b1]),
      Finset.card_insert_of_notMem (by simp [hne_0_a1, hne_0_b1]),
      Finset.card_insert_of_notMem (by simp [hne_a1_b1]),
      Finset.card_singleton]
  refine no_indep4_of_b_le_four h hb I hIcard ?_
  intro u hu v hv
  simp only [I, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  · exact G.loopless.irrefl _
  · exact hn_y1_0
  · exact hn_y1_a1
  · exact hn_y1_b1
  · exact fun hadj => hn_y1_0 hadj.symm
  · exact G.loopless.irrefl _
  · exact hn_0_a1
  · exact hn_0_b1
  · exact fun hadj => hn_y1_a1 hadj.symm
  · exact fun hadj => hn_0_a1 hadj.symm
  · exact G.loopless.irrefl _
  · exact hn_a1_b1
  · exact fun hadj => hn_y1_b1 hadj.symm
  · exact fun hadj => hn_0_b1 hadj.symm
  · exact fun hadj => hn_a1_b1 hadj.symm
  · exact G.loopless.irrefl _

/-! ### Section 7: Case 2C (`D = 3`) and Case 2D (`D ≥ 4`) — Contradictions -/

omit [DecidableEq α] [Nontrivial α] in
private lemma false_of_diam_eq_three_self_centered {G : SimpleGraph α} (h : G.Connected)
    (hD : G.diam = 3) (hecc : ∀ v : α, (G.eccent v).toNat = 3)
    (hb : G.largestInducedBipartiteSubgraphSize ≤ 5) : False := by
  classical
  have : Nonempty α := h.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hp_len : p.length = 3 := hp.trans (huv.trans hD)
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  let v0 := p.getVert 0
  let v1 := p.getVert 1
  let v2 := p.getVert 2
  let v3 := p.getVert 3
  have hdist_p : ∀ i j, i ≤ 3 → j ≤ 3 →
      G.dist (p.getVert i) (p.getVert j) = if i ≤ j then j - i else i - j := fun i j hi hj =>
    shortest_path_dist_eq h p hp (by omega) (by omega)
  have hVp_inj : ∀ i j, i ≤ 3 → j ≤ 3 → p.getVert i = p.getVert j → i = j := fun i j hi hj heq =>
    hpath.getVert_injOn (show i ≤ p.length by omega) (show j ≤ p.length by omega) heq
  have hadj_p : ∀ i j, i ≤ 3 → j ≤ 3 → G.Adj (p.getVert i) (p.getVert j) → i + 1 = j ∨ j + 1 = i :=
    fun i j hi hj hadj => shortest_path_adj_iff h p hp (by omega) (by omega) hadj
  -- Obtain w1 at dist 3 from v1, and w2 at dist 3 from v2
  obtain ⟨w1, hw1⟩ := exists_dist_eq_eccent_toNat (G := G) v1
  rw [hecc v1] at hw1
  obtain ⟨w2, hw2⟩ := exists_dist_eq_eccent_toNat (G := G) v2
  rw [hecc v2] at hw2
  -- Neither w1 nor w2 is on P
  have hw1_notP : ∀ j ≤ 3, w1 ≠ p.getVert j := by
    intro j hj heq
    rw [heq] at hw1
    have hd := hdist_p 1 j (by omega) hj
    rw [hw1] at hd; split_ifs at hd <;> omega
  have hw2_notP : ∀ j ≤ 3, w2 ≠ p.getVert j := by
    intro j hj heq
    rw [heq] at hw2
    have hd := hdist_p 2 j (by omega) hj
    rw [hw2] at hd; split_ifs at hd <;> omega
  -- Neighbors of w1 on P can only be v3; neighbors of w2 on P can only be v0
  have hw1_nbr : ∀ j ≤ 3, G.Adj w1 (p.getVert j) → j = 3 := by
    intro j hj hadj
    have ht := h.dist_triangle (u := v1) (v := p.getVert j) (w := w1)
    have h1 : G.dist v1 (p.getVert j) = if 1 ≤ j then j - 1 else 1 - j := hdist_p 1 j (by omega) hj
    have h2 : G.dist (p.getVert j) w1 ≤ 1 := dist_le hadj.symm.toWalk
    split_ifs at h1 <;> omega
  have hw2_nbr : ∀ j ≤ 3, G.Adj w2 (p.getVert j) → j = 0 := by
    intro j hj hadj
    have ht := h.dist_triangle (u := v2) (v := p.getVert j) (w := w2)
    have h1 : G.dist v2 (p.getVert j) = if 2 ≤ j then j - 2 else 2 - j := hdist_p 2 j (by omega) hj
    have h2 : G.dist (p.getVert j) w2 ≤ 1 := dist_le hadj.symm.toWalk
    split_ifs at h1 <;> omega
  -- Helper: build a 6-element bipartite set {v0, v1, v2, v3, x, y}
  have h6 : ∀ (x y : α) (hx : ∀ j ≤ 3, x ≠ p.getVert j) (hy : ∀ j ≤ 3, y ≠ p.getVert j)
      (hxy : x ≠ y) (cx cy : Bool)
      (hcx : ∀ j ≤ 3, G.Adj x (p.getVert j) → cx ≠ (j % 2 == 0))
      (hcy : ∀ j ≤ 3, G.Adj y (p.getVert j) → cy ≠ (j % 2 == 0))
      (hcxy : G.Adj x y → cx ≠ cy), False := by
    intro x y hx hy hxy cx cy hcx hcy hcxy
    let Vp : Finset α := (Finset.range 4).image p.getVert
    have hVp_card : Vp.card = 4 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range 4
      · intro a ha b hb' hab
        exact hVp_inj a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')) hab
    have hx_not : x ∉ Vp := by
      intro hm; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
      exact hx j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjeq.symm
    have hy_not : y ∉ Vp := by
      intro hm; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
      exact hy j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjeq.symm
    let S : Finset α := insert x (insert y Vp)
    have hScard : S.card = 6 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [hxy, hx_not]),
        Finset.card_insert_of_notMem hy_not, hVp_card]
    let c : α → Bool := fun z =>
      if z = x then cx
      else if z = y then cy
      else if hz : ∃ j ≤ 3, p.getVert j = z then (Classical.choose hz % 2 == 0)
      else false
    have hc_p : ∀ j (hj : j ≤ 3), c (p.getVert j) = (j % 2 == 0) := by
      intro j hj
      have hne1 : p.getVert j ≠ x := (hx j hj).symm
      have hne2 : p.getVert j ≠ y := (hy j hj).symm
      have hex : ∃ k ≤ 3, p.getVert k = p.getVert j := ⟨j, hj, rfl⟩
      simp only [c, if_neg hne1, if_neg hne2, dif_pos hex]
      have hk := Classical.choose_spec hex
      rw [hVp_inj _ j hk.1 hj hk.2]
    have hle := card_le_largestInducedBipartite G S c (by
      intro a ha b hb' hab
      have ha' : a = x ∨ a = y ∨ a ∈ Vp := by simpa [S] using ha
      have hb'' : b = x ∨ b = y ∨ b ∈ Vp := by simpa [S] using hb'
      rcases ha' with hax | hay | haP <;> rcases hb'' with hbx | hby | hbP
      · exact absurd (hax.trans hbx.symm) hab.ne
      · subst a; subst b; simp only [c, ite_true, if_neg hxy.symm]; exact hcxy hab
      · subst a
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hbP
        have hj' : j ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hc_p j hj']
        simp only [c, ite_true]
        exact hcx j hj' hab
      · subst a; subst b; simp only [c, ite_true, if_neg hxy.symm]; exact (hcxy hab.symm).symm
      · exact absurd (hay.trans hby.symm) hab.ne
      · subst a
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hbP
        have hj' : j ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hc_p j hj']
        simp only [c, if_neg hxy.symm, ite_true]
        exact hcy j hj' hab
      · subst b
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp haP
        have hj' : j ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hc_p j hj']
        simp only [c, ite_true]
        exact (hcx j hj' hab.symm).symm
      · subst b
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp haP
        have hj' : j ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hc_p j hj']
        simp only [c, if_neg hxy.symm, ite_true]
        exact (hcy j hj' hab.symm).symm
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp haP
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hbP
        have hi' : i ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hj' : j ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hc_p i hi', hc_p j hj']
        rcases hadj_p i j hi' hj' hab with h1 | h2 <;> simp <;> omega)
    omega
  by_cases h12 : w1 ≠ w2
  · exact h6 w1 w2 hw1_notP hw2_notP h12 true false
      (fun j hj hadj => by have := hw1_nbr j hj hadj; subst this; decide)
      (fun j hj hadj => by have := hw2_nbr j hj hadj; subst this; decide)
      (fun _ => by decide)
  · push Not at h12
    -- w1 = w2 =: w has NO neighbors on P!
    have hw_noP : ∀ j ≤ 3, ¬ G.Adj w1 (p.getVert j) := by
      intro j hj hadj
      have h1 := hw1_nbr j hj hadj
      have h2 := hw2_nbr j hj (h12 ▸ hadj)
      omega
    obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist v1 w1
    have hq_len : q.length = 3 := hq.trans hw1
    let u2 := q.getVert 2
    have hdu2_v1 : G.dist v1 u2 = 2 := by
      have := shortest_path_dist_eq h q hq (i := 0) (j := 2) (by omega) (by omega)
      simpa using this
    have hu2_w1 : G.Adj u2 w1 := by
      have h1 : G.Adj (q.getVert 2) (q.getVert (2 + 1)) := q.adj_getVert_succ (by omega)
      have h2 : q.getVert (2 + 1) = w1 := by
        rw [show 2 + 1 = q.length by omega, Walk.getVert_length]
      rwa [h2] at h1
    have hu2_notP : ∀ j ≤ 3, u2 ≠ p.getVert j := by
      intro j hj heq
      by_cases hj3 : j = 3
      · subst hj3; exact hw_noP 3 (by omega) (heq ▸ hu2_w1.symm)
      · have hd := hdist_p 1 j (by omega) hj
        rw [← heq, hdu2_v1] at hd
        split_ifs at hd <;> omega
    have hu2_ne_w1 : u2 ≠ w1 := hu2_w1.ne
    -- Neighbors of u2 on P can only be v0 or v3, and NOT both!
    have hu2_nbr : ∀ j ≤ 3, G.Adj u2 (p.getVert j) → j = 0 ∨ j = 3 := by
      intro j hj hadj
      by_cases hj1 : j = 1
      · subst hj1
        have : G.dist v1 u2 ≤ 1 := dist_le hadj.symm.toWalk
        omega
      · by_cases hj2 : j = 2
        · subst hj2
          have ht := h.dist_triangle (u := v2) (v := u2) (w := w1)
          have h1 : G.dist v2 u2 ≤ 1 := dist_le hadj.symm.toWalk
          have h2 : G.dist u2 w1 ≤ 1 := dist_le hu2_w1.toWalk
          have : G.dist v2 w1 = 3 := h12 ▸ hw2
          omega
        · omega
    by_cases h0 : G.Adj u2 v0
    · -- Then ¬ G.Adj u2 v3 (else dist(v0, v3) ≤ 2)
      have hn3 : ¬ G.Adj u2 v3 := by
        intro h3
        have ht := h.dist_triangle (u := v0) (v := u2) (w := v3)
        have h1 : G.dist v0 u2 ≤ 1 := dist_le h0.symm.toWalk
        have h2 : G.dist u2 v3 ≤ 1 := dist_le h3.toWalk
        have h03 : G.dist v0 v3 = 3 := by
          have := hdist_p 0 3 (by omega) (by omega)
          simpa [v0, v3] using this
        omega
      exact h6 u2 w1 hu2_notP hw1_notP hu2_ne_w1 false true
        (fun j hj hadj => by
          rcases hu2_nbr j hj hadj with rfl | rfl
          · decide
          · exact absurd hadj hn3)
        (fun j hj hadj => absurd hadj (hw_noP j hj))
        (fun _ => by decide)
    · exact h6 u2 w1 hu2_notP hw1_notP hu2_ne_w1 true false
        (fun j hj hadj => by
          rcases hu2_nbr j hj hadj with rfl | rfl
          · exact absurd hadj h0
          · decide)
        (fun j hj hadj => absurd hadj (hw_noP j hj))
        (fun _ => by decide)

omit [DecidableEq α] [Nontrivial α] in
private lemma false_of_diam_ge_four_self_centered {G : SimpleGraph α} (h : G.Connected)
    (hD : 4 ≤ G.diam) (hecc : ∀ v : α, (G.eccent v).toNat = G.diam)
    (hb : G.largestInducedBipartiteSubgraphSize ≤ G.diam + 2) : False := by
  classical
  have : Nonempty α := h.nonempty
  let D := G.diam
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have hp_len : p.length = D := hp.trans huv
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  have hdist_p : ∀ i j, i ≤ D → j ≤ D →
      G.dist (p.getVert i) (p.getVert j) = if i ≤ j then j - i else i - j := fun i j hi hj =>
    shortest_path_dist_eq h p hp (by omega) (by omega)
  have hVp_inj : ∀ i j, i ≤ D → j ≤ D → p.getVert i = p.getVert j → i = j := fun i j hi hj heq =>
    hpath.getVert_injOn (show i ≤ p.length by omega) (show j ≤ p.length by omega) heq
  have hadj_p : ∀ i j, i ≤ D → j ≤ D → G.Adj (p.getVert i) (p.getVert j) → i + 1 = j ∨ j + 1 = i :=
    fun i j hi hj hadj => shortest_path_adj_iff h p hp (by omega) (by omega) hadj
  let m := D / 2
  have hm_le : m ≤ D := by omega
  let vm := p.getVert m
  obtain ⟨w, hw⟩ := exists_dist_eq_eccent_toNat (G := G) vm
  rw [hecc vm] at hw
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist vm w
  have hq_len : q.length = D := hq.trans hw
  let x := q.getVert (D - 1)
  let y := q.getVert D
  have hdx : G.dist vm x = D - 1 := by
    have := shortest_path_dist_eq h q hq (i := 0) (j := D - 1) (by omega) (by omega)
    simpa [x] using this
  have hdy : G.dist vm y = D := by
    have := shortest_path_dist_eq h q hq (i := 0) (j := D) (by omega) (by omega)
    simpa [y] using this
  have hxy : x ≠ y := by intro heq; rw [heq] at hdx; omega
  have hx_notP : ∀ j ≤ D, x ≠ p.getVert j := by
    intro j hj heq
    have hd := hdist_p m j hm_le hj
    rw [← heq] at hd
    have : G.dist vm x = if m ≤ j then j - m else m - j := hd
    rw [hdx] at this
    split_ifs at this <;> omega
  have hy_notP : ∀ j ≤ D, y ≠ p.getVert j := by
    intro j hj heq
    have hd := hdist_p m j hm_le hj
    rw [← heq] at hd
    have : G.dist vm y = if m ≤ j then j - m else m - j := hd
    rw [hdy] at this
    split_ifs at this <;> omega
  -- y has NO neighbors on P!
  have hy_noP : ∀ j ≤ D, ¬ G.Adj y (p.getVert j) := by
    intro j hj hadj
    have ht := h.dist_triangle (u := vm) (v := p.getVert j) (w := y)
    have h1 : G.dist vm (p.getVert j) = if m ≤ j then j - m else m - j := hdist_p m j hm_le hj
    have h2 : G.dist (p.getVert j) y ≤ 1 := dist_le hadj.symm.toWalk
    split_ifs at h1 <;> omega
  -- Every neighbor of x on P has parity equal to D % 2!
  have hx_nbr_par : ∀ j ≤ D, G.Adj x (p.getVert j) → j % 2 = D % 2 := by
    intro j hj hadj
    have ht := h.dist_triangle (u := vm) (v := p.getVert j) (w := x)
    have h1 : G.dist vm (p.getVert j) = if m ≤ j then j - m else m - j := hdist_p m j hm_le hj
    have h2 : G.dist (p.getVert j) x ≤ 1 := dist_le hadj.symm.toWalk
    split_ifs at h1 <;> omega
  -- Now color V(P) by j % 2 == 0, x by !(D % 2 == 0), y by (D % 2 == 0)
  let Vp : Finset α := (Finset.range (D + 1)).image p.getVert
  have hVp_card : Vp.card = D + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb' hab
      exact hVp_inj a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')) hab
  have hx_not : x ∉ Vp := by
    intro hm; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
    exact hx_notP j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjeq.symm
  have hy_not : y ∉ Vp := by
    intro hm; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
    exact hy_notP j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjeq.symm
  let S : Finset α := insert x (insert y Vp)
  have hScard : S.card = D + 3 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hxy, hx_not]),
      Finset.card_insert_of_notMem hy_not, hVp_card]
  let cx : Bool := !(D % 2 == 0)
  let cy : Bool := (D % 2 == 0)
  let c : α → Bool := fun z =>
    if z = x then cx
    else if z = y then cy
    else if hz : ∃ j ≤ D, p.getVert j = z then (Classical.choose hz % 2 == 0)
    else false
  have hc_p : ∀ j (hj : j ≤ D), c (p.getVert j) = (j % 2 == 0) := by
    intro j hj
    have hne1 : p.getVert j ≠ x := (hx_notP j hj).symm
    have hne2 : p.getVert j ≠ y := (hy_notP j hj).symm
    have hex : ∃ k ≤ D, p.getVert k = p.getVert j := ⟨j, hj, rfl⟩
    simp only [c, if_neg hne1, if_neg hne2, dif_pos hex]
    have hk := Classical.choose_spec hex
    rw [hVp_inj _ j hk.1 hj hk.2]
  have hcx_ne_cy : cx ≠ cy := by simp [cx, cy]
  have hle := card_le_largestInducedBipartite G S c (by
    intro a ha b hb' hab
    have ha' : a = x ∨ a = y ∨ a ∈ Vp := by simpa [S] using ha
    have hb'' : b = x ∨ b = y ∨ b ∈ Vp := by simpa [S] using hb'
    rcases ha' with hax | hay | haP <;> rcases hb'' with hbx | hby | hbP
    · exact absurd (hax.trans hbx.symm) hab.ne
    · subst a; subst b; simp only [c, ite_true, if_neg hxy.symm]; exact hcx_ne_cy
    · subst a
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hbP
      have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hc_p j hj']
      simp only [c, ite_true, cx]
      have hpar := hx_nbr_par j hj' hab
      rw [hpar]; simp
    · subst a; subst b; simp only [c, ite_true, if_neg hxy.symm]; exact hcx_ne_cy.symm
    · exact absurd (hay.trans hby.symm) hab.ne
    · subst a
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hbP
      exact absurd hab (hy_noP j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    · subst b
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp haP
      have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hc_p j hj']
      simp only [c, ite_true, cx]
      have hpar := hx_nbr_par j hj' hab.symm
      rw [hpar]; simp
    · subst b
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp haP
      exact absurd hab.symm (hy_noP j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp haP
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hbP
      have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hc_p i hi', hc_p j hj']
      rcases hadj_p i j hi' hj' hab with h1 | h2 <;> simp <;> omega)
  omega

/-! ### Section 8: Main Theorem (Verbatim Upstream Statement) -/

omit [Nontrivial α] in
/--
WOWII [Conjecture 198a](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph `G`, if `b(G) ≤ 2 + ecc_avg(G)`, then `G` has a Hamiltonian path.
Here `b(G)` is the number of vertices in a largest induced bipartite subgraph, and
`ecc_avg(G)` is the average eccentricity of `G`.
A Hamiltonian path is a walk visiting every vertex exactly once.
-/
theorem conjecture198a (G : SimpleGraph α) (h : G.Connected)
    (hb : b G ≤ 2 + averageEccentricity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  rcases subsingleton_or_nontrivial α with hsub | hnt
  · obtain ⟨v⟩ := h.nonempty
    exact ⟨v, v, Walk.nil, Walk.IsPath.nil.isHamiltonian_of_mem
      (fun w => by simp [Subsingleton.elim w v])⟩
  have havg_le : averageEccentricity G ≤ (G.diam : ℝ) := averageEccentricity_le_diam h
  have hb_le_D2_R : (G.largestInducedBipartiteSubgraphSize : ℝ) ≤ (G.diam : ℝ) + 2 := by
    unfold b at hb
    linarith
  have hb_le_D2 : G.largestInducedBipartiteSubgraphSize ≤ G.diam + 2 := by
    exact_mod_cast hb_le_D2_R
  by_cases hcase1 : G.largestInducedBipartiteSubgraphSize ≤ G.diam + 1
  · exact hamiltonian_of_b_eq_diam_add_one h hcase1
  · have hb_eq : G.largestInducedBipartiteSubgraphSize = G.diam + 2 := by omega
    have havg_ge : (G.diam : ℝ) ≤ averageEccentricity G := by
      unfold b at hb
      rw [hb_eq] at hb
      push_cast at hb
      linarith
    have hecc : ∀ v : α, (G.eccent v).toNat = G.diam := forall_eccent_eq_diam_of_avg_eq h havg_ge
    have hD_pos : 1 ≤ G.diam := Nat.pos_of_ne_zero (G.connected_iff_diam_ne_zero.mp h)
    by_cases hD1 : G.diam = 1
    · exact hamiltonian_of_diam_eq_one hD1
    · by_cases hD2 : G.diam = 2
      · rw [hD2] at hecc hb_eq
        exact hamiltonian_of_diam_eq_two_self_centered h hecc (by omega)
      · by_cases hD3 : G.diam = 3
        · exfalso
          rw [hD3] at hecc hb_eq
          exact false_of_diam_eq_three_self_centered h hD3 hecc (by omega)
        · exfalso
          exact false_of_diam_ge_four_self_centered h (by omega) hecc (by omega)

end WrittenOnTheWallII.GraphConjecture198a
