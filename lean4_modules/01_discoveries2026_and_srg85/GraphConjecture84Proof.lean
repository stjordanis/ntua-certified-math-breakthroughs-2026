/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tier 1 Machine-Checked Complete Proof of `WrittenOnTheWallII.GraphConjecture84`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture84.lean`
(tagged `@[category research open, AMS 5]`):

For any finite nontrivial simple connected graph `G` with positive minimum degree `δ(G) > 0`,
$$\frac{2 \cdot \mathrm{rad}(G)}{\delta(G)} \le \mathrm{tree}(G),$$
where `tree(G) = largestInducedTreeSize G` is the number of vertices in a largest induced
subtree of `G`, `rad(G) = G.radius.toNat` is the radius, and `δ(G) = G.minDegree` is the
minimum degree.

## Proof Architecture
1. **Fan Chung's Induced Tree Bound (Erdős–Saks–Sós 1986, Theorem 2.2)**
   (`chung_induced_tree_bound`): Every finite connected graph `G` satisfies
   `2 * G.radius.toNat - 1 ≤ largestInducedTreeSize G`.
2. **Tree Radius-Order Bound** (`two_mul_radius_le_card_of_isTree`): Every finite tree `G`
   satisfies `2 * G.radius.toNat ≤ Fintype.card α`.
3. **Cut-Vertex Induced Tree Theorem (Gebendorfer)**
   (`two_mul_radius_le_largestInducedTreeSize_of_hasCutVertex`): Every finite connected graph `G`
   possessing a cut vertex satisfies `2 * G.radius.toNat ≤ largestInducedTreeSize G`.
4. **Verbatim Closure of `WrittenOnTheWallII.GraphConjecture84.conjecture84`**:
   - If `δ(G) ≥ 2`, a radial shortest path gives `tree(G) ≥ rad(G) + 1 > 2 * rad(G) / δ(G)`.
   - If `δ(G) = 1` and `|V| = 2`, `G ≅ K_2` gives `rad(G) = 1`, `tree(G) = 2`.
   - If `δ(G) = 1` and `|V| ≥ 3`, the unique neighbor of a degree-1 vertex is a cut vertex, so
     the Cut-Vertex Theorem gives `tree(G) ≥ 2 * rad(G)`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms.
-/

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.style.longLine false

namespace Discoveries2026.GraphConjecture84Proof

open SimpleGraph

/-! ## Section 1: Verbatim Definitions & Induced-Tree / Metric Utilities -/

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree`. -/
noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

omit [DecidableEq α] in
/-- The order of any induced tree is bounded by `largestInducedTreeSize`. -/
lemma card_le_largestInducedTreeSize {G : SimpleGraph α} {s : Finset α}
    (hs : (G.induce (s : Set α)).IsTree) :
    s.card ≤ largestInducedTreeSize G := by
  unfold largestInducedTreeSize
  apply le_csSup
  · refine ⟨Fintype.card α, ?_⟩
    intro n hn
    obtain ⟨t, rfl, _⟩ := hn
    exact Finset.card_le_univ t
  · exact ⟨s, rfl, hs⟩

omit [DecidableEq α] in
/-- Every finite graph with a vertex has an induced tree of order at least 1. -/
lemma one_le_largestInducedTreeSize (G : SimpleGraph α) [Nonempty α] :
    1 ≤ largestInducedTreeSize G := by
  classical
  let x : α := Classical.choice (inferInstance : Nonempty α)
  let s : Finset α := {x}
  have hs : (s : Set α) = {x} := by simp [s]
  have hT : (G.induce (s : Set α)).IsTree := by
    rw [hs]
    have : Nonempty ↥({x} : Set α) := ⟨⟨x, by simp⟩⟩
    have : Subsingleton ↥({x} : Set α) := ⟨fun a b => by
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp a.property).trans
        (Set.mem_singleton_iff.mp b.property).symm⟩
    exact IsTree.of_subsingleton
  simpa [s] using card_le_largestInducedTreeSize hT

omit [Fintype α] in
/-- Attaching a new vertex along its unique neighbor in an induced tree gives a larger
induced tree. -/
lemma induce_insert_of_unique_adj {G : SimpleGraph α} {s : Finset α} {z a : α}
    (hT : (G.induce (s : Set α)).IsTree)
    (_hz : z ∉ s) (ha : a ∈ s) (hza : G.Adj z a)
    (huniq : ∀ ⦃b : α⦄, b ∈ s → G.Adj z b → b = a) :
    (G.induce ((insert z s : Finset α) : Set α)).IsTree := by
  classical
  constructor
  · have hsconn : (G.induce (s : Set α)).Preconnected := hT.connected.preconnected
    have hzconn : (G.induce ({z} : Set α)).Preconnected := .of_subsingleton
    have hconn := connected_induce_union (v := z) (w := a) (s := ({z} : Set α))
      (t := (s : Set α)) hzconn hsconn (by simp) (by simpa using ha) hza
    rw [Finset.coe_insert]
    simpa only [Set.singleton_union] using hconn
  · intro v c hc
    let e : G.induce ((insert z s : Finset α) : Set α) ↪g G :=
      SimpleGraph.Embedding.induce _
    let q : G.Walk (e v) (e v) := c.map e.toHom
    have hq : q.IsCycle := (Walk.isCycle_map_iff_of_injective e.injective).2 hc
    have hq_mem (w : α) (hw : w ∈ q.support) : w ∈ insert z s := by
      dsimp [q] at hw
      rw [Walk.support_map] at hw
      obtain ⟨w', _, rfl⟩ := List.mem_map.mp hw
      exact w'.property
    by_cases hzq : z ∈ q.support
    · let r : G.Walk z z := q.rotate z hzq
      have hr : r.IsCycle := hq.rotate hzq
      have hrsnd : r.snd ∈ q.support := by
        apply (q.mem_support_rotate_iff z hzq).mp
        simpa only [r] using r.getVert_mem_support 1
      have hrpen : r.penultimate ∈ q.support := by
        apply (q.mem_support_rotate_iff z hzq).mp
        simpa only [r] using r.getVert_mem_support (r.length - 1)
      have hadj_snd : G.Adj z r.snd := r.adj_snd hr.not_nil
      have hadj_pen : G.Adj z r.penultimate := (r.adj_penultimate hr.not_nil).symm
      have hsnd : r.snd ∈ s := by
        rcases Finset.mem_insert.mp (hq_mem _ hrsnd) with heq | hmem
        · exact (hadj_snd.ne heq.symm).elim
        · exact hmem
      have hpen : r.penultimate ∈ s := by
        rcases Finset.mem_insert.mp (hq_mem _ hrpen) with heq | hmem
        · exact (hadj_pen.ne heq.symm).elim
        · exact hmem
      exact hr.snd_ne_penultimate <|
        (huniq hsnd hadj_snd).trans (huniq hpen hadj_pen).symm
    · have hqs : ∀ w ∈ q.support, w ∈ (s : Set α) := by
        intro w hw
        rcases Finset.mem_insert.mp (hq_mem w hw) with heq | hmem
        · subst w; exact (hzq hw).elim
        · simpa using hmem
      let qi := q.induce (s : Set α) hqs
      have hqi : qi.IsCycle := by
        apply (Walk.isCycle_map_iff_of_injective
          (f := (SimpleGraph.Embedding.induce (G := G) (s : Set α)).toHom)
          (SimpleGraph.Embedding.induce (G := G) (s : Set α)).injective).mp
        rw [show qi.map (SimpleGraph.Embedding.induce (G := G) (s : Set α)).toHom = q from
          Walk.map_induce q hqs]
        exact hq
      exact hT.isAcyclic qi hqi

omit [Fintype α] in
/-- A shortest walk induces a tree on its support. -/
lemma induce_support_isTree_of_length_eq_dist {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) :
    (G.induce (p.support.toFinset : Set α)).IsTree := by
  induction p with
  | @nil u =>
      have hset : (↑(Walk.nil : G.Walk u u).support.toFinset : Set α) = {u} := by
        ext; simp
      rw [hset]
      have : Nonempty ↥({u} : Set α) := ⟨⟨u, by simp⟩⟩
      have : Subsingleton ↥({u} : Set α) := ⟨fun a b => by
        apply Subtype.ext
        exact (Set.mem_singleton_iff.mp a.property).trans
          (Set.mem_singleton_iff.mp b.property).symm⟩
      exact IsTree.of_subsingleton
  | @cons u v w huv p ih =>
      have hptail : p.length = G.dist v w :=
        length_eq_dist_of_subwalk hp (Walk.isSubwalk_cons p huv)
      have hT := ih hptail
      have hpath : (p.cons huv).IsPath :=
        (p.cons huv).isPath_of_length_eq_dist hp
      have hu_not : u ∉ p.support.toFinset := by
        simpa using (List.nodup_cons.mp hpath.support_nodup).1
      have huniq : ∀ ⦃b : α⦄, b ∈ p.support.toFinset → G.Adj u b → b = v := by
        intro b hb hub
        have hbmem : b ∈ p.support := by simpa using hb
        obtain ⟨i, hi, hib⟩ := List.mem_iff_getElem.mp hbmem
        have hget : p.getVert i = b := by
          rw [← p.support_getElem_eq_getVert hi, hib]
        have hi_le : i ≤ p.length := by
          have hlen := p.length_support; omega
        have hub' : G.Adj u (p.getVert i) := by simpa [hget] using hub
        let r : G.Walk u w := (p.drop i).cons hub'
        have hdistle : G.dist u w ≤ r.length := G.dist_le r
        have hlen : (p.cons huv).length ≤ r.length := by simpa [hp] using hdistle
        have hi0 : i = 0 := by
          simp only [Walk.length_cons, r, Walk.drop_length] at hlen
          omega
        subst i
        simpa using hget.symm
      have hsupp : (Walk.cons huv p).support.toFinset = insert u p.support.toFinset := by simp
      rw [hsupp]
      exact induce_insert_of_unique_adj hT hu_not (by simp) huv huniq

omit [Fintype α] [DecidableEq α] in
/-- Induced tree lifts from an induced subgraph `G.induce S` back to `G`. -/
lemma isTree_induce_map_subtype {G : SimpleGraph α} {S : Set α}
    {t : Finset S} (ht : ((G.induce S).induce (t : Set S)).IsTree) :
    (G.induce ((t.map (Function.Embedding.subtype (· ∈ S)) : Finset α) : Set α)).IsTree := by
  let t' : Finset α := t.map (Function.Embedding.subtype (· ∈ S))
  have mem_t' : ∀ y : α, y ∈ t' ↔ ∃ (hyS : y ∈ S), (⟨y, hyS⟩ : S) ∈ t := by
    intro y
    simp only [t', Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨a, haS, hat, rfl⟩; exact ⟨haS, hat⟩
    · rintro ⟨hyS, hyt⟩; exact ⟨y, hyS, hyt, rfl⟩
  let φ : ((G.induce S).induce (t : Set S)) ≃g (G.induce (t' : Set α)) :=
    { toFun := fun x => ⟨x.1.1, (mem_t' x.1.1).mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y =>
        have h := (mem_t' y.1).mp y.2
        ⟨⟨y.1, h.choose⟩, h.choose_spec⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by ext; rfl
      map_rel_iff' := fun {x y} => Iff.rfl }
  exact φ.isTree_iff.mp ht

omit [DecidableEq α] in
/-- Passing to an induced subgraph does not increase `largestInducedTreeSize`. -/
lemma largestInducedTreeSize_induce_le (G : SimpleGraph α) (S : Set α) [Fintype S] :
    largestInducedTreeSize (G.induce S) ≤ largestInducedTreeSize G := by
  classical
  unfold largestInducedTreeSize
  set A : Set ℕ := { n | ∃ s : Finset S, s.card = n ∧ ((G.induce S).induce (s : Set S)).IsTree }
  by_cases hne : A.Nonempty
  · apply csSup_le hne
    rintro n ⟨t, rfl, ht⟩
    have ht' := isTree_induce_map_subtype ht
    have hcard : (t.map (Function.Embedding.subtype (· ∈ S))).card = t.card :=
      Finset.card_map _
    rw [← hcard]
    exact card_le_largestInducedTreeSize ht'
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-! ### Metric, Walk & Radius Helpers for Finite Connected Graphs -/

omit [Fintype α] [DecidableEq α] in
lemma walk_getVert_take {G : SimpleGraph α} {u v : α} (p : G.Walk u v)
    {i j : ℕ} (hij : i ≤ j) :
    (p.take j).getVert i = p.getVert i := by
  rw [Walk.take_getVert, min_eq_right hij]

omit [Fintype α] [DecidableEq α] in
lemma walk_support_take_subset {G : SimpleGraph α} {u v : α} (p : G.Walk u v) (n : ℕ) :
    ∀ x ∈ (p.take n).support, x ∈ p.support :=
  fun _ hx => (Walk.isSubwalk_take p n).support_subset hx

omit [Fintype α] [DecidableEq α] in
lemma walk_support_drop_subset {G : SimpleGraph α} {u v : α} (p : G.Walk u v) (n : ℕ) :
    ∀ x ∈ (p.drop n).support, x ∈ p.support :=
  fun _ hx => (Walk.isSubwalk_drop p n).support_subset hx

omit [Fintype α] [DecidableEq α] in
lemma edist_eq_coe_dist {G : SimpleGraph α} (hG : G.Connected) (u v : α) :
    G.edist u v = (G.dist u v : ℕ∞) := by
  have hne : G.edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG u v)
  rw [SimpleGraph.dist, ENat.natCast_toNat hne]

omit [DecidableEq α] in
lemma radius_eq_coe_toNat {G : SimpleGraph α} (hG : G.Connected) :
    G.radius = (G.radius.toNat : ℕ∞) := by
  have : Nonempty α := hG.nonempty
  have hne : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr hG
  exact (ENat.natCast_toNat hne).symm

omit [DecidableEq α] in
lemma exists_dist_ge_radius {G : SimpleGraph α} (hG : G.Connected) (u : α) :
    ∃ v : α, G.radius.toNat ≤ G.dist u v := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  refine ⟨v, ?_⟩
  have hle : G.radius ≤ G.edist u v := hv ▸ G.radius_le_eccent
  rw [radius_eq_coe_toNat hG, edist_eq_coe_dist hG] at hle
  exact Nat.cast_le.mp hle

omit [DecidableEq α] in
lemma exists_center_forall_dist_le {G : SimpleGraph α} (hG : G.Connected) :
    ∃ c : α, ∀ v : α, G.dist c v ≤ G.radius.toNat := by
  have : Nonempty α := hG.nonempty
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  refine ⟨c, fun v => ?_⟩
  have hle : G.edist c v ≤ G.radius := hc ▸ G.edist_le_eccent
  rw [edist_eq_coe_dist hG, radius_eq_coe_toNat hG] at hle
  exact Nat.cast_le.mp hle

omit [DecidableEq α] in
lemma radius_le_of_forall_dist_le {G : SimpleGraph α} (hG : G.Connected)
    (c : α) (k : ℕ) (hk : ∀ v : α, G.dist c v ≤ k) :
    G.radius.toNat ≤ k := by
  have hle : G.radius ≤ (k : ℕ∞) := by
    calc G.radius ≤ G.eccent c := G.radius_le_eccent
      _ ≤ (k : ℕ∞) := by
        rw [G.eccent_le_iff]
        intro v
        rw [edist_eq_coe_dist hG]
        exact Nat.cast_le.mpr (hk v)
  rw [radius_eq_coe_toNat hG] at hle
  exact Nat.cast_le.mp hle

omit [DecidableEq α] in
lemma le_radius_of_forall_exists_dist_ge {G : SimpleGraph α} (hG : G.Connected)
    (k : ℕ) (hk : ∀ u : α, ∃ v : α, k ≤ G.dist u v) :
    k ≤ G.radius.toNat := by
  have : Nonempty α := hG.nonempty
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  obtain ⟨v, hv⟩ := hk c
  have hle : (k : ℕ∞) ≤ G.radius := by
    calc (k : ℕ∞) ≤ (G.dist c v : ℕ∞) := Nat.cast_le.mpr hv
      _ = G.edist c v := (edist_eq_coe_dist hG c v).symm
      _ ≤ G.eccent c := G.edist_le_eccent
      _ = G.radius := hc
  rw [radius_eq_coe_toNat hG] at hle
  exact Nat.cast_le.mp hle

omit [Fintype α] [DecidableEq α] in
lemma dist_le_dist_induce {G : SimpleGraph α} {S : Set α} {x y : S}
    (hreach : (G.induce S).Reachable x y) :
    G.dist x.1 y.1 ≤ (G.induce S).dist x y := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  let q : G.Walk x.1 y.1 := p.map (SimpleGraph.Embedding.induce S).toHom
  calc G.dist x.1 y.1 ≤ q.length := G.dist_le q
    _ = p.length := Walk.length_map _ p
    _ = (G.induce S).dist x y := hp

omit [DecidableEq α] in
/-- Any two vertices in a connected graph yield an induced tree of order `dist u v + 1`. -/
lemma dist_add_one_le_largestInducedTreeSize {G : SimpleGraph α}
    (hG : G.Connected) (u v : α) :
    G.dist u v + 1 ≤ largestInducedTreeSize G := by
  classical
  obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist u v
  have hT := induce_support_isTree_of_length_eq_dist p hp_len
  have hcard : p.support.toFinset.card = G.dist u v + 1 := by
    rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
  simpa [hcard] using card_le_largestInducedTreeSize hT

omit [Fintype α] [DecidableEq α] in
/-- Shortest-walk distance to an intermediate vertex: `dist u (p.getVert i) = i`. -/
lemma dist_getVert_of_length_eq_dist {G : SimpleGraph α} (hG : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have hle1 : G.dist u (p.getVert i) ≤ i := by
    have htake : (p.take i).length = i := by
      rw [Walk.take_length, Nat.min_eq_left hi]
    exact (G.dist_le (p.take i)).trans_eq htake
  have hle2 : G.dist (p.getVert i) v ≤ p.length - i := by
    have hdrop : (p.drop i).length = p.length - i := Walk.drop_length p i
    exact (G.dist_le (p.drop i)).trans_eq hdrop
  have htri : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v :=
    hG.dist_triangle
  omega

omit [Fintype α] [DecidableEq α] in
/-- Shortest-walk distance to the end vertex: `dist (p.getVert i) v = p.length - i`. -/
lemma dist_getVert_end_of_length_eq_dist {G : SimpleGraph α} (hG : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist (p.getVert i) v = p.length - i := by
  have h1 := dist_getVert_of_length_eq_dist hG p hp hi
  have hle2 : G.dist (p.getVert i) v ≤ p.length - i := by
    have hdrop : (p.drop i).length = p.length - i := Walk.drop_length p i
    exact (G.dist_le (p.drop i)).trans_eq hdrop
  have htri : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v :=
    hG.dist_triangle
  omega

omit [Fintype α] [DecidableEq α] in
/-- Distance between two vertices on a shortest walk equals `j - i` for `i ≤ j ≤ p.length`. -/
lemma dist_getVert_getVert_of_length_eq_dist {G : SimpleGraph α} (hG : G.Connected) {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have htake_len : (p.take j).length = j := by
    rw [Walk.take_length, Nat.min_eq_left hj]
  have htake_dist : (p.take j).length = G.dist u (p.getVert j) := by
    rw [htake_len, dist_getVert_of_length_eq_dist hG p hp hj]
  have hget : (p.take j).getVert i = p.getVert i := walk_getVert_take p hij
  have hi_take : i ≤ (p.take j).length := by omega
  have h := dist_getVert_end_of_length_eq_dist hG (p.take j) htake_dist hi_take
  rw [hget, htake_len] at h
  exact h

lemma connected_of_preconnected_nonempty {α : Type*} {G : SimpleGraph α}
    (hpre : G.Preconnected) (hne : Nonempty α) : G.Connected :=
  @SimpleGraph.Connected.mk _ G hpre hne

lemma walk_length_induce {α : Type*} {G : SimpleGraph α} {S : Set α} {u v : α}
    (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) :
    (p.induce S hp).length = p.length := by
  calc (p.induce S hp).length
      = ((p.induce S hp).map (SimpleGraph.Embedding.induce S).toHom).length :=
        (Walk.length_map _ _).symm
    _ = p.length := congrArg Walk.length (Walk.map_induce p hp)

lemma mem_of_mem_support_map_induce {α : Type*} {G : SimpleGraph α} {S : Set α}
    {x y : S} (p : (G.induce S).Walk x y) {w : α}
    (hw : w ∈ (p.map (SimpleGraph.Embedding.induce S).toHom).support) : w ∈ S := by
  rw [Walk.support_map] at hw
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
  exact u.2

omit [DecidableEq α] in
/-- Every finite connected nontrivial graph has a non-cut-vertex (a vertex whose deletion
leaves a connected graph). -/
lemma exists_non_cut_vertex [Nontrivial α] {G : SimpleGraph α} (hG : G.Connected) :
    ∃ x : α, (G.induce ({x}ᶜ : Set α)).Connected := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image Finset.univ (fun v => G.dist a v)
    ⟨a, Finset.mem_univ a⟩
  have hxa : x ≠ a := by
    intro h
    have hpos : 0 < G.dist a b := hG.pos_dist_of_ne hab
    have hle := hxmax b (Finset.mem_univ b)
    rw [h, G.dist_self] at hle
    omega
  refine ⟨x, ?_⟩
  have ha_mem : a ∈ ({x}ᶜ : Set α) := by simp [Ne.symm hxa]
  have hreach_a : ∀ y : ↥({x}ᶜ : Set α), (G.induce ({x}ᶜ : Set α)).Reachable ⟨a, ha_mem⟩ y := by
    intro y
    obtain ⟨p, _, hp_len⟩ := hG.exists_path_of_dist a y.1
    have hx_not : x ∉ p.support := by
      intro hxmem
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxmem
      have hget : p.getVert i = x := by rw [← p.support_getElem_eq_getVert hi, hix]
      have hi_le : i ≤ p.length := by have := p.length_support; omega
      have hdist_x : G.dist a x = i := hget ▸ dist_getVert_of_length_eq_dist hG p hp_len hi_le
      have hy_le : G.dist a y.1 ≤ G.dist a x := hxmax y.1 (Finset.mem_univ y.1)
      have hi_eq : i = p.length := by omega
      have hlast : p.getVert p.length = y.1 := Walk.getVert_length p
      have hxy : x = y.1 := hget.symm.trans (by rw [hi_eq, hlast])
      exact y.2 (by simp [hxy])
    have hp_in : ∀ w ∈ p.support, w ∈ ({x}ᶜ : Set α) := by
      intro w hw hwx
      rw [Set.mem_singleton_iff] at hwx
      exact hx_not (hwx ▸ hw)
    exact ⟨p.induce ({x}ᶜ : Set α) hp_in⟩
  exact connected_of_preconnected_nonempty (fun u v => (hreach_a u).symm.trans (hreach_a v))
    ⟨⟨a, ha_mem⟩⟩

end Definitions


/-! ## Section 2: Fan Chung's Theorem (Erdős–Saks–Sós 1986, Theorem 2.2) -/

section ChungTheorem

/-- **Fan Chung's Theorem (1986):** Every finite connected graph `G` has an induced tree of order
at least `2 * G.radius.toNat - 1`. -/
theorem chung_induced_tree_bound :
    ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      Fintype.card α ≤ n → G.Connected →
      2 * G.radius.toNat - 1 ≤ largestInducedTreeSize G := by
  intro n
  induction n with
  | zero =>
      intro α _ _ G hcard hG
      have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hG.nonempty
      omega
  | succ n ih =>
      intro α _ _ G hcard hG
      classical
      have : Nonempty α := hG.nonempty
      set r := G.radius.toNat
      by_cases hr1 : r ≤ 1
      · have h1 := one_le_largestInducedTreeSize G
        omega
      have hr2 : 2 ≤ r := by omega
      have hnt : Nontrivial α := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        have hr0 : G.radius = 0 := G.radius_eq_zero_iff.mpr ⟨hG.nonempty, h⟩
        have : r = 0 := by simp [r, hr0]
        omega
      by_cases hr_eq2 : r = 2
      · obtain ⟨c, _⟩ := exists_center_forall_dist_le hG
        obtain ⟨w, hw⟩ := exists_dist_ge_radius hG c
        have hbound := dist_add_one_le_largestInducedTreeSize hG c w
        omega
      have hr3 : 3 ≤ r := by omega
      obtain ⟨vr, hHconn⟩ := exists_non_cut_vertex hG
      let S : Set α := {vr}ᶜ
      let H := G.induce S
      have hScard : Fintype.card S ≤ n := by
        have hcard_eq : Fintype.card S = Fintype.card α - 1 := by
          change Fintype.card {x : α // x ≠ vr} = Fintype.card α - 1
          rw [Fintype.card_subtype_compl]
          have : Fintype.card {x : α // x = vr} = 1 := Fintype.card_unique
          omega
        omega
      by_cases hHrad : r ≤ H.radius.toNat
      · have hIH := ih H hScard hHconn
        have hmono : largestInducedTreeSize H ≤ largestInducedTreeSize G :=
          largestInducedTreeSize_induce_le G S
        omega
      have hHrad_le : H.radius.toNat ≤ r - 1 := by omega
      obtain ⟨cH, hcH⟩ := exists_center_forall_dist_le hHconn
      let u0 : α := cH.1
      have hu0_dist_H : ∀ w : α, w ≠ vr → G.dist u0 w ≤ r - 1 := by
        intro w hw
        have hwS : w ∈ S := by simpa [S] using hw
        calc G.dist u0 w ≤ H.dist cH ⟨w, hwS⟩ := dist_le_dist_induce (hHconn cH ⟨w, hwS⟩)
          _ ≤ H.radius.toNat := hcH ⟨w, hwS⟩
          _ ≤ r - 1 := hHrad_le
      have hu0_vr_ge : r ≤ G.dist u0 vr := by
        obtain ⟨w, hw⟩ := exists_dist_ge_radius hG u0
        by_cases hwv : w = vr
        · exact hwv ▸ hw
        · have := hu0_dist_H w hwv
          omega
      have hu0_vr_le : G.dist u0 vr ≤ r := by
        obtain ⟨p⟩ := hG u0 vr
        have hne : u0 ≠ vr := by
          intro heq
          have : G.dist u0 vr = 0 := by simp [heq]
          omega
        have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne hne
        let y := p.penultimate
        have hy_adj : G.Adj y vr := p.adj_penultimate hnotnil
        have hy_ne : y ≠ vr := hy_adj.ne
        have hdy : G.dist u0 y ≤ r - 1 := hu0_dist_H y hy_ne
        have htri : G.dist u0 vr ≤ G.dist u0 y + G.dist y vr := hG.dist_triangle
        have h1 : G.dist y vr = 1 := G.dist_eq_one_iff_adj.mpr hy_adj
        omega
      have hu0_vr : G.dist u0 vr = r := le_antisymm hu0_vr_le hu0_vr_ge
      obtain ⟨P, hP_path, hP_len⟩ := hG.exists_path_of_dist u0 vr
      have hP_r : P.length = r := hP_len.trans hu0_vr
      let u : ℕ → α := fun i => P.getVert i
      have hu0_eq : u 0 = u0 := Walk.getVert_zero P
      have hur_eq : u r = vr := by rw [← hP_r]; exact Walk.getVert_length P
      have hdist_u0_u : ∀ i ≤ r, G.dist u0 (u i) = i := fun i hi =>
        dist_getVert_of_length_eq_dist hG P hP_len (by omega)
      have hdist_u_vr : ∀ i ≤ r, G.dist (u i) vr = r - i := fun i hi => by
        have h := dist_getVert_end_of_length_eq_dist hG P hP_len (i := i) (by omega)
        rwa [hP_r] at h
      have hdist_u_u : ∀ i j, i ≤ j → j ≤ r → G.dist (u i) (u j) = j - i := fun i j hij hj =>
        dist_getVert_getVert_of_length_eq_dist hG P hP_len hij (by omega)
      obtain ⟨z, hz_ge⟩ := exists_dist_ge_radius hG (u 2)
      have hz_ne_vr : z ≠ vr := by
        intro heq
        subst heq
        have := hdist_u_vr 2 (by omega)
        omega
      set k := G.dist u0 z
      have hk_le : k ≤ r - 1 := hu0_dist_H z hz_ne_vr
      have hk_ge : r - 2 ≤ k := by
        have htri : G.dist (u 2) z ≤ G.dist (u 2) u0 + G.dist u0 z := hG.dist_triangle
        have h20 : G.dist (u 2) u0 = 2 := by
          rw [G.dist_comm]; exact hdist_u0_u 2 (by omega)
        omega
      have hk_pos : 1 ≤ k := by omega
      obtain ⟨Q, _, hQ_len⟩ := hG.exists_path_of_dist u0 z
      let w : ℕ → α := fun j => Q.getVert j
      have hw0_eq : w 0 = u0 := Walk.getVert_zero Q
      have hdist_u0_w : ∀ j ≤ k, G.dist u0 (w j) = j := fun j hj =>
        dist_getVert_of_length_eq_dist hG Q hQ_len (by omega)
      have hdist_w_z : ∀ j ≤ k, G.dist (w j) z = k - j := fun j hj => by
        have h := dist_getVert_end_of_length_eq_dist hG Q hQ_len (i := j) (by omega)
        rwa [hQ_len] at h
      have hdisj : ∀ i, 1 ≤ i → i ≤ r → ∀ j, 1 ≤ j → j ≤ k → u i ≠ w j := by
        intro i hi1 hir j hj1 hjk heq
        have hij : i = j := by
          have h1 := hdist_u0_u i hir
          have h2 := hdist_u0_w j hjk
          rw [heq] at h1
          omega
        subst hij
        have htri : G.dist (u 2) z ≤ G.dist (u 2) (u i) + G.dist (w i) z := by
          rw [← heq]; exact hG.dist_triangle
        have hdwz := hdist_w_z i hjk
        by_cases hi2 : i = 1
        · subst hi2
          have h21 : G.dist (u 2) (u 1) = 1 := by
            rw [G.dist_comm]; exact hdist_u_u 1 2 (by omega) (by omega)
          omega
        · have h2i : G.dist (u 2) (u i) = i - 2 := hdist_u_u 2 i (by omega) hir
          omega
      have hno_adj_ge2 : ∀ i, 2 ≤ i → i ≤ r → ∀ j, 1 ≤ j → j ≤ k → ¬ G.Adj (u i) (w j) := by
        intro i hi2 hir j hj1 hjk hadj
        have h1 : G.dist (u 2) z ≤ G.dist (u 2) (u i) + 1 + G.dist (w j) z := by
          calc G.dist (u 2) z ≤ G.dist (u 2) (u i) + G.dist (u i) z := hG.dist_triangle
            _ ≤ G.dist (u 2) (u i) + (G.dist (u i) (w j) + G.dist (w j) z) :=
                Nat.add_le_add_left hG.dist_triangle _
            _ = G.dist (u 2) (u i) + 1 + G.dist (w j) z := by
                rw [G.dist_eq_one_iff_adj.mpr hadj]; omega
        have h2 : G.dist u0 vr ≤ G.dist u0 (w j) + 1 + G.dist (u i) vr := by
          calc G.dist u0 vr ≤ G.dist u0 (w j) + G.dist (w j) vr := hG.dist_triangle
            _ ≤ G.dist u0 (w j) + (G.dist (w j) (u i) + G.dist (u i) vr) :=
                Nat.add_le_add_left hG.dist_triangle _
            _ = G.dist u0 (w j) + 1 + G.dist (u i) vr := by
                rw [G.dist_eq_one_iff_adj.mpr hadj.symm]; omega
        have h2i := hdist_u_u 2 i hi2 hir
        have hdwz := hdist_w_z j hjk
        have hdu0w := hdist_u0_w j hjk
        have hduvr := hdist_u_vr i hir
        omega
      have hno_adj_1 : ∀ j, 2 ≤ j → j ≤ k → ¬ G.Adj (u 1) (w j) := by
        intro j hj2 hjk hadj
        have h1 : G.dist (u 2) z ≤ G.dist (u 2) (u 1) + 1 + G.dist (w j) z := by
          calc G.dist (u 2) z ≤ G.dist (u 2) (u 1) + G.dist (u 1) z := hG.dist_triangle
            _ ≤ G.dist (u 2) (u 1) + (G.dist (u 1) (w j) + G.dist (w j) z) :=
                Nat.add_le_add_left hG.dist_triangle _
            _ = G.dist (u 2) (u 1) + 1 + G.dist (w j) z := by
                rw [G.dist_eq_one_iff_adj.mpr hadj]; omega
        have h21 : G.dist (u 2) (u 1) = 1 := by
          rw [G.dist_comm]; exact hdist_u_u 1 2 (by omega) (by omega)
        have hdwz := hdist_w_z j hjk
        omega
      have hw_ne_lt : ∀ m j, m < j → j ≤ k → w j ≠ w m := by
        intro m j hmj hjk heq
        have h1 := hdist_u0_w j hjk
        have h2 := hdist_u0_w m (by omega)
        rw [heq] at h1; omega
      have hw_adj_lt : ∀ m j, m < j → j ≤ k → G.Adj (w j) (w m) → m + 1 = j := by
        intro m j hmj hjk hadj
        have htri : G.dist u0 (w j) ≤ G.dist u0 (w m) + G.dist (w m) (w j) := hG.dist_triangle
        have h1 := hdist_u0_w j hjk
        have h2 := hdist_u0_w m (by omega)
        rw [G.dist_eq_one_iff_adj.mpr hadj.symm] at htri
        omega
      have hw_adj_prev : ∀ j, 1 ≤ j → j ≤ k → G.Adj (w j) (w (j - 1)) := by
        intro j hj1 hjk
        have h := Q.adj_getVert_succ (i := j - 1) (by omega)
        have hsub : j - 1 + 1 = j := by omega
        rw [hsub] at h
        exact h.symm
      by_cases hadj11 : G.Adj (u 1) (w 1)
      · have hk_eq : k = r - 1 := by
          have h1 : G.dist (u 2) z ≤ G.dist (u 2) (u 1) + 1 + G.dist (w 1) z := by
            calc G.dist (u 2) z ≤ G.dist (u 2) (u 1) + G.dist (u 1) z := hG.dist_triangle
              _ ≤ G.dist (u 2) (u 1) + (G.dist (u 1) (w 1) + G.dist (w 1) z) :=
                  Nat.add_le_add_left hG.dist_triangle _
              _ = G.dist (u 2) (u 1) + 1 + G.dist (w 1) z := by
                  rw [G.dist_eq_one_iff_adj.mpr hadj11]; omega
          have h21 : G.dist (u 2) (u 1) = 1 := by
            rw [G.dist_comm]; exact hdist_u_u 1 2 (by omega) (by omega)
          have hdwz := hdist_w_z 1 hk_pos
          omega
        let P1 := P.drop 1
        have hP1_len : P1.length = G.dist (u 1) vr := by
          have hlen : P1.length = r - 1 := by simp [P1, hP_r]
          rw [hlen, hdist_u_vr 1 (by omega)]
        have hP1_tree : (G.induce (P1.support.toFinset : Set α)).IsTree :=
          induce_support_isTree_of_length_eq_dist P1 hP1_len
        have hP1_path : P1.IsPath := P1.isPath_of_length_eq_dist hP1_len
        have hP1_card : P1.support.toFinset.card = r := by
          rw [List.toFinset_card_of_nodup hP1_path.support_nodup, Walk.length_support]
          simp [P1, hP_r]; omega
        have hP1_mem : ∀ x, x ∈ P1.support.toFinset ↔ ∃ i, 1 ≤ i ∧ i ≤ r ∧ u i = x := by
          intro x
          rw [List.mem_toFinset]
          constructor
          · intro hx
            obtain ⟨t, ht, htx⟩ := List.mem_iff_getElem.mp hx
            have ht_le : t ≤ P1.length := by have := P1.length_support; omega
            have hget : P1.getVert t = x := by rw [← P1.support_getElem_eq_getVert ht, htx]
            have hget' : u (1 + t) = x := by
              dsimp [u]; rw [← Walk.drop_getVert P 1 t]; exact hget
            refine ⟨1 + t, by omega, ?_, hget'⟩
            have : P1.length = r - 1 := by simp [P1, hP_r]
            omega
          · rintro ⟨i, hi1, hir, rfl⟩
            have hget : P1.getVert (i - 1) = u i := by
              dsimp [P1, u]
              rw [Walk.drop_getVert P 1 (i - 1), show 1 + (i - 1) = i by omega]
            rw [← hget]
            exact P1.getVert_mem_support (i - 1)
        let Sset : ℕ → Finset α := fun m =>
          P1.support.toFinset ∪ (Finset.Icc 1 m).image w
        have hbuild : ∀ m ≤ k, (G.induce (Sset m : Set α)).IsTree ∧ (Sset m).card = r + m := by
          intro m
          induction m with
          | zero =>
              intro _
              have hS0 : Sset 0 = P1.support.toFinset := by simp [Sset]
              rw [hS0]; exact ⟨hP1_tree, by omega⟩
          | succ m ihm =>
              intro hm
              obtain ⟨hTm, hcardm⟩ := ihm (by omega)
              have hSm_eq : Sset (m + 1) = insert (w (m + 1)) (Sset m) := by
                ext x
                simp only [Sset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
                  Finset.mem_insert]
                constructor
                · rintro (hx | ⟨j, ⟨hj1, hjm⟩, rfl⟩)
                  · exact Or.inr (Or.inl hx)
                  · by_cases hje : j = m + 1
                    · exact Or.inl (by rw [hje])
                    · exact Or.inr (Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩)
                · rintro (rfl | hx | ⟨j, ⟨hj1, hjm⟩, rfl⟩)
                  · exact Or.inr ⟨m + 1, ⟨by omega, le_rfl⟩, rfl⟩
                  · exact Or.inl hx
                  · exact Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩
              have hw_not_mem : w (m + 1) ∉ Sset m := by
                simp only [Sset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or]
                refine ⟨?_, ?_⟩
                · intro hmem
                  obtain ⟨i, hi1, hir, hiq⟩ := (hP1_mem _).mp hmem
                  exact hdisj i hi1 hir (m + 1) (by omega) hm hiq
                · rintro ⟨j, ⟨hj1, hjm⟩, hjq⟩
                  exact hw_ne_lt j (m + 1) (by omega) hm hjq.symm
              rw [hSm_eq]
              refine ⟨?_, ?_⟩
              · by_cases hm0 : m = 0
                · subst hm0
                  refine induce_insert_of_unique_adj hTm hw_not_mem ?_ hadj11.symm ?_
                  · simp only [Sset, Finset.mem_union]
                    exact Or.inl ((hP1_mem (u 1)).mpr ⟨1, le_rfl, by omega, rfl⟩)
                  · intro b hb hadj
                    simp only [Sset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hb
                    rcases hb with hb | ⟨j, ⟨hj1, hj0⟩, _⟩
                    · obtain ⟨i, hi1, hir, rfl⟩ := (hP1_mem b).mp hb
                      by_cases hi_eq : i = 1
                      · rw [hi_eq]
                      · exact (hno_adj_ge2 i (by omega) hir 1 le_rfl hm hadj.symm).elim
                    · omega
                · have hm_ge1 : 1 ≤ m := by omega
                  refine induce_insert_of_unique_adj hTm hw_not_mem ?_
                    (by simpa using hw_adj_prev (m + 1) (by omega) hm) ?_
                  · simp only [Sset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
                    exact Or.inr ⟨m, ⟨hm_ge1, le_rfl⟩, rfl⟩
                  · intro b hb hadj
                    simp only [Sset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hb
                    rcases hb with hb | ⟨j, ⟨hj1, hjm⟩, rfl⟩
                    · obtain ⟨i, hi1, hir, rfl⟩ := (hP1_mem b).mp hb
                      by_cases hi_eq : i = 1
                      · subst hi_eq
                        exact (hno_adj_1 (m + 1) (by omega) hm hadj.symm).elim
                      · exact (hno_adj_ge2 i (by omega) hir (m + 1) (by omega) hm hadj.symm).elim
                    · have hj_eq := hw_adj_lt j (m + 1) (by omega) hm hadj
                      have : j = m := by omega
                      rw [this]
              · rw [Finset.card_insert_of_notMem hw_not_mem, hcardm]; omega
        obtain ⟨hTk, hcardk⟩ := hbuild k le_rfl
        have hbound := card_le_largestInducedTreeSize hTk
        omega
      · have hP_tree : (G.induce (P.support.toFinset : Set α)).IsTree :=
          induce_support_isTree_of_length_eq_dist P hP_len
        have hP_card : P.support.toFinset.card = r + 1 := by
          rw [List.toFinset_card_of_nodup hP_path.support_nodup, Walk.length_support, hP_r]
        have hP_mem : ∀ x, x ∈ P.support.toFinset ↔ ∃ i, i ≤ r ∧ u i = x := by
          intro x
          rw [List.mem_toFinset]
          constructor
          · intro hx
            obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
            have hi_le : i ≤ r := by have := P.length_support; omega
            have hget : u i = x := by dsimp [u]; rw [← P.support_getElem_eq_getVert hi, hix]
            exact ⟨i, hi_le, hget⟩
          · rintro ⟨i, hir, rfl⟩
            exact P.getVert_mem_support i
        let Sset : ℕ → Finset α := fun m =>
          P.support.toFinset ∪ (Finset.Icc 1 m).image w
        have hbuild : ∀ m ≤ k, (G.induce (Sset m : Set α)).IsTree ∧ (Sset m).card = r + 1 + m := by
          intro m
          induction m with
          | zero =>
              intro _
              have hS0 : Sset 0 = P.support.toFinset := by simp [Sset]
              rw [hS0]; exact ⟨hP_tree, by omega⟩
          | succ m ihm =>
              intro hm
              obtain ⟨hTm, hcardm⟩ := ihm (by omega)
              have hSm_eq : Sset (m + 1) = insert (w (m + 1)) (Sset m) := by
                ext x
                simp only [Sset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
                  Finset.mem_insert]
                constructor
                · rintro (hx | ⟨j, ⟨hj1, hjm⟩, rfl⟩)
                  · exact Or.inr (Or.inl hx)
                  · by_cases hje : j = m + 1
                    · exact Or.inl (by rw [hje])
                    · exact Or.inr (Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩)
                · rintro (rfl | hx | ⟨j, ⟨hj1, hjm⟩, rfl⟩)
                  · exact Or.inr ⟨m + 1, ⟨by omega, le_rfl⟩, rfl⟩
                  · exact Or.inl hx
                  · exact Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩
              have hw_not_mem : w (m + 1) ∉ Sset m := by
                simp only [Sset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or]
                refine ⟨?_, ?_⟩
                · intro hmem
                  obtain ⟨i, hir, hiq⟩ := (hP_mem _).mp hmem
                  by_cases hi0 : i = 0
                  · subst hi0
                    rw [hu0_eq, ← hw0_eq] at hiq
                    exact hw_ne_lt 0 (m + 1) (by omega) hm hiq.symm
                  · exact hdisj i (by omega) hir (m + 1) (by omega) hm hiq
                · rintro ⟨j, ⟨hj1, hjm⟩, hjq⟩
                  exact hw_ne_lt j (m + 1) (by omega) hm hjq.symm
              rw [hSm_eq]
              refine ⟨?_, ?_⟩
              · refine induce_insert_of_unique_adj hTm hw_not_mem ?_
                  (by simpa using hw_adj_prev (m + 1) (by omega) hm) ?_
                · by_cases hm0 : m = 0
                  · subst hm0
                    simp only [Sset, Finset.mem_union]
                    exact Or.inl ((hP_mem (w 0)).mpr ⟨0, by omega, by rw [hu0_eq, hw0_eq]⟩)
                  · simp only [Sset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
                    exact Or.inr ⟨m, ⟨by omega, le_rfl⟩, rfl⟩
                · intro b hb hadj
                  simp only [Sset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hb
                  rcases hb with hb | ⟨j, ⟨hj1, hjm⟩, rfl⟩
                  · obtain ⟨i, hir, rfl⟩ := (hP_mem b).mp hb
                    by_cases hi0 : i = 0
                    · subst hi0
                      rw [hu0_eq, ← hw0_eq] at hadj ⊢
                      have h0 := hw_adj_lt 0 (m + 1) (by omega) hm hadj
                      have : m = 0 := by omega
                      rw [this]
                    · by_cases hi1 : i = 1
                      · subst hi1
                        by_cases hm0 : m = 0
                        · subst hm0; exact (hadj11 hadj.symm).elim
                        · exact (hno_adj_1 (m + 1) (by omega) hm hadj.symm).elim
                      · exact (hno_adj_ge2 i (by omega) hir (m + 1) (by omega) hm hadj.symm).elim
                  · have hj_eq := hw_adj_lt j (m + 1) (by omega) hm hadj
                    have : j = m := by omega
                    rw [this]
              · rw [Finset.card_insert_of_notMem hw_not_mem, hcardm]; omega
        obtain ⟨hTk, hcardk⟩ := hbuild k le_rfl
        have hbound := card_le_largestInducedTreeSize hTk
        omega

end ChungTheorem

/-! ## Section 3: Tree Radius-Order Bound -/

section TreeBound

/-- In a tree, every path is a shortest walk (`p.length = G.dist u v`). -/
lemma length_eq_dist_of_isPath_of_isTree {α : Type*} {G : SimpleGraph α}
    (hT : G.IsTree) {u v : α} {p : G.Walk u v} (hp : p.IsPath) :
    p.length = G.dist u v := by
  obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist u v
  obtain ⟨_, _, huniq⟩ := hT.existsUnique_path u v
  have hpq : p = q := (huniq p hp).trans (huniq q hq_path).symm
  rw [hpq, hq_len]

/-- Every finite tree `G` satisfies `2 * G.radius.toNat ≤ Fintype.card α`. -/
theorem two_mul_radius_le_card_of_isTree {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hT : G.IsTree) :
    2 * G.radius.toNat ≤ Fintype.card α := by
  classical
  have : Nonempty α := hT.connected.nonempty
  obtain ⟨⟨u, v⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (α × α))
    (fun xy => G.dist xy.1 xy.2) ⟨(Classical.choice hT.connected.nonempty,
      Classical.choice hT.connected.nonempty), Finset.mem_univ _⟩
  set d := G.dist u v
  obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist u v
  let m := p.getVert (d / 2)
  have hm_ecc : ∀ w : α, G.dist m w ≤ (d + 1) / 2 := by
    intro w
    obtain ⟨q, hq_path, _⟩ := hT.connected.exists_path_of_dist w m
    have hex : ∃ t : ℕ, t ≤ q.length ∧ q.getVert t ∈ p.support :=
      ⟨q.length, le_rfl, by rw [Walk.getVert_length]; exact p.getVert_mem_support (d / 2)⟩
    let t := Nat.find hex
    have ht_spec : t ≤ q.length ∧ q.getVert t ∈ p.support := Nat.find_spec hex
    have ht_min : ∀ s < t, q.getVert s ∉ p.support := fun s hs => by
      have := Nat.find_min hex hs
      intro hmem
      exact this ⟨by omega, hmem⟩
    let z := q.getVert t
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp ht_spec.2
    have hi_le : i ≤ d := by have := p.length_support; omega
    have hpi : p.getVert i = z := by rw [← p.support_getElem_eq_getVert hi_lt, hi_eq]
    let q1 : G.Walk w z := q.take t
    have hq1_path : q1.IsPath := Walk.isPath_of_isSubwalk (Walk.isSubwalk_take q t) hq_path
    have hq1_len : q1.length = t := by
      simp [q1, Walk.take_length, Nat.min_eq_left ht_spec.1]
    have hq1_avoid : ∀ x ∈ q1.support, x ∈ p.support → x = z := by
      intro x hx1 hxp
      obtain ⟨s, hs_lt, hs_eq⟩ := List.mem_iff_getElem.mp hx1
      have hs_le : s ≤ t := by have := q1.length_support; omega
      have hqs : q.getVert s = x := by
        have h1 : q1.getVert s = x := by rw [← q1.support_getElem_eq_getVert hs_lt, hs_eq]
        rw [← h1]; exact (walk_getVert_take q hs_le).symm
      by_cases hst : s = t
      · rw [← hqs, hst]
      · exact (ht_min s (by omega) (hqs.symm ▸ hxp)).elim
    have ht_bound_left : i ≤ d / 2 → t ≤ i := by
      intro hi_half
      let pR : G.Walk z v := (p.drop i).copy hpi rfl
      have hpR_path : pR.IsPath := by
        have := Walk.isPath_of_isSubwalk (Walk.isSubwalk_drop p i) hp_path
        simpa [pR] using this
      have hpR_len : pR.length = d - i := by simp [pR, Walk.drop_length, hp_len, d]
      have hcomb_path : (q1.append pR).IsPath := by
        rw [Walk.isPath_def]
        have hsupp : (q1.append pR).support = q1.support ++ pR.support.tail := Walk.support_append q1 pR
        rw [hsupp, List.nodup_append]
        refine ⟨hq1_path.support_nodup, hpR_path.support_nodup.tail, ?_⟩
        intro a ha b hb hab
        subst hab
        have ha_p : a ∈ p.support := by
          have : a ∈ pR.support := List.mem_of_mem_tail hb
          have : a ∈ (p.drop i).support := by simpa [pR] using this
          exact walk_support_drop_subset p i a this
        have haz : a = z := hq1_avoid a ha ha_p
        subst haz
        have hhead : z :: pR.support.tail = pR.support := Walk.cons_tail_support pR
        have hnd := hpR_path.support_nodup
        rw [← hhead, List.nodup_cons] at hnd
        exact hnd.1 hb
      have hdist_wv := length_eq_dist_of_isPath_of_isTree hT hcomb_path
      have hle_d : G.dist w v ≤ d := hmax (w, v) (Finset.mem_univ (w, v))
      have hlen_app : (q1.append pR).length = t + (d - i) := by
        rw [Walk.length_append, hq1_len, hpR_len]
      omega
    have ht_bound_right : d / 2 < i → t ≤ d - i := by
      intro hi_half
      let pL : G.Walk z u := ((p.take i).reverse).copy hpi rfl
      have hpL_path : pL.IsPath := by
        have := (Walk.isPath_of_isSubwalk (Walk.isSubwalk_take p i) hp_path).reverse
        simpa [pL] using this
      have hpL_len : pL.length = i := by
        have hi_p : i ≤ p.length := by omega
        simp [pL, Walk.length_reverse, Walk.take_length, Nat.min_eq_left hi_p]
      have hcomb_path : (q1.append pL).IsPath := by
        rw [Walk.isPath_def]
        have hsupp : (q1.append pL).support = q1.support ++ pL.support.tail := Walk.support_append q1 pL
        rw [hsupp, List.nodup_append]
        refine ⟨hq1_path.support_nodup, hpL_path.support_nodup.tail, ?_⟩
        intro a ha b hb hab
        subst hab
        have ha_p : a ∈ p.support := by
          have : a ∈ pL.support := List.mem_of_mem_tail hb
          have : a ∈ (p.take i).reverse.support := by simpa [pL] using this
          rw [Walk.support_reverse, List.mem_reverse] at this
          exact walk_support_take_subset p i a this
        have haz : a = z := hq1_avoid a ha ha_p
        subst haz
        have hhead : z :: pL.support.tail = pL.support := Walk.cons_tail_support pL
        have hnd := hpL_path.support_nodup
        rw [← hhead, List.nodup_cons] at hnd
        exact hnd.1 hb
      have hdist_wu := length_eq_dist_of_isPath_of_isTree hT hcomb_path
      have hle_d : G.dist w u ≤ d := hmax (w, u) (Finset.mem_univ (w, u))
      have hlen_app : (q1.append pL).length = t + i := by
        rw [Walk.length_append, hq1_len, hpL_len]
      omega
    have hdist_wz : G.dist z w ≤ t := by
      rw [G.dist_comm]; exact (G.dist_le q1).trans_eq hq1_len
    have htri : G.dist m w ≤ G.dist m z + G.dist z w := hT.connected.dist_triangle
    by_cases hi_half : i ≤ d / 2
    · have hmz : G.dist m z = d / 2 - i := by
        rw [G.dist_comm, ← hpi]
        exact dist_getVert_getVert_of_length_eq_dist hT.connected p hp_len hi_half (by omega)
      have hti := ht_bound_left hi_half
      omega
    · have hmz : G.dist m z = i - d / 2 := by
        rw [← hpi]
        exact dist_getVert_getVert_of_length_eq_dist hT.connected p hp_len (by omega) (by omega)
      have hti := ht_bound_right (by omega)
      omega
  have hrad_le : G.radius.toNat ≤ (d + 1) / 2 :=
    radius_le_of_forall_dist_le hT.connected m ((d + 1) / 2) hm_ecc
  have hcard_ge : d + 1 ≤ Fintype.card α := by
    have h1 : p.support.toFinset.card = d + 1 := by
      rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
    exact h1 ▸ Finset.card_le_univ _
  omega

end TreeBound

/-! ## Section 4: Cut-Vertex Induced Tree Theorem (Gebendorfer) -/

section CutVertexTheorem

/-- A graph `G` has a cut vertex if some vertex deletion disconnects it. -/
def HasCutVertex {α : Type*} (G : SimpleGraph α) : Prop :=
  ∃ v : α, ¬ (G.induce ({v}ᶜ : Set α)).Connected

/-- A nontrivial separation `(A, B)` of `G` across cut vertex `v`. -/
structure IsSeparation {α : Type*} (G : SimpleGraph α) (v : α) (A B : Set α) : Prop where
  union_eq : A ∪ B = Set.univ
  inter_eq : A ∩ B = {v}
  nonempty_A : (A \ {v}).Nonempty
  nonempty_B : (B \ {v}).Nonempty
  no_adj : ∀ a ∈ A \ {v}, ∀ b ∈ B \ {v}, ¬ G.Adj a b

namespace IsSeparation

variable {α : Type*} {G : SimpleGraph α} {v : α} {A B : Set α}

lemma symm (h : IsSeparation G v A B) : IsSeparation G v B A where
  union_eq := Set.union_comm A B ▸ h.union_eq
  inter_eq := Set.inter_comm A B ▸ h.inter_eq
  nonempty_A := h.nonempty_B
  nonempty_B := h.nonempty_A
  no_adj := fun b hb a ha hadj => h.no_adj a ha b hb hadj.symm

lemma v_mem_left (h : IsSeparation G v A B) : v ∈ A :=
  (Set.mem_inter_iff v A B).mp (h.inter_eq.symm ▸ Set.mem_singleton v) |>.1

lemma v_mem_right (h : IsSeparation G v A B) : v ∈ B :=
  (Set.mem_inter_iff v A B).mp (h.inter_eq.symm ▸ Set.mem_singleton v) |>.2

lemma mem_left_or_right (h : IsSeparation G v A B) (x : α) : x ∈ A ∨ x ∈ B := by
  have hx : x ∈ A ∪ B := h.union_eq.symm ▸ Set.mem_univ x
  exact hx

lemma not_mem_right_of_mem_left_ne (h : IsSeparation G v A B) {x : α} (hxA : x ∈ A) (hxv : x ≠ v) :
    x ∉ B := by
  intro hxB
  have : x ∈ A ∩ B := ⟨hxA, hxB⟩
  rw [h.inter_eq, Set.mem_singleton_iff] at this
  exact hxv this

lemma not_mem_left_of_mem_right_ne (h : IsSeparation G v A B) {x : α} (hxB : x ∈ B) (hxv : x ≠ v) :
    x ∉ A :=
  h.symm.not_mem_right_of_mem_left_ne hxB hxv

/-- Every walk from `A` to `B` must pass through the cut vertex `v`. -/
lemma v_mem_walk (h : IsSeparation G v A B) {a b : α} (p : G.Walk a b)
    (ha : a ∈ A) (hb : b ∈ B) : v ∈ p.support := by
  induction p with
  | @nil u =>
      have : u ∈ A ∩ B := ⟨ha, hb⟩
      rw [h.inter_eq, Set.mem_singleton_iff] at this
      simp [this]
  | @cons u w z huw p ih =>
      by_cases huv : u = v
      · subst huv; simp
      · have hwA : w ∈ A := by
          rcases h.mem_left_or_right w with hwA | hwB
          · exact hwA
          · by_cases hwv : w = v
            · exact hwv ▸ h.v_mem_left
            · exact (h.no_adj u ⟨ha, huv⟩ w ⟨hwB, hwv⟩ huw).elim
        exact List.mem_cons_of_mem u (ih hwA hb)

/-- Distance across a cut-vertex separation splits additively through `v`. -/
lemma dist_eq_add (hG : G.Connected) (h : IsSeparation G v A B) {a b : α}
    (ha : a ∈ A) (hb : b ∈ B) :
    G.dist a b = G.dist a v + G.dist v b := by
  classical
  apply le_antisymm hG.dist_triangle
  obtain ⟨p, _, hp_len⟩ := hG.exists_path_of_dist a b
  have hv : v ∈ p.support := h.v_mem_walk p ha hb
  have h1 : G.dist a v ≤ (p.takeUntil v hv).length := G.dist_le _
  have h2 : G.dist v b ≤ (p.dropUntil v hv).length := G.dist_le _
  have hsum : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
    rw [← Walk.length_append, Walk.take_spec]
  omega

/-- Every simple path between two vertices in `A` stays entirely inside `A`. -/
lemma path_support_subset_left (h : IsSeparation G v A B) {a₁ a₂ : α}
    (p : G.Walk a₁ a₂) (hp : p.IsPath) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) :
    ∀ x ∈ p.support, x ∈ A := by
  classical
  intro x hx
  by_contra hxA
  have hxB : x ∈ B := (h.mem_left_or_right x).resolve_left hxA
  have hxv : x ≠ v := fun hEq => hxA (hEq ▸ h.v_mem_left)
  let p1 : G.Walk a₁ x := p.takeUntil x hx
  let p2 : G.Walk x a₂ := p.dropUntil x hx
  have hv1 : v ∈ p1.support := h.v_mem_walk p1 ha₁ hxB
  have hv2 : v ∈ p2.support := h.symm.v_mem_walk p2 hxB ha₂
  have hv2_tail : v ∈ p2.support.tail := by
    have hcons := Walk.cons_tail_support p2
    rw [← hcons, List.mem_cons] at hv2
    exact hv2.resolve_left (Ne.symm hxv)
  have hspec : p1.append p2 = p := Walk.take_spec p hx
  have hnd : (p1.support ++ p2.support.tail).Nodup := by
    rw [← Walk.support_append, hspec]
    exact hp.support_nodup
  exact (List.nodup_append.mp hnd).2.2 v hv1 v hv2_tail rfl

lemma connected_induce_left (hG : G.Connected) (h : IsSeparation G v A B) :
    (G.induce A).Connected := by
  refine connected_of_preconnected_nonempty (fun x y => ?_) ⟨⟨v, h.v_mem_left⟩⟩
  obtain ⟨p, hp, _⟩ := hG.exists_path_of_dist x.1 y.1
  exact ⟨p.induce A (h.path_support_subset_left p hp x.2 y.2)⟩

lemma dist_induce_left (hG : G.Connected) (h : IsSeparation G v A B) (x y : A) :
    (G.induce A).dist x y = G.dist x.1 y.1 := by
  apply le_antisymm
  · obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist x.1 y.1
    let q := p.induce A (h.path_support_subset_left p hp_path x.2 y.2)
    have hq_len : q.length = p.length := walk_length_induce p _
    exact ((G.induce A).dist_le q).trans_eq (hq_len.trans hp_len)
  · exact dist_le_dist_induce (h.connected_induce_left hG x y)

lemma not_connected_compl (h : IsSeparation G v A B) :
    ¬ (G.induce ({v}ᶜ : Set α)).Connected := by
  intro hconn
  obtain ⟨a, haA, hav⟩ := h.nonempty_A
  obtain ⟨b, hbB, hbv⟩ := h.nonempty_B
  obtain ⟨p⟩ := hconn ⟨a, hav⟩ ⟨b, hbv⟩
  have hv_in : v ∈ (p.map (SimpleGraph.Embedding.induce ({v}ᶜ : Set α)).toHom).support :=
    h.v_mem_walk (p.map (SimpleGraph.Embedding.induce ({v}ᶜ : Set α)).toHom) haA hbB
  have hv_compl : v ∈ ({v}ᶜ : Set α) := mem_of_mem_support_map_induce p hv_in
  exact hv_compl rfl

end IsSeparation

/-- A cut vertex of a nontrivial graph yields a separation `(A, B)`. -/
lemma exists_separation_of_not_connected_compl {α : Type*} [Nontrivial α]
    {G : SimpleGraph α} {v : α} (hnc : ¬ (G.induce ({v}ᶜ : Set α)).Connected) :
    ∃ A B : Set α, IsSeparation G v A B := by
  obtain ⟨a₀, ha₀v⟩ := exists_ne v
  let H := G.induce ({v}ᶜ : Set α)
  have hne : Nonempty ↥({v}ᶜ : Set α) := ⟨⟨a₀, ha₀v⟩⟩
  have hnot_pre : ¬ H.Preconnected := fun hp => hnc (connected_of_preconnected_nonempty hp hne)
  rw [SimpleGraph.Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨u, w, hnuw⟩ := hnot_pre
  let C : Set α := {x | ∃ hx : x ≠ v, H.Reachable u ⟨x, hx⟩}
  let A : Set α := C ∪ {v}
  let B : Set α := Cᶜ
  refine ⟨A, B, ?_⟩
  have hvC : v ∉ C := fun ⟨h, _⟩ => h rfl
  refine
    { union_eq := by
        ext x; simp only [A, B, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
        tauto
      inter_eq := by
        ext x; simp only [A, B, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_compl_iff]
        constructor
        · rintro ⟨hxC | rfl, hnxC⟩
          · exact (hnxC hxC).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hvC⟩
      nonempty_A := ⟨u.1, Or.inl ⟨u.2, Reachable.refl u⟩, u.2⟩
      nonempty_B := ⟨w.1, fun ⟨_, hr⟩ => hnuw hr, w.2⟩
      no_adj := ?_ }
  intro a ⟨haA, hav⟩ b ⟨hbB, hbv⟩ hab
  have haC : a ∈ C := haA.resolve_right hav
  obtain ⟨_, hrua⟩ := haC
  have hadjH : H.Adj ⟨a, hav⟩ ⟨b, hbv⟩ := hab
  exact hbB ⟨hbv, hrua.trans hadjH.reachable⟩

/-- Reachability lifts along inclusions of induced vertex sets. -/
lemma reachable_induce_mono {α : Type*} {G : SimpleGraph α} {S T : Set α} (hST : S ⊆ T)
    {x y : S} (hr : (G.induce S).Reachable x y) :
    (G.induce T).Reachable ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩ := by
  obtain ⟨p⟩ := hr
  let f : G.induce S →g G.induce T := ⟨fun z => ⟨z.1, hST z.2⟩, fun hadj => hadj⟩
  exact ⟨p.map f⟩

/-- Attaching a pendant shortest path `p : G.Walk b y` (whose interior `B \ {b}` has no edges
outside `B`) to an induced tree `S` containing `b` and disjoint from `B \ {b}` produces an
induced tree of order `S.card + p.length`. -/
lemma attach_pendant_path {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hG : G.Connected) {S : Finset α}
    (hTS : (G.induce (S : Set α)).IsTree) {b y : α}
    (hbS : b ∈ S) {A B : Set α} (hsep : IsSeparation G b A B)
    (hS_sub : (S : Set α) ⊆ A)
    (p : G.Walk b y) (hp_len : p.length = G.dist b y)
    (hB_eq : B = {w | w ∈ p.support}) :
    (G.induce ((S ∪ p.support.toFinset : Finset α) : Set α)).IsTree ∧
      (S ∪ p.support.toFinset).card = S.card + p.length := by
  classical
  have hp_path : p.IsPath := p.isPath_of_length_eq_dist hp_len
  let T : ℕ → Finset α := fun m => S ∪ (Finset.Icc 1 m).image (fun j => p.getVert j)
  have hp_get_B : ∀ j ≤ p.length, p.getVert j ∈ B := fun j _ => by
    rw [hB_eq]; exact p.getVert_mem_support j
  have hp_get_ne_b : ∀ j, 1 ≤ j → j ≤ p.length → p.getVert j ≠ b := by
    intro j hj1 hjl heq
    have h := dist_getVert_of_length_eq_dist hG p hp_len hjl
    rw [heq, G.dist_self] at h; omega
  have hp_get_not_S : ∀ j, 1 ≤ j → j ≤ p.length → p.getVert j ∉ S := by
    intro j hj1 hjl hmem
    have hA : p.getVert j ∈ A := hS_sub hmem
    have hB : p.getVert j ∈ B := hp_get_B j hjl
    exact hp_get_ne_b j hj1 hjl (by
      have : p.getVert j ∈ A ∩ B := ⟨hA, hB⟩
      rwa [hsep.inter_eq, Set.mem_singleton_iff] at this)
  have hp_ne_lt : ∀ i j, i < j → j ≤ p.length → p.getVert j ≠ p.getVert i := by
    intro i j hij hjl heq
    have h1 := dist_getVert_of_length_eq_dist hG p hp_len (i := j) hjl
    have h2 := dist_getVert_of_length_eq_dist hG p hp_len (i := i) (by omega)
    rw [heq] at h1; omega
  have hp_adj_lt : ∀ i j, i < j → j ≤ p.length → G.Adj (p.getVert j) (p.getVert i) → i + 1 = j := by
    intro i j hij hjl hadj
    have h1 := dist_getVert_of_length_eq_dist hG p hp_len (i := j) hjl
    have h2 := dist_getVert_of_length_eq_dist hG p hp_len (i := i) (by omega)
    have htri : G.dist b (p.getVert j) ≤ G.dist b (p.getVert i) + G.dist (p.getVert i) (p.getVert j) :=
      hG.dist_triangle
    rw [G.dist_eq_one_iff_adj.mpr hadj.symm] at htri
    omega
  have hbuild : ∀ m ≤ p.length, (G.induce (T m : Set α)).IsTree ∧ (T m).card = S.card + m := by
    intro m
    induction m with
    | zero =>
        intro _
        have hT0 : T 0 = S := by simp [T]
        rw [hT0]; exact ⟨hTS, by omega⟩
    | succ m ihm =>
        intro hm
        obtain ⟨hTm, hcardm⟩ := ihm (by omega)
        have hTm_eq : T (m + 1) = insert (p.getVert (m + 1)) (T m) := by
          ext x
          simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert]
          constructor
          · rintro (hx | ⟨j, ⟨hj1, hjm⟩, rfl⟩)
            · exact Or.inr (Or.inl hx)
            · by_cases hje : j = m + 1
              · exact Or.inl (by rw [hje])
              · exact Or.inr (Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩)
          · rintro (rfl | hx | ⟨j, ⟨hj1, hjm⟩, rfl⟩)
            · exact Or.inr ⟨m + 1, ⟨by omega, le_rfl⟩, rfl⟩
            · exact Or.inl hx
            · exact Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩
        have hnot : p.getVert (m + 1) ∉ T m := by
          simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or]
          refine ⟨hp_get_not_S (m + 1) (by omega) hm, ?_⟩
          rintro ⟨j, ⟨hj1, hjm⟩, heq⟩
          exact hp_ne_lt j (m + 1) (by omega) hm heq.symm
        have hadj_prev : G.Adj (p.getVert (m + 1)) (p.getVert m) :=
          (p.adj_getVert_succ (i := m) (by omega)).symm
        have hprev_mem : p.getVert m ∈ T m := by
          by_cases hm0 : m = 0
          · subst hm0
            simp only [T, Finset.mem_union, Walk.getVert_zero]
            exact Or.inl hbS
          · simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
            exact Or.inr ⟨m, ⟨by omega, le_rfl⟩, rfl⟩
        rw [hTm_eq]
        refine ⟨induce_insert_of_unique_adj hTm hnot hprev_mem hadj_prev ?_, ?_⟩
        · intro w hw hadj
          simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hw
          rcases hw with hwS | ⟨j, ⟨hj1, hjm⟩, rfl⟩
          · by_cases hwb : w = b
            · subst hwb
              have h0 : G.Adj (p.getVert (m + 1)) (p.getVert 0) := by
                simpa [Walk.getVert_zero] using hadj
              have hm0 := hp_adj_lt 0 (m + 1) (by omega) hm h0
              have : m = 0 := by omega
              subst this; simp
            · exact (hsep.no_adj w ⟨hS_sub hwS, hwb⟩ (p.getVert (m + 1))
                ⟨hp_get_B (m + 1) hm, hp_get_ne_b (m + 1) (by omega) hm⟩ hadj.symm).elim
          · have hj := hp_adj_lt j (m + 1) (by omega) hm hadj
            have : j = m := by omega
            rw [this]
        · rw [Finset.card_insert_of_notMem hnot, hcardm]; omega
  have hTend : T p.length = S ∪ p.support.toFinset := by
    ext x
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, List.mem_toFinset]
    constructor
    · rintro (hx | ⟨j, ⟨_, _⟩, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr (p.getVert_mem_support j)
    · rintro (hx | hx)
      · exact Or.inl hx
      · obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hx
        have hj_le : j ≤ p.length := by have := p.length_support; omega
        have hget : p.getVert j = x := by rw [← p.support_getElem_eq_getVert hj_lt, hj_eq]
        by_cases hj0 : j = 0
        · subst hj0; rw [Walk.getVert_zero] at hget; exact Or.inl (hget ▸ hbS)
        · exact Or.inr ⟨j, ⟨by omega, hj_le⟩, hget⟩
  rw [← hTend]
  exact hbuild p.length le_rfl

/-- **Cut-Vertex Induced Tree Theorem (Gebendorfer):**
Every finite connected graph `G` with a cut vertex satisfies
`2 * G.radius.toNat ≤ largestInducedTreeSize G`. -/
theorem two_mul_radius_le_largestInducedTreeSize_of_hasCutVertex :
    ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      Fintype.card α ≤ n → G.Connected → HasCutVertex G →
      2 * G.radius.toNat ≤ largestInducedTreeSize G := by
  intro n
  induction n with
  | zero =>
      intro α _ _ G hcard hG _
      have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hG.nonempty
      omega
  | succ n ih =>
      intro α _ _ G hcard hG hcut
      classical
      have : Nonempty α := hG.nonempty
      set r := G.radius.toNat
      -- Case r = 0
      by_cases hr0 : r = 0
      · omega
      have hnt : Nontrivial α := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        have : G.radius = 0 := G.radius_eq_zero_iff.mpr ⟨hG.nonempty, h⟩
        have : r = 0 := by simp [r, this]
        omega
      -- Case r = 1: universal center `c` must be the cut vertex, giving an induced `P_3`
      by_cases hr1 : r = 1
      · obtain ⟨c, hc⟩ := exists_center_forall_dist_le hG
        have hc_adj : ∀ w : α, w ≠ c → G.Adj c w := fun w hwc => by
          have hd : G.dist c w ≤ 1 := by have := hc w; omega
          have hpos : 0 < G.dist c w := hG.pos_dist_of_ne (Ne.symm hwc)
          exact G.dist_eq_one_iff_adj.mp (by omega)
        obtain ⟨v, hv_nc⟩ := hcut
        have hvc : v = c := by
          by_contra hne
          apply hv_nc
          have hc_mem : c ∈ ({v}ᶜ : Set α) := by simp [Ne.symm hne]
          have hr_c : ∀ z : ↥({v}ᶜ : Set α), (G.induce ({v}ᶜ : Set α)).Reachable ⟨c, hc_mem⟩ z := by
            intro z
            by_cases hzc : z.1 = c
            · have : z = ⟨c, hc_mem⟩ := Subtype.ext hzc
              rw [this]
            · exact Adj.reachable (hc_adj z.1 hzc)
          exact connected_of_preconnected_nonempty (fun x y => (hr_c x).symm.trans (hr_c y))
            ⟨⟨c, hc_mem⟩⟩
        subst v
        obtain ⟨A, B, hsep⟩ := exists_separation_of_not_connected_compl hv_nc
        obtain ⟨a, haA, hav⟩ := hsep.nonempty_A
        obtain ⟨b, hbB, hbv⟩ := hsep.nonempty_B
        have hca : G.Adj c a := hc_adj a hav
        have hcb : G.Adj c b := hc_adj b hbv
        have hnab : ¬ G.Adj a b := hsep.no_adj a ⟨haA, hav⟩ b ⟨hbB, hbv⟩
        have hab : a ≠ b := fun hEq => hsep.not_mem_right_of_mem_left_ne haA hav (hEq ▸ hbB)
        -- Build induced tree `{a, c, b}` of order 3 ≥ 2
        have hT1 : (G.induce (({c} : Finset α) : Set α)).IsTree := by
          have hs : (↑({c} : Finset α) : Set α) = {c} := by simp
          rw [hs]
          have : Nonempty ↥({c} : Set α) := ⟨⟨c, by simp⟩⟩
          have : Subsingleton ↥({c} : Set α) := ⟨fun x y => by
            apply Subtype.ext
            exact (Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm⟩
          exact IsTree.of_subsingleton
        have hav' : a ≠ c := hav
        have hbv' : b ≠ c := hbv
        have hT2 : (G.induce ((insert a {c} : Finset α) : Set α)).IsTree :=
          induce_insert_of_unique_adj hT1 (by simp [hav']) (by simp) hca.symm
            (fun w hw _ => Finset.mem_singleton.mp hw)
        have hT3 : (G.induce ((insert b (insert a {c}) : Finset α) : Set α)).IsTree :=
          induce_insert_of_unique_adj hT2 (by simp [hbv', hab.symm]) (by simp) hcb.symm
            (fun w hw hbw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact (hnab hbw.symm).elim
              · rfl)
        have hcard3 : (insert b (insert a ({c} : Finset α))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hbv', hab.symm]),
            Finset.card_insert_of_notMem (by simp [hav']), Finset.card_singleton]
        have hle := card_le_largestInducedTreeSize hT3
        omega
      have hr2 : 2 ≤ r := by omega
      -- Case `G.IsTree`
      by_cases htree : G.IsTree
      · have h1 := two_mul_radius_le_card_of_isTree htree
        have hTuniv : (G.induce ((Finset.univ : Finset α) : Set α)).IsTree := by
          rw [Finset.coe_univ]
          exact (induceUnivIso G).symm.isTree_iff.mp htree
        have h2 := card_le_largestInducedTreeSize hTuniv
        rw [Finset.card_univ] at h2
        omega
      -- Case contradiction: assume `largestInducedTreeSize G < 2 * r`
      by_contra hlt
      push Not at hlt
      -- Every pair of vertices is at distance ≤ 2r - 2
      have hdiam : ∀ u w : α, G.dist u w ≤ 2 * r - 2 := by
        intro u w
        have := dist_add_one_le_largestInducedTreeSize hG u w
        omega
      -- Minimality: every proper connected induced subgraph with a cut vertex has radius ≤ r - 1
      have hmin : ∀ (S : Set α) [Fintype S],
          Fintype.card S < Fintype.card α →
          (G.induce S).Connected → HasCutVertex (G.induce S) →
          (G.induce S).radius.toNat ≤ r - 1 := by
        intro S _ hScard hSconn hScut
        by_contra hrad
        have hIH := ih (G.induce S) (by omega) hSconn hScut
        have hmono := largestInducedTreeSize_induce_le G S
        omega
      -- Step 1: Great Pruning Lemma for any separation
      have hsep_dichotomy : ∀ {v : α} {A B : Set α}, IsSeparation G v A B →
          ((∃ x ∈ A, r ≤ G.dist v x) ∧ (∀ b ∈ B, G.dist v b ≤ r - 2)) ∨
          ((∃ y ∈ B, r ≤ G.dist v y) ∧ (∀ a ∈ A, G.dist v a ≤ r - 2)) := by
        intro v A B hsep
        obtain ⟨z, hz⟩ := exists_dist_ge_radius hG v
        rcases hsep.mem_left_or_right z with hzA | hzB
        · refine Or.inl ⟨⟨z, hzA, hz⟩, fun b hb => ?_⟩
          have hdzb := hsep.dist_eq_add hG hzA hb
          have hle := hdiam z b
          rw [G.dist_comm (u := z) (v := v)] at hdzb
          omega
        · refine Or.inr ⟨⟨z, hzB, hz⟩, fun a ha => ?_⟩
          have hdaz := hsep.dist_eq_add hG ha hzB
          have hle := hdiam a z
          rw [G.dist_comm (u := a) (v := v)] at hdaz
          omega
      let SmallSide (v : α) (B : Set α) : Prop :=
        ∃ A : Set α, IsSeparation G v A B ∧ ∀ b ∈ B, G.dist v b ≤ r - 2
      have hsmall_pruning : ∀ {v : α} {B : Set α}, SmallSide v B →
          ∃ (y : α) (p : G.Walk v y),
            y ∈ B ∧ p.length = G.dist v y ∧ 1 ≤ p.length ∧ p.length ≤ r - 2 ∧
            B = {w | w ∈ p.support} ∧
            (∀ b ∈ B, G.dist v b ≤ p.length) ∧
            (G.induce B).IsTree ∧
            (G.induce (B \ {v} : Set α)).Connected := by
        rintro v B ⟨A, hsep, hB_le⟩
        have hA_big : ∃ x ∈ A, r ≤ G.dist v x := by
          rcases hsep_dichotomy hsep with ⟨hx, _⟩ | ⟨⟨y, hyB, hyr⟩, _⟩
          · exact hx
          · have := hB_le y hyB; omega
        obtain ⟨xA, hxA_mem, hxA_ge⟩ := hA_big
        -- Pick `y ∈ B` maximizing `G.dist v y`
        let Bfin : Finset α := Finset.univ.filter (· ∈ B)
        have hBfin_ne : Bfin.Nonempty := by
          obtain ⟨b0, hb0, _⟩ := hsep.nonempty_B
          exact ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩⟩
        obtain ⟨y, hy_fin, hy_max⟩ := Finset.exists_max_image Bfin (fun b => G.dist v b) hBfin_ne
        have hyB : y ∈ B := (Finset.mem_filter.mp hy_fin).2
        have hB_le_y : ∀ b ∈ B, G.dist v b ≤ G.dist v y := fun b hb =>
          hy_max b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have hy_pos : 1 ≤ G.dist v y := by
          obtain ⟨b0, hb0, hb0v⟩ := hsep.nonempty_B
          have h1 : 0 < G.dist v b0 := hG.pos_dist_of_ne (Ne.symm hb0v)
          have h2 := hB_le_y b0 hb0
          omega
        obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist v y
        have hp_sub_B : ∀ w ∈ p.support, w ∈ B :=
          hsep.symm.path_support_subset_left p hp_path hsep.v_mem_right hyB
        -- Show `S := A ∪ {w | w ∈ p.support}` must equal `Set.univ`
        let S : Set α := A ∪ {w | w ∈ p.support}
        have hS_conn : (G.induce S).Connected := by
          have hA_conn := hsep.connected_induce_left hG
          have hp_conn : (G.induce {w | w ∈ p.support}).Connected := p.connected_induce_support
          have hvS : v ∈ S := Or.inl hsep.v_mem_left
          have hr_v : ∀ u : S, (G.induce S).Reachable ⟨v, hvS⟩ u := by
            intro u
            rcases u.2 with huA | hup
            · exact reachable_induce_mono Set.subset_union_left
                (hA_conn ⟨v, hsep.v_mem_left⟩ ⟨u.1, huA⟩)
            · exact reachable_induce_mono Set.subset_union_right
                (hp_conn ⟨v, Walk.start_mem_support p⟩ ⟨u.1, hup⟩)
          exact connected_of_preconnected_nonempty (fun u1 u2 => (hr_v u1).symm.trans (hr_v u2))
            ⟨⟨v, hvS⟩⟩
        have hS_cut : HasCutVertex (G.induce S) := by
          refine ⟨⟨v, Or.inl hsep.v_mem_left⟩, ?_⟩
          let A' : Set S := {z | z.1 ∈ A}
          let B' : Set S := {z | z.1 ∈ p.support}
          have hy_ne_v : y ≠ v := fun hEq => by
            have : G.dist v y = 0 := by simp [hEq]
            omega
          have hsepS : IsSeparation (G.induce S) ⟨v, Or.inl hsep.v_mem_left⟩ A' B' :=
            { union_eq := by ext z; exact ⟨fun _ => trivial, fun _ => z.2⟩
              inter_eq := by
                ext z
                simp only [A', B', Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff]
                constructor
                · rintro ⟨hzA, hzp⟩
                  apply Subtype.ext
                  have : z.1 ∈ A ∩ B := ⟨hzA, hp_sub_B z.1 hzp⟩
                  rwa [hsep.inter_eq, Set.mem_singleton_iff] at this
                · rintro rfl; exact ⟨hsep.v_mem_left, Walk.start_mem_support p⟩
              nonempty_A := by
                obtain ⟨a0, ha0A, ha0v⟩ := hsep.nonempty_A
                exact ⟨⟨a0, Or.inl ha0A⟩, ha0A, fun h => ha0v (congrArg Subtype.val h)⟩
              nonempty_B :=
                ⟨⟨y, Or.inr (Walk.end_mem_support p)⟩, Walk.end_mem_support p,
                  fun h => hy_ne_v (congrArg Subtype.val h)⟩
              no_adj := fun a ⟨haA, hav⟩ b ⟨hbp, hbv⟩ hab =>
                hsep.no_adj a.1 ⟨haA, fun h => hav (Subtype.ext h)⟩
                  b.1 ⟨hp_sub_B b.1 hbp, fun h => hbv (Subtype.ext h)⟩ hab }
          exact hsepS.not_connected_compl
        have hS_rad : r ≤ (G.induce S).radius.toNat := by
          apply le_radius_of_forall_exists_dist_ge hS_conn
          intro u
          rcases u.2 with huA | hup
          · obtain ⟨w, hw⟩ := exists_dist_ge_radius hG u.1
            rcases hsep.mem_left_or_right w with hwA | hwB
            · refine ⟨⟨w, Or.inl hwA⟩, hw.trans (dist_le_dist_induce (hS_conn u ⟨w, Or.inl hwA⟩))⟩
            · have h1 : G.dist u.1 w = G.dist u.1 v + G.dist v w := hsep.dist_eq_add hG huA hwB
              have h2 : G.dist u.1 y = G.dist u.1 v + G.dist v y := hsep.dist_eq_add hG huA hyB
              have h3 : G.dist v w ≤ G.dist v y := hB_le_y w hwB
              have h4 : G.dist u.1 y ≤ (G.induce S).dist u ⟨y, Or.inr (Walk.end_mem_support p)⟩ :=
                dist_le_dist_induce (hS_conn u ⟨y, Or.inr (Walk.end_mem_support p)⟩)
              exact ⟨⟨y, Or.inr (Walk.end_mem_support p)⟩, by omega⟩
          · by_cases huv : u.1 = v
            · refine ⟨⟨xA, Or.inl hxA_mem⟩, ?_⟩
              have h4 : G.dist u.1 xA ≤ (G.induce S).dist u ⟨xA, Or.inl hxA_mem⟩ :=
                dist_le_dist_induce (hS_conn u ⟨xA, Or.inl hxA_mem⟩)
              rw [huv] at h4; omega
            · refine ⟨⟨xA, Or.inl hxA_mem⟩, ?_⟩
              have huB : u.1 ∈ B := hp_sub_B u.1 hup
              have h1 : G.dist u.1 xA = G.dist u.1 v + G.dist v xA :=
                hsep.symm.dist_eq_add hG huB hxA_mem
              have hpos : 0 < G.dist u.1 v := hG.pos_dist_of_ne huv
              have h4 : G.dist u.1 xA ≤ (G.induce S).dist u ⟨xA, Or.inl hxA_mem⟩ :=
                dist_le_dist_induce (hS_conn u ⟨xA, Or.inl hxA_mem⟩)
              omega
        have hS_univ : S = Set.univ := by
          by_contra hne
          have hcard_lt : Fintype.card S < Fintype.card α := by
            have hle : Fintype.card S ≤ Fintype.card α := Fintype.card_subtype_le _
            rcases lt_or_eq_of_le hle with hlt' | heq'
            · exact hlt'
            · exfalso
              apply hne
              have : (Finset.univ.filter (· ∈ S)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by simpa [Fintype.card_subtype] using heq')
              ext z
              simp only [Set.mem_univ, iff_true]
              have hz : z ∈ Finset.univ.filter (· ∈ S) := this.symm ▸ Finset.mem_univ z
              exact (Finset.mem_filter.mp hz).2
          have := hmin S hcard_lt hS_conn hS_cut
          omega
        have hB_eq : B = {w | w ∈ p.support} := by
          ext w
          constructor
          · intro hwB
            by_cases hwv : w = v
            · subst hwv; exact Walk.start_mem_support p
            · have hwS : w ∈ S := hS_univ.symm ▸ Set.mem_univ w
              exact hwS.resolve_left (hsep.not_mem_left_of_mem_right_ne hwB hwv)
          · exact hp_sub_B w
        have hB_tree : (G.induce B).IsTree := by
          have hset : B = (p.support.toFinset : Set α) := by ext w; simp [hB_eq]
          rw [hset]
          exact induce_support_isTree_of_length_eq_dist p hp_len
        have hB_sub_conn : (G.induce (B \ {v} : Set α)).Connected := by
          let p1 := p.drop 1
          have hset_eq : (B \ {v} : Set α) = {w | w ∈ p1.support} := by
            ext w
            simp only [Set.mem_diff, Set.mem_singleton_iff, hB_eq, Set.mem_setOf_eq]
            constructor
            · rintro ⟨hw, hwv⟩
              obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hw
              have hi_le : i ≤ p.length := by have := p.length_support; omega
              have hget : p.getVert i = w := by rw [← p.support_getElem_eq_getVert hi_lt, hi_eq]
              have hi_pos : 1 ≤ i := by
                by_contra h0
                have : i = 0 := by omega
                subst this; rw [Walk.getVert_zero] at hget; exact hwv hget.symm
              have hget1 : p1.getVert (i - 1) = w := by
                dsimp [p1]; rw [Walk.drop_getVert, show 1 + (i - 1) = i by omega, hget]
              rw [← hget1]; exact p1.getVert_mem_support (i - 1)
            · intro hw1
              refine ⟨walk_support_drop_subset p 1 w hw1, ?_⟩
              intro hwv
              subst w
              obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hw1
              have ht_le : t ≤ p1.length := by have := p1.length_support; omega
              have hget1 : p1.getVert t = v := by rw [← p1.support_getElem_eq_getVert ht_lt, ht_eq]
              have hget : p.getVert (1 + t) = v := by rw [← Walk.drop_getVert]; exact hget1
              have hlen1 : p1.length = p.length - 1 := Walk.drop_length p 1
              have hd := dist_getVert_of_length_eq_dist hG p hp_len (i := 1 + t) (by omega)
              rw [hget, G.dist_self] at hd
              omega
          rw [hset_eq]
          exact p1.connected_induce_support
        exact ⟨y, p, hyB, hp_len, by omega, by have := hB_le y hyB; omega, hB_eq,
          fun b hb => by have := hB_le_y b hb; omega, hB_tree, hB_sub_conn⟩
      -- Step 2: Uniqueness and nesting/disjointness of SmallSides
      have hsmall_unique : ∀ {v : α} {B₁ B₂ : Set α},
          SmallSide v B₁ → SmallSide v B₂ → B₁ = B₂ := by
        rintro v B₁ B₂ ⟨A₁, hsep₁, hle₁⟩ ⟨A₂, hsep₂, hle₂⟩
        have hA₁_big : ∃ x ∈ A₁, r ≤ G.dist v x := by
          rcases hsep_dichotomy hsep₁ with ⟨hx, _⟩ | ⟨⟨y, hyB, hyr⟩, _⟩
          · exact hx
          · have := hle₁ y hyB; omega
        obtain ⟨x₁, hx₁A, hx₁r⟩ := hA₁_big
        have hx₁_not_B₂ : x₁ ∉ B₂ := fun hxB₂ => by have := hle₂ x₁ hxB₂; omega
        have hx₁A₂ : x₁ ∈ A₂ := (hsep₂.mem_left_or_right x₁).resolve_right hx₁_not_B₂
        have hx₁v : x₁ ≠ v := fun hEq => by rw [hEq, G.dist_self] at hx₁r; omega
        have hsepU : IsSeparation G v (A₁ ∩ A₂) (B₁ ∪ B₂) :=
          { union_eq := by
              ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true]
              rcases hsep₁.mem_left_or_right z with h1 | h1 <;>
              rcases hsep₂.mem_left_or_right z with h2 | h2 <;> tauto
            inter_eq := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨hA1, hA2⟩, hB1 | hB2⟩
                · have : z ∈ A₁ ∩ B₁ := ⟨hA1, hB1⟩
                  rwa [hsep₁.inter_eq, Set.mem_singleton_iff] at this
                · have : z ∈ A₂ ∩ B₂ := ⟨hA2, hB2⟩
                  rwa [hsep₂.inter_eq, Set.mem_singleton_iff] at this
              · rintro rfl; exact ⟨⟨hsep₁.v_mem_left, hsep₂.v_mem_left⟩, Or.inl hsep₁.v_mem_right⟩
            nonempty_A := ⟨x₁, ⟨hx₁A, hx₁A₂⟩, hx₁v⟩
            nonempty_B := by
              obtain ⟨b1, hb1, hb1v⟩ := hsep₁.nonempty_B
              exact ⟨b1, Or.inl hb1, hb1v⟩
            no_adj := by
              intro a ⟨⟨ha1, ha2⟩, hav⟩ b ⟨hb, hbv⟩ hab
              rcases hb with hb1 | hb2
              · exact hsep₁.no_adj a ⟨ha1, hav⟩ b ⟨hb1, hbv⟩ hab
              · exact hsep₂.no_adj a ⟨ha2, hav⟩ b ⟨hb2, hbv⟩ hab }
        have hU_small : SmallSide v (B₁ ∪ B₂) := ⟨A₁ ∩ A₂, hsepU, fun b hb => by
          rcases hb with hb | hb
          · exact hle₁ b hb
          · exact hle₂ b hb⟩
        obtain ⟨_, _, _, _, _, _, _, _, _, hU_conn⟩ := hsmall_pruning hU_small
        have hsub : ∀ {B' A' B'' : Set α}, IsSeparation G v A' B' →
            (G.induce ((B' ∪ B'') \ {v} : Set α)).Connected → B'' ⊆ B' := by
          intro B' A' B'' hsep' hconn' x hx
          by_cases hxv : x = v
          · exact hxv ▸ hsep'.v_mem_right
          · by_contra hxB'
            obtain ⟨b0, hb0, hb0v⟩ := hsep'.nonempty_B
            have hb0U : b0 ∈ (B' ∪ B'') \ {v} := ⟨Or.inl hb0, hb0v⟩
            have hxU : x ∈ (B' ∪ B'') \ {v} := ⟨Or.inr hx, hxv⟩
            obtain ⟨q⟩ := hconn' ⟨b0, hb0U⟩ ⟨x, hxU⟩
            have hxA' : x ∈ A' := (hsep'.mem_left_or_right x).resolve_right hxB'
            have hv_in : v ∈ (q.map (SimpleGraph.Embedding.induce ((B' ∪ B'') \ {v} : Set α)).toHom).support :=
              hsep'.symm.v_mem_walk (q.map (SimpleGraph.Embedding.induce _).toHom) hb0 hxA'
            exact (mem_of_mem_support_map_induce q hv_in).2 rfl
        have h21 : B₂ ⊆ B₁ := hsub hsep₁ hU_conn
        have hU_conn' : (G.induce ((B₂ ∪ B₁) \ {v} : Set α)).Connected := by
          rwa [Set.union_comm]
        have h12 : B₁ ⊆ B₂ := hsub hsep₂ hU_conn'
        exact Set.Subset.antisymm h12 h21
      have hsmall_nest : ∀ {v₁ v₂ : α} {B₁ B₂ : Set α},
          SmallSide v₁ B₁ → SmallSide v₂ B₂ → v₁ ≠ v₂ → v₁ ∈ B₂ → B₁ ⊆ B₂ \ {v₂} := by
        rintro v₁ v₂ B₁ B₂ hS₁ hS₂ hvne hv₁B₂
        obtain ⟨A₁, hsep₁, hle₁⟩ := hS₁
        obtain ⟨A₂, hsep₂, hle₂⟩ := hS₂
        have hv₂_not_B₁ : v₂ ∉ B₁ := by
          intro hv₂B₁
          have hA₁_big : ∃ x ∈ A₁, r ≤ G.dist v₁ x := by
            rcases hsep_dichotomy hsep₁ with ⟨hx, _⟩ | ⟨⟨y, hyB, hyr⟩, _⟩
            · exact hx
            · have := hle₁ y hyB; omega
          obtain ⟨x, hxA₁, hxr⟩ := hA₁_big
          obtain ⟨q, hq_path, _⟩ := hG.exists_path_of_dist v₁ x
          have hq_A₁ : ∀ w ∈ q.support, w ∈ A₁ :=
            hsep₁.path_support_subset_left q hq_path hsep₁.v_mem_left hxA₁
          have hv₂_not_q : v₂ ∉ q.support := fun hmem =>
            hsep₁.not_mem_left_of_mem_right_ne hv₂B₁ hvne.symm (hq_A₁ v₂ hmem)
          have hxB₂ : x ∈ B₂ := by
            by_contra hxB₂
            have hxA₂ : x ∈ A₂ := (hsep₂.mem_left_or_right x).resolve_right hxB₂
            exact hv₂_not_q (hsep₂.symm.v_mem_walk q hv₁B₂ hxA₂)
          have h1 : G.dist v₂ x ≤ r - 2 := hle₂ x hxB₂
          have h2 : G.dist v₂ x = G.dist v₂ v₁ + G.dist v₁ x :=
            hsep₁.symm.dist_eq_add hG hv₂B₁ hxA₁
          have hpos : 0 < G.dist v₂ v₁ := hG.pos_dist_of_ne hvne.symm
          omega
        intro w hwB₁
        have hw_ne_v₂ : w ≠ v₂ := fun hEq => hv₂_not_B₁ (hEq ▸ hwB₁)
        refine ⟨?_, hw_ne_v₂⟩
        by_contra hwB₂
        have hwA₂ : w ∈ A₂ := (hsep₂.mem_left_or_right w).resolve_right hwB₂
        obtain ⟨q⟩ := (hsep₁.symm.connected_induce_left hG) ⟨v₁, hsep₁.v_mem_right⟩ ⟨w, hwB₁⟩
        have hv₂_in : v₂ ∈ (q.map (SimpleGraph.Embedding.induce B₁).toHom).support :=
          hsep₂.symm.v_mem_walk (q.map (SimpleGraph.Embedding.induce B₁).toHom) hv₁B₂ hwA₂
        exact hv₂_not_B₁ (mem_of_mem_support_map_induce q hv₂_in)
      have hsmall_disj : ∀ {v₁ v₂ : α} {B₁ B₂ : Set α},
          SmallSide v₁ B₁ → SmallSide v₂ B₂ → v₁ ≠ v₂ → v₁ ∉ B₂ → v₂ ∉ B₁ → Disjoint B₁ B₂ := by
        rintro v₁ v₂ B₁ B₂ hS₁ hS₂ hvne hv₁_not hv₂_not
        rw [Set.disjoint_left]
        intro w hw₁ hw₂
        obtain ⟨A₁, hsep₁, _⟩ := hS₁
        obtain ⟨A₂, hsep₂, _⟩ := hS₂
        obtain ⟨q⟩ := (hsep₁.symm.connected_induce_left hG) ⟨w, hw₁⟩ ⟨v₁, hsep₁.v_mem_right⟩
        have hv₁A₂ : v₁ ∈ A₂ := (hsep₂.mem_left_or_right v₁).resolve_right hv₁_not
        have hv₂_in : v₂ ∈ (q.map (SimpleGraph.Embedding.induce B₁).toHom).support :=
          hsep₂.symm.v_mem_walk (q.map (SimpleGraph.Embedding.induce B₁).toHom) hw₂ hv₁A₂
        exact hv₂_not (mem_of_mem_support_map_induce q hv₂_in)
      -- Step 3: Core `K` and maximal pendant paths
      let IsPendant (x : α) : Prop := ∃ v B, SmallSide v B ∧ x ∈ B ∧ x ≠ v
      let K : Set α := {x | ¬ IsPendant x}
      -- Every vertex of a cycle lies in `K`
      have hcycle_in_K : ∀ {u : α} (c : G.Walk u u), c.IsCycle → ∀ x ∈ c.support, x ∈ K := by
        intro u c hc x hx ⟨v, B, hS, hxB, hxv⟩
        obtain ⟨_, _, _, _, _, _, _, _, hB_tree, _⟩ := hsmall_pruning hS
        obtain ⟨A, hsep, _⟩ := hS
        let q : G.Walk x x := c.rotate x hx
        have hq : q.IsCycle := hc.rotate hx
        -- `q` cannot stay inside `B` because `G.induce B` is a tree
        have hq_not_B : ∃ a ∈ q.support, a ∉ B := by
          by_contra hall
          push Not at hall
          let qi := q.induce B hall
          have hqi : qi.IsCycle := by
            apply (Walk.isCycle_map_iff_of_injective
              (f := (SimpleGraph.Embedding.induce (G := G) B).toHom)
              (SimpleGraph.Embedding.induce (G := G) B).injective).mp
            rw [show qi.map (SimpleGraph.Embedding.induce (G := G) B).toHom = q from
              Walk.map_induce q hall]
            exact hq
          exact hB_tree.isAcyclic qi hqi
        obtain ⟨a, ha_supp, ha_notB⟩ := hq_not_B
        have haA : a ∈ A := (hsep.mem_left_or_right a).resolve_right ha_notB
        have hax : a ≠ x := fun hEq => ha_notB (hEq ▸ hxB)
        have hav : a ≠ v := fun hEq => ha_notB (hEq ▸ hsep.v_mem_right)
        let q1 : G.Walk x a := q.takeUntil a ha_supp
        let q2 : G.Walk a x := q.dropUntil a ha_supp
        have hv1 : v ∈ q1.support := hsep.symm.v_mem_walk q1 hxB haA
        have hv2 : v ∈ q2.support := hsep.v_mem_walk q2 haA hxB
        -- Show `v` occurs in `q1.support.tail` and `q2.support.tail`, contradicting `q.support.tail.Nodup`
        have hv1_tail : v ∈ q1.support.tail := by
          have hcons := Walk.cons_tail_support q1
          rw [← hcons, List.mem_cons] at hv1
          exact hv1.resolve_left (Ne.symm hxv)
        have hv2_tail : v ∈ q2.support.tail := by
          have hcons := Walk.cons_tail_support q2
          rw [← hcons, List.mem_cons] at hv2
          exact hv2.resolve_left (Ne.symm hav)
        have hspec : q1.append q2 = q := Walk.take_spec q ha_supp
        have hsupp : q.support = q1.support ++ q2.support.tail := by
          rw [← hspec, Walk.support_append]
        have hsupp_tail : q.support.tail = q1.support.tail ++ q2.support.tail := by
          rw [hsupp]
          conv_lhs => rw [← Walk.cons_tail_support q1]
          simp
        have hnd : q.support.tail.Nodup := hq.support_nodup
        rw [hsupp_tail, List.nodup_append] at hnd
        exact hnd.2.2 v hv1_tail v hv2_tail rfl
      -- Since `¬ G.IsTree` and `G.Connected`, `G` has a cycle, so `3 ≤ Fintype.card K`
      have hK_card_ge3 : 3 ≤ Fintype.card K := by
        have hnot_acyc : ¬ G.IsAcyclic := fun hacyc => htree ⟨hG, hacyc⟩
        unfold SimpleGraph.IsAcyclic at hnot_acyc
        push Not at hnot_acyc
        obtain ⟨u, c, hc⟩ := hnot_acyc
        have hsub : c.support.tail.toFinset ⊆ Finset.univ.filter (· ∈ K) := by
          intro x hx
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hcycle_in_K c hc x ?_⟩
          have hx' : x ∈ c.support.tail := List.mem_toFinset.mp hx
          exact List.mem_of_mem_tail hx'
        have hcard_tail : c.support.tail.toFinset.card = c.length := by
          rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
          omega
        have h3 := hc.three_le_length
        have hle := Finset.card_le_card hsub
        have hKcard : (Finset.univ.filter (· ∈ K)).card = Fintype.card K :=
          (Fintype.card_subtype (· ∈ K)).symm
        omega
      -- Every vertex `x ∉ K` lies in a SmallSide rooted at some `b ∈ K`
      have hexists_K_root : ∀ x : α, IsPendant x → ∃ b ∈ K, ∃ B, SmallSide b B ∧ x ∈ B ∧ x ≠ b := by
        intro x hpend
        let fam : Finset (Finset α) := Finset.univ.filter (fun F : Finset α =>
          ∃ v : α, SmallSide v (F : Set α) ∧ x ∈ F ∧ x ≠ v)
        have hfam_ne : fam.Nonempty := by
          obtain ⟨v, B, hS, hxB, hxv⟩ := hpend
          let F : Finset α := Finset.univ.filter (· ∈ B)
          have hFB : (F : Set α) = B := by ext z; simp [F]
          exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hFB.symm ▸ hS,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩, hxv⟩⟩
        obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image fam Finset.card hfam_ne
        obtain ⟨v, hSv, hxF, hxv⟩ := (Finset.mem_filter.mp hF_mem).2
        refine ⟨v, ?_, (F : Set α), hSv, hxF, hxv⟩
        intro ⟨v', B', hSv', hvB', hvv'⟩
        have hsub : (F : Set α) ⊆ B' \ {v'} := hsmall_nest hSv hSv' hvv' hvB'
        let F' : Finset α := Finset.univ.filter (· ∈ B')
        have hF'B' : (F' : Set α) = B' := by ext z; simp [F']
        have hxF' : x ∈ F' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsub hxF).1⟩
        have hxv' : x ≠ v' := (hsub hxF).2
        have hF'_mem : F' ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v', hF'B'.symm ▸ hSv', hxF', hxv'⟩
        have hF_ssub : F ⊂ F' := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsub hz).1⟩, ?_⟩
          intro hEq
          have hv'_mem : v' ∈ F' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by obtain ⟨_, hsep', _⟩ := hSv'; exact hsep'.v_mem_right⟩
          rw [← hEq] at hv'_mem
          exact (hsub hv'_mem).2 rfl
        have hlt_card := Finset.card_lt_card hF_ssub
        have hle_card := hF_max F' hF'_mem
        omega
      -- Canonical pendant data for each `b ∈ K`
      let hasPend (b : α) : Prop := ∃ B, SmallSide b B
      let Bset (b : α) : Set α := if h : hasPend b then Classical.choose h else {b}
      have hBset_small : ∀ {b : α} (h : hasPend b), SmallSide b (Bset b) := fun h => by
        simp only [Bset, dif_pos h]; exact Classical.choose_spec h
      have hBset_eq : ∀ {b : α} {B : Set α}, SmallSide b B → Bset b = B := by
        intro b B hS
        have h : hasPend b := ⟨B, hS⟩
        exact hsmall_unique (hBset_small h) hS
      have hBset_self : ∀ b : α, b ∈ Bset b := by
        intro b
        by_cases h : hasPend b
        · obtain ⟨_, hsep, _⟩ := hBset_small h; exact hsep.v_mem_right
        · simp [Bset, dif_neg h]
      let ell (b : α) : ℕ :=
        if h : hasPend b then (hsmall_pruning (hBset_small h)).choose_spec.choose.length else 0
      let leaf (b : α) : α :=
        if h : hasPend b then (hsmall_pruning (hBset_small h)).choose else b
      have hell_pos_iff : ∀ b : α, 1 ≤ ell b ↔ hasPend b := by
        intro b
        by_cases h : hasPend b
        · simp only [ell, dif_pos h, iff_true, h]
          exact (hsmall_pruning (hBset_small h)).choose_spec.choose_spec.2.2.1
        · simp [ell, dif_neg h, h]
      have hleaf_spec : ∀ b : α, leaf b ∈ Bset b ∧ G.dist b (leaf b) = ell b ∧ ell b ≤ r - 2 ∧
          (∀ w ∈ Bset b, G.dist b w ≤ ell b) := by
        intro b
        by_cases h : hasPend b
        · have hs := (hsmall_pruning (hBset_small h)).choose_spec.choose_spec
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [leaf, dif_pos h]; exact hs.1
          · simp only [leaf, ell, dif_pos h]; exact hs.2.1.symm
          · simp only [ell, dif_pos h]; exact hs.2.2.2.1
          · simp only [ell, dif_pos h]; exact hs.2.2.2.2.2.1
        · refine ⟨by simp [leaf, dif_neg h, hBset_self b], by simp [leaf, ell, dif_neg h],
            by simp [ell, dif_neg h], ?_⟩
          intro w hw
          simp only [Bset, dif_neg h, Set.mem_singleton_iff] at hw
          subst hw; simp [ell, dif_neg h]
      -- Coverage and pairwise disjointness of `{Bset b | b ∈ K}`
      have hcover : ∀ x : α, ∃ b ∈ K, x ∈ Bset b := by
        intro x
        by_cases hxK : x ∈ K
        · exact ⟨x, hxK, hBset_self x⟩
        · have hpend : IsPendant x := not_not.mp hxK
          obtain ⟨b, hbK, B, hSb, hxB, _⟩ := hexists_K_root x hpend
          exact ⟨b, hbK, (hBset_eq hSb).symm ▸ hxB⟩
      have hBset_disj : ∀ {b₁ b₂ : α}, b₁ ∈ K → b₂ ∈ K → b₁ ≠ b₂ → Disjoint (Bset b₁) (Bset b₂) := by
        intro b₁ b₂ hb₁K hb₂K hne
        by_cases h1 : hasPend b₁ <;> by_cases h2 : hasPend b₂
        · apply hsmall_disj (hBset_small h1) (hBset_small h2) hne
          · intro hb₁B₂; exact hb₁K ⟨b₂, Bset b₂, hBset_small h2, hb₁B₂, hne⟩
          · intro hb₂B₁; exact hb₂K ⟨b₁, Bset b₁, hBset_small h1, hb₂B₁, hne.symm⟩
        · rw [Set.disjoint_right]
          intro x hx₂ hx₁
          simp only [Bset, dif_neg h2, Set.mem_singleton_iff] at hx₂
          subst hx₂
          exact hb₂K ⟨b₁, Bset b₁, hBset_small h1, hx₁, hne.symm⟩
        · rw [Set.disjoint_left]
          intro x hx₁ hx₂
          simp only [Bset, dif_neg h1, Set.mem_singleton_iff] at hx₁
          subst hx₁
          exact hb₁K ⟨b₂, Bset b₂, hBset_small h2, hx₂, hne⟩
        · simp [Bset, dif_neg h1, dif_neg h2, hne]
      -- Every vertex of `K` lies in `A_b` for every `b ∈ K` with `hasPend b`
      have hK_sub_A : ∀ {b : α} {A : Set α}, IsSeparation G b A (Bset b) → hasPend b →
          K ⊆ A := by
        intro b A hsep hpb x hxK
        by_cases hxb : x = b
        · exact hxb ▸ hsep.v_mem_left
        · exact (hsep.mem_left_or_right x).resolve_right
            (fun hxB => hxK ⟨b, Bset b, hBset_small hpb, hxB, hxb⟩)
      -- Distance from any `x ∈ K` to `w ∈ Bset b` (`b ∈ K`) splits additively at `b`
      have hdist_K_Bset : ∀ {x b w : α}, x ∈ K → b ∈ K → w ∈ Bset b →
          G.dist x w = G.dist x b + G.dist b w := by
        intro x b w hxK hbK hwB
        by_cases hpb : hasPend b
        · obtain ⟨A, hsep, _⟩ := hBset_small hpb
          exact hsep.dist_eq_add hG (hK_sub_A hsep hpb hxK) hwB
        · simp only [Bset, dif_neg hpb, Set.mem_singleton_iff] at hwB
          subst hwB; simp
      -- Every simple path between vertices of `K` stays in `K`
      have hpath_in_K : ∀ {x y : α} (p : G.Walk x y), p.IsPath → x ∈ K → y ∈ K →
          ∀ z ∈ p.support, z ∈ K := by
        intro x y p hp hxK hyK z hz
        by_contra hzK
        have hpend : IsPendant z := not_not.mp hzK
        obtain ⟨b, hbK, B, hSb, hzB, hzb⟩ := hexists_K_root z hpend
        have hBeq : Bset b = B := hBset_eq hSb
        have hpb : hasPend b := ⟨B, hSb⟩
        obtain ⟨A, hsep, _⟩ := hSb
        have hxA : x ∈ A := hK_sub_A (hBeq.symm ▸ hsep) hpb hxK
        have hyA : y ∈ A := hK_sub_A (hBeq.symm ▸ hsep) hpb hyK
        have hzA : z ∈ A := hsep.path_support_subset_left p hp hxA hyA z hz
        exact hsep.not_mem_left_of_mem_right_ne hzB hzb hzA
      have hK_conn : (G.induce K).Connected := by
        have hKne : K.Nonempty := by
          have : 0 < Fintype.card K := by omega
          obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
          exact ⟨x, hx⟩
        refine connected_of_preconnected_nonempty (fun x y => ?_) ⟨⟨hKne.some, hKne.some_mem⟩⟩
        obtain ⟨p, hp, _⟩ := hG.exists_path_of_dist x.1 y.1
        exact ⟨p.induce K (hpath_in_K p hp x.2 y.2)⟩
      have hdist_K : ∀ (x y : K), (G.induce K).dist x y = G.dist x.1 y.1 := by
        intro x y
        apply le_antisymm
        · obtain ⟨p, hp, hp_len⟩ := hG.exists_path_of_dist x.1 y.1
          let q := p.induce K (hpath_in_K p hp x.2 y.2)
          exact ((G.induce K).dist_le q).trans_eq ((walk_length_induce p _).trans hp_len)
        · exact dist_le_dist_induce (hK_conn x y)
      -- 2-connectivity of `K`: `G.induce (K \ {w})` is connected for every `w ∈ K`
      have hK_two_conn : ∀ w ∈ K, (G.induce (K \ {w} : Set α)).Connected := by
        intro w hwK
        by_contra hnc
        haveI : Nontrivial K := by
          rw [← Fintype.one_lt_card_iff_nontrivial]; omega
        -- Transfer `¬ Connected` on `K \ {w}` to `(G.induce K).induce {⟨w, hwK⟩}ᶜ`
        let wK : K := ⟨w, hwK⟩
        have hncK : ¬ ((G.induce K).induce ({wK}ᶜ : Set K)).Connected := by
          intro hconn
          apply hnc
          let φ : ((G.induce K).induce ({wK}ᶜ : Set K)) ≃g (G.induce (K \ {w} : Set α)) :=
            { toFun := fun z => ⟨z.1.1, z.1.2, fun h => z.2 (Subtype.ext h)⟩
              invFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
              left_inv := fun _ => by ext; rfl
              right_inv := fun _ => by ext; rfl
              map_rel_iff' := fun {_ _} => Iff.rfl }
          exact φ.connected_iff.mp hconn
        obtain ⟨AK, BK, hsepK⟩ := exists_separation_of_not_connected_compl hncK
        -- Extend `(AK, BK)` to a separation `(AG, BG)` of `G` at `w`
        let AG : Set α := {x | ∃ b : K, b ∈ AK ∧ x ∈ Bset b.1}
        let BG : Set α := {x | (∃ b : K, b ∈ BK ∧ b ≠ wK ∧ x ∈ Bset b.1) ∨ x = w}
        have hsepG : IsSeparation G w AG BG :=
          { union_eq := by
              ext x; simp only [AG, BG, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
              obtain ⟨b, hbK, hxB⟩ := hcover x
              let bK : K := ⟨b, hbK⟩
              rcases hsepK.mem_left_or_right bK with hbA | hbB
              · exact Or.inl ⟨bK, hbA, hxB⟩
              · by_cases hbw : bK = wK
                · exact Or.inl ⟨wK, hsepK.v_mem_left, hbw ▸ hxB⟩
                · exact Or.inr (Or.inl ⟨bK, hbB, hbw, hxB⟩)
            inter_eq := by
              ext x; simp only [AG, BG, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨b1, hb1A, hx1⟩, ⟨b2, hb2B, hb2w, hx2⟩ | rfl⟩
                · have hne : b1.1 ≠ b2.1 := fun hEq => by
                    have hbe : b1 = b2 := Subtype.ext hEq
                    subst hbe
                    have : b1 ∈ AK ∩ BK := ⟨hb1A, hb2B⟩
                    rw [hsepK.inter_eq, Set.mem_singleton_iff] at this
                    exact hb2w this
                  exact (Set.disjoint_left.mp (hBset_disj b1.2 b2.2 hne) hx1 hx2).elim
                · rfl
              · intro hEq; rw [hEq]; exact ⟨⟨wK, hsepK.v_mem_left, hBset_self w⟩, Or.inr rfl⟩
            nonempty_A := by
              obtain ⟨aK, haA, haw⟩ := hsepK.nonempty_A
              exact ⟨aK.1, ⟨aK, haA, hBset_self aK.1⟩, fun h => haw (Subtype.ext h)⟩
            nonempty_B := by
              obtain ⟨bK, hbB, hbw⟩ := hsepK.nonempty_B
              exact ⟨bK.1, Or.inl ⟨bK, hbB, hbw, hBset_self bK.1⟩, fun h => hbw (Subtype.ext h)⟩
            no_adj := by
              intro a ⟨⟨b1, hb1A, ha1⟩, haw⟩ b ⟨hb_or, hbw⟩ hab
              rcases hb_or with ⟨b2, hb2B, hb2w, hb2⟩ | rfl
              · have hne : b1.1 ≠ b2.1 := fun hEq => by
                  have hbe : b1 = b2 := Subtype.ext hEq
                  subst hbe
                  have : b1 ∈ AK ∩ BK := ⟨hb1A, hb2B⟩
                  rw [hsepK.inter_eq, Set.mem_singleton_iff] at this
                  exact hb2w this
                -- If `a ≠ b1.1` then `a ∈ Bset b1 \ {b1}`, no edge outside `Bset b1`!
                by_cases ha_eq : a = b1.1
                · by_cases hb_eq : b = b2.1
                  · subst ha_eq; subst hb_eq
                    have hb1w : b1 ≠ wK := fun hEq => haw (congrArg Subtype.val hEq)
                    exact hsepK.no_adj b1 ⟨hb1A, hb1w⟩ b2 ⟨hb2B, hb2w⟩ hab
                  · have hpb2 : hasPend b2.1 := by
                      by_contra hnp
                      simp only [Bset, dif_neg hnp, Set.mem_singleton_iff] at hb2
                      exact hb_eq hb2
                    obtain ⟨A2, hsep2, _⟩ := hBset_small hpb2
                    have haA2 : a ∈ A2 := hK_sub_A hsep2 hpb2 (ha_eq ▸ b1.2)
                    exact hsep2.no_adj a ⟨haA2, ha_eq ▸ hne⟩ b ⟨hb2, hb_eq⟩ hab
                · have hpb1 : hasPend b1.1 := by
                    by_contra hnp
                    simp only [Bset, dif_neg hnp, Set.mem_singleton_iff] at ha1
                    exact ha_eq ha1
                  obtain ⟨A1, hsep1, _⟩ := hBset_small hpb1
                  have hb_not_B1 : b ∉ Bset b1.1 :=
                    Set.disjoint_right.mp (hBset_disj b1.2 b2.2 hne) hb2
                  have hbA1 : b ∈ A1 := (hsep1.mem_left_or_right b).resolve_right hb_not_B1
                  have hb_ne_b1 : b ≠ b1.1 := fun hEq => hb_not_B1 (hEq ▸ hBset_self b1.1)
                  exact hsep1.no_adj b ⟨hbA1, hb_ne_b1⟩ a ⟨ha1, ha_eq⟩ hab.symm
              · exact hbw rfl }
        rcases hsep_dichotomy hsepG with ⟨_, hBG_le⟩ | ⟨_, hAG_le⟩
        · obtain ⟨bK, hbB, hbw⟩ := hsepK.nonempty_B
          exact bK.2 ⟨w, BG, ⟨AG, hsepG, hBG_le⟩,
            Or.inl ⟨bK, hbB, hbw, hBset_self bK.1⟩, fun h => hbw (Subtype.ext h)⟩
        · obtain ⟨aK, haA, haw⟩ := hsepK.nonempty_A
          exact aK.2 ⟨w, AG, ⟨BG, hsepG.symm, hAG_le⟩,
            ⟨aK, haA, hBset_self aK.1⟩, fun h => haw (Subtype.ext h)⟩
      -- Step 4: Universal center-in-K lemma for single-vertex deletions with radius ≤ r - 1
      have hcenter_in_K : ∀ (x : α), (G.induce ({x}ᶜ : Set α)).Connected →
          (G.induce ({x}ᶜ : Set α)).radius.toNat ≤ r - 1 →
          ∃ c ∈ K, c ≠ x ∧ (∀ w : α, w ≠ x → G.dist c w ≤ r - 1) ∧ G.dist c x = r := by
        intro x hxc hrad
        obtain ⟨cH, hcH⟩ := exists_center_forall_dist_le hxc
        let c : α := cH.1
        have hcx : c ≠ x := cH.2
        have hc_other : ∀ w : α, w ≠ x → G.dist c w ≤ r - 1 := by
          intro w hwx
          calc G.dist c w ≤ (G.induce ({x}ᶜ : Set α)).dist cH ⟨w, hwx⟩ :=
                dist_le_dist_induce (hxc cH ⟨w, hwx⟩)
            _ ≤ (G.induce ({x}ᶜ : Set α)).radius.toNat := hcH ⟨w, hwx⟩
            _ ≤ r - 1 := hrad
        have hcx_ge : r ≤ G.dist c x := by
          obtain ⟨w, hw⟩ := exists_dist_ge_radius hG c
          by_cases hwx : w = x
          · exact hwx ▸ hw
          · have := hc_other w hwx; omega
        have hcx_le : G.dist c x ≤ r := by
          obtain ⟨p⟩ := hG c x
          have hnn : ¬ p.Nil := Walk.not_nil_of_ne hcx
          let y := p.penultimate
          have hyx : G.Adj y x := p.adj_penultimate hnn
          have hdy : G.dist c y ≤ r - 1 := hc_other y hyx.ne
          have htri : G.dist c x ≤ G.dist c y + G.dist y x := hG.dist_triangle
          have h1 : G.dist y x = 1 := G.dist_eq_one_iff_adj.mpr hyx
          omega
        have hcx_eq : G.dist c x = r := le_antisymm hcx_le hcx_ge
        have hc_K : c ∈ K := by
          obtain ⟨b, hbK, hcB⟩ := hcover c
          by_cases hcb : c = b
          · exact hcb ▸ hbK
          · exfalso
            have hpb : hasPend b := by
              by_contra hnp
              simp only [Bset, dif_neg hnp, Set.mem_singleton_iff] at hcB
              exact hcb hcB
            obtain ⟨A, hsep, hBle⟩ := hBset_small hpb
            have hb_ecc : ∀ w : α, G.dist b w ≤ r - 1 := by
              intro w
              by_cases hwB : w ∈ Bset b
              · have := hBle w hwB; omega
              · have hwA : w ∈ A := (hsep.mem_left_or_right w).resolve_right hwB
                have hsplit : G.dist c w = G.dist c b + G.dist b w :=
                  hsep.symm.dist_eq_add hG hcB hwA
                have hpos : 0 < G.dist c b := hG.pos_dist_of_ne hcb
                have hcw : G.dist c w ≤ r := by
                  by_cases hwx : w = x
                  · rw [hwx, hcx_eq]
                  · have := hc_other w hwx; omega
                omega
            have hrad_le := radius_le_of_forall_dist_le hG b (r - 1) hb_ecc
            omega
        exact ⟨c, hc_K, hcx, hc_other, hcx_eq⟩
      -- Step 5: At least one vertex of `K` has a pendant path (`1 ≤ ell b0`)
      have hexists_pend_K : ∃ b0 ∈ K, 1 ≤ ell b0 := by
        obtain ⟨v, hv_nc⟩ := hcut
        obtain ⟨A, B, hsep⟩ := exists_separation_of_not_connected_compl hv_nc
        have hex_pend : ∃ x : α, IsPendant x := by
          rcases hsep_dichotomy hsep with ⟨_, hBle⟩ | ⟨_, hAle⟩
          · obtain ⟨b, hbB, hbv⟩ := hsep.nonempty_B
            exact ⟨b, v, B, ⟨A, hsep, hBle⟩, hbB, hbv⟩
          · obtain ⟨a, haA, hav⟩ := hsep.nonempty_A
            exact ⟨a, v, A, ⟨B, hsep.symm, hAle⟩, haA, hav⟩
        obtain ⟨x, hx_pend⟩ := hex_pend
        obtain ⟨b0, hb0K, B0, hSb0, _, _⟩ := hexists_K_root x hx_pend
        exact ⟨b0, hb0K, (hell_pos_iff b0).mpr ⟨B0, hSb0⟩⟩
      -- Step 6: No edge in `K` can join `ell a ≥ 1` to `ell a' = 0` -> EVERY `b ∈ K` has `1 ≤ ell b`
      have hall_pend_K : ∀ b ∈ K, 1 ≤ ell b := by
        obtain ⟨b0, hb0K, hb0_pos⟩ := hexists_pend_K
        have hstep : ∀ {a a' : α}, a ∈ K → a' ∈ K → G.Adj a a' → 1 ≤ ell a → 1 ≤ ell a' := by
          intro a a' haK ha'K haa' ha_pos
          by_contra ha'0
          have hnp : ¬ hasPend a' := fun hp => ha'0 ((hell_pos_iff a').mpr hp)
          have hBa' : Bset a' = {a'} := by simp [Bset, dif_neg hnp]
          have hpa : hasPend a := (hell_pos_iff a).mp ha_pos
          -- `G - a'` is connected
          have hdel_conn : (G.induce ({a'}ᶜ : Set α)).Connected := by
            have hKdel := hK_two_conn a' ha'K
            have ha_mem : a ∈ ({a'}ᶜ : Set α) := haa'.ne
            have hreach_a : ∀ u : ↥({a'}ᶜ : Set α),
                (G.induce ({a'}ᶜ : Set α)).Reachable ⟨a, ha_mem⟩ u := by
              intro u
              obtain ⟨b, hbK, huB⟩ := hcover u.1
              have hba' : b ≠ a' := by
                intro hEq; subst hEq
                rw [hBa', Set.mem_singleton_iff] at huB
                exact u.2 huB
              have hb_sub : Bset b ⊆ ({a'}ᶜ : Set α) := by
                intro z hz hza'
                rw [Set.mem_singleton_iff] at hza'
                subst z
                have hdisj := hBset_disj hbK ha'K hba'
                exact Set.disjoint_left.mp hdisj hz (hBset_self a')
              have hr1 : (G.induce ({a'}ᶜ : Set α)).Reachable ⟨a, ha_mem⟩ ⟨b, hba'⟩ :=
                reachable_induce_mono (fun z hz => hz.2)
                  (hKdel ⟨a, haK, haa'.ne⟩ ⟨b, hbK, hba'⟩)
              have hr2 : (G.induce ({a'}ᶜ : Set α)).Reachable ⟨b, hba'⟩ u := by
                by_cases hpb : hasPend b
                · obtain ⟨_, hsep_b, _⟩ := hBset_small hpb
                  exact reachable_induce_mono hb_sub
                    (hsep_b.symm.connected_induce_left hG ⟨b, hsep_b.v_mem_right⟩ ⟨u.1, huB⟩)
                · simp only [Bset, dif_neg hpb, Set.mem_singleton_iff] at huB
                  have : (⟨b, hba'⟩ : ↥({a'}ᶜ : Set α)) = u := Subtype.ext huB.symm
                  rw [this]
              exact hr1.trans hr2
            exact connected_of_preconnected_nonempty
              (fun u1 u2 => (hreach_a u1).symm.trans (hreach_a u2)) ⟨⟨a, ha_mem⟩⟩
          -- `G - a'` has cut vertex `a`
          have hdel_cut : HasCutVertex (G.induce ({a'}ᶜ : Set α)) := by
            obtain ⟨Aa, hsepa, _⟩ := hBset_small hpa
            -- Pick third vertex `b3 ∈ K \ {a, a'}` using `3 ≤ Fintype.card K`
            have hex3 : ∃ b3 ∈ K, b3 ≠ a ∧ b3 ≠ a' := by
              let Kfin : Finset α := Finset.univ.filter (· ∈ K)
              have hKcard : 3 ≤ Kfin.card := by
                simpa [Kfin, Fintype.card_subtype] using hK_card_ge3
              have hdiff_ne : (Kfin \ ({a, a'} : Finset α)).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                have hsub : Kfin ⊆ ({a, a'} : Finset α) := Finset.sdiff_eq_empty_iff_subset.mp hemp
                have hle := Finset.card_le_card hsub
                have hle2 : ({a, a'} : Finset α).card ≤ 2 := Finset.card_le_two
                omega
              obtain ⟨b3, hb3⟩ := hdiff_ne
              rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hb3
              push Not at hb3
              exact ⟨b3, hb3.1.2, hb3.2.1, hb3.2.2⟩
            obtain ⟨b3, hb3K, hb3a, hb3a'⟩ := hex3
            have hta_ne_a' : leaf a ≠ a' := fun hEq =>
              Set.disjoint_left.mp (hBset_disj haK ha'K haa'.ne) (hleaf_spec a).1
                (hEq ▸ hBset_self a')
            have hta_ne_a : leaf a ≠ a := fun hEq => by
              have h1 := (hleaf_spec a).2.1
              rw [hEq, G.dist_self] at h1; omega
            refine ⟨⟨a, haa'.ne⟩, ?_⟩
            have hsep_del : IsSeparation (G.induce ({a'}ᶜ : Set α)) ⟨a, haa'.ne⟩
                {z | z.1 ∈ Aa} {z | z.1 ∈ Bset a} :=
              { union_eq := by
                  ext z; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
                  exact hsepa.mem_left_or_right z.1
                inter_eq := by
                  ext z; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff]
                  constructor
                  · rintro ⟨hzA, hzB⟩
                    apply Subtype.ext
                    have : z.1 ∈ Aa ∩ Bset a := ⟨hzA, hzB⟩
                    rwa [hsepa.inter_eq, Set.mem_singleton_iff] at this
                  · rintro rfl; exact ⟨hsepa.v_mem_left, hsepa.v_mem_right⟩
                nonempty_A := ⟨⟨b3, hb3a'⟩, hK_sub_A hsepa hpa hb3K,
                  fun h => hb3a (congrArg Subtype.val h)⟩
                nonempty_B := ⟨⟨leaf a, hta_ne_a'⟩, (hleaf_spec a).1,
                  fun h => hta_ne_a (congrArg Subtype.val h)⟩
                no_adj := fun u ⟨huA, hua⟩ v ⟨hvB, hva⟩ huv =>
                  hsepa.no_adj u.1 ⟨huA, fun h => hua (Subtype.ext h)⟩
                    v.1 ⟨hvB, fun h => hva (Subtype.ext h)⟩ huv }
            exact hsep_del.not_connected_compl
          have hdel_card : Fintype.card ({a'}ᶜ : Set α) < Fintype.card α := by
            change Fintype.card {z : α // z ≠ a'} < Fintype.card α
            rw [Fintype.card_subtype_compl]
            have : Fintype.card {z : α // z = a'} = 1 := Fintype.card_unique
            have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hG.nonempty
            omega
          have hdel_rad := hmin ({a'}ᶜ : Set α) hdel_card hdel_conn hdel_cut
          obtain ⟨c, hcK, _, hc_other, hca'⟩ := hcenter_in_K a' hdel_conn hdel_rad
          have hta_ne_a' : leaf a ≠ a' := fun hEq =>
            Set.disjoint_left.mp (hBset_disj haK ha'K haa'.ne) (hleaf_spec a).1
              (hEq ▸ hBset_self a')
          have hcta : G.dist c (leaf a) ≤ r - 1 := hc_other (leaf a) hta_ne_a'
          have hsplit : G.dist c (leaf a) = G.dist c a + ell a := by
            rw [hdist_K_Bset hcK haK (hleaf_spec a).1, (hleaf_spec a).2.1]
          have htri : G.dist c a' ≤ G.dist c a + G.dist a a' := hG.dist_triangle
          have h1 : G.dist a a' = 1 := G.dist_eq_one_iff_adj.mpr haa'
          omega
        have hwalk : ∀ {u v : K}, (G.induce K).Walk u v → 1 ≤ ell u.1 → 1 ≤ ell v.1 := by
          intro u v q
          induction q with
          | nil => exact id
          | @cons x y z hxy _ ihq => exact fun hx => ihq (hstep x.2 y.2 hxy hx)
        intro b hbK
        obtain ⟨q⟩ := hK_conn ⟨b0, hb0K⟩ ⟨b, hbK⟩
        exact hwalk q hb0_pos
      -- Step 7: All pendant lengths in `K` are equal across every edge of `K`, hence constant `ℓ ≥ 1`
      have hell_edge_le : ∀ {a a' : α}, a ∈ K → a' ∈ K → G.Adj a a' → ell a' ≤ ell a := by
        intro a a' haK ha'K haa'
        have ha_pos : 1 ≤ ell a := hall_pend_K a haK
        have ha'_pos : 1 ≤ ell a' := hall_pend_K a' ha'K
        have hpa : hasPend a := (hell_pos_iff a).mp ha_pos
        have hpa' : hasPend a' := (hell_pos_iff a').mp ha'_pos
        let ta := leaf a
        have hta_ne_a : ta ≠ a := fun hEq => by
          have h1 : G.dist a ta = ell a := (hleaf_spec a).2.1
          rw [hEq, G.dist_self] at h1; omega
        -- `G - ta` is connected
        obtain ⟨Aa, hsepa, _⟩ := hBset_small hpa
        have hdel_conn : (G.induce ({ta}ᶜ : Set α)).Connected := by
          have hspec := (hsmall_pruning (hBset_small hpa)).choose_spec.choose_spec
          let p := (hsmall_pruning (hBset_small hpa)).choose_spec.choose
          have hta_eq : ta = (hsmall_pruning (hBset_small hpa)).choose := by simp [ta, leaf, dif_pos hpa]
          have hp_len : p.length = G.dist a ta := by rw [hta_eq]; exact hspec.2.1
          have hBa_eq : Bset a = {w | w ∈ p.support} := hspec.2.2.2.2.1
          have ha_mem : a ∈ ({ta}ᶜ : Set α) := Ne.symm hta_ne_a
          have hr_a : ∀ u : ↥({ta}ᶜ : Set α),
              (G.induce ({ta}ᶜ : Set α)).Reachable ⟨a, ha_mem⟩ u := by
            intro u
            rcases hsepa.mem_left_or_right u.1 with huA | huB
            · have hAa_sub : Aa ⊆ ({ta}ᶜ : Set α) := fun z hz hEq => by
                have hzt : z = ta := Set.mem_singleton_iff.mp hEq
                rw [hzt] at hz
                exact hsepa.not_mem_left_of_mem_right_ne (hleaf_spec a).1 hta_ne_a hz
              exact reachable_induce_mono hAa_sub
                (hsepa.connected_induce_left hG ⟨a, hsepa.v_mem_left⟩ ⟨u.1, huA⟩)
            · rw [hBa_eq] at huB
              obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp huB
              have hi_le : i ≤ p.length := by have := p.length_support; omega
              have hget : p.getVert i = u.1 := by rw [← p.support_getElem_eq_getVert hi_lt, hi_eq]
              have hi_lt_len : i < p.length := by
                rcases lt_or_eq_of_le hi_le with hlt' | heq'
                · exact hlt'
                · exfalso; apply u.2
                  rw [← hget, heq', Walk.getVert_length]; exact hta_eq.symm
              let pt := (p.take i).copy rfl hget
              have hpt_in : ∀ w ∈ pt.support, w ∈ ({ta}ᶜ : Set α) := by
                intro w hw hwt
                rw [Set.mem_singleton_iff] at hwt; subst w
                have hw' : ta ∈ (p.take i).support := by simpa [pt] using hw
                obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hw'
                have hj_le : j ≤ i := by
                  have hlen := (p.take i).length_support
                  rw [Walk.take_length, Nat.min_eq_left hi_le] at hlen; omega
                have hgetj : p.getVert j = ta := by
                  have h1 : (p.take i).getVert j = ta := by
                    rw [← (p.take i).support_getElem_eq_getVert hj_lt, hj_eq]
                  rw [← walk_getVert_take p hj_le]; exact h1
                have hd := dist_getVert_of_length_eq_dist hG p (by rw [hp_len, hta_eq]) (i := j) (by omega)
                rw [hgetj, ← hp_len] at hd; omega
              exact ⟨pt.induce ({ta}ᶜ : Set α) hpt_in⟩
          exact connected_of_preconnected_nonempty
            (fun u1 u2 => (hr_a u1).symm.trans (hr_a u2)) ⟨⟨a, ha_mem⟩⟩
        -- `G - ta` has cut vertex `a'`
        have hdel_cut : HasCutVertex (G.induce ({ta}ᶜ : Set α)) := by
          obtain ⟨Aa', hsepa', _⟩ := hBset_small hpa'
          have hta_not_Ba' : ta ∉ Bset a' :=
            Set.disjoint_left.mp (hBset_disj haK ha'K haa'.ne) (hleaf_spec a).1
          have ha'_ne_ta : a' ≠ ta := fun hEq => hta_not_Ba' (hEq ▸ hBset_self a')
          have ha_ne_ta : a ≠ ta := Ne.symm hta_ne_a
          have hta'_ne_ta : leaf a' ≠ ta := fun hEq => hta_not_Ba' (hEq ▸ (hleaf_spec a').1)
          have hta'_ne_a' : leaf a' ≠ a' := fun hEq => by
            have h1 := (hleaf_spec a').2.1; rw [hEq, G.dist_self] at h1; omega
          refine ⟨⟨a', ha'_ne_ta⟩, ?_⟩
          have hsep_del : IsSeparation (G.induce ({ta}ᶜ : Set α)) ⟨a', ha'_ne_ta⟩
              {z | z.1 ∈ Aa'} {z | z.1 ∈ Bset a'} :=
            { union_eq := by
                ext z; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
                exact hsepa'.mem_left_or_right z.1
              inter_eq := by
                ext z; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff]
                constructor
                · rintro ⟨hzA, hzB⟩
                  apply Subtype.ext
                  have : z.1 ∈ Aa' ∩ Bset a' := ⟨hzA, hzB⟩
                  rwa [hsepa'.inter_eq, Set.mem_singleton_iff] at this
                · rintro rfl; exact ⟨hsepa'.v_mem_left, hsepa'.v_mem_right⟩
              nonempty_A := ⟨⟨a, ha_ne_ta⟩, hK_sub_A hsepa' hpa' haK,
                fun h => haa'.ne (congrArg Subtype.val h)⟩
              nonempty_B := ⟨⟨leaf a', hta'_ne_ta⟩, (hleaf_spec a').1,
                fun h => hta'_ne_a' (congrArg Subtype.val h)⟩
              no_adj := fun u ⟨huA, hua⟩ v ⟨hvB, hva⟩ huv =>
                hsepa'.no_adj u.1 ⟨huA, fun h => hua (Subtype.ext h)⟩
                  v.1 ⟨hvB, fun h => hva (Subtype.ext h)⟩ huv }
          exact hsep_del.not_connected_compl
        have hdel_card : Fintype.card ({ta}ᶜ : Set α) < Fintype.card α := by
          change Fintype.card {z : α // z ≠ ta} < Fintype.card α
          rw [Fintype.card_subtype_compl]
          have : Fintype.card {z : α // z = ta} = 1 := Fintype.card_unique
          have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hG.nonempty
          omega
        have hdel_rad := hmin ({ta}ᶜ : Set α) hdel_card hdel_conn hdel_cut
        obtain ⟨c, hcK, _, hc_other, hcta⟩ := hcenter_in_K ta hdel_conn hdel_rad
        have hta'_ne_ta : leaf a' ≠ ta := fun hEq => by
          have hdisj := hBset_disj haK ha'K haa'.ne
          have h1 : ta ∈ Bset a := (hleaf_spec a).1
          have h2 : ta ∈ Bset a' := hEq ▸ (hleaf_spec a').1
          exact Set.disjoint_left.mp hdisj h1 h2
        have hcta' : G.dist c (leaf a') ≤ r - 1 := hc_other (leaf a') hta'_ne_ta
        have hsp1 : G.dist c ta = G.dist c a + ell a := by
          rw [hdist_K_Bset hcK haK (hleaf_spec a).1, (hleaf_spec a).2.1]
        have hsp2 : G.dist c (leaf a') = G.dist c a' + ell a' := by
          rw [hdist_K_Bset hcK ha'K (hleaf_spec a').1, (hleaf_spec a').2.1]
        have htri : G.dist c a ≤ G.dist c a' + G.dist a' a := hG.dist_triangle
        have h1 : G.dist a' a = 1 := G.dist_eq_one_iff_adj.mpr haa'.symm
        omega
      -- Constant positive pendant length `ℓ ≥ 1` on `K`
      obtain ⟨b0, hb0K, hb0_pos⟩ := hexists_pend_K
      set ℓ := ell b0
      have hell_const : ∀ b ∈ K, ell b = ℓ := by
        intro b hbK
        obtain ⟨q⟩ := hK_conn ⟨b0, hb0K⟩ ⟨b, hbK⟩
        have hle_fwd : ∀ {u v : K} (p : (G.induce K).Walk u v), ell v ≤ ell u := by
          intro u v p
          induction p with
          | nil => exact le_rfl
          | @cons u' v' _ huv _ ihp => exact ihp.trans (hell_edge_le u'.2 v'.2 huv)
        exact le_antisymm (hle_fwd q) (hle_fwd q.reverse)
      -- Step 8: `r ≤ (G.induce K).radius.toNat + ℓ`
      have hrad_K : r ≤ (G.induce K).radius.toNat + ℓ := by
        obtain ⟨cK, hcK⟩ := exists_center_forall_dist_le hK_conn
        apply radius_le_of_forall_dist_le hG cK.1 ((G.induce K).radius.toNat + ℓ)
        intro w
        obtain ⟨b, hbK, hwB⟩ := hcover w
        rw [hdist_K_Bset cK.2 hbK hwB]
        have h1 : G.dist cK.1 b ≤ (G.induce K).radius.toNat := by
          rw [← hdist_K cK ⟨b, hbK⟩]; exact hcK ⟨b, hbK⟩
        have h2 : G.dist b w ≤ ℓ := by
          rw [← hell_const b hbK]; exact (hleaf_spec b).2.2.2 w hwB
        omega
      -- Helper: attach all pendant paths of length `ℓ` to ANY induced tree `T_K ⊆ K`
      have hattach_all : ∀ (TK : Finset α), (TK : Set α) ⊆ K → (G.induce (TK : Set α)).IsTree →
          TK.card * (ℓ + 1) ≤ largestInducedTreeSize G := by
        intro TK hTK_sub hTK_tree
        -- Build by induction on `D ⊆ TK` adding `Bset b` for each `b ∈ D`
        have hfold : ∀ (D : Finset α), D ⊆ TK →
            ∃ S : Finset α,
              (G.induce (S : Set α)).IsTree ∧
              S.card = TK.card + D.card * ℓ ∧
              (TK : Set α) ⊆ (S : Set α) ∧
              (∀ x ∈ S, x ∈ K ∨ ∃ b ∈ D, x ∈ Bset b) := by
          intro D
          induction D using Finset.induction_on with
          | empty =>
              intro _
              exact ⟨TK, hTK_tree, by simp, Set.Subset.rfl, fun x hx => Or.inl (hTK_sub hx)⟩
          | @insert b D' hbD' ihD =>
              intro hsub
              have hbTK : b ∈ TK := hsub (Finset.mem_insert_self b D')
              have hbK : b ∈ K := hTK_sub hbTK
              have hD'_sub : D' ⊆ TK := fun z hz => hsub (Finset.mem_insert_of_mem hz)
              obtain ⟨S, hTS, hScard, hTKS, hSdesc⟩ := ihD hD'_sub
              have hpb : hasPend b := (hell_pos_iff b).mp (by rw [hell_const b hbK]; omega)
              obtain ⟨Ab, hsepb, _⟩ := hBset_small hpb
              have hS_sub_Ab : (S : Set α) ⊆ Ab := by
                intro x hxS
                rcases hSdesc x hxS with hxK | ⟨b', hb'D', hxB'⟩
                · exact hK_sub_A hsepb hpb hxK
                · have hne : b ≠ b' := fun hEq => hbD' (hEq ▸ hb'D')
                  have hnot : x ∉ Bset b :=
                    Set.disjoint_right.mp (hBset_disj hbK (hTK_sub (hD'_sub hb'D')) hne) hxB'
                  exact (hsepb.mem_left_or_right x).resolve_right hnot
              let p := (hsmall_pruning (hBset_small hpb)).choose_spec.choose
              have hps := (hsmall_pruning (hBset_small hpb)).choose_spec.choose_spec
              have hplen : p.length = ℓ := by
                have h1 : ell b = p.length := by dsimp [ell, p]; rw [dif_pos hpb]
                rw [← h1, hell_const b hbK]
              have hattach := attach_pendant_path hG hTS (hTKS hbTK) hsepb hS_sub_Ab p hps.2.1
                hps.2.2.2.2.1
              refine ⟨S ∪ p.support.toFinset, hattach.1, ?_, ?_, ?_⟩
              · rw [hattach.2, hScard, hplen, Finset.card_insert_of_notMem hbD']; ring
              · exact hTKS.trans (by intro z hz; exact Finset.mem_union_left _ hz)
              · intro x hx
                rcases Finset.mem_union.mp hx with hxS | hxp
                · rcases hSdesc x hxS with hxK | ⟨b', hb'D', hxB'⟩
                  · exact Or.inl hxK
                  · exact Or.inr ⟨b', Finset.mem_insert_of_mem hb'D', hxB'⟩
                · refine Or.inr ⟨b, Finset.mem_insert_self b D', ?_⟩
                  rw [hps.2.2.2.2.1]
                  exact List.mem_toFinset.mp hxp
        obtain ⟨S, hTS, hScard, _, _⟩ := hfold TK Finset.Subset.rfl
        have hle := card_le_largestInducedTreeSize hTS
        have hmul : TK.card + TK.card * ℓ = TK.card * (ℓ + 1) := by ring
        omega
      -- Step 9: Finale — case split on `r_K = (G.induce K).radius.toNat`
      set rK := (G.induce K).radius.toNat
      by_cases hrK1 : rK ≤ 1
      · -- Pick any adjacent pair `b₁ ~ b₂` in `K` (exists since `G.induce K` is connected and `|K| ≥ 3`)
        haveI : Nontrivial K := by rw [← Fintype.one_lt_card_iff_nontrivial]; omega
        obtain ⟨b1, b2, hne⟩ := exists_pair_ne K
        obtain ⟨q⟩ := hK_conn b1 b2
        have hnn : ¬ q.Nil := Walk.not_nil_of_ne hne
        let b1' := q.snd
        have hadj : G.Adj b1.1 b1'.1 := q.adj_snd hnn
        have hne' : b1.1 ≠ b1'.1 := hadj.ne
        have hT1 : (G.induce (({b1.1} : Finset α) : Set α)).IsTree := by
          have hs : (↑({b1.1} : Finset α) : Set α) = {b1.1} := by simp
          rw [hs]
          have : Nonempty ↥({b1.1} : Set α) := ⟨⟨b1.1, by simp⟩⟩
          have : Subsingleton ↥({b1.1} : Set α) := ⟨fun x y => by
            apply Subtype.ext
            exact (Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm⟩
          exact IsTree.of_subsingleton
        have hT2 : (G.induce ((insert b1'.1 {b1.1} : Finset α) : Set α)).IsTree :=
          induce_insert_of_unique_adj hT1 (by simp [hne'.symm]) (by simp) hadj.symm
            (fun w hw _ => Finset.mem_singleton.mp hw)
        have hsub2 : ((insert b1'.1 ({b1.1} : Finset α) : Finset α) : Set α) ⊆ K := by
          intro x hx
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact b1'.2
          · exact b1.2
        have hcard2 : (insert b1'.1 ({b1.1} : Finset α)).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hne'.symm]), Finset.card_singleton]
        have hbound := hattach_all (insert b1'.1 {b1.1}) hsub2 hT2
        rw [hcard2] at hbound
        omega
      · -- `rK ≥ 2`: apply Fan Chung's Theorem to `G.induce K` to get an induced tree `TK ⊆ K` of size ≥ 2*rK - 1 ≥ 3
        have hrK2 : 2 ≤ rK := by omega
        have hchung := chung_induced_tree_bound (Fintype.card K) (G.induce K) le_rfl hK_conn
        -- Extract a witnessing induced tree `tK : Finset K` with `2 * rK - 1 ≤ tK.card`
        have hex_tK : ∃ tK : Finset K, 2 * rK - 1 ≤ tK.card ∧
            ((G.induce K).induce (tK : Set K)).IsTree := by
          set Aset : Set ℕ := { m | ∃ s : Finset K, s.card = m ∧ ((G.induce K).induce (s : Set K)).IsTree }
          have hAne : Aset.Nonempty := by
            obtain ⟨b0'⟩ := hK_conn.nonempty
            refine ⟨1, {b0'}, by simp, ?_⟩
            have hs : (↑({b0'} : Finset K) : Set K) = {b0'} := by simp
            rw [hs]
            have : Nonempty ↥({b0'} : Set K) := ⟨⟨b0', by simp⟩⟩
            have : Subsingleton ↥({b0'} : Set K) := ⟨fun x y => by
              apply Subtype.ext
              exact (Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm⟩
            exact IsTree.of_subsingleton
          have hAfin : Aset.Finite := by
            apply Set.Finite.subset (Set.finite_Iic (Fintype.card K))
            rintro m ⟨s, rfl, _⟩
            exact Finset.card_le_univ s
          have hmem : sSup Aset ∈ Aset := Nat.sSup_mem hAne hAfin.bddAbove
          obtain ⟨tK, htK_card, htK_tree⟩ := hmem
          refine ⟨tK, ?_, htK_tree⟩
          change 2 * rK - 1 ≤ sSup Aset at hchung
          omega
        obtain ⟨tK, htK_ge, htK_tree⟩ := hex_tK
        let TK : Finset α := tK.map (Function.Embedding.subtype (· ∈ K))
        have hTK_tree : (G.induce (TK : Set α)).IsTree := isTree_induce_map_subtype htK_tree
        have hTK_sub : (TK : Set α) ⊆ K := by
          intro x hx
          simp only [TK, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
            Finset.mem_coe] at hx
          obtain ⟨y, _, rfl⟩ := hx
          exact y.2
        have hTK_card : TK.card = tK.card := Finset.card_map _
        have hbound := hattach_all TK hTK_sub hTK_tree
        -- Arithmetic: `m ≥ 2*rK - 1 ≥ 3`, `ℓ ≥ 1` ⟹ `m * (ℓ + 1) ≥ 2 * (rK + ℓ) ≥ 2 * r`
        have hm3 : 3 ≤ TK.card := by omega
        have hmul_ge : 2 * (rK + ℓ) ≤ TK.card * (ℓ + 1) := by
          have h1 : (2 * rK - 1) * (ℓ + 1) ≤ TK.card * (ℓ + 1) :=
            Nat.mul_le_mul_right (ℓ + 1) (by omega)
          have h2 : 2 * (rK + ℓ) ≤ (2 * rK - 1) * (ℓ + 1) := by
            have h3 : (2 * rK - 1) * (ℓ + 1) = (2 * rK - 1) + (2 * rK - 1) * ℓ := by
              rw [Nat.mul_add, Nat.mul_one, add_comm]
            have h4 : 3 * ℓ ≤ (2 * rK - 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
            omega
          exact h2.trans h1
        omega

end CutVertexTheorem

/-! ## Section 5: Complete Closure of `WrittenOnTheWallII.GraphConjecture84` -/

section MainTheorem

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
**Tier 1 Machine-Checked Complete Proof of `WrittenOnTheWallII.GraphConjecture84.conjecture84`:**

For every nontrivial finite simple connected graph `G` with `0 < G.minDegree`,
$$\frac{2 \cdot \mathrm{rad}(G)}{\delta(G)} \le \mathrm{tree}(G).$$
-/
theorem conjecture84 (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hδ : 0 < G.minDegree) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  by_cases hδ2 : 2 ≤ G.minDegree
  · -- Case `δ(G) ≥ 2`: a radial shortest path gives `rad(G) + 1 ≤ tree(G)`
    obtain ⟨c, _⟩ := exists_center_forall_dist_le h
    obtain ⟨w, hw⟩ := exists_dist_ge_radius h c
    have htree_ge : G.radius.toNat + 1 ≤ largestInducedTreeSize G := by
      have := dist_add_one_le_largestInducedTreeSize h c w
      omega
    have hδ_pos : (0 : ℝ) < (G.minDegree : ℝ) := by exact_mod_cast hδ
    rw [div_le_iff₀ hδ_pos]
    have hδ_real : (2 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hδ2
    have htree_real : (G.radius.toNat : ℝ) + 1 ≤ (largestInducedTreeSize G : ℝ) := by
      exact_mod_cast htree_ge
    nlinarith
  · -- Case `δ(G) = 1`
    have hδ1 : G.minDegree = 1 := by omega
    rw [hδ1]
    simp only [Nat.cast_one, div_one]
    have hgoal_nat : 2 * G.radius.toNat ≤ largestInducedTreeSize G := by
      by_cases hcard2 : Fintype.card α ≤ 2
      · -- `|V| = 2`: connected graph on 2 vertices is `K_2`, which is a tree
        have hcard_eq : Fintype.card α = 2 := by
          have := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial α)
          omega
        have hacyc : G.IsAcyclic := by
          intro v c hc
          have h3 := hc.three_le_length
          have hlt : c.tail.IsPath := by
            rw [Walk.isPath_def, c.support_tail_of_not_nil hc.not_nil]
            exact hc.support_nodup
          have hlen_lt : c.tail.length < Fintype.card α := hlt.length_lt
          have hlen_c := c.length_tail_add_one hc.not_nil
          omega
        have htree : G.IsTree := ⟨h, hacyc⟩
        have h1 := two_mul_radius_le_card_of_isTree htree
        have hTuniv : (G.induce ((Finset.univ : Finset α) : Set α)).IsTree := by
          rw [Finset.coe_univ]
          exact (induceUnivIso G).symm.isTree_iff.mp htree
        have h2 := card_le_largestInducedTreeSize hTuniv
        rw [Finset.card_univ] at h2
        omega
      · -- `|V| ≥ 3` and `δ(G) = 1`: unique neighbor of a degree-1 vertex is a cut vertex
        obtain ⟨u, hu_deg⟩ := G.exists_minimal_degree_vertex
        rw [hδ1] at hu_deg
        obtain ⟨v, huv, hv_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu_deg.symm
        have hcut : HasCutVertex G := by
          refine ⟨v, ?_⟩
          -- Pick a third vertex `w ∉ {u, v}`
          have hex_w : ∃ w : α, w ≠ u ∧ w ≠ v := by
            by_contra hall
            push Not at hall
            have hsub : (Finset.univ : Finset α) ⊆ {u, v} := by
              intro z _
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases hzu : z = u
              · exact Or.inl hzu
              · exact Or.inr (hall z hzu)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_univ] at hle
            have hle2 : ({u, v} : Finset α).card ≤ 2 := Finset.card_le_two
            omega
          obtain ⟨w, hwu, hwv⟩ := hex_w
          have hsep : IsSeparation G v ({u, v} : Set α) ({u}ᶜ : Set α) :=
            { union_eq := by ext z; simp; tauto
              inter_eq := by
                ext z
                simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                  Set.mem_compl_iff]
                constructor
                · rintro ⟨rfl | rfl, hzu⟩
                  · exact (hzu rfl).elim
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, huv.ne.symm⟩
              nonempty_A := ⟨u, Or.inl rfl, huv.ne⟩
              nonempty_B := ⟨w, hwu, hwv⟩
              no_adj := by
                intro a ⟨haA, hav⟩ b ⟨hbu, hbv⟩ hab
                have hau : a = u := haA.resolve_right hav
                subst hau
                exact hbv (hv_uniq b hab) }
          exact hsep.not_connected_compl
        exact two_mul_radius_le_largestInducedTreeSize_of_hasCutVertex (Fintype.card α) G le_rfl h hcut
    exact_mod_cast hgoal_nat

end MainTheorem

#print axioms chung_induced_tree_bound
#print axioms two_mul_radius_le_card_of_isTree
#print axioms two_mul_radius_le_largestInducedTreeSize_of_hasCutVertex
#print axioms conjecture84

end Discoveries2026.GraphConjecture84Proof
