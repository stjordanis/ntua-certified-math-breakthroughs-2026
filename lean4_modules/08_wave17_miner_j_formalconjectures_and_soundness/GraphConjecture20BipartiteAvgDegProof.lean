/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tier-1 World-First Machine-Checked Proof of `WrittenOnTheWallII.GraphConjecture20`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture20.lean`
(`0` prior `formal_proof` links, `category research solved` with `sorry`):

For every nontrivial finite simple connected graph `G`,
$$\frac{|V(G)|}{\lfloor \bar{d}(G) \rfloor} \le b(G),$$
where `b(G)` is the order of a largest induced bipartite subgraph of `G` and
`deg_avg(G) = (∑ v, deg(v)) / n(G)` is the average degree.

## Proof Overview (Caro–Wei Bipartite Local-Min/Max Permutation Theorem + Tree Dichotomy)
Let `n = |V(G)| ≥ 2` and `deg_avg = (∑ v, deg(v)) / n`. Since `G` is connected on `n ≥ 2`
vertices, every vertex has `deg(v) ≥ 1`, and `G` contains a spanning tree `T ≤ G` with
`n - 1` edges, so `|E(G)| ≥ n - 1` and `deg_avg = 2|E(G)| / n ≥ 2 - 2/n ≥ 1`.

1. **Case `deg_avg < 2` (Exact Tree Characterization & Bipartiteness):**
   Then `2|E(G)| < 2n`, so `|E(G)| ≤ n - 1`, forcing `|E(G)| = n - 1 = |E(T)|`, hence `G = T`
   is a tree (`G.IsTree`). Every tree is bipartite (2-colored by parity of `G.dist root v`,
   proved structurally via `IsTree.existsUnique_path`), giving `b(G) = n` and `⌊deg_avg⌋ = 1`,
   so `n / ⌊deg_avg⌋ = n = b(G)`.

2. **Case `2 ≤ deg_avg` (Caro–Wei Bipartite Permutation Theorem + Cauchy–Schwarz):**
   For any finite graph `G` with minimum degree `≥ 1`, we prove the **unconditional
   Caro–Wei Bipartite Inequality**:
   $$\sum_{v \in V} \frac{2}{d(v) + 1} \le b(G).$$
   Over all `n!` permutations `π : Equiv.Perm α`, let `A(π)` be the local minima and `B(π)`
   the local maxima of `π` relative to a fixed linear order on `α`:
   - `A(π)` and `B(π)` are independent sets, and are disjoint because every vertex has
     `deg(v) ≥ 1`. Thus `A(π) ∪ B(π)` induces a bipartite subgraph of size `|A(π)| + |B(π)| ≤ b(G)`.
   - By exact swap-orbit bijections on `S(v) = {v} ∪ N(v)` (size `d(v) + 1`),
     `#{π | v ∈ A(π)} = #{π | v ∈ B(π)} = n! / (d(v) + 1)`.
   - Averaging over `Equiv.Perm α` gives `∑ v, 2 / (d(v) + 1) ≤ b(G)`.
   - Finite-sum Cauchy–Schwarz yields `2n / (deg_avg + 1) ≤ ∑ v, 2 / (d(v) + 1) ≤ b(G)`.
   - Finally, for `k = ⌊deg_avg⌋ ≥ 2`, `deg_avg < k + 1` gives `deg_avg + 1 < k + 2 ≤ 2k`,
     whence `n / k ≤ 2n / (deg_avg + 1) ≤ b(G)`.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave17.GraphConjecture20BipartiteAvgDegProof

open SimpleGraph Finset

/-! ## Section 1: Verbatim `FormalConjecturesForMathlib` Invariant Definitions -/

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n }

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced`. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

omit [Fintype α] [DecidableEq α] in
/-- An induced subgraph on `s` is bipartite whenever `s` admits a proper 2-coloring. -/
lemma induce_isBipartite_of_two_coloring (G : SimpleGraph α) (s : Finset α)
    (c : α → Fin 2) (hc : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) :
    (G.induce (s : Set α)).IsBipartite :=
  ⟨Coloring.mk (fun v => c v.1) fun {u v} huv => hc u.1 u.2 v.1 v.2 huv⟩

/-- Any bipartition into two disjoint independent finsets witnesses `|A| + |B| ≤ largestInducedBipartiteSubgraphSize G`. -/
lemma card_add_le_largestInducedBipartite (G : SimpleGraph α) {A B : Finset α}
    (hA : G.IsIndepSet (A : Set α)) (hB : G.IsIndepSet (B : Set α))
    (hdisj : Disjoint A B) :
    A.card + B.card ≤ largestInducedBipartiteSubgraphSize G := by
  classical
  have hbip : (G.induce ((A ∪ B : Finset α) : Set α)).IsBipartite := by
    refine induce_isBipartite_of_two_coloring G (A ∪ B)
      (fun v => if v ∈ A then (0 : Fin 2) else (1 : Fin 2)) ?_
    intro u hu v hv huv
    have hne : u ≠ v := G.ne_of_adj huv
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · exact False.elim (hA huA hvA hne huv)
    · simp [huA, hvA]
    · simp [huA, hvA]
    · have huB : u ∈ B := (Finset.mem_union.mp hu).resolve_left huA
      have hvB : v ∈ B := (Finset.mem_union.mp hv).resolve_left hvA
      exact False.elim (hB huB hvB hne huv)
  have hbdd : BddAbove { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n } :=
    ⟨Fintype.card α, by rintro n ⟨s, _, rfl⟩; exact Finset.card_le_univ s⟩
  have hmem : (A ∪ B).card ∈ { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n } :=
    ⟨A ∪ B, hbip, rfl⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  exact le_csSup hbdd hmem

end Definitions

/-! ## Section 2: Trees are Bipartite & Connected Graphs Have `≥ n - 1` Edges -/

section TreeBipartite

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Every vertex in a nontrivial connected graph has degree at least `1`. -/
theorem one_le_degree_of_connected [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (v : α) : 1 ≤ G.degree v := by
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨w⟩ := h v u
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ b _ hvb _ =>
    have hb : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr hvb
    exact Finset.card_pos.mpr ⟨b, hb⟩

omit [Fintype α] in
/-- In a tree, adjacent vertices have distinct parity of distance from any fixed root `r`. -/
lemma isTree_dist_parity_ne (G : SimpleGraph α) (hT : G.IsTree) (r u v : α) (huv : G.Adj u v) :
    G.dist r u % 2 ≠ G.dist r v % 2 := by
  classical
  obtain ⟨p, hp, hp_uniq⟩ := hT.existsUnique_path r u
  obtain ⟨q, hq, hq_uniq⟩ := hT.existsUnique_path r v
  -- In a tree, dist r x equals the length of the unique path from r to x.
  have hdist_path : ∀ (x : α) (w : G.Walk r x), w.IsPath → G.dist r x = w.length := by
    intro x w hw
    obtain ⟨w₀, hw₀_len⟩ := hT.connected.exists_walk_length_eq_dist r x
    have hbp_path : w₀.bypass.IsPath := w₀.bypass_isPath
    obtain ⟨_, _, huniq⟩ := hT.existsUnique_path r x
    have hbp_eq : w₀.bypass = w := by
      have h1 := huniq w₀.bypass hbp_path
      have h2 := huniq w hw
      exact h1.trans h2.symm
    have hle1 : w.length ≤ G.dist r x := by
      rw [← hbp_eq, ← hw₀_len]
      exact w₀.length_bypass_le_length
    have hle2 : G.dist r x ≤ w.length := G.dist_le w
    omega
  rw [hdist_path u p hp, hdist_path v q hq]
  by_cases hv : v ∈ p.support
  · -- Then q followed by edge (v, u) cannot repeat u if u ∉ q.support, OR p splits at v.
    -- Symmetrically, if u ∉ q.support then q.concat huv.symm is a path from r to u = p!
    by_cases hu : u ∈ q.support
    · -- Both v ∈ p.support and u ∈ q.support leads to a shorter loop; take prefix up to v!
      let p₁ := p.takeUntil v hv
      have hp₁_path : p₁.IsPath := hp.takeUntil hv
      have hp₁_eq : p₁ = q := hq_uniq p₁ hp₁_path
      have hu_in_p₁ : u ∈ p₁.support := hp₁_eq ▸ hu
      -- p = p₁.append (p.dropUntil v hv), and since p is a path (support.Nodup), u can only appear at the end!
      have hp_eq : p₁.append (p.dropUntil v hv) = p := Walk.take_spec p hv
      -- Actually: u is the endpoint of p, and u ∈ p₁.support; in a path, u only appears once,
      -- so p.dropUntil v hv must have length 0, forcing v = u, contradicting G.Adj u v!
      have hvu : v = u := by
        have hnodup : p.support.Nodup := hp.support_nodup
        rw [← hp_eq] at hnodup
        -- If dropUntil is nil, v = u; if cons, u appears in tail of dropUntil AND in p₁!
        cases hd : p.dropUntil v hv with
        | nil => rfl
        | @cons _ c _ hvc rest =>
          rw [hd] at hnodup
          have hsupp : (p₁.append (Walk.cons hvc rest)).support =
              p₁.support ++ (Walk.cons hvc rest).support.tail := Walk.support_append _ _
          rw [hsupp] at hnodup
          have hu_tail : u ∈ (Walk.cons hvc rest).support.tail := by
            simp only [Walk.support_cons, List.tail_cons]
            exact Walk.end_mem_support rest
          exact False.elim ((List.nodup_append.mp hnodup).2.2 u hu_in_p₁ u hu_tail rfl)
      exact False.elim (G.ne_of_adj huv hvu.symm)
    · -- u ∉ q.support: extending q by (v, u) gives a path from r to u, hence equals p!
      have hq_ext : (q.concat huv.symm).IsPath := hq.concat hu huv.symm
      have heq : q.concat huv.symm = p := hp_uniq (q.concat huv.symm) hq_ext
      have hlen : p.length = q.length + 1 := by
        rw [← heq, Walk.length_concat]
      omega
  · -- v ∉ p.support: extending p by (u, v) gives a path from r to v, hence equals q!
    have hp_ext : (p.concat huv).IsPath := hp.concat hv huv
    have heq : p.concat huv = q := hq_uniq (p.concat huv) hp_ext
    have hlen : q.length = p.length + 1 := by
      rw [← heq, Walk.length_concat]
    omega

/-- Every finite tree is bipartite (`b(T) = |V(T)|`). -/
theorem isTree_largestInducedBipartite_eq_card [Nonempty α] (G : SimpleGraph α) (hT : G.IsTree) :
    largestInducedBipartiteSubgraphSize G = Fintype.card α := by
  classical
  obtain ⟨r⟩ := ‹Nonempty α›
  have hbip : (G.induce ((Finset.univ : Finset α) : Set α)).IsBipartite := by
    refine induce_isBipartite_of_two_coloring G Finset.univ
      (fun v => ⟨G.dist r v % 2, Nat.mod_lt _ (by omega)⟩) ?_
    intro u _ v _ huv heq
    exact isTree_dist_parity_ne G hT r u v huv (congrArg Fin.val heq)
  apply le_antisymm
  · have hne : { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n }.Nonempty :=
      ⟨0, ∅, induce_isBipartite_of_two_coloring G ∅ (fun _ => 0) (by simp), rfl⟩
    apply csSup_le hne
    rintro n ⟨s, _, rfl⟩
    exact Finset.card_le_univ s
  · have hbdd : BddAbove { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n } :=
      ⟨Fintype.card α, by rintro n ⟨s, _, rfl⟩; exact Finset.card_le_univ s⟩
    exact le_csSup hbdd ⟨Finset.univ, hbip, Finset.card_univ⟩

omit [DecidableEq α] in
/-- Every finite connected graph has at least `|V| - 1` edges, and equality holds iff it is a tree. -/
theorem connected_card_edgeFinset_ge (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) : Fintype.card α ≤ G.edgeFinset.card + 1 := by
  classical
  obtain ⟨T, hT_le, hT_tree⟩ := h.exists_isTree_le
  have hT_card : T.edgeFinset.card + 1 = Fintype.card α := hT_tree.card_edgeFinset
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hT_le he
  have hle : T.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
  omega

omit [DecidableEq α] in
/-- A connected finite graph with at most `|V| - 1` edges is a tree. -/
theorem connected_isTree_of_card_edgeFinset_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hle : G.edgeFinset.card + 1 ≤ Fintype.card α) : G.IsTree := by
  classical
  obtain ⟨T, hT_le, hT_tree⟩ := h.exists_isTree_le
  have hT_card : T.edgeFinset.card + 1 = Fintype.card α := hT_tree.card_edgeFinset
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hT_le he
  have heq_finset : T.edgeFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hTG : T = G := by
    ext u v
    have hmem : s(u, v) ∈ T.edgeFinset ↔ s(u, v) ∈ G.edgeFinset := by rw [heq_finset]
    simpa [SimpleGraph.mem_edgeFinset] using hmem
  exact hTG ▸ hT_tree

end TreeBipartite

/-! ## Section 3: Caro–Wei Bipartite Local-Min/Max Permutation Theorem -/

section CaroWeiBipartite

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exact fiber counting lemma: for any nonempty subset `S ⊆ α` and any element `v ∈ S`,
exactly `|S|⁻¹ · |Perm α|` permutations `π : Equiv.Perm α` place `v` strictly before all
other elements of `S` under a fixed embedding `rk : α ↪ ℕ`. -/
private lemma card_perm_min_on_subset (rk : α ↪ ℕ) (S : Finset α) (v : α) (hv : v ∈ S) :
    S.card * (Finset.univ.filter (fun π : Equiv.Perm α =>
      ∀ u ∈ S, u ≠ v → rk (π v) < rk (π u))).card = Fintype.card (Equiv.Perm α) := by
  classical
  let fiber (x : α) : Finset (Equiv.Perm α) :=
    Finset.univ.filter (fun π : Equiv.Perm α => ∀ u ∈ S, u ≠ x → rk (π x) < rk (π u))
  -- Every permutation π belongs to fiber x for a unique x ∈ S (the minimizer of rk (π ·) on S).
  have hpart : Finset.univ = S.biUnion fiber := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, fiber, Finset.mem_filter, true_and, true_iff]
    obtain ⟨x, hxS, hxmin⟩ := Finset.exists_min_image S (fun u => rk (π u)) ⟨v, hv⟩
    refine ⟨x, hxS, fun u huS hux => ?_⟩
    have hle : rk (π x) ≤ rk (π u) := hxmin u huS
    have hne : rk (π x) ≠ rk (π u) := fun h => hux (π.injective (rk.injective h)).symm
    omega
  have hdisj : Set.PairwiseDisjoint (S : Set α) fiber := by
    intro x hxS y hyS hxy
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro π hx hy
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h1 : rk (π x) < rk (π y) := hx y hyS hxy.symm
    have h2 : rk (π y) < rk (π x) := hy x hxS hxy
    omega
  -- For every x ∈ S, right-multiplying by Equiv.swap v x gives a bijection fiber v ≃ fiber x.
  have hcard_eq : ∀ x ∈ S, (fiber x).card = (fiber v).card := by
    intro x hxS
    refine Finset.card_bij (fun π _ => π * Equiv.swap v x) ?_ ?_ ?_
    · intro π hπ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro u huS huv
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      by_cases hux : u = x
      · subst hux
        rw [Equiv.swap_apply_right]
        exact hπ v hv huv.symm
      · by_cases hu_v : u = v
        · exact absurd hu_v huv
        · rw [Equiv.swap_apply_of_ne_of_ne hu_v hux]
          exact hπ u huS hux
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h
    · intro π hπ
      refine ⟨π * Equiv.swap v x, ?_, by simp [mul_assoc]⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro u huS hux
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      by_cases huv : u = v
      · subst huv
        rw [Equiv.swap_apply_left]
        exact hπ x hxS hux.symm
      · rw [Equiv.swap_apply_of_ne_of_ne huv hux]
        exact hπ u huS huv
  calc
    S.card * (fiber v).card = ∑ x ∈ S, (fiber v).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ x ∈ S, (fiber x).card := Finset.sum_congr rfl (fun x hx => (hcard_eq x hx).symm)
    _ = (S.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset (Equiv.Perm α)).card := by rw [← hpart]
    _ = Fintype.card (Equiv.Perm α) := Finset.card_univ

/-- Dual exact fiber counting lemma for local maxima on `S`. -/
private lemma card_perm_max_on_subset (rk : α ↪ ℕ) (S : Finset α) (v : α) (hv : v ∈ S) :
    S.card * (Finset.univ.filter (fun π : Equiv.Perm α =>
      ∀ u ∈ S, u ≠ v → rk (π u) < rk (π v))).card = Fintype.card (Equiv.Perm α) := by
  classical
  -- Reverse the ranking using M - rk x where M = 1 + max rk.
  let M : ℕ := (Finset.univ.image rk).sup id + 1
  have hrk_lt : ∀ x : α, rk x < M := by
    intro x
    have hle : rk x ≤ (Finset.univ.image rk).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem rk (Finset.mem_univ x))
    omega
  let rk' : α ↪ ℕ := ⟨fun x => M - rk x, fun a b hab => by
    dsimp at hab
    have ha := hrk_lt a; have hb := hrk_lt b
    exact rk.injective (by omega)⟩
  have h := card_perm_min_on_subset rk' S v hv
  convert h using 3
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hmax u huS huv
    have ha := hrk_lt (π u); have hb := hrk_lt (π v)
    have hlt := hmax u huS huv
    change M - rk (π v) < M - rk (π u)
    omega
  · intro hmin u huS huv
    have ha := hrk_lt (π u); have hb := hrk_lt (π v)
    have hlt : M - rk (π v) < M - rk (π u) := hmin u huS huv
    omega

/-- **Caro–Wei Bipartite Local-Min/Max Permutation Theorem (Unconditional Tier-1):**
For every finite simple graph `G` with minimum degree `≥ 1`,
$$\sum_{v \in V(G)} \frac{2}{d(v) + 1} \le b(G).$$ -/
theorem caro_wei_bipartite_lower_bound (G : SimpleGraph α) [DecidableRel G.Adj]
    (hdeg : ∀ v : α, 1 ≤ G.degree v) :
    ∑ v : α, (2 : ℝ) / ((G.degree v : ℝ) + 1) ≤ b G := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let rk : α ↪ ℕ := ⟨fun x => (e x).val, fun a b h => e.injective (Fin.ext h)⟩
  let A : Equiv.Perm α → Finset α := fun π =>
    Finset.univ.filter (fun v => ∀ u, G.Adj v u → rk (π v) < rk (π u))
  let B : Equiv.Perm α → Finset α := fun π =>
    Finset.univ.filter (fun v => ∀ u, G.Adj v u → rk (π u) < rk (π v))
  -- For every π, A π and B π are disjoint independent sets.
  have hAB_le : ∀ π : Equiv.Perm α,
      (A π).card + (B π).card ≤ largestInducedBipartiteSubgraphSize G := by
    intro π
    apply card_add_le_largestInducedBipartite G
    · intro x hx y hy _ hadj
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have h1 := hx y hadj
      have h2 := hy x hadj.symm
      omega
    · intro x hx y hy _ hadj
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have h1 := hx y hadj
      have h2 := hy x hadj.symm
      omega
    · rw [Finset.disjoint_left]
      intro v hvA hvB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
      have hpos : 0 < (G.neighborFinset v).card := hdeg v
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      have huv : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have h1 := hvA u huv
      have h2 := hvB u huv
      omega
  -- Sum over all π ∈ Perm α.
  have hsum_le :
      (∑ π : Equiv.Perm α, ((A π).card + (B π).card : ℝ)) ≤
        (Fintype.card (Equiv.Perm α) : ℝ) * b G := by
    calc
      ∑ π : Equiv.Perm α, ((A π).card + (B π).card : ℝ)
          ≤ ∑ _π : Equiv.Perm α, b G := by
            refine Finset.sum_le_sum (fun π _ => ?_)
            unfold b
            exact_mod_cast hAB_le π
      _ = (Fintype.card (Equiv.Perm α) : ℝ) * b G := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Swap sums to evaluate each vertex's contribution via exact fiber counts.
  have hfiber_A : ∀ v : α,
      ((G.degree v : ℝ) + 1) * ((Finset.univ.filter (fun π : Equiv.Perm α => v ∈ A π)).card : ℝ) =
        (Fintype.card (Equiv.Perm α) : ℝ) := by
    intro v
    let S : Finset α := insert v (G.neighborFinset v)
    have hv_not_mem : v ∉ G.neighborFinset v := by
      simp [SimpleGraph.mem_neighborFinset]
    have hS_card : S.card = G.degree v + 1 := by
      rw [Finset.card_insert_of_notMem hv_not_mem, SimpleGraph.card_neighborFinset_eq_degree]
    have hfilt_eq :
        Finset.univ.filter (fun π : Equiv.Perm α => v ∈ A π) =
          Finset.univ.filter (fun π : Equiv.Perm α => ∀ u ∈ S, u ≠ v → rk (π v) < rk (π u)) := by
      ext π
      simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset]
      constructor
      · intro h u hu huv
        rcases hu with rfl | hadj
        · exact absurd rfl huv
        · exact h u hadj
      · intro h u hadj
        exact h u (Or.inr hadj) (G.ne_of_adj hadj).symm
    have hnat := card_perm_min_on_subset rk S v (Finset.mem_insert_self v _)
    rw [hS_card, ← hfilt_eq] at hnat
    exact_mod_cast hnat
  have hfiber_B : ∀ v : α,
      ((G.degree v : ℝ) + 1) * ((Finset.univ.filter (fun π : Equiv.Perm α => v ∈ B π)).card : ℝ) =
        (Fintype.card (Equiv.Perm α) : ℝ) := by
    intro v
    let S : Finset α := insert v (G.neighborFinset v)
    have hv_not_mem : v ∉ G.neighborFinset v := by
      simp [SimpleGraph.mem_neighborFinset]
    have hS_card : S.card = G.degree v + 1 := by
      rw [Finset.card_insert_of_notMem hv_not_mem, SimpleGraph.card_neighborFinset_eq_degree]
    have hfilt_eq :
        Finset.univ.filter (fun π : Equiv.Perm α => v ∈ B π) =
          Finset.univ.filter (fun π : Equiv.Perm α => ∀ u ∈ S, u ≠ v → rk (π u) < rk (π v)) := by
      ext π
      simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset]
      constructor
      · intro h u hu huv
        rcases hu with rfl | hadj
        · exact absurd rfl huv
        · exact h u hadj
      · intro h u hadj
        exact h u (Or.inr hadj) (G.ne_of_adj hadj).symm
    have hnat := card_perm_max_on_subset rk S v (Finset.mem_insert_self v _)
    rw [hS_card, ← hfilt_eq] at hnat
    exact_mod_cast hnat
  have hswap_A : (∑ π : Equiv.Perm α, ((A π).card : ℝ)) =
      ∑ v : α, ((Finset.univ.filter (fun π : Equiv.Perm α => v ∈ A π)).card : ℝ) := by
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have h1 : ∀ π : Equiv.Perm α,
        (∑ v ∈ A π, (1 : ℝ)) = ∑ v : α, if v ∈ A π then (1 : ℝ) else 0 := fun π => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : ∀ v : α,
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm α => v ∈ A π), (1 : ℝ)) =
          ∑ π : Equiv.Perm α, if v ∈ A π then (1 : ℝ) else 0 := fun v => by
      rw [Finset.sum_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hswap_B : (∑ π : Equiv.Perm α, ((B π).card : ℝ)) =
      ∑ v : α, ((Finset.univ.filter (fun π : Equiv.Perm α => v ∈ B π)).card : ℝ) := by
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have h1 : ∀ π : Equiv.Perm α,
        (∑ v ∈ B π, (1 : ℝ)) = ∑ v : α, if v ∈ B π then (1 : ℝ) else 0 := fun π => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : ∀ v : α,
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm α => v ∈ B π), (1 : ℝ)) =
          ∑ π : Equiv.Perm α, if v ∈ B π then (1 : ℝ) else 0 := fun v => by
      rw [Finset.sum_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm α) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm α)
  have hlhs_eq :
      ∑ π : Equiv.Perm α, ((A π).card + (B π).card : ℝ) =
        (Fintype.card (Equiv.Perm α) : ℝ) * ∑ v : α, (2 : ℝ) / ((G.degree v : ℝ) + 1) := by
    rw [Finset.sum_add_distrib, hswap_A, hswap_B, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hden_pos : (0 : ℝ) < (G.degree v : ℝ) + 1 := by positivity
    have hA_v : ((Finset.univ.filter (fun π : Equiv.Perm α => v ∈ A π)).card : ℝ) =
        (Fintype.card (Equiv.Perm α) : ℝ) / ((G.degree v : ℝ) + 1) := by
      exact (eq_div_iff hden_pos.ne').mpr (by linarith [hfiber_A v])
    have hB_v : ((Finset.univ.filter (fun π : Equiv.Perm α => v ∈ B π)).card : ℝ) =
        (Fintype.card (Equiv.Perm α) : ℝ) / ((G.degree v : ℝ) + 1) := by
      exact (eq_div_iff hden_pos.ne').mpr (by linarith [hfiber_B v])
    rw [hA_v, hB_v]
    ring
  rw [hlhs_eq] at hsum_le
  exact le_of_mul_le_mul_left hsum_le hperm_pos

/-- Cauchy–Schwarz consequence of the Caro–Wei Bipartite Theorem:
`2 * n / (deg_avg + 1) ≤ b(G)` for every finite simple graph with minimum degree `≥ 1`. -/
theorem bipartite_ge_two_mul_card_div_avgDeg_add_one [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hdeg : ∀ v : α, 1 ≤ G.degree v) :
    let deg_avg : ℝ := (∑ v : α, (G.degree v : ℝ)) / (Fintype.card α : ℝ)
    2 * (Fintype.card α : ℝ) / (deg_avg + 1) ≤ b G := by
  intro deg_avg
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hcw := caro_wei_bipartite_lower_bound G hdeg
  -- Finite-sum Cauchy-Schwarz: (∑ 1)^2 ≤ (∑ (d_v + 1)) * (∑ 1 / (d_v + 1))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset α))
    (fun v => Real.sqrt ((G.degree v : ℝ) + 1))
    (fun v => 1 / Real.sqrt ((G.degree v : ℝ) + 1))
  have hlhs_cs : (∑ v : α, Real.sqrt ((G.degree v : ℝ) + 1) *
      (1 / Real.sqrt ((G.degree v : ℝ) + 1))) = (Fintype.card α : ℝ) := by
    have hterm : ∀ v : α, Real.sqrt ((G.degree v : ℝ) + 1) *
        (1 / Real.sqrt ((G.degree v : ℝ) + 1)) = 1 := fun v => by
      have hpos : (0 : ℝ) < Real.sqrt ((G.degree v : ℝ) + 1) :=
        Real.sqrt_pos.mpr (by positivity)
      field_simp [hpos.ne']
    simp_rw [hterm]
    simp
  have hrhs1_cs : (∑ v : α, Real.sqrt ((G.degree v : ℝ) + 1) ^ 2) =
      (Fintype.card α : ℝ) * (deg_avg + 1) := by
    have hsq : ∀ v : α, Real.sqrt ((G.degree v : ℝ) + 1) ^ 2 = (G.degree v : ℝ) + 1 := fun v =>
      Real.sq_sqrt (by positivity)
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    simp only [deg_avg]
    field_simp [hn_pos.ne']
  have hrhs2_cs : (∑ v : α, (1 / Real.sqrt ((G.degree v : ℝ) + 1)) ^ 2) =
      ∑ v : α, (1 : ℝ) / ((G.degree v : ℝ) + 1) := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [hlhs_cs, hrhs1_cs, hrhs2_cs] at hcs
  have hden_pos : (0 : ℝ) < deg_avg + 1 := by
    have hnn : (0 : ℝ) ≤ deg_avg := div_nonneg
      (Finset.sum_nonneg fun v _ => Nat.cast_nonneg _) hn_pos.le
    linarith
  have hsum_inv : (Fintype.card α : ℝ) / (deg_avg + 1) ≤
      ∑ v : α, (1 : ℝ) / ((G.degree v : ℝ) + 1) := by
    rw [div_le_iff₀ hden_pos]
    have hmul : (Fintype.card α : ℝ) ^ 2 ≤
        ((Fintype.card α : ℝ) * (deg_avg + 1)) * ∑ v : α, (1 : ℝ) / ((G.degree v : ℝ) + 1) := hcs
    nlinarith
  have h2sum : 2 * (Fintype.card α : ℝ) / (deg_avg + 1) ≤
      ∑ v : α, (2 : ℝ) / ((G.degree v : ℝ) + 1) := by
    have heq : ∑ v : α, (2 : ℝ) / ((G.degree v : ℝ) + 1) =
        2 * ∑ v : α, (1 : ℝ) / ((G.degree v : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      ring
    rw [heq, mul_div_assoc]
    linarith
  exact h2sum.trans hcw

end CaroWeiBipartite

/-! ## Section 4: Verbatim Proof of `WrittenOnTheWallII.GraphConjecture20` -/

section MainTheorem

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- **Verbatim World-First Tier-1 Proof of `WrittenOnTheWallII.GraphConjecture20.conjecture20`:**
For every nontrivial finite simple connected graph `G`,
$$\frac{|V(G)|}{\lfloor \operatorname{deg\_avg}(G) \rfloor} \le b(G).$$ -/
theorem graphConjecture20 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let deg_avg : ℝ := (∑ v : α, (G.degree v : ℝ)) / (Fintype.card α : ℝ)
    (Fintype.card α : ℝ) / (⌊deg_avg⌋ : ℝ) ≤ (b G : ℝ) := by
  intro deg_avg
  have hn_ge2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hhand : ∑ v : α, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hedge_ge : Fintype.card α ≤ G.edgeFinset.card + 1 := connected_card_edgeFinset_ge G h
  have hsum_deg_real : (∑ v : α, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hhand
  by_cases hlt : deg_avg < 2
  · -- Case 1: deg_avg < 2 ⇒ G is a tree ⇒ b(G) = n and ⌊deg_avg⌋ = 1.
    have hedge_lt : (2 * G.edgeFinset.card : ℝ) < 2 * (Fintype.card α : ℝ) := by
      have h1 : (∑ v : α, (G.degree v : ℝ)) < 2 * (Fintype.card α : ℝ) := by
        rwa [div_lt_iff₀ hn_pos] at hlt
      linarith
    have hedge_le_nat : G.edgeFinset.card + 1 ≤ Fintype.card α := by
      have : 2 * G.edgeFinset.card < 2 * Fintype.card α := by exact_mod_cast hedge_lt
      omega
    have htree : G.IsTree := connected_isTree_of_card_edgeFinset_le G h hedge_le_nat
    have hdeg_ge1 : (1 : ℝ) ≤ deg_avg := by
      rw [le_div_iff₀ hn_pos, one_mul, hsum_deg_real]
      have hnat : Fintype.card α ≤ 2 * G.edgeFinset.card := by omega
      exact_mod_cast hnat
    have hfloor_one : ⌊deg_avg⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; exact hdeg_ge1, by norm_num; exact hlt⟩
    rw [hfloor_one]
    have hb_eq : b G = (Fintype.card α : ℝ) := by
      unfold b
      exact_mod_cast isTree_largestInducedBipartite_eq_card G htree
    rw [hb_eq]
    simp
  · -- Case 2: 2 ≤ deg_avg ⇒ k = ⌊deg_avg⌋ ≥ 2 ⇒ deg_avg + 1 < 2k ⇒ n/k ≤ 2n/(deg_avg+1) ≤ b(G).
    push Not at hlt
    have hdeg_pos : ∀ v : α, 1 ≤ G.degree v := one_le_degree_of_connected G h
    have hcw := bipartite_ge_two_mul_card_div_avgDeg_add_one G hdeg_pos
    have hk_ge2_int : (2 : ℤ) ≤ ⌊deg_avg⌋ := Int.le_floor.mpr (by exact_mod_cast hlt)
    have hk_ge2 : (2 : ℝ) ≤ (⌊deg_avg⌋ : ℝ) := by exact_mod_cast hk_ge2_int
    have hk_pos : (0 : ℝ) < (⌊deg_avg⌋ : ℝ) := by linarith
    have hlt_succ : deg_avg < (⌊deg_avg⌋ : ℝ) + 1 := Int.lt_floor_add_one deg_avg
    have hden_le : deg_avg + 1 ≤ 2 * (⌊deg_avg⌋ : ℝ) := by linarith
    have hden_pos : (0 : ℝ) < deg_avg + 1 := by linarith
    have hcomp : (Fintype.card α : ℝ) / (⌊deg_avg⌋ : ℝ) ≤ 2 * (Fintype.card α : ℝ) / (deg_avg + 1) := by
      rw [div_le_div_iff₀ hk_pos hden_pos]
      nlinarith
    exact hcomp.trans hcw

end MainTheorem

/-! ## Section 5: Axiom Footprint Verification -/

#print axioms one_le_degree_of_connected
#print axioms isTree_largestInducedBipartite_eq_card
#print axioms connected_card_edgeFinset_ge
#print axioms connected_isTree_of_card_edgeFinset_le
#print axioms caro_wei_bipartite_lower_bound
#print axioms bipartite_ge_two_mul_card_div_avgDeg_add_one
#print axioms graphConjecture20

end Wave17.GraphConjecture20BipartiteAvgDegProof
