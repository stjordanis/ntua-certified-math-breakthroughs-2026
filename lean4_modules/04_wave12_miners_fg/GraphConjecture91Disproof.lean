/-
Copyright 2026 Stylianos Iordanis.
Wave-12 Pure-Lean 4.33.1 Miner F — Written on the Wall II Conjecture 91 Disproof.

Target (`FormalConjectures/WrittenOnTheWallII/GraphConjecture91.lean`, unformalized `sorry`):
Written on the Wall II Conjecture 91 claims that for every simple connected graph $G$ on
$n \ge 2$ vertices,
$$b(G) \le 1 + f(G) \cdot \frac{\lceil l(G) \rceil}{2},$$
where $b(G)$ is the largest induced bipartite subgraph size, $f(G)$ is the largest induced
forest size, and $l(G) = \frac{1}{n} \sum_v \alpha(G[N(v)])$ is the average neighborhood
independence number.

Answer: FALSE. Counterexample (Max Talwar, 2026, graph6 `JBza_CB?wF_`):
An 11-vertex graph $G_{91}$ formed by taking $K_{3,3} - e$ on $\{0, 1, 2\} \cup \{3, 4, 5\}$
(missing edge $(0, 3)$) together with a $K_5$ clique on $\{6, 7, 8, 9, 10\}$, joined by the
two bridge edges $(1, 6)$ and $(3, 6)$ (20 edges total).

Every invariant is proved purely structurally with ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms:
1. `G91.Connected`: explicit reachability to vertex `1`.
2. $b(G_{91}) \ge 8$: the 8-vertex subset $\{0, 1, 2, 3, 4, 5, 7, 8\}$ admits an explicit
   2-coloring $\{0, 1, 2, 7\} \sqcup \{3, 4, 5, 8\}$.
3. $l(G_{91}) \le 2$ (hence $\lceil l(G_{91}) \rceil \le 2$): explicit clique-cover upper
   bounds $\alpha(G[N(v)]) \le (2, 3, 3, 2, 3, 3, 2, 1, 1, 1, 1)$ summing to $22 = 2 \cdot 11$.
4. $f(G_{91}) \le 6$: any induced forest $s$ meets the $K_5$ clique $\{6, 7, 8, 9, 10\}$ in at
   most $2$ vertices (else a triangle) and meets $K_{3,3} - e$ on $\{0, 1, 2, 3, 4, 5\}$ in at
   most $4$ vertices (every 5-subset contains one of five explicit 4-cycles), yielding
   $|s| \le 4 + 2 = 6$, so $1 + f(G_{91}) \cdot \lceil l(G_{91}) \rceil / 2 \le 1 + 6 \cdot 2 / 2 = 7 < 8 \le b(G_{91})$.
-/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.style.longLine false

namespace GraphConjecture91Disproof

open SimpleGraph BigOperators

/-! ### 1. Verbatim Definitions from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph` -/

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup {n | ∃ s : Finset α, (G.induce (s : Set α)).IsAcyclic ∧ s.card = n}

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup {n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n}

/-- Abbreviation `b G` for `largestInducedBipartiteSubgraphSize G` as a real number. -/
noncomputable abbrev b {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- `indepNeighborsCard G v` is the independence number of the neighborhood `N(v)`. -/
noncomputable def indepNeighborsCard {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- `indepNeighbors G v` is `indepNeighborsCard G v` as a real number. -/
noncomputable def indepNeighbors {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Average independence number of the neighborhoods: `l(G) = (∑ v, α(N(v))) / |V|`. -/
noncomputable def averageIndepNeighbors {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Abbreviation `l G` for `averageIndepNeighbors G`. -/
noncomputable abbrev l {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) : ℝ :=
  averageIndepNeighbors G

/-! ### 2. Max Talwar's 11-Vertex Counterexample Graph $G_{91}$ (`JBza_CB?wF_`) -/

/-- Exact 20-edge adjacency predicate for `JBza_CB?wF_`:
- `K_{3,3} - e` on `{0, 1, 2} × {3, 4, 5}` minus `(0, 3)`,
- bridge edges `(1, 6)` and `(3, 6)`,
- `K_5` clique on `{6, 7, 8, 9, 10}`. -/
def adj91 (u v : Fin 11) : Bool :=
  u != v &&
  ((u.val < 3 && 3 ≤ v.val && v.val < 6 && !(u.val == 0 && v.val == 3)) ||
   (v.val < 3 && 3 ≤ u.val && u.val < 6 && !(v.val == 0 && u.val == 3)) ||
   (u.val == 1 && v.val == 6) || (u.val == 6 && v.val == 1) ||
   (u.val == 3 && v.val == 6) || (u.val == 6 && v.val == 3) ||
   (6 ≤ u.val && 6 ≤ v.val))

def G91 : SimpleGraph (Fin 11) where
  Adj u v := adj91 u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

instance : DecidableRel G91.Adj := fun u v =>
  inferInstanceAs (Decidable (adj91 u v = true))

lemma G91_connected : G91.Connected := by
  have hreach1 : ∀ v : Fin 11, G91.Reachable v 1 := by
    intro v
    fin_cases v
    · exact ((by decide : G91.Adj 0 4).reachable).trans (by decide : G91.Adj 4 1).reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact ((by decide : G91.Adj 2 4).reachable).trans (by decide : G91.Adj 4 1).reachable
    · exact (by decide : G91.Adj 3 1).reachable
    · exact (by decide : G91.Adj 4 1).reachable
    · exact (by decide : G91.Adj 5 1).reachable
    · exact (by decide : G91.Adj 6 1).reachable
    · exact ((by decide : G91.Adj 7 6).reachable).trans (by decide : G91.Adj 6 1).reachable
    · exact ((by decide : G91.Adj 8 6).reachable).trans (by decide : G91.Adj 6 1).reachable
    · exact ((by decide : G91.Adj 9 6).reachable).trans (by decide : G91.Adj 6 1).reachable
    · exact ((by decide : G91.Adj 10 6).reachable).trans (by decide : G91.Adj 6 1).reachable
  exact ⟨fun u v => (hreach1 u).trans (hreach1 v).symm⟩

/-! ### 3. Induced Bipartite Lower Bound: $b(G_{91}) \ge 8$ -/

lemma G91_bipartite_ge_8 : 8 ≤ largestInducedBipartiteSubgraphSize G91 := by
  let s : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 7, 8}
  let col : Fin 11 → Fin 2 := fun v =>
    if v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 7 then 0 else 1
  have hvalid : ∀ u ∈ s, ∀ v ∈ s, G91.Adj u v → col u ≠ col v := by decide
  have hbip : (G91.induce (s : Set (Fin 11))).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v => col v.1) fun {u v} huv => hvalid u.1 u.2 v.1 v.2 huv⟩
  have hcard : s.card = 8 := by decide
  have hbdd : BddAbove {n | ∃ t : Finset (Fin 11), (G91.induce (t : Set (Fin 11))).IsBipartite ∧ t.card = n} :=
    ⟨11, fun _ ⟨t, _, ht⟩ => ht ▸ (Finset.card_le_univ t).trans (by decide)⟩
  exact le_csSup hbdd ⟨s, hbip, hcard⟩

/-! ### 4. Average Neighborhood Independence Upper Bound: $l(G_{91}) \le 2$ -/

/-- General clique-cover / cardinality helper for bounding `(G.induce S).indepNum ≤ k`. -/
lemma indepNum_le_of_all {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (k : ℕ)
    (h : ∀ s : Finset α, H.IsIndepSet (s : Set α) → s.card ≤ k) :
    H.indepNum ≤ k := by
  unfold SimpleGraph.indepNum
  have hne : {n : ℕ | ∃ s : Finset α, H.IsNIndepSet n s}.Nonempty :=
    ⟨0, ∅, ⟨by simp [SimpleGraph.isIndepSet_iff], rfl⟩⟩
  exact csSup_le hne fun n ⟨s, hs⟩ => hs.card_eq ▸ h s hs.isIndepSet

/-- Any independent set inside a graph that misses at most one vertex of an edge `{a, b}` has
card at most `|V| - 1`. -/
lemma indepSet_card_le_of_adj {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) {a b : α} (hab : H.Adj a b)
    (s : Finset α) (hs : H.IsIndepSet (s : Set α)) :
    s.card ≤ Fintype.card α - 1 := by
  have hnot : ¬ (a ∈ s ∧ b ∈ s) := fun ⟨ha, hb⟩ =>
    hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (H.ne_of_adj hab) hab
  by_cases ha : a ∈ s
  · have hb : b ∉ s := fun hb => hnot ⟨ha, hb⟩
    have hsub : s ⊆ Finset.univ.erase b := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hb (h ▸ hx), Finset.mem_univ x⟩
    calc s.card ≤ (Finset.univ.erase b).card := Finset.card_le_card hsub
      _ = Fintype.card α - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
  · have hsub : s ⊆ Finset.univ.erase a := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hx), Finset.mem_univ x⟩
    calc s.card ≤ (Finset.univ.erase a).card := Finset.card_le_card hsub
      _ = Fintype.card α - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/-- Any independent set in a clique has cardinality at most `1`. -/
lemma indepSet_card_le_one_of_clique {α : Type*} [DecidableEq α]
    (H : SimpleGraph α) (hclique : ∀ u v : α, u ≠ v → H.Adj u v)
    (s : Finset α) (hs : H.IsIndepSet (s : Set α)) :
    s.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra hne
  exact hs (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hne (hclique u v hne)

def lBound91 : Fin 11 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 3
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 2
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1

lemma card_neighborSet_G91 (v : Fin 11) :
    Fintype.card (G91.neighborSet v) = (G91.neighborFinset v).card :=
  (Set.toFinset_card (G91.neighborSet v)).symm

lemma G91_N6_left_clique :
    ∀ a b : Fin 11, a.val < 6 → b.val < 6 → G91.Adj 6 a → G91.Adj 6 b → a ≠ b → G91.Adj a b := by
  decide

lemma G91_right_clique :
    ∀ a b : Fin 11, 6 ≤ a.val → 6 ≤ b.val → a ≠ b → G91.Adj a b := by
  decide

lemma G91_Nge7_clique :
    ∀ v a b : Fin 11, 7 ≤ v.val → G91.Adj v a → G91.Adj v b → a ≠ b → G91.Adj a b := by
  decide

lemma indepNeighborsCard_G91_le (v : Fin 11) :
    indepNeighborsCard G91 v ≤ lBound91 v := by
  unfold indepNeighborsCard
  apply indepNum_le_of_all
  intro s hs
  fin_cases v
  · -- v = 0: |N(0)| = 2
    exact (Finset.card_le_univ s).trans (by rw [card_neighborSet_G91]; decide)
  · -- v = 1: |N(1)| = 4, and 3 ~ 6 in N(1) ⇒ ≤ 3
    have hle := indepSet_card_le_of_adj (G91.induce (G91.neighborSet 1))
      (a := ⟨3, by decide⟩) (b := ⟨6, by decide⟩) (by decide) s hs
    exact hle.trans (by rw [card_neighborSet_G91]; decide)
  · -- v = 2: |N(2)| = 3
    exact (Finset.card_le_univ s).trans (by rw [card_neighborSet_G91]; decide)
  · -- v = 3: |N(3)| = 3, and 1 ~ 6 in N(3) ⇒ ≤ 2
    have hle := indepSet_card_le_of_adj (G91.induce (G91.neighborSet 3))
      (a := ⟨1, by decide⟩) (b := ⟨6, by decide⟩) (by decide) s hs
    exact hle.trans (by rw [card_neighborSet_G91]; decide)
  · -- v = 4: |N(4)| = 3
    exact (Finset.card_le_univ s).trans (by rw [card_neighborSet_G91]; decide)
  · -- v = 5: |N(5)| = 3
    exact (Finset.card_le_univ s).trans (by rw [card_neighborSet_G91]; decide)
  · -- v = 6: N(6) = {1, 3} ∪ {7, 8, 9, 10}, each part is a clique ⇒ s.card ≤ 1 + 1 = 2!
    let sA := s.filter fun x => x.1.val < 6
    let sB := s.filter fun x => 6 ≤ x.1.val
    have hsplit : s.card = sA.card + sB.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        by_cases hlt : x.1.val < 6
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hA : sA.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra hne
      have hu1 := (Finset.mem_filter.mp hu).2
      have hv1 := (Finset.mem_filter.mp hv).2
      have hadj : G91.Adj u.1 v.1 :=
        G91_N6_left_clique u.1 v.1 hu1 hv1 u.2 v.2 (fun h => hne (Subtype.ext h))
      exact hs (Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hv).1) hne hadj
    have hB : sB.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra hne
      have hu1 := (Finset.mem_filter.mp hu).2
      have hv1 := (Finset.mem_filter.mp hv).2
      have hadj : G91.Adj u.1 v.1 :=
        G91_right_clique u.1 v.1 hu1 hv1 (fun h => hne (Subtype.ext h))
      exact hs (Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hv).1) hne hadj
    change s.card ≤ 2
    omega
  · -- v = 7: N(7) is a K_4 clique ⇒ ≤ 1
    exact indepSet_card_le_one_of_clique _ (fun u v hne =>
      G91_Nge7_clique 7 u.1 v.1 (by decide) u.2 v.2 (fun h => hne (Subtype.ext h))) s hs
  · -- v = 8: N(8) is a K_4 clique ⇒ ≤ 1
    exact indepSet_card_le_one_of_clique _ (fun u v hne =>
      G91_Nge7_clique 8 u.1 v.1 (by decide) u.2 v.2 (fun h => hne (Subtype.ext h))) s hs
  · -- v = 9: N(9) is a K_4 clique ⇒ ≤ 1
    exact indepSet_card_le_one_of_clique _ (fun u v hne =>
      G91_Nge7_clique 9 u.1 v.1 (by decide) u.2 v.2 (fun h => hne (Subtype.ext h))) s hs
  · -- v = 10: N(10) is a K_4 clique ⇒ ≤ 1
    exact indepSet_card_le_one_of_clique _ (fun u v hne =>
      G91_Nge7_clique 10 u.1 v.1 (by decide) u.2 v.2 (fun h => hne (Subtype.ext h))) s hs

lemma G91_l_le_two : l G91 ≤ 2 := by
  unfold l averageIndepNeighbors indepNeighbors
  have hsum_nat : (∑ v : Fin 11, lBound91 v) = 22 := by decide
  have hsum_le : (∑ v : Fin 11, (indepNeighborsCard G91 v : ℝ)) ≤ 22 := by
    calc (∑ v : Fin 11, (indepNeighborsCard G91 v : ℝ))
        ≤ ∑ v : Fin 11, (lBound91 v : ℝ) := Finset.sum_le_sum fun v _ =>
            Nat.cast_le.mpr (indepNeighborsCard_G91_le v)
      _ = ((∑ v : Fin 11, lBound91 v : ℕ) : ℝ) := by rw [Nat.cast_sum]
      _ = 22 := by rw [hsum_nat]; norm_num
  have hcard : (Fintype.card (Fin 11) : ℝ) = 11 := by norm_num
  rw [hcard]
  linarith

/-! ### 5. Structural Induced Forest Upper Bound: $f(G_{91}) \le 6$ -/

/-- No acyclic graph contains a 3-cycle `a ~ b ~ c ~ a`. -/
lemma not_three_cycle_of_isAcyclic {β : Type*} [DecidableEq β] {H : SimpleGraph β}
    (hacyc : H.IsAcyclic) {a b c : β}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) : False := by
  let w : H.Walk a a :=
    SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil))
  have hcyc : w.IsCycle := by
    have hne_ab : a ≠ b := H.ne_of_adj hab
    have hne_bc : b ≠ c := H.ne_of_adj hbc
    have hne_ca : c ≠ a := H.ne_of_adj hca
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by simp [w, hne_ab, hne_bc, hne_ca, hne_ab.symm, hne_ca.symm]⟩,
      by simp [w],
      by simp [w, hne_bc, hne_ca, hne_ab.symm]⟩
  exact hacyc w hcyc

/-- No acyclic graph contains a 4-cycle `a ~ b ~ c ~ d ~ a` with distinct vertices. -/
lemma not_four_cycle_of_isAcyclic {β : Type*} [DecidableEq β] {H : SimpleGraph β}
    (hacyc : H.IsAcyclic) {a b c d : β}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let w : H.Walk a a :=
    SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil)))
  have hcyc : w.IsCycle := by
    have hne_ab : a ≠ b := H.ne_of_adj hab
    have hne_bc : b ≠ c := H.ne_of_adj hbc
    have hne_cd : c ≠ d := H.ne_of_adj hcd
    have hne_da : d ≠ a := H.ne_of_adj hda
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by simp [w, hne_ab, hne_bc, hne_cd, hne_da, hac, hbd,
        hne_ab.symm, hne_da.symm, hac.symm]⟩,
      by simp [w],
      by simp [w, hne_bc, hne_cd, hne_da, hbd, hne_ab.symm, hac.symm]⟩
  exact hacyc w hcyc

/-- Core structural bound: EVERY induced forest `s` of `G91` has at most `6` vertices
(`≤ 4` in `K_{3,3} - e` and `≤ 2` in `K_5`). -/
lemma G91_induced_forest_card_le_6 (s : Finset (Fin 11))
    (hacyc : (G91.induce (s : Set (Fin 11))).IsAcyclic) : s.card ≤ 6 := by
  let sL := s.filter fun v => v.val < 6
  let sR := s.filter fun v => 6 ≤ v.val
  have hsplit : s.card = sL.card + sR.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
    congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      by_cases hlt : v.val < 6
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr ⟨hv, by omega⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  -- Claim A: sR.card ≤ 2 (since {6, 7, 8, 9, 10} is a K_5 clique, ≥ 3 vertices form a 3-cycle!).
  have hsR_le2 : sR.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ sR.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
        ∃ a ∈ sR, ∃ b ∈ sR, ∃ c ∈ sR, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < sR.card)
      have hcard1 : 2 ≤ (sR.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (sR.erase a).card)
      rcases Finset.mem_erase.mp hb' with ⟨hba, hb⟩
      have hcard2 : 1 ≤ ((sR.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb']; omega
      obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by omega : 0 < ((sR.erase a).erase b).card)
      rcases Finset.mem_erase.mp hc' with ⟨hcb, hc''⟩
      rcases Finset.mem_erase.mp hc'' with ⟨hca, hc⟩
      exact ⟨a, ha, b, hb, c, hc, hba.symm, hca.symm, hcb.symm⟩
    have ha6 : 6 ≤ a.val := (Finset.mem_filter.mp ha).2
    have hb6 : 6 ≤ b.val := (Finset.mem_filter.mp hb).2
    have hc6 : 6 ≤ c.val := (Finset.mem_filter.mp hc).2
    have hK5 : ∀ x y : Fin 11, 6 ≤ x.val → 6 ≤ y.val → x ≠ y → G91.Adj x y := by decide
    exact not_three_cycle_of_isAcyclic hacyc
      (a := ⟨a, (Finset.mem_filter.mp ha).1⟩)
      (b := ⟨b, (Finset.mem_filter.mp hb).1⟩)
      (c := ⟨c, (Finset.mem_filter.mp hc).1⟩)
      (hK5 a b ha6 hb6 hab) (hK5 b c hb6 hc6 hbc) (hK5 c a hc6 ha6 hac.symm)
  -- Claim B: sL.card ≤ 4 (every 5-subset of {0..5} contains one of five 4-cycles in K_{3,3} - e!).
  have hsL_le4 : sL.card ≤ 4 := by
    by_contra hgt
    have hge5 : 5 ≤ sL.card := by omega
    -- Helper: if 4 specific vertices of a 4-cycle all belong to s, immediate contradiction!
    have kill4 : ∀ a b c d : Fin 11,
        G91.Adj a b → G91.Adj b c → G91.Adj c d → G91.Adj d a → a ≠ c → b ≠ d →
        a ∈ s → b ∈ s → c ∈ s → d ∈ s → False := fun a b c d hab hbc hcd hda hac hbd ha hb hc hd =>
      not_four_cycle_of_isAcyclic hacyc
        (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) (d := ⟨d, hd⟩)
        hab hbc hcd hda (fun h => hac (congrArg Subtype.val h)) (fun h => hbd (congrArg Subtype.val h))
    -- Among {0, 1, 2, 3, 4, 5}, at most ONE vertex can be missing from sL!
    have hsub6 : sL ⊆ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) := by
      intro x hx
      have hx6 : x.val < 6 := (Finset.mem_filter.mp hx).2
      fin_cases x <;> simp_all
    have hmiss : ∀ x y : Fin 11, x ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) →
        y ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 11)) → x ≠ y → x ∈ s ∨ y ∈ s := by
      intro x y hx6 hy6 hxy
      by_contra hboth
      push Not at hboth
      have hxnot : x ∉ sL := fun h => hboth.1 (Finset.mem_filter.mp h).1
      have hynot : y ∉ sL := fun h => hboth.2 (Finset.mem_filter.mp h).1
      have hsub4 : sL ⊆ (({0, 1, 2, 3, 4, 5} : Finset (Fin 11)).erase x).erase y := fun z hz =>
        Finset.mem_erase.mpr ⟨fun h => hynot (h ▸ hz),
          Finset.mem_erase.mpr ⟨fun h => hxnot (h ▸ hz), hsub6 hz⟩⟩
      have hcard4 : ((({0, 1, 2, 3, 4, 5} : Finset (Fin 11)).erase x).erase y).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy6⟩),
            Finset.card_erase_of_mem hx6]
        decide
      have hle4 : sL.card ≤ 4 := hcard4 ▸ Finset.card_le_card hsub4
      omega
    -- Check which vertex of {1, 2, 4, 5} is missing from s!
    by_cases h4 : (4 : Fin 11) ∈ s
    · by_cases h5 : (5 : Fin 11) ∈ s
      · by_cases h1 : (1 : Fin 11) ∈ s
        · by_cases h2 : (2 : Fin 11) ∈ s
          · exact kill4 1 4 2 5 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) h1 h4 h2 h5
          · have h0 : (0 : Fin 11) ∈ s :=
              (hmiss 0 2 (by decide) (by decide) (by decide)).resolve_right h2
            exact kill4 0 4 1 5 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) h0 h4 h1 h5
        · have h0 : (0 : Fin 11) ∈ s :=
            (hmiss 0 1 (by decide) (by decide) (by decide)).resolve_right h1
          have h2 : (2 : Fin 11) ∈ s :=
            (hmiss 2 1 (by decide) (by decide) (by decide)).resolve_right h1
          exact kill4 0 4 2 5 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) h0 h4 h2 h5
      · -- 5 ∉ s ⇒ 1, 2, 3, 4 ALL belong to s ⇒ 4-cycle (1, 3, 2, 4)!
        have h1 : (1 : Fin 11) ∈ s := (hmiss 1 5 (by decide) (by decide) (by decide)).resolve_right h5
        have h2 : (2 : Fin 11) ∈ s := (hmiss 2 5 (by decide) (by decide) (by decide)).resolve_right h5
        have h3 : (3 : Fin 11) ∈ s := (hmiss 3 5 (by decide) (by decide) (by decide)).resolve_right h5
        exact kill4 1 3 2 4 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) h1 h3 h2 h4
    · -- 4 ∉ s ⇒ 1, 2, 3, 5 ALL belong to s ⇒ 4-cycle (1, 3, 2, 5)!
      have h1 : (1 : Fin 11) ∈ s := (hmiss 1 4 (by decide) (by decide) (by decide)).resolve_right h4
      have h2 : (2 : Fin 11) ∈ s := (hmiss 2 4 (by decide) (by decide) (by decide)).resolve_right h4
      have h3 : (3 : Fin 11) ∈ s := (hmiss 3 4 (by decide) (by decide) (by decide)).resolve_right h4
      have h5 : (5 : Fin 11) ∈ s := (hmiss 5 4 (by decide) (by decide) (by decide)).resolve_right h4
      exact kill4 1 3 2 5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h1 h3 h2 h5
  omega

lemma G91_forest_le_6 : largestInducedForestSize G91 ≤ 6 := by
  unfold largestInducedForestSize
  have hne : {n | ∃ s : Finset (Fin 11), (G91.induce (s : Set (Fin 11))).IsAcyclic ∧ s.card = n}.Nonempty :=
    ⟨0, ∅, ⟨fun {v} _ _ => (Finset.notMem_empty v.1 (Finset.mem_coe.mp v.2)).elim, rfl⟩⟩
  exact csSup_le hne fun n ⟨s, hacyc, hcard⟩ => hcard ▸ G91_induced_forest_card_le_6 s hacyc

/-! ### 6. Verbatim Disproof of Written on the Wall II Conjecture 91 -/

/-- **Verbatim Disproof of WOWII Conjecture 91:**
The 11-vertex connected graph $G_{91}$ (`JBza_CB?wF_`) satisfies $b(G_{91}) \ge 8$,
$f(G_{91}) \le 6$, and $l(G_{91}) \le 2$, violating
$b(G) \le 1 + f(G) \cdot \lceil l(G) \rceil / 2 \le 7$. -/
theorem conjecture91 :
    ¬ ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        b G ≤ 1 + (largestInducedForestSize G : ℝ) * ⌈l G⌉ / 2 := by
  intro h
  have hspec := h G91 G91_connected
  have hb : (8 : ℝ) ≤ b G91 := by exact_mod_cast G91_bipartite_ge_8
  have hf : (largestInducedForestSize G91 : ℝ) ≤ 6 := by exact_mod_cast G91_forest_le_6
  have hl_nonneg : (0 : ℝ) ≤ l G91 := by
    unfold l averageIndepNeighbors indepNeighbors
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hceil_le : (⌈l G91⌉ : ℝ) ≤ 2 := by
    have hle : ⌈l G91⌉ ≤ (2 : ℤ) := Int.ceil_le.mpr (by simpa using G91_l_le_two)
    exact_mod_cast hle
  have hceil_nonneg : (0 : ℝ) ≤ (⌈l G91⌉ : ℝ) := by
    have h0 : (0 : ℤ) ≤ ⌈l G91⌉ := Int.ceil_nonneg hl_nonneg
    exact_mod_cast h0
  have hf_nonneg : (0 : ℝ) ≤ (largestInducedForestSize G91 : ℝ) := Nat.cast_nonneg _
  have hprod : (largestInducedForestSize G91 : ℝ) * (⌈l G91⌉ : ℝ) ≤ 12 := by
    nlinarith
  linarith

#print axioms G91_connected
#print axioms G91_bipartite_ge_8
#print axioms G91_l_le_two
#print axioms G91_forest_le_6
#print axioms conjecture91

end GraphConjecture91Disproof
