/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tier-1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture23`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture23.lean`
(tagged `@[category research solved, question, AMS 5]` with `sorry` and ZERO prior formal proofs):

For every nontrivial finite simple connected graph `G`,
$$\left\lfloor \alpha(G) + \frac{\operatorname{dist}_{\mathrm{avg}}(M)}{2} \right\rfloor \le b(G),$$
where `α(G) = G.indepNum` is the independence number, `M = {v | G.degree v = G.maxDegree}` is the
set of maximum-degree vertices, `distAvgSet G M` is the average distance between distinct pairs of
vertices in `M`, and `b(G)` is the order of a largest induced bipartite subgraph.

## Original Compact 19-Vertex, 22-Edge Counterexample (`G23` on `Fin 19`)
Smaller than the 25-vertex (`b = 19, α = 15, dist = 10`) instance noted in the WoWII register,
we construct a clean 19-vertex, 22-edge connected graph `G23` consisting of four vertex-disjoint
triangles `T₀ = {0, 1, 2}`, `T₁ = {3, 4, 5}`, `T₂ = {6, 7, 8}`, `T₃ = {9, 10, 11}` linked into a
chain via three degree-2 connector vertices `12` (`1–12–3`), `13` (`4–13–6`), `14` (`7–14–9`), plus
two leaves `{15, 16}` attached to `0` and two leaves `{17, 18}` attached to `10`:
- `G23.Connected` and `Nontrivial (Fin 19)`.
- `G23.maxDegree = 4` with `M = {0, 10}` (the unique two vertices of degree `4`).
- `G23.dist 0 10 = 10`: upper bound via the explicit 10-edge walk `0–1–12–3–4–13–6–7–14–9–10`,
  lower bound via an explicit 1-Lipschitz vertex potential `pot23 : Fin 19 → ℕ` (`pot23 0 = 0`,
  `pot23 10 = 10`, `G23.Adj u v → pot23 v ≤ pot23 u + 1`), giving `distAvgSet G23 M = 10`.
- `11 ≤ G23.indepNum`: witnessed explicitly by the 11-vertex independent set
  `{2, 5, 8, 11, 12, 13, 14, 15, 16, 17, 18}`.
- `b G23 ≤ 15`: every induced bipartite subgraph `s` is triangle-free, hence omits at least one
  vertex from each of the four pairwise-disjoint triangles `T₀, T₁, T₂, T₃`, so
  `4 ≤ (Finset.univ \ s).card` and `s.card ≤ 19 - 4 = 15`.
- Consequently `LHS = ⌊α(G23) + 10 / 2⌋ ≥ ⌊11 + 5⌋ = 16 > 15 ≥ b(G23) = RHS`, strictly refuting
  `WrittenOnTheWallII.GraphConjecture23`.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave15.GraphConjecture23Disproof

open SimpleGraph Finset

/-! ## Section 1: Verbatim `FormalConjecturesForMathlib` Invariant Definitions -/

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`. -/
noncomputable def distAvgSet (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if pairs.Nonempty then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
  else 0

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n }

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Induced`. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end Definitions

/-! ## Section 2: General Structural Lemmas (1-Lipschitz Walk Bound & Triangle Bipartite Bound) -/

/-- Along any walk `p : G.Walk u v`, a 1-Lipschitz potential `φ : α → ℕ` increases by at most
    `p.length`. -/
theorem pot_le_add_walk_length {α : Type*} {G : SimpleGraph α} (φ : α → ℕ)
    (hlip : ∀ u v, G.Adj u v → φ v ≤ φ u + 1) :
    ∀ {u v : α} (p : G.Walk u v), φ v ≤ φ u + p.length
  | _, _, .nil => by simp
  | u, v, .cons (v := w) huw p => by
    have h1 : φ w ≤ φ u + 1 := hlip u w huw
    have h2 : φ v ≤ φ w + p.length := pot_le_add_walk_length φ hlip p
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- In a connected graph, any 1-Lipschitz potential `φ` lower-bounds `G.dist u v` by `φ v - φ u`. -/
theorem pot_sub_le_dist {α : Type*} {G : SimpleGraph α} (hG : G.Connected)
    (φ : α → ℕ) (hlip : ∀ u v, G.Adj u v → φ v ≤ φ u + 1) (u v : α) :
    φ v ≤ φ u + G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  rw [← hp]
  exact pot_le_add_walk_length φ hlip p

/-- No induced bipartite subgraph can contain all three vertices of a triangle. -/
theorem not_all_mem_of_triangle_bipartite {α : Type*} {G : SimpleGraph α} {s : Finset α}
    (hbip : (G.induce (s : Set α)).IsBipartite) {x y z : α}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    ¬ (x ∈ s ∧ y ∈ s ∧ z ∈ s) := by
  rintro ⟨hx, hy, hz⟩
  rcases hbip with ⟨c⟩
  have h1 : c ⟨x, hx⟩ ≠ c ⟨y, hy⟩ := c.valid hxy
  have h2 : c ⟨y, hy⟩ ≠ c ⟨z, hz⟩ := c.valid hyz
  have h3 : c ⟨z, hz⟩ ≠ c ⟨x, hx⟩ := c.valid hzx
  generalize c ⟨x, hx⟩ = cx at h1 h3
  generalize c ⟨y, hy⟩ = cy at h1 h2
  generalize c ⟨z, hz⟩ = cz at h2 h3
  fin_cases cx <;> fin_cases cy <;> fin_cases cz <;> simp_all

/-! ## Section 3: Explicit 19-Vertex, 22-Edge Counterexample Graph `G23` -/

/-- Decidable adjacency function for the 19-vertex, 22-edge graph `G23`. -/
def adj23 (u v : Fin 19) : Bool :=
  match u.val with
  | 0  => match v.val with | 1 | 2 | 15 | 16 => true | _ => false
  | 1  => match v.val with | 0 | 2 | 12 => true | _ => false
  | 2  => match v.val with | 0 | 1 => true | _ => false
  | 3  => match v.val with | 4 | 5 | 12 => true | _ => false
  | 4  => match v.val with | 3 | 5 | 13 => true | _ => false
  | 5  => match v.val with | 3 | 4 => true | _ => false
  | 6  => match v.val with | 7 | 8 | 13 => true | _ => false
  | 7  => match v.val with | 6 | 8 | 14 => true | _ => false
  | 8  => match v.val with | 6 | 7 => true | _ => false
  | 9  => match v.val with | 10 | 11 | 14 => true | _ => false
  | 10 => match v.val with | 9 | 11 | 17 | 18 => true | _ => false
  | 11 => match v.val with | 9 | 10 => true | _ => false
  | 12 => match v.val with | 1 | 3 => true | _ => false
  | 13 => match v.val with | 4 | 6 => true | _ => false
  | 14 => match v.val with | 7 | 9 => true | _ => false
  | 15 => match v.val with | 0 => true | _ => false
  | 16 => match v.val with | 0 => true | _ => false
  | 17 => match v.val with | 10 => true | _ => false
  | 18 => match v.val with | 10 => true | _ => false
  | _  => false

private theorem adj23_symm : ∀ u v : Fin 19, adj23 u v = true → adj23 v u = true := by
  decide

private theorem adj23_loopless : ∀ u : Fin 19, adj23 u u ≠ true := by
  decide

/-- The 19-vertex, 22-edge simple graph `G23`. -/
def G23 : SimpleGraph (Fin 19) where
  Adj u v := adj23 u v = true
  symm := ⟨adj23_symm⟩
  loopless := ⟨adj23_loopless⟩

instance : DecidableRel G23.Adj :=
  fun u v => inferInstanceAs (Decidable (adj23 u v = true))

/-- Connectivity of `G23`. -/
theorem G23_connected : G23.Connected := by
  refine Connected.mk fun u v => ?_
  have hreach0 : ∀ w : Fin 19, G23.Reachable w 0 := by
    have h01 : G23.Reachable 1 0 := (by decide : G23.Adj 1 0).reachable
    have h12 : G23.Reachable 12 0 := (by decide : G23.Adj 12 1).reachable.trans h01
    have h3 : G23.Reachable 3 0 := (by decide : G23.Adj 3 12).reachable.trans h12
    have h4 : G23.Reachable 4 0 := (by decide : G23.Adj 4 3).reachable.trans h3
    have h13 : G23.Reachable 13 0 := (by decide : G23.Adj 13 4).reachable.trans h4
    have h6 : G23.Reachable 6 0 := (by decide : G23.Adj 6 13).reachable.trans h13
    have h7 : G23.Reachable 7 0 := (by decide : G23.Adj 7 6).reachable.trans h6
    have h14 : G23.Reachable 14 0 := (by decide : G23.Adj 14 7).reachable.trans h7
    have h9 : G23.Reachable 9 0 := (by decide : G23.Adj 9 14).reachable.trans h14
    have h10 : G23.Reachable 10 0 := (by decide : G23.Adj 10 9).reachable.trans h9
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact h01
    · exact (by decide : G23.Adj 2 0).reachable
    · exact h3
    · exact h4
    · exact (by decide : G23.Adj 5 3).reachable.trans h3
    · exact h6
    · exact h7
    · exact (by decide : G23.Adj 8 6).reachable.trans h6
    · exact h9
    · exact h10
    · exact (by decide : G23.Adj 11 9).reachable.trans h9
    · exact h12
    · exact h13
    · exact h14
    · exact (by decide : G23.Adj 15 0).reachable
    · exact (by decide : G23.Adj 16 0).reachable
    · exact (by decide : G23.Adj 17 10).reachable.trans h10
    · exact (by decide : G23.Adj 18 10).reachable.trans h10
  exact (hreach0 u).trans (hreach0 v).symm

/-- Exact maximum degree `G23.maxDegree = 4` and characterization of `M = {0, 10}`. -/
theorem G23_maxDegree_eq_four : G23.maxDegree = 4 := by
  decide

theorem G23_mem_maxDeg_iff (v : Fin 19) :
    G23.degree v = G23.maxDegree ↔ v = 0 ∨ v = 10 := by
  rw [G23_maxDegree_eq_four]
  fin_cases v <;> decide

/-- Explicit 1-Lipschitz distance potential from vertex `0` in `G23`. -/
def pot23 (v : Fin 19) : ℕ :=
  match v.val with
  | 0 | 15 | 16 => 0
  | 1 | 2 => 1
  | 12 => 2
  | 3 => 3
  | 4 | 5 => 4
  | 13 => 5
  | 6 => 6
  | 7 | 8 => 7
  | 14 => 8
  | 9 => 9
  | _ => 10

private theorem pot23_lipschitz : ∀ u v : Fin 19, G23.Adj u v → pot23 v ≤ pot23 u + 1 := by
  decide

/-- Exact shortest-path distance `G23.dist 0 10 = 10`. -/
theorem G23_dist_0_10 : G23.dist 0 10 = 10 := by
  apply le_antisymm
  · let w : G23.Walk 0 10 :=
      .cons (by decide : G23.Adj 0 1)
      (.cons (by decide : G23.Adj 1 12)
      (.cons (by decide : G23.Adj 12 3)
      (.cons (by decide : G23.Adj 3 4)
      (.cons (by decide : G23.Adj 4 13)
      (.cons (by decide : G23.Adj 13 6)
      (.cons (by decide : G23.Adj 6 7)
      (.cons (by decide : G23.Adj 7 14)
      (.cons (by decide : G23.Adj 14 9)
      (.cons (by decide : G23.Adj 9 10) .nil)))))))))
    exact G23.dist_le w
  · have h := pot_sub_le_dist G23_connected pot23 pot23_lipschitz 0 10
    have h0 : pot23 0 = 0 := rfl
    have h10 : pot23 10 = 10 := rfl
    omega

/-- Exact average distance between distinct max-degree vertices: `distAvgSet G23 M = 10`. -/
theorem G23_distAvgSet_M :
    distAvgSet G23 {v : Fin 19 | G23.degree v = G23.maxDegree} = 10 := by
  unfold distAvgSet
  have hfn : ∀ (pairs : Finset (Fin 19 × Fin 19)),
      pairs = ({(0, 10), (10, 0)} : Finset (Fin 19 × Fin 19)) →
      (if pairs.Nonempty then
        (∑ p ∈ pairs, (G23.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
      else 0) = 10 := by
    intro pairs hpairs
    rw [hpairs]
    have hne : ({(0, 10), (10, 0)} : Finset (Fin 19 × Fin 19)).Nonempty := by decide
    rw [if_pos hne]
    have hpair_ne : ((0 : Fin 19), (10 : Fin 19)) ≠ ((10 : Fin 19), (0 : Fin 19)) := by decide
    rw [Finset.sum_pair hpair_ne, Finset.card_pair hpair_ne]
    have hsymm : G23.dist 10 0 = 10 := by rw [G23.dist_comm]; exact G23_dist_0_10
    rw [G23_dist_0_10, hsymm]
    norm_num
  apply hfn
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_ofPred_eq,
    G23_mem_maxDeg_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> decide

/-- Explicit 11-vertex independent set `{2, 5, 8, 11, 12, 13, 14, 15, 16, 17, 18}`. -/
def indepSet23 : Finset (Fin 19) := {2, 5, 8, 11, 12, 13, 14, 15, 16, 17, 18}

theorem G23_indepNum_ge_11 : 11 ≤ G23.indepNum := by
  have hind : G23.IsNIndepSet 11 indepSet23 := by
    refine ⟨?_, by decide⟩
    intro u hu v hv huv
    have hdec : ∀ a ∈ indepSet23, ∀ b ∈ indepSet23, a ≠ b → ¬ G23.Adj a b := by decide
    exact hdec u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv
  unfold SimpleGraph.indepNum
  refine le_csSup ?_ ⟨indepSet23, hind⟩
  exact ⟨19, fun n ⟨s, hs⟩ => hs.card_eq ▸ (Finset.card_le_univ s).trans (by simp)⟩

/-- Every induced bipartite subgraph of `G23` has cardinality at most `15`, proved purely from the
    four vertex-disjoint triangles `T₀, T₁, T₂, T₃` (zero subset enumeration). -/
theorem G23_induced_bipartite_card_le_15 (s : Finset (Fin 19))
    (hbip : (G23.induce (s : Set (Fin 19))).IsBipartite) :
    s.card ≤ 15 := by
  have hmiss : ∀ (a b c : Fin 19), G23.Adj a b → G23.Adj b c → G23.Adj c a →
      ∃ x ∈ ({a, b, c} : Finset (Fin 19)), x ∉ s := by
    intro a b c hab hbc hca
    have hnot := not_all_mem_of_triangle_bipartite hbip hab hbc hca
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · exact ⟨c, by simp, fun hc => hnot ⟨ha, hb, hc⟩⟩
      · exact ⟨b, by simp, hb⟩
    · exact ⟨a, by simp, ha⟩
  obtain ⟨x0, hx0T, hx0s⟩ := hmiss 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨x1, hx1T, hx1s⟩ := hmiss 3 4 5 (by decide) (by decide) (by decide)
  obtain ⟨x2, hx2T, hx2s⟩ := hmiss 6 7 8 (by decide) (by decide) (by decide)
  obtain ⟨x3, hx3T, hx3s⟩ := hmiss 9 10 11 (by decide) (by decide) (by decide)
  have h01 : x0 ≠ x1 := by
    intro h; subst h
    have : ∀ z : Fin 19, ¬ (z ∈ ({0, 1, 2} : Finset (Fin 19)) ∧ z ∈ ({3, 4, 5} : Finset (Fin 19))) := by decide
    exact this x0 ⟨hx0T, hx1T⟩
  have h02 : x0 ≠ x2 := by
    intro h; subst h
    have : ∀ z : Fin 19, ¬ (z ∈ ({0, 1, 2} : Finset (Fin 19)) ∧ z ∈ ({6, 7, 8} : Finset (Fin 19))) := by decide
    exact this x0 ⟨hx0T, hx2T⟩
  have h03 : x0 ≠ x3 := by
    intro h; subst h
    have : ∀ z : Fin 19, ¬ (z ∈ ({0, 1, 2} : Finset (Fin 19)) ∧ z ∈ ({9, 10, 11} : Finset (Fin 19))) := by decide
    exact this x0 ⟨hx0T, hx3T⟩
  have h12 : x1 ≠ x2 := by
    intro h; subst h
    have : ∀ z : Fin 19, ¬ (z ∈ ({3, 4, 5} : Finset (Fin 19)) ∧ z ∈ ({6, 7, 8} : Finset (Fin 19))) := by decide
    exact this x1 ⟨hx1T, hx2T⟩
  have h13 : x1 ≠ x3 := by
    intro h; subst h
    have : ∀ z : Fin 19, ¬ (z ∈ ({3, 4, 5} : Finset (Fin 19)) ∧ z ∈ ({9, 10, 11} : Finset (Fin 19))) := by decide
    exact this x1 ⟨hx1T, hx3T⟩
  have h23 : x2 ≠ x3 := by
    intro h; subst h
    have : ∀ z : Fin 19, ¬ (z ∈ ({6, 7, 8} : Finset (Fin 19)) ∧ z ∈ ({9, 10, 11} : Finset (Fin 19))) := by decide
    exact this x2 ⟨hx2T, hx3T⟩
  let M : Finset (Fin 19) := {x0, x1, x2, x3}
  have hMcard : M.card = 4 := by
    simp [M, h01, h02, h03, h12, h13, h23]
  have hdisj : Disjoint s M := by
    rw [Finset.disjoint_right]
    intro z hz
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard_union : s.card + M.card ≤ 19 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  omega

theorem G23_b_le_15 : b G23 ≤ 15 := by
  unfold b largestInducedBipartiteSubgraphSize
  have hnat : sSup { n | ∃ s : Finset (Fin 19), (G23.induce (s : Set (Fin 19))).IsBipartite ∧ s.card = n } ≤ 15 := by
    refine csSup_le ?_ ?_
    · refine ⟨0, ∅, ?_, rfl⟩
      exact ⟨Coloring.mk (fun v => absurd v.2 (by simp)) fun {u} => absurd u.2 (by simp)⟩
    · rintro n ⟨s, hs, rfl⟩
      exact G23_induced_bipartite_card_le_15 s hs
  exact_mod_cast hnat

/-! ## Section 4: Verbatim Refutation of `WrittenOnTheWallII.GraphConjecture23` -/

/-- **Tier-1 Verbatim Disproof of `WrittenOnTheWallII.GraphConjecture23`**:
    There exists a nontrivial finite connected simple graph (`G23` on `Fin 19`) strictly violating
    `⌊α(G) + distAvgSet G M / 2⌋ ≤ b G` (`LHS ≥ 16 > 15 ≥ RHS`). -/
theorem graphConjecture23_disproof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected),
      let M : Set α := {v | G.degree v = G.maxDegree}
      (⌊(G.indepNum : ℝ) + distAvgSet G M / 2⌋ : ℝ) ≤ b G := by
  intro hconj
  have hspec := hconj (Fin 19) G23 G23_connected
  change (⌊(G23.indepNum : ℝ) +
      distAvgSet G23 {v : Fin 19 | G23.degree v = G23.maxDegree} / 2⌋ : ℝ) ≤ b G23 at hspec
  rw [G23_distAvgSet_M] at hspec
  have halpha : (11 : ℝ) ≤ (G23.indepNum : ℝ) := by exact_mod_cast G23_indepNum_ge_11
  have hfloor : (16 : ℤ) ≤ ⌊(G23.indepNum : ℝ) + (10 : ℝ) / 2⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith
  have hfloor_r : (16 : ℝ) ≤ (⌊(G23.indepNum : ℝ) + (10 : ℝ) / 2⌋ : ℝ) := by exact_mod_cast hfloor
  have hb : b G23 ≤ 15 := G23_b_le_15
  linarith

/-! ## Axiom Verification -/

#print axioms pot_le_add_walk_length
#print axioms pot_sub_le_dist
#print axioms not_all_mem_of_triangle_bipartite
#print axioms G23_connected
#print axioms G23_maxDegree_eq_four
#print axioms G23_dist_0_10
#print axioms G23_distAvgSet_M
#print axioms G23_indepNum_ge_11
#print axioms G23_induced_bipartite_card_le_15
#print axioms G23_b_le_15
#print axioms graphConjecture23_disproof

end Wave15.GraphConjecture23Disproof
