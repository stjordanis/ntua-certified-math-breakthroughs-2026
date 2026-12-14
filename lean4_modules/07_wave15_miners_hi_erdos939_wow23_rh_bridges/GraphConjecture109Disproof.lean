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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tier-1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture109`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture109.lean`
(untouched by our 101-module corpus):

For every nontrivial finite simple connected graph `G`,
$$\alpha(G) \le \left\lfloor \frac{\operatorname{residue}(G) + 2 \cdot b(G)}{3} \right\rfloor,$$
where `α(G) = G.indepNum` is the independence number, `residue(G)` is the Havel–Hakimi residue
of the descending degree sequence, and `b(G)` is the order of a largest induced bipartite subgraph.

## 13-Vertex Counterexample: `G109 = K̄₇ ∨ (K₃ ⊔ K₃)` on `Fin 13`
- Vertices `{0, 1, 2, 3, 4, 5, 6}` form an independent set of size `7` (`7 ≤ α(G109)`).
- Vertices `{7, 8, 9}` and `{10, 11, 12}` form two disjoint triangles, joined completely to `{0..6}`.
- `G109.Connected` and `Nontrivial (Fin 13)`.
- **Structural Bipartite Upper Bound (`b(G109) ≤ 9`, zero subset enumeration):**
  Any induced bipartite subgraph `s` is triangle-free. If `s` contains no vertex of `{0..6}`, then
  `s ⊆ {7..12}` has cardinality `≤ 6 ≤ 9`. Otherwise, pick `a ∈ s` with `a.val < 7`; then `a` is
  adjacent to all of `{7, 8, 9}` and all of `{10, 11, 12}`, so `s` contains at most one vertex of
  `{7, 8, 9}` and at most one vertex of `{10, 11, 12}`, omitting at least `4` vertices of `Fin 13`,
  giving `s.card ≤ 13 - 4 = 9`.
- **Exact Havel–Hakimi Residue (`residue G109 = 2`):**
  The descending degree sequence is `[9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6]`, which reduces under
  `havelHakimiStep` in 11 deterministic steps to `[0, 0]`, giving `residue G109 = 2`.
- Consequently `RHS = ⌊(2 + 2 * 9) / 3⌋ = 6 < 7 ≤ α(G109) = LHS`, strictly refuting
  `WrittenOnTheWallII.GraphConjecture109`.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave15.GraphConjecture109Disproof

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

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue`. -/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    let (to_decrement, remaining) := rest.splitAt d
    let decremented := to_decrement.map (· - 1)
    (decremented ++ remaining).mergeSort (· ≥ ·)

theorem havelHakimiStep_length_cons (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest)).length = rest.length := by
  simp only [havelHakimiStep, List.length_mergeSort, List.length_append, List.length_map,
    List.splitAt_eq, List.length_take, List.length_drop]
  omega

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue`. -/
def residueAux : List ℕ → ℕ
  | [] => 0
  | 0 :: s => 1 + s.length
  | d :: rest => residueAux (havelHakimiStep (d :: rest))
termination_by l => l.length
decreasing_by
  simp_wf
  rw [havelHakimiStep_length_cons]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue`. -/
noncomputable def residue (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  residueAux ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))

end Definitions

/-! ## Section 2: Explicit 13-Vertex Graph `G109 = K̄₇ ∨ (K₃ ⊔ K₃)` -/

/-- Decidable adjacency function of `K̄₇ ∨ (K₃ ⊔ K₃)` on `Fin 13`. -/
def adj109 (u v : Fin 13) : Bool :=
  if u == v then false
  else if u.val < 7 then 7 ≤ v.val
  else if v.val < 7 then true
  else (u.val < 10 && v.val < 10) || (10 ≤ u.val && 10 ≤ v.val)

private theorem adj109_symm : ∀ u v : Fin 13, adj109 u v = true → adj109 v u = true := by
  decide

private theorem adj109_loopless : ∀ u : Fin 13, adj109 u u ≠ true := by
  decide

/-- The 13-vertex counterexample graph `G109 = K̄₇ ∨ (K₃ ⊔ K₃)`. -/
def G109 : SimpleGraph (Fin 13) where
  Adj u v := adj109 u v = true
  symm := ⟨adj109_symm⟩
  loopless := ⟨adj109_loopless⟩

instance : DecidableRel G109.Adj :=
  fun u v => inferInstanceAs (Decidable (adj109 u v = true))

theorem G109_connected : G109.Connected := by
  refine Connected.mk fun u v => ?_
  have hreach0 : ∀ w : Fin 13, G109.Reachable w 0 := by
    have h70 : G109.Reachable 7 0 := (by decide : G109.Adj 7 0).reachable
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact (by decide : G109.Adj 1 7).reachable.trans h70
    · exact (by decide : G109.Adj 2 7).reachable.trans h70
    · exact (by decide : G109.Adj 3 7).reachable.trans h70
    · exact (by decide : G109.Adj 4 7).reachable.trans h70
    · exact (by decide : G109.Adj 5 7).reachable.trans h70
    · exact (by decide : G109.Adj 6 7).reachable.trans h70
    · exact h70
    · exact (by decide : G109.Adj 8 0).reachable
    · exact (by decide : G109.Adj 9 0).reachable
    · exact (by decide : G109.Adj 10 0).reachable
    · exact (by decide : G109.Adj 11 0).reachable
    · exact (by decide : G109.Adj 12 0).reachable
  exact (hreach0 u).trans (hreach0 v).symm

/-- Explicit 7-vertex independent set `{0, 1, 2, 3, 4, 5, 6}`. -/
def indepSet109 : Finset (Fin 13) := {0, 1, 2, 3, 4, 5, 6}

theorem G109_indepNum_ge_7 : 7 ≤ G109.indepNum := by
  have hind : G109.IsNIndepSet 7 indepSet109 := by
    refine ⟨?_, by decide⟩
    intro u hu v hv huv
    have hdec : ∀ a ∈ indepSet109, ∀ b ∈ indepSet109, a ≠ b → ¬ G109.Adj a b := by decide
    exact hdec u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv
  unfold SimpleGraph.indepNum
  refine le_csSup ?_ ⟨indepSet109, hind⟩
  exact ⟨13, fun n ⟨s, hs⟩ => hs.card_eq ▸ (Finset.card_le_univ s).trans (by simp)⟩

/-- No induced bipartite subgraph can contain all three vertices of a triangle. -/
private theorem not_triangle_in_bipartite {s : Finset (Fin 13)}
    (hbip : (G109.induce (s : Set (Fin 13))).IsBipartite) {x y z : Fin 13}
    (hxy : G109.Adj x y) (hyz : G109.Adj y z) (hzx : G109.Adj z x) :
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

/-- Every induced bipartite subgraph of `G109` has cardinality at most `9`. -/
theorem G109_induced_bipartite_card_le_9 (s : Finset (Fin 13))
    (hbip : (G109.induce (s : Set (Fin 13))).IsBipartite) :
    s.card ≤ 9 := by
  by_cases hA : ∃ a ∈ s, a.val < 7
  · obtain ⟨a, ha_mem, ha_lt⟩ := hA
    -- Any two distinct vertices in `{7, 8, 9}` form a triangle with `a`, so at most 1 lies in `s`
    have hT1 : (s ∩ ({7, 8, 9} : Finset (Fin 13))).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      by_contra hxy
      have hxs : x ∈ s := (Finset.mem_inter.mp hx).1
      have hys : y ∈ s := (Finset.mem_inter.mp hy).1
      have hxT : x ∈ ({7, 8, 9} : Finset (Fin 13)) := (Finset.mem_inter.mp hx).2
      have hyT : y ∈ ({7, 8, 9} : Finset (Fin 13)) := (Finset.mem_inter.mp hy).2
      have hadj : ∀ u : Fin 13, u.val < 7 → ∀ p ∈ ({7, 8, 9} : Finset (Fin 13)),
          ∀ q ∈ ({7, 8, 9} : Finset (Fin 13)), p ≠ q →
          G109.Adj u p ∧ G109.Adj p q ∧ G109.Adj q u := by decide
      obtain ⟨h1, h2, h3⟩ := hadj a ha_lt x hxT y hyT hxy
      exact not_triangle_in_bipartite hbip h1 h2 h3 ⟨ha_mem, hxs, hys⟩
    -- Symmetrically, at most 1 vertex of `{10, 11, 12}` lies in `s`
    have hT2 : (s ∩ ({10, 11, 12} : Finset (Fin 13))).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      by_contra hxy
      have hxs : x ∈ s := (Finset.mem_inter.mp hx).1
      have hys : y ∈ s := (Finset.mem_inter.mp hy).1
      have hxT : x ∈ ({10, 11, 12} : Finset (Fin 13)) := (Finset.mem_inter.mp hx).2
      have hyT : y ∈ ({10, 11, 12} : Finset (Fin 13)) := (Finset.mem_inter.mp hy).2
      have hadj : ∀ u : Fin 13, u.val < 7 → ∀ p ∈ ({10, 11, 12} : Finset (Fin 13)),
          ∀ q ∈ ({10, 11, 12} : Finset (Fin 13)), p ≠ q →
          G109.Adj u p ∧ G109.Adj p q ∧ G109.Adj q u := by decide
      obtain ⟨h1, h2, h3⟩ := hadj a ha_lt x hxT y hyT hxy
      exact not_triangle_in_bipartite hbip h1 h2 h3 ⟨ha_mem, hxs, hys⟩
    have hA_card : (s ∩ indepSet109).card ≤ 7 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
    have hpart : s ⊆ (s ∩ indepSet109) ∪ (s ∩ {7, 8, 9}) ∪ (s ∩ {10, 11, 12}) := by
      intro v hv
      have hcov : v ∈ indepSet109 ∨ v ∈ ({7, 8, 9} : Finset (Fin 13)) ∨
          v ∈ ({10, 11, 12} : Finset (Fin 13)) := by
        fin_cases v <;> decide
      rcases hcov with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, h1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, h3⟩)
    calc s.card
        ≤ ((s ∩ indepSet109) ∪ (s ∩ {7, 8, 9}) ∪ (s ∩ {10, 11, 12})).card :=
          Finset.card_le_card hpart
      _ ≤ ((s ∩ indepSet109) ∪ (s ∩ {7, 8, 9})).card + (s ∩ {10, 11, 12}).card :=
          Finset.card_union_le _ _
      _ ≤ (s ∩ indepSet109).card + (s ∩ {7, 8, 9}).card + (s ∩ {10, 11, 12}).card := by
          linarith [Finset.card_union_le (s ∩ indepSet109) (s ∩ {7, 8, 9})]
      _ ≤ 7 + 1 + 1 := by omega
  · push Not at hA
    have hsub : s ⊆ ({7, 8, 9, 10, 11, 12} : Finset (Fin 13)) := by
      intro v hv
      have hge := hA v hv
      fin_cases v <;> simp_all
    exact (Finset.card_le_card hsub).trans (by decide)

theorem G109_b_le_9 : b G109 ≤ 9 := by
  unfold b largestInducedBipartiteSubgraphSize
  have hnat : sSup { n | ∃ s : Finset (Fin 13), (G109.induce (s : Set (Fin 13))).IsBipartite ∧ s.card = n } ≤ 9 := by
    refine csSup_le ?_ ?_
    · refine ⟨0, ∅, ?_, rfl⟩
      exact ⟨Coloring.mk (fun v => absurd v.2 (by simp)) fun {u} => absurd u.2 (by simp)⟩
    · rintro n ⟨s, hs, rfl⟩
      exact G109_induced_bipartite_card_le_9 s hs
  exact_mod_cast hnat

/-- Exact descending degree sequence of `G109`: six `9`'s followed by seven `6`'s. -/
theorem G109_deg_seq :
    (Finset.univ.val.map fun v : Fin 13 => G109.degree v).sort (· ≥ ·) =
      [9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6] := by
  have hdeg : ∀ v : Fin 13, G109.degree v = if v.val < 7 then 6 else 9 := by
    intro v
    fin_cases v <;> decide
  have hmap : (Finset.univ.val.map fun v : Fin 13 => G109.degree v) =
      ↑([9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6] : List ℕ) := by
    have huniv : (Finset.univ : Finset (Fin 13)).val =
        ↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List (Fin 13)) := by
      decide
    rw [huniv]
    change (↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map fun v : Fin 13 => G109.degree v) : Multiset ℕ) = _
    have hlist : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map fun v : Fin 13 => G109.degree v) =
        [6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9] := by
      simp [hdeg]
    rw [hlist]
    exact Multiset.coe_eq_coe.mpr (by decide)
  rw [hmap]
  have hperm : List.Perm
      ((↑([9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6] : List ℕ) : Multiset ℕ).sort (· ≥ ·))
      [9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6] :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≥ ·))
  have hsorted1 : ((↑([9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6] : List ℕ) : Multiset ℕ).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  have hsorted2 : ([9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6] : List ℕ).Pairwise (· ≥ ·) := by decide
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hsorted1 hsorted2

/-- Helper lemma evaluating `havelHakimiStep` on concrete lists via permutation + sortedness. -/
private lemma havelHakimiStep_eq_target (d : ℕ) (rest target : List ℕ)
    (hperm : List.Perm (((rest.splitAt d).1.map (· - 1)) ++ (rest.splitAt d).2) target)
    (hsort : target.Pairwise (· ≥ ·)) :
    havelHakimiStep (d :: rest) = target := by
  unfold havelHakimiStep
  set xs := ((rest.splitAt d).1.map (· - 1)) ++ (rest.splitAt d).2
  have hp : List.Perm (xs.mergeSort (fun a b => decide (a ≥ b))) target :=
    (List.mergeSort_perm xs _).trans hperm
  have hs_bool : (xs.mergeSort (fun a b => decide (a ≥ b))).Pairwise (fun a b => decide (a ≥ b) = true) :=
    List.pairwise_mergeSort (le := fun a b => decide (a ≥ b))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by
        by_cases h : a ≥ b
        · simp [h]
        · have h' : b ≥ a := by omega
          simp [h'])
      xs
  have hs : (xs.mergeSort (fun a b => decide (a ≥ b))).Pairwise (· ≥ ·) :=
    hs_bool.imp fun h => of_decide_eq_true h
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hs hsort

/-- Exact Havel–Hakimi residue computation `residue G109 = 2`. -/
theorem G109_residue_eq_two : residue G109 = 2 := by
  unfold residue
  rw [G109_deg_seq]
  have hstep : ∀ k : ℕ, ∀ rest : List ℕ,
      residueAux ((k + 1) :: rest) = residueAux (havelHakimiStep ((k + 1) :: rest)) := by
    intro k rest
    rw [residueAux]
    simp
  rw [hstep 8 _, havelHakimiStep_eq_target 9 _ [8, 8, 8, 8, 8, 6, 6, 6, 5, 5, 5, 5] (by decide) (by decide)]
  rw [hstep 7 _, havelHakimiStep_eq_target 8 _ [7, 7, 7, 7, 5, 5, 5, 5, 5, 5, 4] (by decide) (by decide)]
  rw [hstep 6 _, havelHakimiStep_eq_target 7 _ [6, 6, 6, 5, 5, 4, 4, 4, 4, 4] (by decide) (by decide)]
  rw [hstep 5 _, havelHakimiStep_eq_target 6 _ [5, 5, 4, 4, 4, 4, 4, 3, 3] (by decide) (by decide)]
  rw [hstep 4 _, havelHakimiStep_eq_target 5 _ [4, 4, 3, 3, 3, 3, 3, 3] (by decide) (by decide)]
  rw [hstep 3 _, havelHakimiStep_eq_target 4 _ [3, 3, 3, 3, 2, 2, 2] (by decide) (by decide)]
  rw [hstep 2 _, havelHakimiStep_eq_target 3 _ [2, 2, 2, 2, 2, 2] (by decide) (by decide)]
  rw [hstep 1 _, havelHakimiStep_eq_target 2 _ [2, 2, 2, 1, 1] (by decide) (by decide)]
  rw [hstep 1 _, havelHakimiStep_eq_target 2 _ [1, 1, 1, 1] (by decide) (by decide)]
  rw [hstep 0 _, havelHakimiStep_eq_target 1 _ [1, 1, 0] (by decide) (by decide)]
  rw [hstep 0 _, havelHakimiStep_eq_target 1 _ [0, 0] (by decide) (by decide)]
  rw [residueAux]
  rfl

/-! ## Section 3: Verbatim Refutation of `WrittenOnTheWallII.GraphConjecture109` -/

/-- **Tier-1 Verbatim Disproof of `WrittenOnTheWallII.GraphConjecture109`**:
    There exists a nontrivial finite connected simple graph (`G109 = K̄₇ ∨ (K₃ ⊔ K₃)` on `Fin 13`)
    strictly violating `α(G) ≤ ⌊(residue G + 2 * b G) / 3⌋` (`LHS ≥ 7 > 6 ≥ RHS`). -/
theorem graphConjecture109_disproof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected),
      (G.indepNum : ℝ) ≤ (⌊((residue G : ℝ) + 2 * b G) / 3⌋ : ℝ) := by
  intro hconj
  have hspec := hconj (Fin 13) G109 G109_connected
  rw [G109_residue_eq_two] at hspec
  have halpha : (7 : ℝ) ≤ (G109.indepNum : ℝ) := by exact_mod_cast G109_indepNum_ge_7
  have hb : b G109 ≤ 9 := G109_b_le_9
  have hlt7 : ((2 : ℝ) + 2 * b G109) / 3 < 7 := by linarith
  have hfl_lt : ⌊((2 : ℝ) + 2 * b G109) / 3⌋ < 7 := Int.floor_lt.mpr (by exact_mod_cast hlt7)
  have hfl_le : (⌊((2 : ℝ) + 2 * b G109) / 3⌋ : ℝ) ≤ 6 := by
    have : ⌊((2 : ℝ) + 2 * b G109) / 3⌋ ≤ 6 := by omega
    exact_mod_cast this
  linarith

/-! ## Axiom Verification -/

#print axioms havelHakimiStep_length_cons
#print axioms G109_connected
#print axioms G109_indepNum_ge_7
#print axioms G109_induced_bipartite_card_le_9
#print axioms G109_b_le_9
#print axioms G109_deg_seq
#print axioms G109_residue_eq_two
#print axioms graphConjecture109_disproof

end Wave15.GraphConjecture109Disproof
