/-
Copyright (c) 2026 Stylianos Iordanis (National Technical University of Athens, NTUA).
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tier-1 World-First Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture291`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture291.lean`
(`0` prior `formal_proof` links, `category research solved` with `sorry`):

For every nontrivial finite simple connected graph `G` with `2 < |V(G)|`,
$$\gamma_t(G) \le k + \operatorname{frequency}(t_{\min}(v)),$$
where:
- `γ_t(G) = G.totalDominationNumber` is the total domination number,
- `k = havelHakimiZeroStep G` is the first step in which `0` appears (or the list empties)
  during the Havel–Hakimi reduction of the descending degree sequence of `G`,
- `frequency(t_min(v)) = freqMinTriangles G` is the number of vertices achieving the
  minimum count of incident triangles (`numTrianglesAtVertex G v`).

## 12-Vertex Counterexample: `G291` on `Fin 12` (26 Edges, Zero Subset Enumeration)
- Core `{0, 1, 2, 3, 4, 5}` induces a complete graph `K₆` (`15` edges).
- Five degree-2 triangle ears attached to pairs inside `K₆`:
  `6 ↔ {1, 2}`, `7 ↔ {3, 5}`, `8 ↔ {0, 2}`, `9 ↔ {0, 1}`, `10 ↔ {0, 1}` (`10` edges).
- One pendant leaf `11` attached solely to `4` (`1` edge).

### Zero-Enumeration Structural Proofs
1. **`G291.Connected`:** Every vertex in `{0..5}` connects directly to `0` (`K₆`), and every
   vertex in `{6..11}` has an explicit neighbor in `{0..5}`.
2. **`totalDominationNumber G291 = 4` (4-Line Disjoint-Partition Lower Bound):**
   Let `D` be any total dominating set of `G291`:
   - `11` has unique neighbor `4`, forcing `4 ∈ D` (`|D ∩ {4}| = 1`).
   - `7` has open neighborhood `{3, 5}`, forcing `1 ≤ |D ∩ {3, 5}|`.
   - `6, 8, 9` have open neighborhoods `{1, 2}, {0, 2}, {0, 1}` — all three pairs of `{0, 1, 2}` —
     so no single vertex of `{0, 1, 2}` hits all three, forcing `2 ≤ |D ∩ {0, 1, 2}|`.
   - Since `{4}`, `{3, 5}`, and `{0, 1, 2}` are pairwise disjoint, `|D| ≥ 1 + 1 + 2 = 4`.
   - Conversely, `{0, 1, 3, 4}` is an explicit total dominating set of size `4`.
3. **`havelHakimiZeroStep G291 = 2`:**
   The exact descending degree sequence is `[8, 8, 7, 6, 6, 6, 2, 2, 2, 2, 2, 1]`.
   - Step 0: `[8, 8, 7, 6, 6, 6, 2, 2, 2, 2, 2, 1]` (no `0`).
   - Step 1: `[7, 6, 5, 5, 5, 2, 2, 1, 1, 1, 1]` (no `0`).
   - Step 2: `[5, 4, 4, 4, 1, 1, 1, 1, 1, 0]` (`0` appears!).
4. **`freqMinTriangles G291 = 1`:**
   - Vertex `11` has degree `1`, so `numTrianglesAtVertex G291 11 = 0`.
   - Every vertex `v ∈ {0..10}` belongs to an explicit 3-clique of `G291`, so
     `numTrianglesAtVertex G291 v ≥ 1`.
   - Thus `minTrianglesAtVertex G291 = 0` and the minimizer set is `{11}` (cardinality `1`).
5. Consequently `γ_t(G291) = 4 > 2 + 1 = havelHakimiZeroStep G291 + freqMinTriangles G291`,
   refuting `WrittenOnTheWallII.GraphConjecture291.conjecture291` verbatim!

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave17.GraphConjecture291TrianglesDisproof

open SimpleGraph Finset

/-! ## Section 1: Verbatim `FormalConjectures` & `FormalConjecturesForMathlib` Definitions -/

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
structure IsTotalNDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : IsTotalDominating G (D : Set α)
  card_eq : D.card = n

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsTotalNDominatingSet G n D}

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`. -/
noncomputable def numTrianglesAtVertex (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue`. -/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    let (to_decrement, remaining) := rest.splitAt d
    let decremented := to_decrement.map (· - 1)
    (decremented ++ remaining).mergeSort (· ≥ ·)

/-- Verbatim from `FormalConjectures/WrittenOnTheWallII/GraphConjecture291.lean`. -/
noncomputable def minTrianglesAtVertex [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (numTrianglesAtVertex G)

/-- Verbatim from `FormalConjectures/WrittenOnTheWallII/GraphConjecture291.lean`. -/
noncomputable def freqMinTriangles [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun v => numTrianglesAtVertex G v = minTrianglesAtVertex G)).card

/-- Verbatim from `FormalConjectures/WrittenOnTheWallII/GraphConjecture291.lean`. -/
noncomputable def descDegreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map (fun v : α => G.degree v)).sort (· ≥ ·)

/-- Verbatim from `FormalConjectures/WrittenOnTheWallII/GraphConjecture291.lean`. -/
noncomputable def havelHakimiIterate (G : SimpleGraph α) [DecidableRel G.Adj] (i : ℕ) : List ℕ :=
  (havelHakimiStep)^[i] (descDegreeSequence G)

/-- Verbatim from `FormalConjectures/WrittenOnTheWallII/GraphConjecture291.lean`. -/
noncomputable def havelHakimiZeroStep (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  sInf {i | 0 ∈ havelHakimiIterate G i ∨ havelHakimiIterate G i = []}

end Definitions

/-! ## Section 2: Explicit 12-Vertex Counterexample Graph `G291` -/

/-- Decidable adjacency function of `G291` on `Fin 12`:
`K₆` on `{0..5}`, triangle ears `6-{1,2}, 7-{3,5}, 8-{0,2}, 9-{0,1}, 10-{0,1}`, leaf `11-4`. -/
def adj291 (u v : Fin 12) : Bool :=
  if u == v then false
  else if u.val < 6 && v.val < 6 then true
  else
    let a := min u.val v.val
    let b := max u.val v.val
    match b with
    | 6  => a == 1 || a == 2
    | 7  => a == 3 || a == 5
    | 8  => a == 0 || a == 2
    | 9  => a == 0 || a == 1
    | 10 => a == 0 || a == 1
    | 11 => a == 4
    | _  => false

private theorem adj291_symm : ∀ u v : Fin 12, adj291 u v = true → adj291 v u = true := by
  decide

private theorem adj291_loopless : ∀ u : Fin 12, adj291 u u ≠ true := by
  decide

/-- The 12-vertex counterexample graph `G291`. -/
def G291 : SimpleGraph (Fin 12) where
  Adj u v := adj291 u v = true
  symm := ⟨adj291_symm⟩
  loopless := ⟨adj291_loopless⟩

instance instDecidableRelG291 : DecidableRel G291.Adj :=
  fun u v => inferInstanceAs (Decidable (adj291 u v = true))

/-! ## Section 3: Connectivity of `G291` -/

private lemma G291_reachable_zero (v : Fin 12) : G291.Reachable 0 v := by
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (show G291.Adj 0 1 by decide)).trans
      (Adj.reachable (show G291.Adj 1 6 by decide))
  · exact (Adj.reachable (show G291.Adj 0 3 by decide)).trans
      (Adj.reachable (show G291.Adj 3 7 by decide))
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (show G291.Adj 0 4 by decide)).trans
      (Adj.reachable (show G291.Adj 4 11 by decide))

/-- `G291` is connected. -/
theorem G291_connected : G291.Connected where
  preconnected u v := (G291_reachable_zero u).symm.trans (G291_reachable_zero v)
  nonempty := ⟨0⟩

/-! ## Section 4: Exact Total Domination Number `γ_t(G291) = 4` (Zero Enumeration) -/

private lemma G291_adj_11_iff (w : Fin 12) : G291.Adj 11 w ↔ w = 4 := by
  fin_cases w <;> decide

private lemma G291_adj_7_iff (w : Fin 12) : G291.Adj 7 w ↔ w = 3 ∨ w = 5 := by
  fin_cases w <;> decide

private lemma G291_adj_6_iff (w : Fin 12) : G291.Adj 6 w ↔ w = 1 ∨ w = 2 := by
  fin_cases w <;> decide

private lemma G291_adj_8_iff (w : Fin 12) : G291.Adj 8 w ↔ w = 0 ∨ w = 2 := by
  fin_cases w <;> decide

private lemma G291_adj_9_iff (w : Fin 12) : G291.Adj 9 w ↔ w = 0 ∨ w = 1 := by
  fin_cases w <;> decide

/-- Disjoint-partition lower bound: every total dominating set of `G291` has size `≥ 4`. -/
theorem G291_totalDom_card_ge_four (D : Finset (Fin 12))
    (hD : IsTotalDominating G291 (D : Set (Fin 12))) : 4 ≤ D.card := by
  -- 1. 4 ∈ D (unique neighbor of leaf 11).
  obtain ⟨w11, hw11D, hw11_adj⟩ := hD 11
  have h4D : (4 : Fin 12) ∈ D := by
    rw [(G291_adj_11_iff w11).mp hw11_adj] at hw11D
    exact hw11D
  -- 2. Some vertex of {3, 5} is in D (neighbors of 7).
  obtain ⟨w7, hw7D, hw7_adj⟩ := hD 7
  have hw7_mem : w7 ∈ ({3, 5} : Finset (Fin 12)) := by
    rcases (G291_adj_7_iff w7).mp hw7_adj with rfl | rfl <;> simp
  -- 3. At least 2 vertices of {0, 1, 2} are in D (hitting {1,2}, {0,2}, {0,1}).
  obtain ⟨w6, hw6D, hw6_adj⟩ := hD 6
  obtain ⟨w8, hw8D, hw8_adj⟩ := hD 8
  obtain ⟨w9, hw9D, hw9_adj⟩ := hD 9
  have h012_ge2 : 2 ≤ (D ∩ ({0, 1, 2} : Finset (Fin 12))).card := by
    have h6 := (G291_adj_6_iff w6).mp hw6_adj
    have h8 := (G291_adj_8_iff w8).mp hw8_adj
    have h9 := (G291_adj_9_iff w9).mp hw9_adj
    rcases h6 with rfl | rfl
    · -- 1 ∈ D; from h8, either 0 ∈ D or 2 ∈ D
      have h1D : (1 : Fin 12) ∈ D := Finset.mem_coe.mp hw6D
      rcases h8 with rfl | rfl
      · have h0D : (0 : Fin 12) ∈ D := Finset.mem_coe.mp hw8D
        exact Finset.one_lt_card.mpr ⟨1, by simp [h1D], 0, by simp [h0D], by decide⟩
      · have h2D : (2 : Fin 12) ∈ D := Finset.mem_coe.mp hw8D
        exact Finset.one_lt_card.mpr ⟨1, by simp [h1D], 2, by simp [h2D], by decide⟩
    · -- 2 ∈ D; from h9, either 0 ∈ D or 1 ∈ D
      have h2D : (2 : Fin 12) ∈ D := Finset.mem_coe.mp hw6D
      rcases h9 with rfl | rfl
      · have h0D : (0 : Fin 12) ∈ D := Finset.mem_coe.mp hw9D
        exact Finset.one_lt_card.mpr ⟨2, by simp [h2D], 0, by simp [h0D], by decide⟩
      · have h1D : (1 : Fin 12) ∈ D := Finset.mem_coe.mp hw9D
        exact Finset.one_lt_card.mpr ⟨2, by simp [h2D], 1, by simp [h1D], by decide⟩
  have h4_ge1 : 1 ≤ (D ∩ ({4} : Finset (Fin 12))).card :=
    Finset.card_pos.mpr ⟨4, Finset.mem_inter.mpr ⟨h4D, Finset.mem_singleton_self 4⟩⟩
  have h35_ge1 : 1 ≤ (D ∩ ({3, 5} : Finset (Fin 12))).card :=
    Finset.card_pos.mpr ⟨w7, Finset.mem_inter.mpr ⟨hw7D, hw7_mem⟩⟩
  -- Combine via disjoint union of the three subsets of D.
  have hd1 : Disjoint (D ∩ ({4} : Finset (Fin 12))) (D ∩ ({3, 5} : Finset (Fin 12))) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
  have hd2 : Disjoint ((D ∩ ({4} : Finset (Fin 12))) ∪ (D ∩ ({3, 5} : Finset (Fin 12))))
      (D ∩ ({0, 1, 2} : Finset (Fin 12))) := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
    · exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (by decide)
  have hsub : ((D ∩ ({4} : Finset (Fin 12))) ∪ (D ∩ ({3, 5} : Finset (Fin 12)))) ∪
      (D ∩ ({0, 1, 2} : Finset (Fin 12))) ⊆ D := by
    refine Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      Finset.inter_subset_left
  have hcard_union :
      (D ∩ ({4} : Finset (Fin 12))).card + (D ∩ ({3, 5} : Finset (Fin 12))).card +
        (D ∩ ({0, 1, 2} : Finset (Fin 12))).card ≤ D.card := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
    exact Finset.card_le_card hsub
  omega

/-- Explicit total dominating set `{0, 1, 3, 4}` of size `4`. -/
theorem G291_totalDom_witness :
    IsTotalNDominatingSet G291 4 ({0, 1, 3, 4} : Finset (Fin 12)) where
  isTotalDominating v := by
    fin_cases v
    · exact ⟨1, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨1, by simp, by decide⟩
    · exact ⟨3, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨4, by simp, by decide⟩
  card_eq := by decide

/-- Exact total domination number: `totalDominationNumber G291 = 4`. -/
theorem G291_totalDominationNumber_eq_four : totalDominationNumber G291 = 4 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨{0, 1, 3, 4}, G291_totalDom_witness⟩
  · have hne : {n | ∃ D : Finset (Fin 12), IsTotalNDominatingSet G291 n D}.Nonempty :=
      ⟨4, {0, 1, 3, 4}, G291_totalDom_witness⟩
    apply le_csInf hne
    rintro n ⟨D, hD⟩
    rw [← hD.card_eq]
    exact G291_totalDom_card_ge_four D hD.isTotalDominating

/-! ## Section 5: Exact Havel–Hakimi Zero Step `k(G291) = 2` -/

private lemma G291_degrees :
    ∀ v : Fin 12, G291.degree v =
      match v.val with
      | 0 => 8 | 1 => 8 | 2 => 7 | 3 => 6 | 4 => 6 | 5 => 6
      | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 2 | 10 => 2 | _ => 1 := by
  decide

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

private lemma G291_descDegreeSequence :
    descDegreeSequence G291 = [8, 8, 7, 6, 6, 6, 2, 2, 2, 2, 2, 1] := by
  unfold descDegreeSequence
  have hval : (Finset.univ : Finset (Fin 12)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)) := by
    decide
  rw [hval, Multiset.map_coe]
  have hmap : List.map (fun v : Fin 12 => G291.degree v)
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] = [8, 8, 7, 6, 6, 6, 2, 2, 2, 2, 2, 1] := by
    decide
  rw [hmap]
  have hperm : List.Perm
      ((↑([8, 8, 7, 6, 6, 6, 2, 2, 2, 2, 2, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·))
      [8, 8, 7, 6, 6, 6, 2, 2, 2, 2, 2, 1] :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≥ ·))
  have hsorted1 : ((↑([8, 8, 7, 6, 6, 6, 2, 2, 2, 2, 2, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  have hsorted2 : ([8, 8, 7, 6, 6, 6, 2, 2, 2, 2, 2, 1] : List ℕ).Pairwise (· ≥ ·) := by decide
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hsorted1 hsorted2

private lemma G291_hh_step0 :
    havelHakimiIterate G291 0 = [8, 8, 7, 6, 6, 6, 2, 2, 2, 2, 2, 1] := by
  simp [havelHakimiIterate, G291_descDegreeSequence]

private lemma G291_hh_step1 :
    havelHakimiIterate G291 1 = [7, 6, 5, 5, 5, 2, 2, 1, 1, 1, 1] := by
  simp only [havelHakimiIterate, Function.iterate_one, G291_descDegreeSequence]
  exact havelHakimiStep_eq_target 8 _ [7, 6, 5, 5, 5, 2, 2, 1, 1, 1, 1] (by decide) (by decide)

private lemma G291_hh_step2 :
    havelHakimiIterate G291 2 = [5, 4, 4, 4, 1, 1, 1, 1, 1, 0] := by
  have h2 : havelHakimiIterate G291 2 = havelHakimiStep (havelHakimiIterate G291 1) := by
    simp [havelHakimiIterate, Function.iterate_succ_apply']
  rw [h2, G291_hh_step1]
  exact havelHakimiStep_eq_target 7 _ [5, 4, 4, 4, 1, 1, 1, 1, 1, 0] (by decide) (by decide)

/-- Exact Havel–Hakimi zero step: `havelHakimiZeroStep G291 = 2`. -/
theorem G291_havelHakimiZeroStep_eq_two : havelHakimiZeroStep G291 = 2 := by
  unfold havelHakimiZeroStep
  have h2 : 2 ∈ {i | 0 ∈ havelHakimiIterate G291 i ∨ havelHakimiIterate G291 i = []} := by
    left; rw [G291_hh_step2]; decide
  apply le_antisymm
  · exact Nat.sInf_le h2
  · apply le_csInf ⟨2, h2⟩
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    by_contra hlt
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · rw [G291_hh_step0] at hi; exact absurd hi (by decide)
    · rw [G291_hh_step1] at hi; exact absurd hi (by decide)

/-! ## Section 6: Exact Minimum-Triangle Frequency `freqMinTriangles G291 = 1` -/

private lemma G291_numTriangles_11 : numTrianglesAtVertex G291 11 = 0 := by
  unfold numTrianglesAtVertex
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs h11s
  have hclique : G291.IsNClique 3 s := (SimpleGraph.mem_cliqueFinset_iff).mp hs
  -- s has 3 elements including 11, so s \ {11} has 2 distinct elements adjacent to 11.
  have hsub_card : (s.erase 11).card = 2 := by
    rw [Finset.card_erase_of_mem h11s, hclique.2]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (s.erase 11).card)
  have ha_ne : a ≠ 11 := (Finset.mem_erase.mp ha).1
  have hb_ne : b ≠ 11 := (Finset.mem_erase.mp hb).1
  have ha_s : a ∈ s := (Finset.mem_erase.mp ha).2
  have hb_s : b ∈ s := (Finset.mem_erase.mp hb).2
  have ha_adj : G291.Adj 11 a := hclique.1 h11s ha_s ha_ne.symm
  have hb_adj : G291.Adj 11 b := hclique.1 h11s hb_s hb_ne.symm
  have ha4 : a = 4 := (G291_adj_11_iff a).mp ha_adj
  have hb4 : b = 4 := (G291_adj_11_iff b).mp hb_adj
  exact hab (ha4.trans hb4.symm)

private lemma G291_numTriangles_pos_of_ne_11 (v : Fin 12) (hv : v ≠ 11) :
    0 < numTrianglesAtVertex G291 v := by
  unfold numTrianglesAtVertex
  rw [Finset.card_pos]
  have witness : ∃ s : Finset (Fin 12), G291.IsNClique 3 s ∧ v ∈ s := by
    fin_cases v
    · exact ⟨{0, 1, 2}, ⟨by decide, by decide⟩, by simp⟩
    · exact ⟨{0, 1, 2}, ⟨by decide, by decide⟩, by simp⟩
    · exact ⟨{0, 1, 2}, ⟨by decide, by decide⟩, by simp⟩
    · exact ⟨{3, 4, 5}, ⟨by decide, by decide⟩, by simp⟩
    · exact ⟨{3, 4, 5}, ⟨by decide, by decide⟩, by simp⟩
    · exact ⟨{3, 4, 5}, ⟨by decide, by decide⟩, by simp⟩
    · exact ⟨{1, 2, 6}, ⟨by decide, by decide⟩, by simp⟩
    · exact ⟨{3, 5, 7}, ⟨by decide, by decide⟩, by simp⟩
    · exact ⟨{0, 2, 8}, ⟨by decide, by decide⟩, by simp⟩
    · exact ⟨{0, 1, 9}, ⟨by decide, by decide⟩, by simp⟩
    · exact ⟨{0, 1, 10}, ⟨by decide, by decide⟩, by simp⟩
    · exact absurd rfl hv
  obtain ⟨s, hs_clique, hvs⟩ := witness
  exact ⟨s, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_cliqueFinset_iff).mpr hs_clique, hvs⟩⟩

private lemma G291_minTriangles_eq_zero : minTrianglesAtVertex G291 = 0 := by
  unfold minTrianglesAtVertex
  apply le_antisymm
  · calc
      Finset.univ.inf' Finset.univ_nonempty (numTrianglesAtVertex G291)
          ≤ numTrianglesAtVertex G291 11 := Finset.inf'_le _ (Finset.mem_univ 11)
      _ = 0 := G291_numTriangles_11
  · exact Nat.zero_le _

/-- Exact minimum-triangle frequency: `freqMinTriangles G291 = 1`. -/
theorem G291_freqMinTriangles_eq_one : freqMinTriangles G291 = 1 := by
  unfold freqMinTriangles
  rw [G291_minTriangles_eq_zero]
  have hfilt :
      Finset.univ.filter (fun v : Fin 12 => numTrianglesAtVertex G291 v = 0) = {11} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h0
      by_contra hne
      have hpos := G291_numTriangles_pos_of_ne_11 v hne
      omega
    · rintro rfl
      exact G291_numTriangles_11
  rw [hfilt, Finset.card_singleton]

/-! ## Section 7: Verbatim World-First Tier-1 Disproof of `GraphConjecture291` -/

/-- **Verbatim World-First Tier-1 Disproof of `WrittenOnTheWallII.GraphConjecture291.conjecture291`:**
Refutes the universal statement for connected simple graphs on `> 2` vertices via the
12-vertex witness `G291` (`γ_t = 4 > 2 + 1 = k + freqMinTriangles`). -/
theorem graphConjecture291_disproof :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected) (_hn : 2 < Fintype.card α),
      totalDominationNumber G ≤ havelHakimiZeroStep G + freqMinTriangles G := by
  intro hconj
  have hbad := hconj (Fin 12) G291 G291_connected (by decide)
  rw [G291_totalDominationNumber_eq_four, G291_havelHakimiZeroStep_eq_two,
    G291_freqMinTriangles_eq_one] at hbad
  omega

/-- Exact `False ↔ ...` phrasing verbatim matching `FormalConjectures/WrittenOnTheWallII/GraphConjecture291.lean`. -/
theorem graphConjecture291_iff_false :
    False ↔
      ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
        (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected) (_hn : 2 < Fintype.card α),
        totalDominationNumber G ≤ havelHakimiZeroStep G + freqMinTriangles G :=
  ⟨False.elim, graphConjecture291_disproof⟩

/-! ## Section 8: Axiom Footprint Verification -/

#print axioms G291_connected
#print axioms G291_totalDom_card_ge_four
#print axioms G291_totalDominationNumber_eq_four
#print axioms G291_havelHakimiZeroStep_eq_two
#print axioms G291_freqMinTriangles_eq_one
#print axioms graphConjecture291_disproof
#print axioms graphConjecture291_iff_false

end Wave17.GraphConjecture291TrianglesDisproof
