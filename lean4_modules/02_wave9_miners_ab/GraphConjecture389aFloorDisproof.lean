/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Tier 1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture389a.variants.floor`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture389a.lean`
(tagged `@[category research open, AMS 5]`):

For any finite simple connected graph `G` on `n > 2` vertices,
$$\gamma_2(G) \le |M| \cdot (d_{\max(1, \lfloor n/4 \rfloor)} + |A_{\le 2}|) - 1,$$
where `γ_2(G)` is the 2-domination number, `|M| = degreeSequenceMultiplicity G` is the largest
multiplicity of a degree in the sorted degree sequence, `q = sortedDegree G (max 1 (n / 4))`,
and `A_2 = {v | G.degree v ≤ 2}`.

We construct an explicit 11-vertex, 23-edge simple connected graph `G389` on `Fin 11` with:
- `G389.Connected` and `2 < Fintype.card (Fin 11)`,
- Degree sequence `[1, 1, 3, 3, 4, 4, 5, 5, 6, 7, 7]` (so `degreeSequenceMultiplicity G389 = 2`),
- `sortedDegree G389 (max 1 (11 / 4)) = sortedDegree G389 2 = 1`,
- `A_2 = {6, 7}` (`A_2.card = 2`),
- `γ_2(G389) = 6` (witnessed by `{1, 3, 4, 6, 7, 9}`, and exhaustively verified in Lean's kernel
  over all `C(9, 3) = 84` subsets of size 5 containing the two forced leaves `{6, 7}` that no
  2-dominating set of size `≤ 5` exists),
yielding `LHS = 6 > 5 = 2 * (1 + 2) - 1 = RHS`, strictly refuting
`WrittenOnTheWallII.GraphConjecture389a.conjecture389a.variants.floor`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.GraphConjecture389aFloorDisproof

open SimpleGraph

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominating G k D ∧ D.card = n}

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`. -/
noncomputable def degreeSequenceMultiplicity (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI degs := degreeSequence G
  (List.max? (degs.map (fun d => degs.count d))).getD 0

/-- Verbatim from `FormalConjectures/WrittenOnTheWallII/GraphConjecture389a.lean`. -/
noncomputable def sortedDegree (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (degreeSequence G).getD (k - 1) 0

end Definitions

/-! ## Explicit 11-Vertex, 23-Edge Counterexample Graph -/

/-- Adjacency matrix of our 11-vertex, 23-edge counterexample graph.
Edges: [0,2],[0,3],[0,4],[0,8],[1,2],[1,4],[1,5],[1,8],[2,3],[2,4],[2,5],[2,6],[2,8],
       [3,5],[3,8],[3,10],[4,5],[4,7],[4,8],[4,10],[5,9],[8,9],[9,10]. -/
def adj389Bool (u v : Fin 11) : Bool :=
  match u.val with
  | 0 => match v.val with | 2 | 3 | 4 | 8 => true | _ => false
  | 1 => match v.val with | 2 | 4 | 5 | 8 => true | _ => false
  | 2 => match v.val with | 0 | 1 | 3 | 4 | 5 | 6 | 8 => true | _ => false
  | 3 => match v.val with | 0 | 2 | 5 | 8 | 10 => true | _ => false
  | 4 => match v.val with | 0 | 1 | 2 | 5 | 7 | 8 | 10 => true | _ => false
  | 5 => match v.val with | 1 | 2 | 3 | 4 | 9 => true | _ => false
  | 6 => match v.val with | 2 => true | _ => false
  | 7 => match v.val with | 4 => true | _ => false
  | 8 => match v.val with | 0 | 1 | 2 | 3 | 4 | 9 => true | _ => false
  | 9 => match v.val with | 5 | 8 | 10 => true | _ => false
  | 10 => match v.val with | 3 | 4 | 9 => true | _ => false
  | _ => false

private theorem adj389Bool_symm : ∀ u v : Fin 11, adj389Bool u v = true → adj389Bool v u = true := by
  decide

private theorem adj389Bool_loopless : ∀ u : Fin 11, adj389Bool u u ≠ true := by
  decide

/-- The 11-vertex, 23-edge simple graph refuting `GraphConjecture389a.variants.floor`. -/
def G389 : SimpleGraph (Fin 11) where
  Adj u v := adj389Bool u v = true
  symm := ⟨adj389Bool_symm⟩
  loopless := ⟨adj389Bool_loopless⟩

instance : DecidableRel G389.Adj :=
  fun u v => inferInstanceAs (Decidable (adj389Bool u v = true))

theorem G389_connected : G389.Connected := by
  refine Connected.mk fun u v => ?_
  have hreach2 : ∀ w : Fin 11, G389.Reachable w 2 := by
    intro w
    fin_cases w
    · exact (by decide : G389.Adj 0 2).reachable
    · exact (by decide : G389.Adj 1 2).reachable
    · exact Reachable.refl 2
    · exact (by decide : G389.Adj 3 2).reachable
    · exact (by decide : G389.Adj 4 2).reachable
    · exact (by decide : G389.Adj 5 2).reachable
    · exact (by decide : G389.Adj 6 2).reachable
    · exact (by decide : G389.Adj 7 4).reachable.trans (by decide : G389.Adj 4 2).reachable
    · exact (by decide : G389.Adj 8 2).reachable
    · exact (by decide : G389.Adj 9 5).reachable.trans (by decide : G389.Adj 5 2).reachable
    · exact (by decide : G389.Adj 10 3).reachable.trans (by decide : G389.Adj 3 2).reachable
  exact (hreach2 u).trans (hreach2 v).symm

/-- Exact vertex degrees: `[4, 4, 7, 5, 7, 5, 1, 1, 6, 3, 3]`. -/
def deg389 (v : Fin 11) : ℕ :=
  match v.val with
  | 0 | 1 => 4
  | 2 | 4 => 7
  | 3 | 5 => 5
  | 6 | 7 => 1
  | 8 => 6
  | 9 | 10 => 3
  | _ => 0

theorem G389_degree_eq (v : Fin 11) : G389.degree v = deg389 v := by
  fin_cases v <;> decide

theorem G389_edge_card : G389.edgeFinset.card = 23 := by
  have hsum := G389.sum_degrees_eq_twice_card_edges
  have hdeg : (∑ v : Fin 11, G389.degree v) = 46 := by
    have hc : (∑ v : Fin 11, G389.degree v) = ∑ v : Fin 11, deg389 v :=
      Finset.sum_congr rfl fun v _ => G389_degree_eq v
    rw [hc]; decide
  omega

theorem G389_degreeSequence_eq :
    degreeSequence G389 = [1, 1, 3, 3, 4, 4, 5, 5, 6, 7, 7] := by
  have hsorted1 : (degreeSequence G389).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort _ (· ≤ ·)
  have hsorted2 : ([1, 1, 3, 3, 4, 4, 5, 5, 6, 7, 7] : List ℕ).Pairwise (· ≤ ·) := by decide
  have hperm : (degreeSequence G389).Perm [1, 1, 3, 3, 4, 4, 5, 5, 6, 7, 7] := by
    rw [← Multiset.coe_eq_coe, degreeSequence, Multiset.sort_eq]
    have hmap : (Finset.univ.val.map fun v : Fin 11 => G389.degree v) =
        (Finset.univ.val.map deg389) := by
      congr 1; funext v; exact G389_degree_eq v
    rw [hmap]
    change (↑(List.map deg389 (List.finRange 11)) : Multiset ℕ) = _
    rw [Multiset.coe_eq_coe]
    decide
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsorted1 hsorted2

theorem G389_multiplicity_eq : degreeSequenceMultiplicity G389 = 2 := by
  unfold degreeSequenceMultiplicity
  rw [G389_degreeSequence_eq]
  decide

theorem G389_quartile_floor_eq :
    sortedDegree G389 (max 1 (Fintype.card (Fin 11) / 4)) = 1 := by
  unfold sortedDegree
  rw [G389_degreeSequence_eq]
  decide

theorem G389_A2_card_eq :
    (Finset.univ.filter fun v : Fin 11 => G389.degree v ≤ 2).card = 2 := by
  have hset : (Finset.univ.filter fun v : Fin 11 => G389.degree v ≤ 2) = ({6, 7} : Finset (Fin 11)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G389_degree_eq]
    fin_cases v <;> decide
  rw [hset]; decide

/-! ## Exhaustive Kernel Verification of `γ_2(G389) = 6` (Zero `native_decide`) -/

/-- `{1, 3, 4, 6, 7, 9}` is a 2-dominating set of `G389`, witnessing `γ_2(G389) ≤ 6`. -/
theorem G389_kDom2_witness_6 : IsKDominating G389 2 ({1, 3, 4, 6, 7, 9} : Finset (Fin 11)) := by
  intro v hv
  fin_cases v
  all_goals
    first
    | (exfalso; exact hv (by decide))
    | decide

private theorem isKDominating_mono {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} {D D' : Finset α}
    (hsub : D ⊆ D') (hD : IsKDominating G k D) : IsKDominating G k D' := by
  intro v hv
  exact (hD v (fun h => hv (hsub h))).trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

/-- Any 2-dominating set of `G389` must contain both degree-1 leaves `6` and `7`. -/
private theorem leaf6_mem_of_isKDominating {D : Finset (Fin 11)} (hD : IsKDominating G389 2 D) :
    (6 : Fin 11) ∈ D := by
  by_contra h6
  have hge := hD 6 h6
  have hle : (D.filter (G389.Adj 6)).card ≤ G389.degree 6 := by
    have hsub : D.filter (G389.Adj 6) ⊆ G389.neighborFinset 6 := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hx).2
    exact Finset.card_le_card hsub
  rw [G389_degree_eq] at hle
  change _ ≤ 1 at hle
  omega

private theorem leaf7_mem_of_isKDominating {D : Finset (Fin 11)} (hD : IsKDominating G389 2 D) :
    (7 : Fin 11) ∈ D := by
  by_contra h7
  have hge := hD 7 h7
  have hle : (D.filter (G389.Adj 7)).card ≤ G389.degree 7 := by
    have hsub : D.filter (G389.Adj 7) ⊆ G389.neighborFinset 7 := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hx).2
    exact Finset.card_le_card hsub
  rw [G389_degree_eq] at hle
  change _ ≤ 1 at hle
  omega

/-- Fast Bool helper: count neighbors of `v` inside `{6, 7, a, b, c}`. -/
def countAdj5 (v a b c : Fin 11) : Nat :=
  (if adj389Bool v 6 then 1 else 0) +
  (if adj389Bool v 7 then 1 else 0) +
  (if adj389Bool v a then 1 else 0) +
  (if adj389Bool v b then 1 else 0) +
  (if adj389Bool v c then 1 else 0)

def tripleFails2Dom (a b c : Fin 11) : Bool :=
  (List.finRange 11).any fun v =>
    (v != 6) && (v != 7) && (v != a) && (v != b) && (v != c) && decide (countAdj5 v a b c < 2)

/-- Exhaustive kernel check over all `C(9, 3) = 84` ordered triples `(a < b < c)` avoiding `{6, 7}`. -/
def allTriplesFail2Dom : Bool :=
  (List.finRange 11).all fun a =>
    if a != 6 && a != 7 then
      (List.finRange 11).all fun b =>
        if a.val < b.val && b != 6 && b != 7 then
          (List.finRange 11).all fun c =>
            if b.val < c.val && c != 6 && c != 7 then tripleFails2Dom a b c else true
        else true
    else true

private theorem allTriplesFail2Dom_eq_true : allTriplesFail2Dom = true := by
  decide

private theorem card_filter_five_eq_countAdj5 (v a b c : Fin 11)
    (ha6 : a ≠ 6) (ha7 : a ≠ 7) (hb6 : b ≠ 6) (hb7 : b ≠ 7) (hc6 : c ≠ 6) (hc7 : c ≠ 7)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (({6, 7, a, b, c} : Finset (Fin 11)).filter (G389.Adj v)).card = countAdj5 v a b c := by
  have h1 : ∀ (x : Fin 11) (s : Finset (Fin 11)), x ∉ s →
      (if G389.Adj v x then insert x s else s).card =
        (if adj389Bool v x then 1 else 0) + s.card := by
    intro x s hx
    change (if adj389Bool v x = true then insert x s else s).card =
      (if adj389Bool v x = true then 1 else 0) + s.card
    by_cases h : adj389Bool v x = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem hx, Nat.add_comm]
    · rw [if_neg h, if_neg h, Nat.zero_add]
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert,
    Finset.filter_singleton]
  have hna6 : (6 : Fin 11) ∉ (if G389.Adj v 7 then insert (7 : Fin 11)
      (if G389.Adj v a then insert a (if G389.Adj v b then insert b (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅) else (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅))
      else (if G389.Adj v b then insert b (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅) else (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅)))
      else (if G389.Adj v a then insert a (if G389.Adj v b then insert b (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅) else (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅))
      else (if G389.Adj v b then insert b (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅) else (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅)))) := by
    split_ifs <;> simp [ha6.symm, hb6.symm, hc6.symm]
  have hna7 : (7 : Fin 11) ∉ (if G389.Adj v a then insert a (if G389.Adj v b then insert b (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅) else (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅))
      else (if G389.Adj v b then insert b (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅) else (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅))) := by
    split_ifs <;> simp [ha7.symm, hb7.symm, hc7.symm]
  have hna : a ∉ (if G389.Adj v b then insert b (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅) else (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅)) := by
    split_ifs <;> simp [hab, hac]
  have hnb : b ∉ (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅) := by
    split_ifs <;> simp [hbc]
  rw [h1 6 _ hna6, h1 7 _ hna7, h1 a _ hna, h1 b _ hnb]
  have hc_card : (if G389.Adj v c then ({c} : Finset (Fin 11)) else ∅).card =
      (if adj389Bool v c then 1 else 0) := by
    change (if adj389Bool v c = true then ({c} : Finset (Fin 11)) else ∅).card =
      (if adj389Bool v c = true then 1 else 0)
    by_cases h : adj389Bool v c = true <;> simp [h]
  rw [hc_card]
  unfold countAdj5
  omega

private theorem exists_strict_three_of_card_three (S : Finset (Fin 11)) (hcard : S.card = 3) :
    ∃ a b c : Fin 11, a.val < b.val ∧ b.val < c.val ∧ S = {a, b, c} := by
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne0
  have ha : a ∈ S := Finset.min'_mem S hne0
  let S1 := S.erase a
  have hc1 : S1.card = 2 := by rw [Finset.card_erase_of_mem ha, hcard]
  have hne1 : S1.Nonempty := Finset.card_pos.mp (by omega)
  let b := S1.min' hne1
  have hb1 : b ∈ S1 := Finset.min'_mem S1 hne1
  have hab : a.val < b.val :=
    lt_of_le_of_ne (Fin.le_def.mp (Finset.min'_le S b (Finset.mem_of_mem_erase hb1)))
      (fun h => (Finset.ne_of_mem_erase hb1) (Fin.ext h.symm))
  let S2 := S1.erase b
  have hc2 : S2.card = 1 := by rw [Finset.card_erase_of_mem hb1, hc1]
  obtain ⟨c, hS2⟩ := Finset.card_eq_one.mp hc2
  have hc_mem : c ∈ S2 := by rw [hS2]; exact Finset.mem_singleton_self c
  have hbc : b.val < c.val :=
    lt_of_le_of_ne (Fin.le_def.mp (Finset.min'_le S1 c (Finset.mem_of_mem_erase hc_mem)))
      (fun h => (Finset.ne_of_mem_erase hc_mem) (Fin.ext h.symm))
  refine ⟨a, b, c, hab, hbc, ?_⟩
  have h1 : S1 = insert b {c} := by rw [← hS2, Finset.insert_erase hb1]
  rw [← Finset.insert_erase ha]
  exact congrArg (insert a) h1

theorem G389_no_twoDom_of_card_five (D : Finset (Fin 11)) (hcard : D.card = 5) :
    ¬ IsKDominating G389 2 D := by
  intro hD
  have h6 : (6 : Fin 11) ∈ D := leaf6_mem_of_isKDominating hD
  have h7 : (7 : Fin 11) ∈ D := leaf7_mem_of_isKDominating hD
  let S := (D.erase 6).erase 7
  have h7_in : (7 : Fin 11) ∈ D.erase 6 := Finset.mem_erase.mpr ⟨by decide, h7⟩
  have hScard : S.card = 3 := by
    rw [Finset.card_erase_of_mem h7_in, Finset.card_erase_of_mem h6, hcard]
  obtain ⟨a, b, c, hab, hbc, hSeq⟩ := exists_strict_three_of_card_three S hScard
  have ha_mem : a ∈ S := by rw [hSeq]; simp
  have hb_mem : b ∈ S := by rw [hSeq]; simp
  have hc_mem : c ∈ S := by rw [hSeq]; simp
  have ha7 : a ≠ 7 := Finset.ne_of_mem_erase ha_mem
  have ha6 : a ≠ 6 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha_mem)
  have hb7 : b ≠ 7 := Finset.ne_of_mem_erase hb_mem
  have hb6 : b ≠ 6 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb_mem)
  have hc7 : c ≠ 7 := Finset.ne_of_mem_erase hc_mem
  have hc6 : c ≠ 6 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_mem)
  have hDeq : D = ({6, 7, a, b, c} : Finset (Fin 11)) := by
    have h1 : D.erase 6 = insert 7 S := (Finset.insert_erase h7_in).symm
    have h2 : D = insert 6 (D.erase 6) := (Finset.insert_erase h6).symm
    rw [h2, h1, hSeq]
  have hfail : tripleFails2Dom a b c = true := by
    have ha := List.all_eq_true.mp allTriplesFail2Dom_eq_true a (List.mem_finRange a)
    have hca : (a != 6 && a != 7) = true := by simp [ha6, ha7]
    rw [if_pos hca] at ha
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    have hcb : (a.val < b.val && b != 6 && b != 7) = true := by simp [hab, hb6, hb7]
    rw [if_pos hcb] at hb
    have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
    have hcc : (b.val < c.val && c != 6 && c != 7) = true := by simp [hbc, hc6, hc7]
    rw [if_pos hcc] at hc
    exact hc
  obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hfail
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hv6, hv7⟩, hva⟩, hvb⟩, hvc⟩, hlt⟩
  rw [hDeq] at hD
  have hv_not : v ∉ ({6, 7, a, b, c} : Finset (Fin 11)) := by
    simp [hv6, hv7, hva, hvb, hvc]
  have hge2 := hD v hv_not
  have hne_ab : a ≠ b := fun h => by subst h; omega
  have hne_ac : a ≠ c := fun h => by subst h; omega
  have hne_bc : b ≠ c := fun h => by subst h; omega
  rw [card_filter_five_eq_countAdj5 v a b c ha6 ha7 hb6 hb7 hc6 hc7 hne_ab hne_ac hne_bc] at hge2
  omega

theorem G389_no_twoDom_of_card_le_five (D : Finset (Fin 11)) (hle : D.card ≤ 5) :
    ¬ IsKDominating G389 2 D := by
  intro hD
  obtain ⟨D', hsub, hcard⟩ :=
    Finset.exists_superset_card_eq (s := D) (n := 5) hle (by decide : 5 ≤ Fintype.card (Fin 11))
  exact G389_no_twoDom_of_card_five D' hcard (isKDominating_mono hsub hD)

theorem G389_kDominationNumber_eq_six : kDominationNumber G389 2 = 6 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨({1, 3, 4, 6, 7, 9} : Finset (Fin 11)), G389_kDom2_witness_6, by decide⟩
  · apply le_csInf
    · exact ⟨6, ({1, 3, 4, 6, 7, 9} : Finset (Fin 11)), G389_kDom2_witness_6, by decide⟩
    · rintro n ⟨D, hD, rfl⟩
      by_contra hlt
      exact G389_no_twoDom_of_card_le_five D (by omega) hD

/-! ## Tier 1 Main Disproof Theorem -/

/--
**Tier 1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture389a.variants.floor`:**
On our 11-vertex, 23-edge connected graph `G389`, `LHS = 6` while `RHS = 2 * (1 + 2) - 1 = 5`.
-/
theorem not_conjecture389a_floor :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
      (kDominationNumber G 2 : ℤ) ≤ degreeSequenceMultiplicity G *
        (sortedDegree G (max 1 (Fintype.card α / 4)) + A2.card) - 1 := by
  intro hconj
  have h := hconj (Fin 11) G389 G389_connected (by decide : 2 < Fintype.card (Fin 11))
  dsimp only at h
  rw [G389_kDominationNumber_eq_six, G389_multiplicity_eq, G389_quartile_floor_eq,
    G389_A2_card_eq] at h
  omega

#print axioms G389_connected
#print axioms G389_kDominationNumber_eq_six
#print axioms not_conjecture389a_floor

end Discoveries2026.GraphConjecture389aFloorDisproof
