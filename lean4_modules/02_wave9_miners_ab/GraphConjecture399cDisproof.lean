/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tier 1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture399c`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean`
(tagged `@[category research open, AMS 5]`):

For any finite simple connected graph `G` on `n > 2` vertices,
$$\gamma_2(G) \le \frac{2}{3} \mathrm{WP}(\overline{G}) + 2|M|,$$
where `γ_2(G)` is the 2-domination number, `WP` is the largest `k` with `k + d_k ≤ n` for the
nondecreasing degree sequence `d_1 ≤ ⋯ ≤ d_n`, and `M` is the set of vertices of minimum local
independence `α(G[N(v)])`.

We construct an explicit 11-vertex, 15-edge simple connected graph `G399` on `Fin 11` with:
- `G399.Connected` and `2 < Fintype.card (Fin 11)`,
- Degree sequence `[1, 2, 2, 2, 2, 2, 2, 4, 4, 4, 5]` yielding `WP = 7`,
- Local independence `indepNeighborsCard G399 2 = 1` (since vertex `2` has unique neighbor `8`),
  and `2 ≤ indepNeighborsCard G399 v` for every `v ≠ 2` (each has two non-adjacent neighbors),
  yielding `M = {2}` and `M.card = 1`,
- `γ_2(G399) = 7` (witnessed by `{2, 4, 5, 6, 8, 9, 10}`, and exhaustively verified in Lean's
  kernel over all `C(10, 5) = 252` subsets of size 6 containing the forced leaf `2` that no
  2-dominating set of size `≤ 6` exists),
yielding `LHS = 7 > 20 / 3 = (2 / 3) * 7 + 2 * 1 = RHS`, strictly refuting `GraphConjecture399c`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Discoveries2026.GraphConjecture399cDisproof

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

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Independence`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end Definitions

/-! ## Explicit 11-Vertex, 15-Edge Counterexample Graph -/

/-- Adjacency matrix of our 11-vertex, 15-edge counterexample graph.
Edges: [0,4],[0,8],[0,9],[0,10],[1,4],[1,8],[2,8],[3,4],[3,6],[4,5],[5,7],[5,8],[5,9],[6,8],[7,10]. -/
def adj399Bool (u v : Fin 11) : Bool :=
  match u.val with
  | 0 => match v.val with | 4 | 8 | 9 | 10 => true | _ => false
  | 1 => match v.val with | 4 | 8 => true | _ => false
  | 2 => match v.val with | 8 => true | _ => false
  | 3 => match v.val with | 4 | 6 => true | _ => false
  | 4 => match v.val with | 0 | 1 | 3 | 5 => true | _ => false
  | 5 => match v.val with | 4 | 7 | 8 | 9 => true | _ => false
  | 6 => match v.val with | 3 | 8 => true | _ => false
  | 7 => match v.val with | 5 | 10 => true | _ => false
  | 8 => match v.val with | 0 | 1 | 2 | 5 | 6 => true | _ => false
  | 9 => match v.val with | 0 | 5 => true | _ => false
  | 10 => match v.val with | 0 | 7 => true | _ => false
  | _ => false

private theorem adj399Bool_symm : ∀ u v : Fin 11, adj399Bool u v = true → adj399Bool v u = true := by
  decide

private theorem adj399Bool_loopless : ∀ u : Fin 11, adj399Bool u u ≠ true := by
  decide

def G399 : SimpleGraph (Fin 11) where
  Adj u v := adj399Bool u v = true
  symm := ⟨adj399Bool_symm⟩
  loopless := ⟨adj399Bool_loopless⟩

instance : DecidableRel G399.Adj :=
  fun u v => inferInstanceAs (Decidable (adj399Bool u v = true))

theorem G399_connected : G399.Connected := by
  refine Connected.mk fun u v => ?_
  have hreach8 : ∀ w : Fin 11, G399.Reachable w 8 := by
    intro w
    fin_cases w
    · exact (by decide : G399.Adj 0 8).reachable
    · exact (by decide : G399.Adj 1 8).reachable
    · exact (by decide : G399.Adj 2 8).reachable
    · exact (by decide : G399.Adj 3 6).reachable.trans (by decide : G399.Adj 6 8).reachable
    · exact (by decide : G399.Adj 4 0).reachable.trans (by decide : G399.Adj 0 8).reachable
    · exact (by decide : G399.Adj 5 8).reachable
    · exact (by decide : G399.Adj 6 8).reachable
    · exact (by decide : G399.Adj 7 5).reachable.trans (by decide : G399.Adj 5 8).reachable
    · exact Reachable.refl 8
    · exact (by decide : G399.Adj 9 0).reachable.trans (by decide : G399.Adj 0 8).reachable
    · exact (by decide : G399.Adj 10 0).reachable.trans (by decide : G399.Adj 0 8).reachable
  exact (hreach8 u).trans (hreach8 v).symm

/-- Exact vertex degrees: `[4, 2, 1, 2, 4, 4, 2, 2, 5, 2, 2]`. -/
def deg399 (v : Fin 11) : ℕ :=
  match v.val with
  | 0 | 4 | 5 => 4
  | 2 => 1
  | 8 => 5
  | _ => 2

theorem G399_degree_eq (v : Fin 11) : G399.degree v = deg399 v := by
  fin_cases v <;> decide

theorem G399_edge_card : G399.edgeFinset.card = 15 := by
  have hsum := G399.sum_degrees_eq_twice_card_edges
  have hdeg : (∑ v : Fin 11, G399.degree v) = 30 := by
    have hc : (∑ v : Fin 11, G399.degree v) = ∑ v : Fin 11, deg399 v :=
      Finset.sum_congr rfl fun v _ => G399_degree_eq v
    rw [hc]; decide
  omega

theorem G399_degreeSequence_eq :
    degreeSequence G399 = [1, 2, 2, 2, 2, 2, 2, 4, 4, 4, 5] := by
  have hsorted1 : (degreeSequence G399).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort _ (· ≤ ·)
  have hsorted2 : ([1, 2, 2, 2, 2, 2, 2, 4, 4, 4, 5] : List ℕ).Pairwise (· ≤ ·) := by decide
  have hperm : (degreeSequence G399).Perm [1, 2, 2, 2, 2, 2, 2, 4, 4, 4, 5] := by
    rw [← Multiset.coe_eq_coe, degreeSequence, Multiset.sort_eq]
    have hmap : (Finset.univ.val.map fun v : Fin 11 => G399.degree v) =
        (Finset.univ.val.map deg399) := by
      congr 1; funext v; exact G399_degree_eq v
    rw [hmap]
    change (↑(List.map deg399 (List.finRange 11)) : Multiset ℕ) = _
    rw [Multiset.coe_eq_coe]
    decide
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsorted1 hsorted2

theorem G399_WP_eq :
    ((Finset.range (Fintype.card (Fin 11) + 1)).filter fun k =>
      0 < k ∧ k + (degreeSequence G399).getD (k - 1) 0 ≤ Fintype.card (Fin 11)).sup id = 7 := by
  rw [G399_degreeSequence_eq]
  decide

/-! ## Local Independence: `indepNeighborsCard G399 2 = 1` and `≥ 2` for all `v ≠ 2` -/

private theorem indepNeighborsCard_le_degree (v : Fin 11) :
    indepNeighborsCard G399 v ≤ G399.degree v := by
  unfold indepNeighborsCard SimpleGraph.indepNum
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    simp [SimpleGraph.IsIndepSet]
  · rintro n ⟨s, hs⟩
    rw [← hs.card_eq]
    have hcard := s.card_le_univ
    have hft : Fintype.card (G399.neighborSet v) = G399.degree v :=
      G399.card_neighborSet_eq_degree v
    omega

private theorem two_le_indepNeighborsCard_of_pair (v a b : Fin 11)
    (hab : a ≠ b) (hva : G399.Adj v a) (hvb : G399.Adj v b) (hnab : ¬ G399.Adj a b) :
    2 ≤ indepNeighborsCard G399 v := by
  unfold indepNeighborsCard SimpleGraph.indepNum
  apply le_csSup
  · exact ⟨Fintype.card (G399.neighborSet v), fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  · let a' : G399.neighborSet v := ⟨a, hva⟩
    let b' : G399.neighborSet v := ⟨b, hvb⟩
    have hne' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
    refine ⟨({a', b'} : Finset (G399.neighborSet v)), ?_, Finset.card_pair hne'⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hnab
    · exact fun h => hnab h.symm
    · exact (hxy rfl).elim

theorem G399_indepNbr_2_eq_one : indepNeighborsCard G399 2 = 1 := by
  apply le_antisymm
  · have h := indepNeighborsCard_le_degree 2
    rw [G399_degree_eq] at h
    exact h
  · unfold indepNeighborsCard SimpleGraph.indepNum
    apply le_csSup
    · exact ⟨Fintype.card (G399.neighborSet 2), fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
    · let e : G399.neighborSet 2 := ⟨8, by decide⟩
      refine ⟨({e} : Finset (G399.neighborSet 2)), ?_, Finset.card_singleton e⟩
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact (hxy (hx.trans hy.symm)).elim

theorem G399_two_le_indepNbr_of_ne_two (v : Fin 11) (hv : v ≠ 2) :
    2 ≤ indepNeighborsCard G399 v := by
  fin_cases v
  · exact two_le_indepNeighborsCard_of_pair 0 4 8 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 1 4 8 (by decide) (by decide) (by decide) (by decide)
  · exact (hv rfl).elim
  · exact two_le_indepNeighborsCard_of_pair 3 4 6 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 4 0 1 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 5 4 7 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 6 3 8 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 7 5 10 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 8 0 1 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 9 0 5 (by decide) (by decide) (by decide) (by decide)
  · exact two_le_indepNeighborsCard_of_pair 10 0 7 (by decide) (by decide) (by decide) (by decide)

theorem G399_M_card_eq_one :
    (Finset.univ.filter fun v : Fin 11 => ∀ w, indepNeighborsCard G399 v ≤ indepNeighborsCard G399 w).card = 1 := by
  have hset : (Finset.univ.filter fun v : Fin 11 =>
      ∀ w, indepNeighborsCard G399 v ≤ indepNeighborsCard G399 w) = ({2} : Finset (Fin 11)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hmin
      by_contra hv
      have h1 := hmin 2
      have h2 := G399_two_le_indepNbr_of_ne_two v hv
      rw [G399_indepNbr_2_eq_one] at h1
      omega
    · rintro rfl w
      rw [G399_indepNbr_2_eq_one]
      by_cases hw : w = 2
      · rw [hw, G399_indepNbr_2_eq_one]
      · have := G399_two_le_indepNbr_of_ne_two w hw; omega
  rw [hset]; decide

/-! ## Exhaustive Kernel Verification of `γ_2(G399) = 7` (Zero `native_decide`) -/

theorem G399_kDom2_witness_7 : IsKDominating G399 2 ({2, 4, 5, 6, 8, 9, 10} : Finset (Fin 11)) := by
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

private theorem leaf2_mem_of_isKDominating {D : Finset (Fin 11)} (hD : IsKDominating G399 2 D) :
    (2 : Fin 11) ∈ D := by
  by_contra h2
  have hge := hD 2 h2
  have hle : (D.filter (G399.Adj 2)).card ≤ G399.degree 2 := by
    apply Finset.card_le_card
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_filter.mp hx).2
  rw [G399_degree_eq] at hle
  change _ ≤ 1 at hle
  omega

/-- Fast Bool helper: count neighbors of `v` inside `{2, a, b, c, d, e}`. -/
def countAdj6 (v a b c d e : Fin 11) : Nat :=
  (if adj399Bool v 2 then 1 else 0) +
  (if adj399Bool v a then 1 else 0) +
  (if adj399Bool v b then 1 else 0) +
  (if adj399Bool v c then 1 else 0) +
  (if adj399Bool v d then 1 else 0) +
  (if adj399Bool v e then 1 else 0)

def quintFails2Dom (a b c d e : Fin 11) : Bool :=
  (List.finRange 11).any fun v =>
    (v != 2) && (v != a) && (v != b) && (v != c) && (v != d) && (v != e) &&
      decide (countAdj6 v a b c d e < 2)

/-- Exhaustive kernel check over all `C(10, 5) = 252` ordered 5-tuples avoiding leaf `2`. -/
def allQuintsFail2Dom : Bool :=
  (List.finRange 11).all fun a =>
    if a != 2 then
      (List.finRange 11).all fun b =>
        if a.val < b.val && b != 2 then
          (List.finRange 11).all fun c =>
            if b.val < c.val && c != 2 then
              (List.finRange 11).all fun d =>
                if c.val < d.val && d != 2 then
                  (List.finRange 11).all fun e =>
                    if d.val < e.val && e != 2 then quintFails2Dom a b c d e else true
                else true
            else true
        else true
    else true

private theorem allQuintsFail2Dom_eq_true : allQuintsFail2Dom = true := by
  decide

private theorem card_filter_insert_eq (v x : Fin 11) (s : Finset (Fin 11)) (hx : x ∉ s) :
    ((insert x s).filter (G399.Adj v)).card =
      (if adj399Bool v x then 1 else 0) + (s.filter (G399.Adj v)).card := by
  rw [Finset.filter_insert]
  have hx' : x ∉ s.filter (G399.Adj v) := fun h => hx (Finset.mem_filter.mp h).1
  change (if adj399Bool v x = true then insert x (s.filter (G399.Adj v)) else s.filter (G399.Adj v)).card =
    (if adj399Bool v x = true then 1 else 0) + (s.filter (G399.Adj v)).card
  by_cases h : adj399Bool v x = true
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem hx', Nat.add_comm]
  · rw [if_neg h, if_neg h, Nat.zero_add]

private theorem card_filter_six_eq_countAdj6 (v a b c d e : Fin 11)
    (ha2 : a ≠ 2) (hb2 : b ≠ 2) (hc2 : c ≠ 2) (hd2 : d ≠ 2) (he2 : e ≠ 2)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    (({2, a, b, c, d, e} : Finset (Fin 11)).filter (G399.Adj v)).card = countAdj6 v a b c d e := by
  rw [card_filter_insert_eq v 2 {a, b, c, d, e} (by simp [ha2.symm, hb2.symm, hc2.symm, hd2.symm, he2.symm])]
  rw [card_filter_insert_eq v a {b, c, d, e} (by simp [hab, hac, had, hae])]
  rw [card_filter_insert_eq v b {c, d, e} (by simp [hbc, hbd, hbe])]
  rw [card_filter_insert_eq v c {d, e} (by simp [hcd, hce])]
  rw [card_filter_insert_eq v d {e} (by simp [hde])]
  have he_card : (({e} : Finset (Fin 11)).filter (G399.Adj v)).card =
      (if adj399Bool v e then 1 else 0) := by
    rw [Finset.filter_singleton]
    change (if adj399Bool v e = true then ({e} : Finset (Fin 11)) else ∅).card =
      (if adj399Bool v e = true then 1 else 0)
    by_cases h : adj399Bool v e = true <;> simp [h]
  rw [he_card]
  unfold countAdj6
  omega

private theorem exists_strict_five_of_card_five (S : Finset (Fin 11)) (hcard : S.card = 5) :
    ∃ a b c d e : Fin 11,
      a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧ d.val < e.val ∧ S = {a, b, c, d, e} := by
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne0; have ha : a ∈ S := Finset.min'_mem S hne0
  let S1 := S.erase a; have hc1 : S1.card = 4 := by rw [Finset.card_erase_of_mem ha, hcard]
  have hne1 : S1.Nonempty := Finset.card_pos.mp (by omega)
  let b := S1.min' hne1; have hb1 : b ∈ S1 := Finset.min'_mem S1 hne1
  have hab : a.val < b.val := lt_of_le_of_ne (Fin.le_def.mp (Finset.min'_le S b (Finset.mem_of_mem_erase hb1)))
    (fun h => Finset.ne_of_mem_erase hb1 (Fin.ext h.symm))
  let S2 := S1.erase b; have hc2 : S2.card = 3 := by rw [Finset.card_erase_of_mem hb1, hc1]
  have hne2 : S2.Nonempty := Finset.card_pos.mp (by omega)
  let c := S2.min' hne2; have hc_m : c ∈ S2 := Finset.min'_mem S2 hne2
  have hbc : b.val < c.val := lt_of_le_of_ne (Fin.le_def.mp (Finset.min'_le S1 c (Finset.mem_of_mem_erase hc_m)))
    (fun h => Finset.ne_of_mem_erase hc_m (Fin.ext h.symm))
  let S3 := S2.erase c; have hc3 : S3.card = 2 := by rw [Finset.card_erase_of_mem hc_m, hc2]
  have hne3 : S3.Nonempty := Finset.card_pos.mp (by omega)
  let d := S3.min' hne3; have hd_m : d ∈ S3 := Finset.min'_mem S3 hne3
  have hcd : c.val < d.val := lt_of_le_of_ne (Fin.le_def.mp (Finset.min'_le S2 d (Finset.mem_of_mem_erase hd_m)))
    (fun h => Finset.ne_of_mem_erase hd_m (Fin.ext h.symm))
  let S4 := S3.erase d; have hc4 : S4.card = 1 := by rw [Finset.card_erase_of_mem hd_m, hc3]
  obtain ⟨e, hS4⟩ := Finset.card_eq_one.mp hc4
  have he_m : e ∈ S4 := by rw [hS4]; exact Finset.mem_singleton_self e
  have hde : d.val < e.val := lt_of_le_of_ne (Fin.le_def.mp (Finset.min'_le S3 e (Finset.mem_of_mem_erase he_m)))
    (fun h => Finset.ne_of_mem_erase he_m (Fin.ext h.symm))
  refine ⟨a, b, c, d, e, hab, hbc, hcd, hde, ?_⟩
  have e3 : S3 = insert d {e} := by rw [← hS4, Finset.insert_erase hd_m]
  have e2 : S2 = insert c (insert d {e}) := by rw [← e3, Finset.insert_erase hc_m]
  have e1 : S1 = insert b (insert c (insert d {e})) := by rw [← e2, Finset.insert_erase hb1]
  rw [← Finset.insert_erase ha]
  exact congrArg (insert a) e1

theorem G399_no_twoDom_of_card_six (D : Finset (Fin 11)) (hcard : D.card = 6) :
    ¬ IsKDominating G399 2 D := by
  intro hD
  have h2 : (2 : Fin 11) ∈ D := leaf2_mem_of_isKDominating hD
  let S := D.erase 2
  have hScard : S.card = 5 := by rw [Finset.card_erase_of_mem h2, hcard]
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hSeq⟩ := exists_strict_five_of_card_five S hScard
  have ha2 : a ≠ 2 := Finset.ne_of_mem_erase (show a ∈ D.erase 2 by change a ∈ S; rw [hSeq]; simp)
  have hb2 : b ≠ 2 := Finset.ne_of_mem_erase (show b ∈ D.erase 2 by change b ∈ S; rw [hSeq]; simp)
  have hc2 : c ≠ 2 := Finset.ne_of_mem_erase (show c ∈ D.erase 2 by change c ∈ S; rw [hSeq]; simp)
  have hd2 : d ≠ 2 := Finset.ne_of_mem_erase (show d ∈ D.erase 2 by change d ∈ S; rw [hSeq]; simp)
  have he2 : e ≠ 2 := Finset.ne_of_mem_erase (show e ∈ D.erase 2 by change e ∈ S; rw [hSeq]; simp)
  have hDeq : D = ({2, a, b, c, d, e} : Finset (Fin 11)) := by
    rw [← Finset.insert_erase h2]
    exact congrArg (insert 2) hSeq
  have hfail : quintFails2Dom a b c d e = true := by
    have ha := List.all_eq_true.mp allQuintsFail2Dom_eq_true a (List.mem_finRange a)
    rw [if_pos (by simp [ha2])] at ha
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    rw [if_pos (by simp [hab, hb2])] at hb
    have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
    rw [if_pos (by simp [hbc, hc2])] at hc
    have hd := List.all_eq_true.mp hc d (List.mem_finRange d)
    rw [if_pos (by simp [hcd, hd2])] at hd
    have he := List.all_eq_true.mp hd e (List.mem_finRange e)
    rw [if_pos (by simp [hde, he2])] at he
    exact he
  obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hfail
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hv2, hva⟩, hvb⟩, hvc⟩, hvd⟩, hve⟩, hlt⟩
  rw [hDeq] at hD
  have hge2 := hD v (by simp [hv2, hva, hvb, hvc, hvd, hve])
  rw [card_filter_six_eq_countAdj6 v a b c d e ha2 hb2 hc2 hd2 he2
    (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega)
    (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega)
    (fun h => by subst h; omega) (fun h => by subst h; omega) (fun h => by subst h; omega)
    (fun h => by subst h; omega)] at hge2
  omega

theorem G399_no_twoDom_of_card_le_six (D : Finset (Fin 11)) (hle : D.card ≤ 6) :
    ¬ IsKDominating G399 2 D := by
  intro hD
  obtain ⟨D', hsub, hcard⟩ :=
    Finset.exists_superset_card_eq (s := D) (n := 6) hle (by decide : 6 ≤ Fintype.card (Fin 11))
  exact G399_no_twoDom_of_card_six D' hcard (isKDominating_mono hsub hD)

theorem G399_kDominationNumber_eq_seven : kDominationNumber G399 2 = 7 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨({2, 4, 5, 6, 8, 9, 10} : Finset (Fin 11)), G399_kDom2_witness_7, by decide⟩
  · apply le_csInf
    · exact ⟨7, ({2, 4, 5, 6, 8, 9, 10} : Finset (Fin 11)), G399_kDom2_witness_7, by decide⟩
    · rintro n ⟨D, hD, rfl⟩
      by_contra hlt
      exact G399_no_twoDom_of_card_le_six D (by omega) hD

/-! ## Tier 1 Main Disproof Theorem -/

/--
**Tier 1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture399c.conjecture399c`:**
On our 11-vertex, 15-edge connected graph `G399`, `LHS = 7` while `RHS = (2/3)*7 + 2*1 = 20/3`.
-/
theorem not_conjecture399c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let WP := ((Finset.range (Fintype.card α + 1)).filter fun k =>
        0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card α).sup id
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
      (kDominationNumber G 2 : ℝ) ≤ 2 / 3 * WP + 2 * M.card := by
  intro hconj
  have h := hconj (Fin 11) G399 G399_connected (by decide : 2 < Fintype.card (Fin 11))
  dsimp only at h
  have hM : ∀ (inst : DecidablePred (fun v : Fin 11 =>
      ∀ w, indepNeighborsCard G399 v ≤ indepNeighborsCard G399 w)),
      (@Finset.filter _ _ inst Finset.univ).card = 1 := by
    intro inst
    convert G399_M_card_eq_one
  rw [G399_kDominationNumber_eq_seven, G399_WP_eq, hM] at h
  norm_num at h

#print axioms G399_connected
#print axioms G399_kDominationNumber_eq_seven
#print axioms not_conjecture399c

end Discoveries2026.GraphConjecture399cDisproof
