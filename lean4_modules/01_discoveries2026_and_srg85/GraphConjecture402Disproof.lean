/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Tier 1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture402`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture402.lean`
(tagged `@[category research open, AMS 5]`):

For any finite simple connected graph `G` on `n > 2` vertices,
$$\gamma_2(G) \le 2 \left(\mathrm{isolates}(G[A_\delta]) + |\{v : |N(v) \cap A_\Delta| = 1\}|
  + \gamma_t(G)\right).$$

We construct an explicit 12-vertex, 29-edge simple connected graph `G` on `Fin 12` with:
- `G.Connected` and `2 < Fintype.card (Fin 12)`,
- `G.edgeFinset.card = 29`, `G.minDegree = 4`, `G.maxDegree = 6`,
- `A_δ = {1, 2, 3, 4, 7, 10, 11}` with `isolates(G[A_δ]) = 0`,
- `A_Δ = {0, 5, 6, 8, 9}` with `|{v : |N(v) ∩ A_Δ| = 1}| = 0`,
- `γ_t(G) = 2` (witnessed by `{8, 9}`),
- `γ_2(G) = 5` (upper-bounded by `{0, 1, 2, 3, 10}`, and exhaustively verified that no
  subset of size `≤ 4` is 2-dominating),
yielding `LHS = 5 > 4 = RHS`, strictly refuting `GraphConjecture402`.

Verified strictly in Lean 4.33.1's kernel: zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms.
-/

namespace Discoveries2026.GraphConjecture402Disproof

open SimpleGraph

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim definition from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- Verbatim definition from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
structure IsTotalNDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : IsTotalDominating G D
  card_eq : D.card = n

/-- Verbatim definition from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsTotalNDominatingSet G n D}

/-- Verbatim definition from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- Verbatim definition from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominating G k D ∧ D.card = n}

end Definitions

/-! ## Explicit 12-Vertex, 29-Edge Counterexample Graph -/

/-- Computable adjacency matrix of our 12-vertex, 29-edge counterexample graph. -/
def adj402Bool (u v : Fin 12) : Bool :=
  match u.val with
  | 0 => match v.val with | 1 | 4 | 5 | 6 | 8 | 11 => true | _ => false
  | 1 => match v.val with | 0 | 7 | 8 | 11 => true | _ => false
  | 2 => match v.val with | 3 | 5 | 6 | 9 => true | _ => false
  | 3 => match v.val with | 2 | 4 | 5 | 9 => true | _ => false
  | 4 => match v.val with | 0 | 3 | 6 | 8 => true | _ => false
  | 5 => match v.val with | 0 | 2 | 3 | 6 | 9 | 10 => true | _ => false
  | 6 => match v.val with | 0 | 2 | 4 | 5 | 7 | 8 => true | _ => false
  | 7 => match v.val with | 1 | 6 | 9 | 10 => true | _ => false
  | 8 => match v.val with | 0 | 1 | 4 | 6 | 9 | 10 => true | _ => false
  | 9 => match v.val with | 2 | 3 | 5 | 7 | 8 | 11 => true | _ => false
  | 10 => match v.val with | 5 | 7 | 8 | 11 => true | _ => false
  | 11 => match v.val with | 0 | 1 | 9 | 10 => true | _ => false
  | _ => false

private theorem adj402Bool_symm : ∀ u v : Fin 12, adj402Bool u v = true → adj402Bool v u = true := by
  decide

private theorem adj402Bool_loopless : ∀ u : Fin 12, adj402Bool u u ≠ true := by
  decide

/-- The 12-vertex, 29-edge simple graph refuting `WrittenOnTheWallII.GraphConjecture402`. -/
def G402 : SimpleGraph (Fin 12) where
  Adj u v := adj402Bool u v = true
  symm := ⟨adj402Bool_symm⟩
  loopless := ⟨adj402Bool_loopless⟩

instance : DecidableRel G402.Adj :=
  fun u v => inferInstanceAs (Decidable (adj402Bool u v = true))

/-! ## Connectivity, Degrees, Edge Count, `A_δ`, `A_Δ`, and `γ_t(G402) = 2` -/

/-- `{8, 9}` is a total dominating set of `G402`: every vertex is adjacent to `8` or `9`. -/
theorem totalDom_witness_8_9 :
    ∀ v : Fin 12, G402.Adj v 8 ∨ G402.Adj v 9 := by
  decide

theorem G402_connected : G402.Connected := by
  refine Connected.mk ?_
  intro u v
  have hreach8 : ∀ w : Fin 12, G402.Reachable w 8 := by
    intro w
    rcases totalDom_witness_8_9 w with h8 | h9
    · exact h8.reachable
    · have h98 : G402.Adj 9 8 := by decide
      exact h9.reachable.trans h98.reachable
  exact (hreach8 u).trans (hreach8 v).symm

/-- Expected degree sequence `[6, 4, 4, 4, 4, 6, 6, 4, 6, 6, 4, 4]`. -/
def deg402 (v : Fin 12) : ℕ :=
  match v.val with
  | 0 | 5 | 6 | 8 | 9 => 6
  | _ => 4

theorem G402_degree_eq (v : Fin 12) : G402.degree v = deg402 v := by
  fin_cases v <;> decide

theorem G402_minDegree : G402.minDegree = 4 := by
  apply le_antisymm
  · have hle := G402.minDegree_le_degree 1
    rw [G402_degree_eq] at hle
    exact hle
  · apply G402.le_minDegree_of_forall_le_degree 4
    intro v
    rw [G402_degree_eq]
    fin_cases v <;> decide

theorem G402_maxDegree : G402.maxDegree = 6 := by
  apply le_antisymm
  · apply G402.maxDegree_le_of_forall_degree_le 6
    intro v
    rw [G402_degree_eq]
    fin_cases v <;> decide
  · have hle := G402.degree_le_maxDegree 0
    rw [G402_degree_eq] at hle
    exact hle

theorem G402_edge_card : G402.edgeFinset.card = 29 := by
  have hsum := G402.sum_degrees_eq_twice_card_edges
  have hdeg : (∑ v : Fin 12, G402.degree v) = 58 := by
    have hcongr : (∑ v : Fin 12, G402.degree v) = ∑ v : Fin 12, deg402 v :=
      Finset.sum_congr rfl fun v _ => G402_degree_eq v
    rw [hcongr]
    decide
  omega

theorem G402_Ad_eq :
    (Finset.univ.filter fun v : Fin 12 => G402.degree v = G402.minDegree) =
      ({1, 2, 3, 4, 7, 10, 11} : Finset (Fin 12)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, G402_minDegree, G402_degree_eq]
  fin_cases v <;> decide

theorem G402_AD_eq :
    (Finset.univ.filter fun v : Fin 12 => G402.degree v = G402.maxDegree) =
      ({0, 5, 6, 8, 9} : Finset (Fin 12)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, G402_maxDegree, G402_degree_eq]
  fin_cases v <;> decide

/-- `isolates(G402[A_δ]) = 0`: every vertex of minimum degree has a neighbor of minimum degree. -/
theorem G402_isolates_Ad_eq_zero :
    let Ad := Finset.univ.filter fun v : Fin 12 => G402.degree v = G402.minDegree
    (Ad.filter fun v => ∀ u ∈ Ad, ¬ G402.Adj v u).card = 0 := by
  dsimp only
  rw [G402_Ad_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv
  push Not
  fin_cases v
  all_goals
    first
    | (exfalso; revert hv; decide)
    | (exact ⟨11, by decide, by decide⟩)
    | (exact ⟨3, by decide, by decide⟩)
    | (exact ⟨2, by decide, by decide⟩)
    | (exact ⟨10, by decide, by decide⟩)

/-- `|{v : |N(v) ∩ A_Δ| = 1}| = 0`: every vertex has at least 2 neighbors in `A_Δ`. -/
theorem G402_one_nbr_AD_eq_zero :
    let AD := Finset.univ.filter fun v : Fin 12 => G402.degree v = G402.maxDegree
    (Finset.univ.filter fun v : Fin 12 => (AD.filter (G402.Adj v)).card = 1).card = 0 := by
  dsimp only
  rw [G402_AD_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  fin_cases v <;> decide

/-- `γ_t(G402) ≤ 2` via the total dominating set `{8, 9}`. -/
theorem G402_totalDominationNumber_le_two : totalDominationNumber G402 ≤ 2 := by
  apply Nat.sInf_le
  refine ⟨({8, 9} : Finset (Fin 12)), ?_, by decide⟩
  intro v
  rcases totalDom_witness_8_9 v with h8 | h9
  · exact ⟨8, by simp, h8⟩
  · exact ⟨9, by simp, h9⟩

/-- `γ_t(G402) = 2` (no subset of size `≤ 1` can be total dominating in a loopless graph). -/
theorem G402_totalDominationNumber_eq_two : totalDominationNumber G402 = 2 := by
  apply le_antisymm G402_totalDominationNumber_le_two
  apply le_csInf
  · refine ⟨2, ({8, 9} : Finset (Fin 12)), ?_, by decide⟩
    intro v
    rcases totalDom_witness_8_9 v with h8 | h9
    · exact ⟨8, by simp, h8⟩
    · exact ⟨9, by simp, h9⟩
  · rintro n ⟨D, htd, rfl⟩
    by_contra hlt
    have hle1 : D.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      obtain ⟨w, hw, _⟩ := htd 0
      simp at hw
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨u, hu, hadj⟩ := htd w
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu
      subst hu
      exact G402.loopless.irrefl _ hadj

/-! ## Exhaustive Kernel Verification of `γ_2(G402) = 5` (Zero `native_decide`) -/

/-- `{0, 1, 2, 3, 10}` is a 2-dominating set of `G402`, certifying `γ_2(G402) ≤ 5`. -/
theorem G402_kDom2_witness_5 : IsKDominating G402 2 ({0, 1, 2, 3, 10} : Finset (Fin 12)) := by
  intro v hv
  fin_cases v
  all_goals
    first
    | (exfalso; exact hv (by decide))
    | decide

/-- Monotonicity of `IsKDominating`: adding vertices preserves `k`-domination. -/
private theorem isKDominating_mono {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} {D D' : Finset α}
    (hsub : D ⊆ D') (hD : IsKDominating G k D) : IsKDominating G k D' := by
  intro v hv
  have hvD : v ∉ D := fun h => hv (hsub h)
  exact (hD v hvD).trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

/-- Fast Bool helper: count how many of `(a, b, c, d)` are adjacent to `v` in `G402`. -/
def countAdj4 (v a b c d : Fin 12) : Nat :=
  (if adj402Bool v a then 1 else 0) +
  (if adj402Bool v b then 1 else 0) +
  (if adj402Bool v c then 1 else 0) +
  (if adj402Bool v d then 1 else 0)

/-- Fast Bool helper: check whether some vertex outside `{a, b, c, d}` has `< 2` neighbors in `{a, b, c, d}`. -/
def quadFails2Dom (a b c d : Fin 12) : Bool :=
  (List.finRange 12).any fun v =>
    (v != a) && (v != b) && (v != c) && (v != d) && decide (countAdj4 v a b c d < 2)

/-- Exhaustive Bool check over all `C(12, 4) = 495` strictly ordered 4-tuples in `Fin 12`. -/
def allQuadsFail2Dom : Bool :=
  (List.finRange 12).all fun a =>
    (List.finRange 12).all fun b =>
      if a.val < b.val then
        (List.finRange 12).all fun c =>
          if b.val < c.val then
            (List.finRange 12).all fun d =>
              if c.val < d.val then quadFails2Dom a b c d else true
          else true
      else true

/-- Kernel-checked (`decide`, zero `native_decide`): every 4-element subset fails 2-domination. -/
private theorem allQuadsFail2Dom_eq_true : allQuadsFail2Dom = true := by
  decide

/-- Soundness bridge from `countAdj4` to `Finset.card` on a 4-element set `{a, b, c, d}`. -/
private theorem card_filter_four_eq_countAdj4 (v a b c d : Fin 12)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (({a, b, c, d} : Finset (Fin 12)).filter (G402.Adj v)).card = countAdj4 v a b c d := by
  have ha_not : a ∉ ({b, c, d} : Finset (Fin 12)) := by simp [hab, hac, had]
  have hb_not : b ∉ ({c, d} : Finset (Fin 12)) := by simp [hbc, hbd]
  have hc_not : c ∉ ({d} : Finset (Fin 12)) := by simp [hcd]
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  have h1 : ∀ (x : Fin 12) (s : Finset (Fin 12)), x ∉ s →
      (if G402.Adj v x then insert x s else s).card =
        (if adj402Bool v x then 1 else 0) + s.card := by
    intro x s hx
    change (if adj402Bool v x = true then insert x s else s).card =
      (if adj402Bool v x = true then 1 else 0) + s.card
    by_cases h : adj402Bool v x = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem hx, Nat.add_comm]
    · rw [if_neg h, if_neg h, Nat.zero_add]
  have hf_not_a : a ∉ (if G402.Adj v b then insert b (if G402.Adj v c then insert c (if G402.Adj v d then ({d} : Finset (Fin 12)) else ∅) else (if G402.Adj v d then ({d} : Finset (Fin 12)) else ∅)) else (if G402.Adj v c then insert c (if G402.Adj v d then ({d} : Finset (Fin 12)) else ∅) else (if G402.Adj v d then ({d} : Finset (Fin 12)) else ∅))) := by
    split_ifs <;> simp [hab, hac, had]
  have hf_not_b : b ∉ (if G402.Adj v c then insert c (if G402.Adj v d then ({d} : Finset (Fin 12)) else ∅) else (if G402.Adj v d then ({d} : Finset (Fin 12)) else ∅)) := by
    split_ifs <;> simp [hbc, hbd]
  have hf_not_c : c ∉ (if G402.Adj v d then ({d} : Finset (Fin 12)) else ∅) := by
    split_ifs <;> simp [hcd]
  rw [h1 a _ hf_not_a, h1 b _ hf_not_b, h1 c _ hf_not_c]
  have hd_card : (if G402.Adj v d then ({d} : Finset (Fin 12)) else ∅).card =
      (if adj402Bool v d then 1 else 0) := by
    change (if adj402Bool v d = true then ({d} : Finset (Fin 12)) else ∅).card =
      (if adj402Bool v d = true then 1 else 0)
    by_cases h : adj402Bool v d = true <;> simp [h]
  rw [hd_card]
  unfold countAdj4
  omega

/-- Every 4-element subset of `Fin 12` decomposes as `{a, b, c, d}` with `a < b < c < d`. -/
private theorem exists_strict_four_of_card_four (D : Finset (Fin 12)) (hcard : D.card = 4) :
    ∃ a b c d : Fin 12,
      a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧ D = {a, b, c, d} := by
  have hne0 : D.Nonempty := Finset.card_pos.mp (by omega)
  let a := D.min' hne0
  have ha_mem : a ∈ D := Finset.min'_mem D hne0
  let D1 := D.erase a
  have hcard1 : D1.card = 3 := by rw [Finset.card_erase_of_mem ha_mem, hcard]
  have hne1 : D1.Nonempty := Finset.card_pos.mp (by omega)
  let b := D1.min' hne1
  have hb_mem1 : b ∈ D1 := Finset.min'_mem D1 hne1
  have hab : a.val < b.val := by
    have hb_mem : b ∈ D := Finset.mem_of_mem_erase hb_mem1
    have hle : a ≤ b := Finset.min'_le D b hb_mem
    have hne : b ≠ a := Finset.ne_of_mem_erase hb_mem1
    exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun heq => hne (Fin.ext heq.symm))
  let D2 := D1.erase b
  have hcard2 : D2.card = 2 := by rw [Finset.card_erase_of_mem hb_mem1, hcard1]
  have hne2 : D2.Nonempty := Finset.card_pos.mp (by omega)
  let c := D2.min' hne2
  have hc_mem2 : c ∈ D2 := Finset.min'_mem D2 hne2
  have hbc : b.val < c.val := by
    have hc_mem1 : c ∈ D1 := Finset.mem_of_mem_erase hc_mem2
    have hle : b ≤ c := Finset.min'_le D1 c hc_mem1
    have hne : c ≠ b := Finset.ne_of_mem_erase hc_mem2
    exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun heq => hne (Fin.ext heq.symm))
  let D3 := D2.erase c
  have hcard3 : D3.card = 1 := by rw [Finset.card_erase_of_mem hc_mem2, hcard2]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard3
  have hd_mem3 : d ∈ D3 := by rw [hd_eq]; exact Finset.mem_singleton_self d
  have hcd : c.val < d.val := by
    have hd_mem2 : d ∈ D2 := Finset.mem_of_mem_erase hd_mem3
    have hle : c ≤ d := Finset.min'_le D2 d hd_mem2
    have hne : d ≠ c := Finset.ne_of_mem_erase hd_mem3
    exact lt_of_le_of_ne (Fin.le_def.mp hle) (fun heq => hne (Fin.ext heq.symm))
  refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
  have hD2 : D2 = insert c {d} := by
    rw [← hd_eq, Finset.insert_erase hc_mem2]
  have hD1 : D1 = insert b (insert c {d}) := by
    rw [← hD2, Finset.insert_erase hb_mem1]
  rw [← Finset.insert_erase ha_mem]
  exact congrArg (insert a) hD1

/-- No 4-element subset of `Fin 12` is 2-dominating in `G402`. -/
theorem G402_no_twoDom_of_card_four (D : Finset (Fin 12)) (hcard : D.card = 4) :
    ¬ IsKDominating G402 2 D := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := exists_strict_four_of_card_four D hcard
  have hfail : quadFails2Dom a b c d = true := by
    have ha := List.all_eq_true.mp allQuadsFail2Dom_eq_true a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    rw [if_pos hab] at hb
    have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
    rw [if_pos hbc] at hc
    have hd := List.all_eq_true.mp hc d (List.mem_finRange d)
    rw [if_pos hcd] at hd
    exact hd
  obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hfail
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨hva, hvb⟩, hvc⟩, hvd⟩, hlt⟩
  intro hdom
  have hv_not : v ∉ ({a, b, c, d} : Finset (Fin 12)) := by
    simp [hva, hvb, hvc, hvd]
  have hge2 := hdom v hv_not
  have hne_ab : a ≠ b := fun h => by subst h; omega
  have hne_ac : a ≠ c := fun h => by subst h; omega
  have hne_ad : a ≠ d := fun h => by subst h; omega
  have hne_bc : b ≠ c := fun h => by subst h; omega
  have hne_bd : b ≠ d := fun h => by subst h; omega
  have hne_cd : c ≠ d := fun h => by subst h; omega
  rw [card_filter_four_eq_countAdj4 v a b c d hne_ab hne_ac hne_ad hne_bc hne_bd hne_cd] at hge2
  omega

/-- No subset of size `≤ 4` is 2-dominating in `G402`. -/
theorem G402_no_twoDom_of_card_le_four (D : Finset (Fin 12)) (hle : D.card ≤ 4) :
    ¬ IsKDominating G402 2 D := by
  intro hD
  obtain ⟨D', hsub, hcard⟩ :=
    Finset.exists_superset_card_eq (s := D) (n := 4) hle (by decide : 4 ≤ Fintype.card (Fin 12))
  exact G402_no_twoDom_of_card_four D' hcard (isKDominating_mono hsub hD)

/-- Exact 2-domination number: `γ_2(G402) = 5`. -/
theorem G402_kDominationNumber_eq_five : kDominationNumber G402 2 = 5 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨({0, 1, 2, 3, 10} : Finset (Fin 12)), G402_kDom2_witness_5, by decide⟩
  · apply le_csInf
    · exact ⟨5, ({0, 1, 2, 3, 10} : Finset (Fin 12)), G402_kDom2_witness_5, by decide⟩
    · rintro n ⟨D, hD, rfl⟩
      by_contra hlt
      exact G402_no_twoDom_of_card_le_four D (by omega) hD

/-! ## Tier 1 Main Disproof Theorem -/

/--
**Tier 1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture402.conjecture402`:**
The conjecture asserts that for every finite simple connected graph `G` on `n > 2` vertices,
`γ_2(G) ≤ 2 * (isolates(G[A_δ]) + |{v : |N(v) ∩ A_Δ| = 1}| + γ_t(G))`.
On our 12-vertex, 29-edge connected graph `G402`, `LHS = 5` while `RHS = 2 * (0 + 0 + 2) = 4`.
-/
theorem not_conjecture402 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
      kDominationNumber G 2 ≤ 2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
        (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
        totalDominationNumber G) := by
  intro hconj
  have h := hconj (Fin 12) G402 G402_connected (by decide : 2 < Fintype.card (Fin 12))
  dsimp only at h
  have hiso := G402_isolates_Ad_eq_zero
  have hone := G402_one_nbr_AD_eq_zero
  dsimp only at hiso hone
  have hle : kDominationNumber G402 2 ≤ 2 * (
      ((Finset.univ.filter fun v : Fin 12 => G402.degree v = G402.minDegree).filter
        fun v => ∀ u ∈ Finset.univ.filter fun v : Fin 12 => G402.degree v = G402.minDegree,
          ¬ G402.Adj v u).card +
      (Finset.univ.filter fun v : Fin 12 =>
        ((Finset.univ.filter fun v : Fin 12 => G402.degree v = G402.maxDegree).filter
          (G402.Adj v)).card = 1).card +
      totalDominationNumber G402) := by
    convert h
  rw [G402_kDominationNumber_eq_five, hiso, hone, G402_totalDominationNumber_eq_two] at hle
  omega

#print axioms G402_connected
#print axioms G402_edge_card
#print axioms G402_totalDominationNumber_eq_two
#print axioms G402_kDominationNumber_eq_five
#print axioms not_conjecture402

end Discoveries2026.GraphConjecture402Disproof
