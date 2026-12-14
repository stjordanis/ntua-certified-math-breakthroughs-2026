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
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tier-1 Machine-Checked Disproof of `WrittenOnTheWallII.GraphConjecture327`

Verbatim statement from `FormalConjectures/WrittenOnTheWallII/GraphConjecture327.lean`
(untouched by our 101-module corpus):

For every finite simple connected graph `G`, if
$$3 \cdot \gamma(G) = i(G),$$
then `G` is well totally dominated (`IsWellTotallyDominated G`), where `γ(G)` is the domination
number, `i(G)` is the independent domination number, and a graph is well totally dominated iff
every minimal total dominating set has the same cardinality.

## 12-Vertex Counterexample (`G327` on `Fin 12`, zero subset enumeration)
Vertices: `0 = u`, `1 = v`, `2..6 = a₀..a₄`, `7..11 = b₀..b₄`.
Edges: `(0, 1)`, `(0, 2..6)`, `(1, 7..11)`, `(2, 10)`, `(3, 10)`, `(4, 7)`, `(5, 7)`, `(6, 10)`, `(6, 11)`.
- `G327.Connected`.
- `dominationNumber G327 = 2`: `{0, 1}` dominates `G327`, and no single vertex dominates `G327`.
- `indepDominationNumber G327 = 6`:
  - Upper bound: `{0, 7, 8, 9, 10, 11}` is an independent dominating set of size `6`.
  - Lower bound (pure structural case split on `0 ∈ D`, `1 ∈ D`, `7 ∈ D`, `10 ∈ D`, zero powerset
    enumeration): every independent dominating set `D` has cardinality `≥ 6`.
- Therefore `3 * dominationNumber G327 = 3 * 2 = 6 = indepDominationNumber G327`.
- `¬ IsWellTotallyDominated G327`: BOTH `{0, 1}` (size `2`) and `{1, 7, 10}` (size `3`) are
  minimal total dominating sets of `G327`, and `2 ≠ 3`.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms
`{propext, Classical.choice, Quot.sound}` only.
-/

set_option linter.style.longLine false

namespace Wave15.GraphConjecture327Disproof

open SimpleGraph Finset

/-! ## Section 1: Verbatim `FormalConjecturesForMathlib` Invariant Definitions -/

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
structure IsNDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isDominating : IsDominating G (D : Set α)
  card_eq : D.card = n

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNDominatingSet G n D}

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet (D : Set α)
  isDominating : IsDominating G (D : Set α)
  card_eq : D.card = n

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination`. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNIndepDominatingSet G n D}

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated`. -/
def IsTotalDominatingSet (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  ∀ v : α, ∃ w ∈ S, G.Adj v w

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated`. -/
def IsMinimalTotalDominatingSet (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  IsTotalDominatingSet G S ∧
  ∀ T : Finset α, T ⊂ S → ¬ IsTotalDominatingSet G T

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WellTotallyDominated`. -/
def IsWellTotallyDominated (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  ∀ S T : Finset α,
    IsMinimalTotalDominatingSet G S →
    IsMinimalTotalDominatingSet G T →
    S.card = T.card

end Definitions

/-! ## Section 2: Explicit 12-Vertex Counterexample Graph `G327` -/

/-- Adjacency matrix of `G327` on `Fin 12` (`0=u, 1=v, 2..6=a0..a4, 7..11=b0..b4`). -/
def adj327 (u v : Fin 12) : Bool :=
  match u.val with
  | 0  => match v.val with | 1 | 2 | 3 | 4 | 5 | 6 => true | _ => false
  | 1  => match v.val with | 0 | 7 | 8 | 9 | 10 | 11 => true | _ => false
  | 2  => match v.val with | 0 | 10 => true | _ => false
  | 3  => match v.val with | 0 | 10 => true | _ => false
  | 4  => match v.val with | 0 | 7 => true | _ => false
  | 5  => match v.val with | 0 | 7 => true | _ => false
  | 6  => match v.val with | 0 | 10 | 11 => true | _ => false
  | 7  => match v.val with | 1 | 4 | 5 => true | _ => false
  | 8  => match v.val with | 1 => true | _ => false
  | 9  => match v.val with | 1 => true | _ => false
  | 10 => match v.val with | 1 | 2 | 3 | 6 => true | _ => false
  | 11 => match v.val with | 1 | 6 => true | _ => false
  | _  => false

private theorem adj327_symm : ∀ u v : Fin 12, adj327 u v = true → adj327 v u = true := by
  decide

private theorem adj327_loopless : ∀ u : Fin 12, adj327 u u ≠ true := by
  decide

/-- The 12-vertex counterexample graph `G327`. -/
def G327 : SimpleGraph (Fin 12) where
  Adj u v := adj327 u v = true
  symm := ⟨adj327_symm⟩
  loopless := ⟨adj327_loopless⟩

instance : DecidableRel G327.Adj :=
  fun u v => inferInstanceAs (Decidable (adj327 u v = true))

theorem G327_connected : G327.Connected := by
  refine Connected.mk fun u v => ?_
  have hreach0 : ∀ w : Fin 12, G327.Reachable w 0 := by
    have h10 : G327.Reachable 1 0 := (by decide : G327.Adj 1 0).reachable
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact h10
    · exact (by decide : G327.Adj 2 0).reachable
    · exact (by decide : G327.Adj 3 0).reachable
    · exact (by decide : G327.Adj 4 0).reachable
    · exact (by decide : G327.Adj 5 0).reachable
    · exact (by decide : G327.Adj 6 0).reachable
    · exact (by decide : G327.Adj 7 1).reachable.trans h10
    · exact (by decide : G327.Adj 8 1).reachable.trans h10
    · exact (by decide : G327.Adj 9 1).reachable.trans h10
    · exact (by decide : G327.Adj 10 1).reachable.trans h10
    · exact (by decide : G327.Adj 11 1).reachable.trans h10
  exact (hreach0 u).trans (hreach0 v).symm

/-- Exact domination number `dominationNumber G327 = 2`. -/
theorem G327_dominationNumber_eq_two : dominationNumber G327 = 2 := by
  unfold dominationNumber
  apply le_antisymm
  · refine Nat.sInf_le ?_
    refine ⟨{0, 1}, ?_, by decide⟩
    intro v
    fin_cases v <;> decide
  · refine le_csInf ?_ ?_
    · refine ⟨2, {0, 1}, ?_, by decide⟩
      intro v
      fin_cases v <;> decide
    · rintro n ⟨D, hDdom, rfl⟩
      by_contra hlt
      have hle : D.card ≤ 1 := by omega
      rcases Finset.card_le_one_iff_subset_singleton.mp hle with ⟨x, hsub⟩
      have hmiss : ∀ a : Fin 12, ∃ y : Fin 12, y ≠ a ∧ ¬ G327.Adj y a := by
        intro a; fin_cases a <;> decide
      obtain ⟨y, hya, hny⟩ := hmiss x
      rcases hDdom y with hyD | ⟨w, hwD, hyw⟩
      · exact hya (Finset.mem_singleton.mp (hsub hyD))
      · have hwx : w = x := Finset.mem_singleton.mp (hsub hwD)
        exact hny (hwx ▸ hyw)

/-- Helper: if `D` is independent in `G327` and `u ∈ D` with `G327.Adj u v`, then `v ∉ D`. -/
private lemma not_mem_of_indep_adj {D : Finset (Fin 12)} (hind : G327.IsIndepSet (D : Set (Fin 12)))
    {u v : Fin 12} (hu : u ∈ D) (huv : G327.Adj u v) : v ∉ D := by
  intro hv
  exact hind (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (G327.ne_of_adj huv) huv

/-- Helper: if `D` dominates `v` and no neighbor of `v` lies in `D`, then `v ∈ D`. -/
private lemma mem_of_dom_neighbors_not_mem {D : Finset (Fin 12)}
    (hdom : IsDominating G327 (D : Set (Fin 12))) {v : Fin 12}
    (hnb : ∀ w : Fin 12, G327.Adj v w → w ∉ D) : v ∈ D := by
  rcases hdom v with hv | ⟨w, hwD, hvw⟩
  · exact Finset.mem_coe.mp hv
  · exact absurd (Finset.mem_coe.mp hwD) (hnb w hvw)

/-- Structural lower bound: EVERY independent dominating set of `G327` has cardinality `≥ 6`. -/
theorem G327_indepDom_card_ge_six (D : Finset (Fin 12))
    (hind : G327.IsIndepSet (D : Set (Fin 12))) (hdom : IsDominating G327 (D : Set (Fin 12))) :
    6 ≤ D.card := by
  have hnb0 : ∀ w : Fin 12, G327.Adj 0 w → w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by decide
  have hnb2 : ∀ w : Fin 12, G327.Adj 2 w → w = 0 ∨ w = 10 := by decide
  have hnb3 : ∀ w : Fin 12, G327.Adj 3 w → w = 0 ∨ w = 10 := by decide
  have hnb4 : ∀ w : Fin 12, G327.Adj 4 w → w = 0 ∨ w = 7 := by decide
  have hnb5 : ∀ w : Fin 12, G327.Adj 5 w → w = 0 ∨ w = 7 := by decide
  have hnb6 : ∀ w : Fin 12, G327.Adj 6 w → w = 0 ∨ w = 10 ∨ w = 11 := by decide
  have hnb7 : ∀ w : Fin 12, G327.Adj 7 w → w = 1 ∨ w = 4 ∨ w = 5 := by decide
  have hnb8 : ∀ w : Fin 12, G327.Adj 8 w → w = 1 := by decide
  have hnb9 : ∀ w : Fin 12, G327.Adj 9 w → w = 1 := by decide
  have hnb10 : ∀ w : Fin 12, G327.Adj 10 w → w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 6 := by decide
  have hnb11 : ∀ w : Fin 12, G327.Adj 11 w → w = 1 ∨ w = 6 := by decide
  by_cases h0 : (0 : Fin 12) ∈ D
  · -- Case 1: `0 ∈ D` forces `1..6 ∉ D`, hence `{0, 7, 8, 9, 10, 11} ⊆ D`
    have h1 : (1 : Fin 12) ∉ D := not_mem_of_indep_adj hind h0 (by decide)
    have h2 : (2 : Fin 12) ∉ D := not_mem_of_indep_adj hind h0 (by decide)
    have h3 : (3 : Fin 12) ∉ D := not_mem_of_indep_adj hind h0 (by decide)
    have h4 : (4 : Fin 12) ∉ D := not_mem_of_indep_adj hind h0 (by decide)
    have h5 : (5 : Fin 12) ∉ D := not_mem_of_indep_adj hind h0 (by decide)
    have h6 : (6 : Fin 12) ∉ D := not_mem_of_indep_adj hind h0 (by decide)
    have h7 : (7 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
      rcases hnb7 w hw with rfl | rfl | rfl <;> assumption
    have h8 : (8 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
      rw [hnb8 w hw]; exact h1
    have h9 : (9 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
      rw [hnb9 w hw]; exact h1
    have h10 : (10 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
      rcases hnb10 w hw with rfl | rfl | rfl | rfl <;> assumption
    have h11 : (11 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
      rcases hnb11 w hw with rfl | rfl <;> assumption
    have hsub : ({0, 7, 8, 9, 10, 11} : Finset (Fin 12)) ⊆ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact (by decide : ({0, 7, 8, 9, 10, 11} : Finset (Fin 12)).card = 6) ▸ Finset.card_le_card hsub
  · by_cases h1 : (1 : Fin 12) ∈ D
    · -- Case 2: `1 ∈ D` forces `0, 7..11 ∉ D`, hence `{1, 2, 3, 4, 5, 6} ⊆ D`
      have h7 : (7 : Fin 12) ∉ D := not_mem_of_indep_adj hind h1 (by decide)
      have h10 : (10 : Fin 12) ∉ D := not_mem_of_indep_adj hind h1 (by decide)
      have h11 : (11 : Fin 12) ∉ D := not_mem_of_indep_adj hind h1 (by decide)
      have h2 : (2 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
        rcases hnb2 w hw with rfl | rfl <;> assumption
      have h3 : (3 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
        rcases hnb3 w hw with rfl | rfl <;> assumption
      have h4 : (4 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
        rcases hnb4 w hw with rfl | rfl <;> assumption
      have h5 : (5 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
        rcases hnb5 w hw with rfl | rfl <;> assumption
      have h6 : (6 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
        rcases hnb6 w hw with rfl | rfl | rfl <;> assumption
      have hsub : ({1, 2, 3, 4, 5, 6} : Finset (Fin 12)) ⊆ D := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact (by decide : ({1, 2, 3, 4, 5, 6} : Finset (Fin 12)).card = 6) ▸ Finset.card_le_card hsub
    · -- Case 3: `0 ∉ D` and `1 ∉ D` forces leaves `8, 9 ∈ D`
      have h8 : (8 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
        rw [hnb8 w hw]; exact h1
      have h9 : (9 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
        rw [hnb9 w hw]; exact h1
      by_cases h7 : (7 : Fin 12) ∈ D
      · -- Subcase 3a: `7 ∈ D` blocks `4, 5`; dominating `0` forces one of `{2, 3, 6}` in `D`,
        -- which blocks `10`, forcing `2, 3 ∈ D` and one of `{6, 11} ∈ D`!
        have h4 : (4 : Fin 12) ∉ D := not_mem_of_indep_adj hind h7 (by decide)
        have h5 : (5 : Fin 12) ∉ D := not_mem_of_indep_adj hind h7 (by decide)
        have h10 : (10 : Fin 12) ∉ D := by
          intro h10in
          have h2 : (2 : Fin 12) ∉ D := not_mem_of_indep_adj hind h10in (by decide)
          have h3 : (3 : Fin 12) ∉ D := not_mem_of_indep_adj hind h10in (by decide)
          have h6 : (6 : Fin 12) ∉ D := not_mem_of_indep_adj hind h10in (by decide)
          have h0in : (0 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
            rcases hnb0 w hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          exact h0 h0in
        have h2 : (2 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
          rcases hnb2 w hw with rfl | rfl <;> assumption
        have h3 : (3 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
          rcases hnb3 w hw with rfl | rfl <;> assumption
        by_cases h6 : (6 : Fin 12) ∈ D
        · have hsub : ({2, 3, 6, 7, 8, 9} : Finset (Fin 12)) ⊆ D := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          exact (by decide : ({2, 3, 6, 7, 8, 9} : Finset (Fin 12)).card = 6) ▸ Finset.card_le_card hsub
        · have h11 : (11 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
            rcases hnb11 w hw with rfl | rfl <;> assumption
          have hsub : ({2, 3, 7, 8, 9, 11} : Finset (Fin 12)) ⊆ D := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          exact (by decide : ({2, 3, 7, 8, 9, 11} : Finset (Fin 12)).card = 6) ▸ Finset.card_le_card hsub
      · -- Subcase 3b: `7 ∉ D` forces `4, 5 ∈ D`
        have h4 : (4 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
          rcases hnb4 w hw with rfl | rfl <;> assumption
        have h5 : (5 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
          rcases hnb5 w hw with rfl | rfl <;> assumption
        by_cases h10 : (10 : Fin 12) ∈ D
        · have h6 : (6 : Fin 12) ∉ D := not_mem_of_indep_adj hind h10 (by decide)
          have h11 : (11 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
            rcases hnb11 w hw with rfl | rfl <;> assumption
          have hsub : ({4, 5, 8, 9, 10, 11} : Finset (Fin 12)) ⊆ D := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          exact (by decide : ({4, 5, 8, 9, 10, 11} : Finset (Fin 12)).card = 6) ▸ Finset.card_le_card hsub
        · have h2 : (2 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
            rcases hnb2 w hw with rfl | rfl <;> assumption
          have h3 : (3 : Fin 12) ∈ D := mem_of_dom_neighbors_not_mem hdom fun w hw => by
            rcases hnb3 w hw with rfl | rfl <;> assumption
          have hsub : ({2, 3, 4, 5, 8, 9} : Finset (Fin 12)) ⊆ D := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          exact (by decide : ({2, 3, 4, 5, 8, 9} : Finset (Fin 12)).card = 6) ▸ Finset.card_le_card hsub

/-- Exact independent domination number `indepDominationNumber G327 = 6`. -/
theorem G327_indepDominationNumber_eq_six : indepDominationNumber G327 = 6 := by
  unfold indepDominationNumber
  have hwit : IsNIndepDominatingSet G327 6 ({0, 7, 8, 9, 10, 11} : Finset (Fin 12)) := by
    refine ⟨?_, ?_, by decide⟩
    · intro u hu v hv huv
      have hdec : ∀ a ∈ ({0, 7, 8, 9, 10, 11} : Finset (Fin 12)),
          ∀ b ∈ ({0, 7, 8, 9, 10, 11} : Finset (Fin 12)), a ≠ b → ¬ G327.Adj a b := by decide
      exact hdec u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv
    · intro v
      fin_cases v <;> decide
  apply le_antisymm
  · exact Nat.sInf_le ⟨{0, 7, 8, 9, 10, 11}, hwit⟩
  · refine le_csInf ⟨6, {0, 7, 8, 9, 10, 11}, hwit⟩ ?_
    rintro n ⟨D, hind, hdom, rfl⟩
    exact G327_indepDom_card_ge_six D hind hdom

/-- `{0, 1}` is a minimal total dominating set of `G327` of size `2`. -/
theorem G327_mtds_two : IsMinimalTotalDominatingSet G327 ({0, 1} : Finset (Fin 12)) := by
  refine ⟨fun v => by fin_cases v <;> decide, ?_⟩
  intro T hTsub hTdom
  have hnot_both : ¬ ((0 : Fin 12) ∈ T ∧ (1 : Fin 12) ∈ T) := by
    rintro ⟨h0, h1⟩
    have hsup : ({0, 1} : Finset (Fin 12)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact hTsub.2 hsup
  by_cases h0 : (0 : Fin 12) ∈ T
  · have h1 : (1 : Fin 12) ∉ T := fun h1 => hnot_both ⟨h0, h1⟩
    obtain ⟨w, hwT, h0w⟩ := hTdom 0
    have hw01 := hTsub.1 hwT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw01
    rcases hw01 with rfl | rfl
    · exact absurd h0w (by decide)
    · exact h1 hwT
  · obtain ⟨w, hwT, h1w⟩ := hTdom 1
    have hw01 := hTsub.1 hwT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw01
    rcases hw01 with rfl | rfl
    · exact h0 hwT
    · exact absurd h1w (by decide)

/-- `{1, 7, 10}` is a minimal total dominating set of `G327` of size `3`. -/
theorem G327_mtds_three : IsMinimalTotalDominatingSet G327 ({1, 7, 10} : Finset (Fin 12)) := by
  refine ⟨fun v => by fin_cases v <;> decide, ?_⟩
  intro T hTsub hTdom
  have h1 : (1 : Fin 12) ∈ T := by
    obtain ⟨w, hwT, h8w⟩ := hTdom 8
    have hw := hTsub.1 hwT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hwT
    · exact absurd h8w (by decide)
    · exact absurd h8w (by decide)
  have h7 : (7 : Fin 12) ∈ T := by
    obtain ⟨w, hwT, h4w⟩ := hTdom 4
    have hw := hTsub.1 hwT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact absurd h4w (by decide)
    · exact hwT
    · exact absurd h4w (by decide)
  have h10 : (10 : Fin 12) ∈ T := by
    obtain ⟨w, hwT, h2w⟩ := hTdom 2
    have hw := hTsub.1 hwT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact absurd h2w (by decide)
    · exact absurd h2w (by decide)
    · exact hwT
  have hsup : ({1, 7, 10} : Finset (Fin 12)) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact hTsub.2 hsup

theorem G327_not_wellTotallyDominated : ¬ IsWellTotallyDominated G327 := by
  intro hwtd
  have hcard := hwtd {0, 1} {1, 7, 10} G327_mtds_two G327_mtds_three
  have h2 : ({0, 1} : Finset (Fin 12)).card = 2 := by decide
  have h3 : ({1, 7, 10} : Finset (Fin 12)).card = 3 := by decide
  omega

/-! ## Section 3: Verbatim Refutation of `WrittenOnTheWallII.GraphConjecture327` -/

/-- **Tier-1 Verbatim Disproof of `WrittenOnTheWallII.GraphConjecture327`**:
    There exists a finite connected simple graph (`G327` on `Fin 12`) satisfying
    `3 * dominationNumber G = indepDominationNumber G` (`3 * 2 = 6`) that is NOT well totally
    dominated (admitting minimal total dominating sets of sizes `2` and `3`). -/
theorem graphConjecture327_disproof :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (_hG : G.Connected) (_h : 3 * dominationNumber G = indepDominationNumber G),
      IsWellTotallyDominated G := by
  intro hconj
  have hcond : 3 * dominationNumber G327 = indepDominationNumber G327 := by
    rw [G327_dominationNumber_eq_two, G327_indepDominationNumber_eq_six]
  exact G327_not_wellTotallyDominated (hconj (Fin 12) G327 G327_connected hcond)

/-! ## Axiom Verification -/

#print axioms G327_connected
#print axioms G327_dominationNumber_eq_two
#print axioms G327_indepDom_card_ge_six
#print axioms G327_indepDominationNumber_eq_six
#print axioms G327_mtds_two
#print axioms G327_mtds_three
#print axioms G327_not_wellTotallyDominated
#print axioms graphConjecture327_disproof

end Wave15.GraphConjecture327Disproof
