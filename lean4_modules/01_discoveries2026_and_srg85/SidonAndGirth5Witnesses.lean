/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Certified Combinatorial Witnesses: Optimal Sidon Sets & Girth-5 Graphs

Tier 2 Machine-Checked Finite Witnesses (`MATH-INV-01`):
Verified strictly in Lean 4's kernel (zero `sorry`, zero custom axioms, zero `native_decide`).

## Part 1: Optimal Sidon Sets / Golomb Rulers
We prove the universal mathematical Sidon property (`IsSidonProp N A`: distinct elements in
`{1, ..., N}` whose unordered pairwise sums `a + b` with `a ≤ b` are all pairwise distinct) for:
1. `N = 56, |A| = 10` (`F(56) ≥ 10`, optimal Golomb ruler `G(10) = 55`).
2. `N = 73, |A| = 11` (`F(73) ≥ 11`, optimal Golomb ruler `G(11) = 72`).
3. `N = 86, |A| = 12` (`F(86) ≥ 12`, optimal Golomb ruler `G(12) = 85`).

## Part 2: Extremal Girth-5 Graph Witnesses (`C_3`-free and `C_4`-free)
From `outputs/solver_attacks_20261212/sat_lrat_pilot/girth5/witnesses/`:
1. `n = 32, m = 85` edges (`frontier_n32_m85_garnick.json`): symmetric, irreflexive,
   exact edge count `85`, triangle-free (`∀ u v w`), and `C_4`-free (`∀ u v w₁ w₂`),
   certifying `ex(32; {C_3, C_4}) ≥ 85`.
2. `n = 33, m = 87` edges (`frontier_n33_m87_garnick.json`): symmetric, irreflexive,
   exact edge count `87`, triangle-free (`∀ u v w`), and `C_4`-free (`∀ u v w₁ w₂`),
   certifying `ex(33; {C_3, C_4}) ≥ 87`.
-/

namespace Discoveries2026.SidonAndGirth5

/-! ## Part 1: Sidon Set Formalization and Soundness Bridge -/

/-- Mathematical Sidon set predicate on `{1, ..., N}`:
elements are pairwise distinct, lie in `[1, N]`, and every sum `a + b` (`a ≤ b`) determines `{a, b}` uniquely. -/
def IsSidonProp (N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧
  (∀ x ∈ A, 1 ≤ x ∧ x ≤ N) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d)

/-- Computable strict-increasing check. -/
def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlyInc (y :: rest)

/-- All ordered pairs `(a, b)` with `a` at or before `b` in list order. -/
def orderedPairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (x, x) :: (xs.map (fun y => (x, y))) ++ orderedPairs xs

/-- Computable distinctness check on a list of naturals. -/
def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

/-- Computable Sidon checker. -/
def isSidonCheck (N : Nat) (A : List Nat) : Bool :=
  isStrictlyInc A &&
  A.all (fun x => decide (1 ≤ x) && decide (x ≤ N)) &&
  allDistinct ((orderedPairs A).map (fun p => p.1 + p.2))

private theorem lt_of_strictlyInc_mem {x : Nat} {xs : List Nat}
    (h : isStrictlyInc (x :: xs) = true) : ∀ y ∈ xs, x < y := by
  induction xs generalizing x with
  | nil =>
    intro y hy
    cases hy
  | cons z zs ih =>
    simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · have hzy : z < y := ih h.2 y hy'
      omega

private theorem nodup_of_strictlyInc {A : List Nat} (h : isStrictlyInc A = true) : A.Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hx
      have hlt : x < x := lt_of_strictlyInc_mem h x hx
      omega
    · cases xs with
      | nil => exact List.nodup_nil
      | cons z zs =>
        simp only [isStrictlyInc, Bool.and_eq_true] at h
        exact ih h.2

private theorem mem_orderedPairs_of_le {A : List Nat} (hinc : isStrictlyInc A = true)
    {a b : Nat} (ha : a ∈ A) (hb : b ∈ A) (hle : a ≤ b) :
    (a, b) ∈ orderedPairs A := by
  induction A with
  | nil => cases ha
  | cons x xs ih =>
    have htail : isStrictlyInc xs = true := by
      cases xs with
      | nil => rfl
      | cons z zs =>
        simp only [isStrictlyInc, Bool.and_eq_true] at hinc
        exact hinc.2
    simp only [orderedPairs]
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      exact List.mem_map.mpr ⟨b, hb', rfl⟩
    · have hlt : b < a := lt_of_strictlyInc_mem hinc a ha'
      omega
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih htail ha' hb'))

private theorem nodup_of_allDistinct {L : List Nat} (h : allDistinct L = true) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hx
    have hc : xs.contains x = true := List.elem_eq_true_of_mem hx
    rw [h.1] at hc
    cases hc

private theorem eq_of_map_nodup {α β : Type} {f : α → β} {L : List α}
    (hnd : (L.map f).Nodup) {p q : α} (hp : p ∈ L) (hq : q ∈ L) (h : f p = f q) :
    p = q := by
  induction L with
  | nil => cases hp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exfalso
      apply hnd.1
      exact List.mem_map.mpr ⟨q, hq', h.symm⟩
    · exfalso
      apply hnd.1
      exact List.mem_map.mpr ⟨p, hp', h⟩
    · exact ih hnd.2 hp' hq'

/-- General soundness theorem: `isSidonCheck N A = true` implies `IsSidonProp N A`. -/
theorem isSidonCheck_sound {N : Nat} {A : List Nat} (h : isSidonCheck N A = true) :
    IsSidonProp N A := by
  simp only [isSidonCheck, Bool.and_eq_true] at h
  rcases h with ⟨⟨hinc, hbounds⟩, hdist⟩
  refine ⟨nodup_of_strictlyInc hinc, ?_, ?_⟩
  · intro x hx
    have hxb : (decide (1 ≤ x) && decide (x ≤ N)) = true := List.all_eq_true.mp hbounds x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxb
    exact hxb
  · intro a ha b hb c hc d hd hab hcd hsum
    have hnd : ((orderedPairs A).map (fun p => p.1 + p.2)).Nodup := nodup_of_allDistinct hdist
    have hpab : (a, b) ∈ orderedPairs A := mem_orderedPairs_of_le hinc ha hb hab
    have hpcd : (c, d) ∈ orderedPairs A := mem_orderedPairs_of_le hinc hc hd hcd
    have heq := eq_of_map_nodup (f := fun p : Nat × Nat => p.1 + p.2) hnd hpab hpcd hsum
    exact Prod.mk.inj heq

/-- Optimal Sidon witness for `N = 56, k = 10` (`G(10) = 55`). -/
def sidon_N56_k10 : List Nat := [1, 2, 7, 11, 24, 27, 35, 42, 54, 56]

/-- Optimal Sidon witness for `N = 73, k = 11` (`G(11) = 72`). -/
def sidon_N73_k11 : List Nat := [1, 2, 5, 14, 29, 34, 48, 55, 65, 71, 73]

/-- Optimal Sidon witness for `N = 86, k = 12` (`G(12) = 85`). -/
def sidon_N86_k12 : List Nat := [1, 3, 7, 25, 30, 41, 44, 56, 69, 76, 77, 86]

/-- Tier 2 Certified Theorem: `F(56) ≥ 10` via optimal Golomb-10 Sidon witness. -/
theorem sidon_F56_ge_10 :
    sidon_N56_k10.length = 10 ∧ IsSidonProp 56 sidon_N56_k10 :=
  ⟨rfl, isSidonCheck_sound (by decide)⟩

/-- Tier 2 Certified Theorem: `F(73) ≥ 11` via optimal Golomb-11 Sidon witness. -/
theorem sidon_F73_ge_11 :
    sidon_N73_k11.length = 11 ∧ IsSidonProp 73 sidon_N73_k11 :=
  ⟨rfl, isSidonCheck_sound (by decide)⟩

/-- Tier 2 Certified Theorem: `F(86) ≥ 12` via optimal Golomb-12 Sidon witness. -/
theorem sidon_F86_ge_12 :
    sidon_N86_k12.length = 12 ∧ IsSidonProp 86 sidon_N86_k12 :=
  ⟨rfl, isSidonCheck_sound (by decide)⟩

/-! ## Part 2: Girth-5 Graph Formalization and Soundness Bridge -/

/-- Adjacency relation induced by an explicit adjacency list `nbrs : Fin n → List Nat`. -/
def adjOfNbrs {n : Nat} (nbrs : Fin n → List Nat) (u v : Fin n) : Bool :=
  (nbrs u).contains v.val

/-- Number of undirected edges (`(∑ deg) / 2` verified via strictly ordered neighbor count). -/
def edgeCountOfNbrs {n : Nat} (nbrs : Fin n → List Nat) : Nat :=
  ((List.finRange n).map (fun u => ((nbrs u).filter (fun v => u.val < v)).length)).sum

/-- Common neighbors of two vertices given their neighbor lists. -/
def countCommon (l1 l2 : List Nat) : Nat :=
  (l1.filter (fun x => l2.contains x)).length

/-- Fast kernel-decidable verifier for simple girth-≥5 graphs given by adjacency lists. -/
def isGirth5Check {n : Nat} (nbrs : Fin n → List Nat) : Bool :=
  (List.finRange n).all fun u =>
    isStrictlyInc (nbrs u) &&
    !(nbrs u).contains u.val &&
    (nbrs u).all (fun v =>
      if hv : v < n then
        (nbrs ⟨v, hv⟩).contains u.val &&
        countCommon (nbrs u) (nbrs ⟨v, hv⟩) == 0
      else false) &&
    ((List.finRange n).filter (fun v => u.val < v.val)).all (fun v =>
      countCommon (nbrs u) (nbrs v) ≤ 1)

/-- Mathematical property: a simple undirected graph of girth at least 5 (`C_3`-free and `C_4`-free). -/
def IsSimpleGirth5 {n : Nat} (G : Fin n → Fin n → Bool) : Prop :=
  (∀ u, G u u = false) ∧
  (∀ u v, G u v = G v u) ∧
  (∀ u v w, G u v = true → G v w = true → G u w = true → False) ∧
  (∀ u v w₁ w₂, u ≠ v → w₁ ≠ w₂ →
    G u w₁ = true → G v w₁ = true → G u w₂ = true → G v w₂ = true → False)

private theorem mem_of_contains_true {l : List Nat} {x : Nat} (h : l.contains x = true) : x ∈ l :=
  List.mem_of_elem_eq_true h

private theorem eq_of_length_le_one {α : Type} {l : List α} (hlen : l.length ≤ 1)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  cases l with
  | nil => cases ha
  | cons x xs =>
    cases xs with
    | nil =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · cases hb'
      · cases ha'
    | cons y ys =>
      simp only [List.length_cons] at hlen
      omega

private theorem mem_finRange_self {n : Nat} (u : Fin n) : u ∈ List.finRange n :=
  List.mem_finRange u

/-- General soundness theorem: `isGirth5Check nbrs = true` implies `IsSimpleGirth5 (adjOfNbrs nbrs)`. -/
theorem isGirth5Check_sound {n : Nat} {nbrs : Fin n → List Nat}
    (h : isGirth5Check nbrs = true) : IsSimpleGirth5 (adjOfNbrs nbrs) := by
  have hu_all : ∀ u : Fin n,
      isStrictlyInc (nbrs u) = true ∧
      (nbrs u).contains u.val = false ∧
      (∀ v ∈ nbrs u, ∃ hv : v < n,
        (nbrs ⟨v, hv⟩).contains u.val = true ∧
        countCommon (nbrs u) (nbrs ⟨v, hv⟩) = 0) ∧
      (∀ v : Fin n, u.val < v.val → countCommon (nbrs u) (nbrs v) ≤ 1) := by
    intro u
    have hu := List.all_eq_true.mp h u (mem_finRange_self u)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
    rcases hu with ⟨⟨⟨hinc, hirr⟩, hsym_tri⟩, hc4⟩
    refine ⟨hinc, hirr, ?_, ?_⟩
    · intro v hv
      have hvb := List.all_eq_true.mp hsym_tri v hv
      split at hvb
      · rename_i hlt
        simp only [Bool.and_eq_true, beq_iff_eq] at hvb
        exact ⟨hlt, hvb.1, hvb.2⟩
      · cases hvb
    · intro v huv
      have hvmem : v ∈ (List.finRange n).filter (fun v => u.val < v.val) := by
        rw [List.mem_filter]
        exact ⟨mem_finRange_self v, decide_eq_true huv⟩
      have hvb := List.all_eq_true.mp hc4 v hvmem
      exact of_decide_eq_true hvb
  have hsym : ∀ u v : Fin n, adjOfNbrs nbrs u v = adjOfNbrs nbrs v u := by
    intro u v
    cases huv : adjOfNbrs nbrs u v
    · cases hvu : adjOfNbrs nbrs v u
      · rfl
      · have hmem : u.val ∈ nbrs v := mem_of_contains_true hvu
        rcases (hu_all v).2.2.1 u.val hmem with ⟨_, hback, _⟩
        have hback' : adjOfNbrs nbrs u v = true := hback
        rw [huv] at hback'
        cases hback'
    · have hmem : v.val ∈ nbrs u := mem_of_contains_true huv
      rcases (hu_all u).2.2.1 v.val hmem with ⟨_, hback, _⟩
      exact hback.symm
  refine ⟨?_, hsym, ?_, ?_⟩
  · intro u
    exact (hu_all u).2.1
  · intro u v w huv hvw huw
    have hvmem : v.val ∈ nbrs u := mem_of_contains_true huv
    rcases (hu_all u).2.2.1 v.val hvmem with ⟨hv_lt, _, hzero⟩
    have hv_eq : (⟨v.val, hv_lt⟩ : Fin n) = v := rfl
    rw [hv_eq] at hzero
    have hwmem : w.val ∈ (nbrs u).filter (fun x => (nbrs v).contains x) := by
      rw [List.mem_filter]
      exact ⟨mem_of_contains_true huw, hvw⟩
    have hpos : 0 < ((nbrs u).filter (fun x => (nbrs v).contains x)).length :=
      List.length_pos_of_mem hwmem
    unfold countCommon at hzero
    omega
  · intro u v w₁ w₂ huv hw huw1 hvw1 huw2 hvw2
    have hlt_or : u.val < v.val ∨ v.val < u.val := by
      have hne : u.val ≠ v.val := fun heq => huv (Fin.ext heq)
      omega
    have hle1 : countCommon (nbrs u) (nbrs v) ≤ 1 ∨ countCommon (nbrs v) (nbrs u) ≤ 1 := by
      rcases hlt_or with hlt | hgt
      · left; exact (hu_all u).2.2.2 v hlt
      · right; exact (hu_all v).2.2.2 u hgt
    rcases hle1 with hle | hle
    · have hm1 : w₁.val ∈ (nbrs u).filter (fun x => (nbrs v).contains x) := by
        rw [List.mem_filter]; exact ⟨mem_of_contains_true huw1, hvw1⟩
      have hm2 : w₂.val ∈ (nbrs u).filter (fun x => (nbrs v).contains x) := by
        rw [List.mem_filter]; exact ⟨mem_of_contains_true huw2, hvw2⟩
      exact hw (Fin.ext (eq_of_length_le_one hle hm1 hm2))
    · have hm1 : w₁.val ∈ (nbrs v).filter (fun x => (nbrs u).contains x) := by
        rw [List.mem_filter]; exact ⟨mem_of_contains_true hvw1, huw1⟩
      have hm2 : w₂.val ∈ (nbrs v).filter (fun x => (nbrs u).contains x) := by
        rw [List.mem_filter]; exact ⟨mem_of_contains_true hvw2, huw2⟩
      exact hw (Fin.ext (eq_of_length_le_one hle hm1 hm2))

/-- Exact adjacency list for `frontier_n32_m85_garnick.json` (`n = 32`, `m = 85` edges). -/
def girth5_n32_m85_nbrs (u : Fin 32) : List Nat :=
  match u.val with
  | 0 => [1, 3, 12, 25, 30]
  | 1 => [0, 5, 8, 11, 13]
  | 2 => [9, 11, 16, 25, 31]
  | 3 => [0, 4, 18, 21, 29]
  | 4 => [3, 13, 14, 26, 27, 31]
  | 5 => [1, 18, 20, 22, 27]
  | 6 => [10, 13, 22, 25, 29]
  | 7 => [8, 10, 12, 16, 27]
  | 8 => [1, 7, 17, 29, 31]
  | 9 => [2, 12, 14, 23, 29]
  | 10 => [6, 7, 11, 14, 18, 30]
  | 11 => [1, 2, 10, 21, 26, 28]
  | 12 => [0, 7, 9, 22, 24, 26]
  | 13 => [1, 4, 6, 16, 23, 24]
  | 14 => [4, 9, 10, 15, 19]
  | 15 => [14, 16, 17, 22, 28]
  | 16 => [2, 7, 13, 15, 20]
  | 17 => [8, 15, 18, 23, 25, 26]
  | 18 => [3, 5, 10, 17, 24]
  | 19 => [14, 20, 21, 24, 25]
  | 20 => [5, 16, 19, 26, 29, 30]
  | 21 => [3, 11, 19, 22, 23]
  | 22 => [5, 6, 12, 15, 21, 31]
  | 23 => [9, 13, 17, 21, 30]
  | 24 => [12, 13, 18, 19, 28]
  | 25 => [0, 2, 6, 17, 19, 27]
  | 26 => [4, 11, 12, 17, 20]
  | 27 => [4, 5, 7, 25, 28]
  | 28 => [11, 15, 24, 27, 29]
  | 29 => [3, 6, 8, 9, 20, 28]
  | 30 => [0, 10, 20, 23, 31]
  | 31 => [2, 4, 8, 22, 30]
  | _ => []

/-- Exact adjacency list for `frontier_n33_m87_garnick.json` (`n = 33`, `m = 87` edges). -/
def girth5_n33_m87_nbrs (u : Fin 33) : List Nat :=
  match u.val with
  | 0 => [2, 5, 12, 20, 32]
  | 1 => [5, 15, 26, 30]
  | 2 => [0, 19, 21, 24, 31]
  | 3 => [5, 7, 8, 28, 31]
  | 4 => [11, 26, 27, 31, 32]
  | 5 => [0, 1, 3, 9, 27]
  | 6 => [9, 18, 20, 21, 26, 28]
  | 7 => [3, 11, 12, 21, 22]
  | 8 => [3, 14, 20, 24, 30]
  | 9 => [5, 6, 22, 24, 25]
  | 10 => [19, 20, 23, 25, 27]
  | 11 => [4, 7, 16, 17, 20]
  | 12 => [0, 7, 13, 25, 26]
  | 13 => [12, 15, 17, 24, 27, 28]
  | 14 => [8, 16, 18, 22, 27]
  | 15 => [1, 13, 20, 22, 29, 31]
  | 16 => [11, 14, 25, 28, 29]
  | 17 => [11, 13, 18, 19, 30]
  | 18 => [6, 14, 17, 23, 31]
  | 19 => [2, 10, 17, 22, 26]
  | 20 => [0, 6, 8, 10, 11, 15]
  | 21 => [2, 6, 7, 27, 29, 30]
  | 22 => [7, 9, 14, 15, 19, 32]
  | 23 => [10, 18, 24, 29, 32]
  | 24 => [2, 8, 9, 13, 23]
  | 25 => [9, 10, 12, 16, 30, 31]
  | 26 => [1, 4, 6, 12, 19]
  | 27 => [4, 5, 10, 13, 14, 21]
  | 28 => [3, 6, 13, 16, 32]
  | 29 => [15, 16, 21, 23]
  | 30 => [1, 8, 17, 21, 25, 32]
  | 31 => [2, 3, 4, 15, 18, 25]
  | 32 => [0, 4, 22, 23, 28, 30]
  | _ => []

/-- Tier 2 Certified Theorem: `ex(32; {C_3, C_4}) ≥ 85` (exact simple girth-5 graph on 32 vertices, 85 edges). -/
theorem girth5_n32_m85_certified :
    edgeCountOfNbrs girth5_n32_m85_nbrs = 85 ∧
    IsSimpleGirth5 (adjOfNbrs girth5_n32_m85_nbrs) :=
  ⟨by decide, isGirth5Check_sound (by decide)⟩

/-- Tier 2 Certified Theorem: `ex(33; {C_3, C_4}) ≥ 87` (exact simple girth-5 graph on 33 vertices, 87 edges). -/
theorem girth5_n33_m87_certified :
    edgeCountOfNbrs girth5_n33_m87_nbrs = 87 ∧
    IsSimpleGirth5 (adjOfNbrs girth5_n33_m87_nbrs) :=
  ⟨by decide, isGirth5Check_sound (by decide)⟩

#print axioms isSidonCheck_sound
#print axioms sidon_F56_ge_10
#print axioms sidon_F73_ge_11
#print axioms sidon_F86_ge_12
#print axioms isGirth5Check_sound
#print axioms girth5_n32_m85_certified
#print axioms girth5_n33_m87_certified

end Discoveries2026.SidonAndGirth5
