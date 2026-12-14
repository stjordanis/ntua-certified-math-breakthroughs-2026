/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Certified Frontier Combinatorial Witnesses: Girth-5 (`N = 34, M = 90` and `N = 35, M = 95`) & Second OGR-11 Sidon Witness

Tier 2 Machine-Checked Finite Witnesses (`MATH-INV-01`):
Verified strictly in Lean 4.33.1's kernel (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms; `#print axioms` verified to use at most standard axioms).

## Part 1: Extremal Girth-5 Graph Frontier Witnesses (`C_3`-free and `C_4`-free)
From `outputs/quick_wins_20261212/workstation1_sat_frontier/witnesses/`:
1. `best_girth5_N34.txt` (`n = 34, m = 90` edges): symmetric, irreflexive, exact edge count `90`,
   triangle-free (`∀ u v w`), and `C_4`-free (`∀ u v w₁ w₂`), certifying `ex(34; {C_3, C_4}) ≥ 90`.
2. `best_girth5_N35_push.txt` (`n = 35, m = 95` edges): symmetric, irreflexive, exact edge count
   `95`, triangle-free (`∀ u v w`), and `C_4`-free (`∀ u v w₁ w₂`), certifying
   `ex(35; {C_3, C_4}) ≥ 95`.

## Part 2: Second Optimal Golomb Ruler OGR-11 / Sidon Witness (`N = 73, k = 11`)
Certifies `A = [1, 2, 10, 20, 25, 32, 53, 57, 59, 70, 73]` satisfies `IsSidonProp 73 A`
(`F(73) ≥ 11`, optimal Golomb ruler `G(11) = 72`) and is non-reflection-equivalent to the
Wave-6 witness `[1, 2, 5, 14, 29, 34, 48, 55, 65, 71, 73]`.
-/

namespace Discoveries2026.Girth5N34N35Witnesses

/-! ## Part 1: Girth-5 Graph Formalization and Soundness Bridge -/

/-- Computable strict-increasing check on a list of naturals. -/
def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlyInc (y :: rest)

/-- Adjacency relation induced by an explicit adjacency list `nbrs : Fin n → List Nat`. -/
def adjOfNbrs {n : Nat} (nbrs : Fin n → List Nat) (u v : Fin n) : Bool :=
  (nbrs u).contains v.val

/-- Number of undirected edges (`(∑ deg) / 2` verified via strictly ordered neighbor count). -/
def edgeCountOfNbrs {n : Nat} (nbrs : Fin n → List Nat) : Nat :=
  ((List.finRange n).map (fun u => ((nbrs u).filter (fun v => u.val < v)).length)).sum

/-- Number of common neighbors of two vertices given their neighbor lists. -/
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

/-- Exact adjacency list for `best_girth5_N34.txt` (`n = 34`, `m = 90` edges). -/
def girth5_n34_m90_nbrs (u : Fin 34) : List Nat :=
  match u.val with
  | 0 => [2, 17, 22, 27, 30]
  | 1 => [2, 20, 25, 29, 31]
  | 2 => [0, 1, 21, 26, 33]
  | 3 => [4, 17, 23, 28, 31, 33]
  | 4 => [3, 5, 18, 24, 29]
  | 5 => [4, 19, 25, 30, 32]
  | 6 => [7, 20, 22, 28, 32]
  | 7 => [6, 21, 23, 29, 30]
  | 8 => [9, 18, 26, 28, 30]
  | 9 => [8, 10, 19, 22, 29, 33]
  | 10 => [9, 11, 20, 23]
  | 11 => [10, 21, 24, 27, 31, 32]
  | 12 => [13, 16, 17, 26, 29, 32]
  | 13 => [12, 14, 18, 22, 31]
  | 14 => [13, 15, 19, 23, 27]
  | 15 => [14, 16, 20, 24, 30, 33]
  | 16 => [12, 15, 21, 25, 28]
  | 17 => [0, 3, 12, 19, 20]
  | 18 => [4, 8, 13, 20, 21]
  | 19 => [5, 9, 14, 17, 21]
  | 20 => [1, 6, 10, 15, 17, 18]
  | 21 => [2, 7, 11, 16, 18, 19]
  | 22 => [0, 6, 9, 13, 24, 25]
  | 23 => [3, 7, 10, 14, 25, 26]
  | 24 => [4, 11, 15, 22, 26]
  | 25 => [1, 5, 16, 22, 23]
  | 26 => [2, 8, 12, 23, 24]
  | 27 => [0, 11, 14, 28, 29]
  | 28 => [3, 6, 8, 16, 27]
  | 29 => [1, 4, 7, 9, 12, 27]
  | 30 => [0, 5, 7, 8, 15, 31]
  | 31 => [1, 3, 11, 13, 30]
  | 32 => [5, 6, 11, 12, 33]
  | 33 => [2, 3, 9, 15, 32]
  | _ => []

/-- Exact adjacency list for `best_girth5_N35_push.txt` (`n = 35`, `m = 95` edges). -/
def girth5_n35_m95_nbrs (u : Fin 35) : List Nat :=
  match u.val with
  | 0 => [1, 17, 21, 25, 29, 31]
  | 1 => [0, 18, 22, 26, 32]
  | 2 => [3, 23, 28, 29, 32]
  | 3 => [2, 4, 19, 24, 25, 33]
  | 4 => [3, 20, 21, 26, 30, 34]
  | 5 => [6, 9, 17, 28, 34]
  | 6 => [5, 7, 18, 23, 25, 30]
  | 7 => [6, 8, 24, 26, 31]
  | 8 => [7, 9, 19, 21, 27, 32]
  | 9 => [5, 8, 20, 22, 29, 33]
  | 10 => [11, 13, 17, 23, 26, 33]
  | 11 => [10, 18, 24, 27, 29, 34]
  | 12 => [13, 19, 22, 28, 30, 31]
  | 13 => [10, 12, 20, 25, 32]
  | 14 => [15, 16, 17, 24, 30, 32]
  | 15 => [14, 18, 21, 28, 33]
  | 16 => [14, 20, 23, 27, 31]
  | 17 => [0, 5, 10, 14, 19]
  | 18 => [1, 6, 11, 15, 19, 20]
  | 19 => [3, 8, 12, 17, 18]
  | 20 => [4, 9, 13, 16, 18]
  | 21 => [0, 4, 8, 15, 23]
  | 22 => [1, 9, 12, 23, 24]
  | 23 => [2, 6, 10, 16, 21, 22]
  | 24 => [3, 7, 11, 14, 22]
  | 25 => [0, 3, 6, 13, 27]
  | 26 => [1, 4, 7, 10, 28]
  | 27 => [8, 11, 16, 25, 28]
  | 28 => [2, 5, 12, 15, 26, 27]
  | 29 => [0, 2, 9, 11, 30]
  | 30 => [4, 6, 12, 14, 29]
  | 31 => [0, 7, 12, 16, 33, 34]
  | 32 => [1, 2, 8, 13, 14, 34]
  | 33 => [3, 9, 10, 15, 31]
  | 34 => [4, 5, 11, 31, 32]
  | _ => []

/-- Tier 2 Certified Theorem: `ex(34; {C_3, C_4}) ≥ 90`
(exact simple girth-≥5 graph on 34 vertices with 90 edges). -/
theorem girth5_n34_m90_certified :
    edgeCountOfNbrs girth5_n34_m90_nbrs = 90 ∧
    IsSimpleGirth5 (adjOfNbrs girth5_n34_m90_nbrs) :=
  ⟨by decide, isGirth5Check_sound (by decide)⟩

/-- Tier 2 Certified Theorem: `ex(35; {C_3, C_4}) ≥ 95`
(exact simple girth-≥5 graph on 35 vertices with 95 edges). -/
theorem girth5_n35_m95_certified :
    edgeCountOfNbrs girth5_n35_m95_nbrs = 95 ∧
    IsSimpleGirth5 (adjOfNbrs girth5_n35_m95_nbrs) :=
  ⟨by decide, isGirth5Check_sound (by decide)⟩

/-! ## Part 2: Second Optimal OGR-11 Sidon Witness (`N = 73, k = 11`) -/

/-- Mathematical Sidon set predicate on `{1, ..., N}`:
elements are pairwise distinct, lie in `[1, N]`, and every sum `a + b` (`a ≤ b`) determines `{a, b}` uniquely. -/
def IsSidonProp (N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧
  (∀ x ∈ A, 1 ≤ x ∧ x ≤ N) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d)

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

/-- Second optimal OGR-11 Sidon witness (`N = 73, k = 11`, `G(11) = 72`). -/
def sidon_N73_k11_second : List Nat := [1, 2, 10, 20, 25, 32, 53, 57, 59, 70, 73]

/-- First optimal OGR-11 Sidon witness from Wave 6 (for non-equivalence check). -/
def sidon_N73_k11_first : List Nat := [1, 2, 5, 14, 29, 34, 48, 55, 65, 71, 73]

/-- Tier 2 Certified Theorem: Second distinct optimal OGR-11 Sidon witness (`F(73) ≥ 11`). -/
theorem sidon_F73_ge_11_second :
    sidon_N73_k11_second.length = 11 ∧
    IsSidonProp 73 sidon_N73_k11_second ∧
    sidon_N73_k11_second ≠ sidon_N73_k11_first ∧
    sidon_N73_k11_second ≠ (sidon_N73_k11_first.map (fun x => 74 - x)).reverse :=
  ⟨rfl, isSidonCheck_sound (by decide), by decide, by decide⟩

#print axioms isGirth5Check_sound
#print axioms girth5_n34_m90_certified
#print axioms girth5_n35_m95_certified
#print axioms isSidonCheck_sound
#print axioms sidon_F73_ge_11_second

end Discoveries2026.Girth5N34N35Witnesses
