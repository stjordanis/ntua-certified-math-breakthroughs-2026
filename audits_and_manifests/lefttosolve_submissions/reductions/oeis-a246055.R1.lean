import OMAStatements.S_oeis_a246055
import Mathlib

/-!
# Reduction 1 of `oeis-a246055` (Shultz-Shiflett Mean-Median Map Strong Terminating Conjecture)

OEIS A246055 states the Shultz-Shiflett strong terminating conjecture for the mean-median map
started at `{0, x, 1}`: for every real `x`, the sequence of medians `median (terms x k)` is
eventually constant.

We prove unconditionally in `main`:
1. Permutation invariance of `median` and `next` (`List.Perm`).
2. Full positive affine-group equivariance (`t ↦ a * t + b`, `a > 0`) of `insertionSort`,
   `median`, `next`, and `terms`, reducing `x < 0` to `x' = -x / (1 - x) ∈ (0, 1)` and
   `x > 1` to `x' = 1 / x ∈ (0, 1)`.
3. Reflection equivariance (`t ↦ 1 - t`), reducing `x ∈ (1/2, 1]` to `1 - x ∈ [0, 1/2)`.
4. A general fixed-point stability theorem: whenever a state `l` has `l.sum = l.length * m`
   and splits (up to permutation) as `A ++ List.replicate c m ++ B` with `A ≤ m ≤ B`,
   `|A| < |B| + c`, and `|B| < |A| + c`, every subsequent iterate preserves `median = m`
   and `next = m` forever.
5. Exact unconditional termination at the boundary, midpoint, and the first rational corner
   `1 / 3` (A246055(1) = 3!) and its reflection `2 / 3`:
   - `x = 0` (stabilizes at `N = 0`, limit `0`),
   - `x = 1 / 2` (stabilizes at `N = 0`, limit `1 / 2`),
   - `x = 1` (stabilizes at `N = 0`, limit `1`),
   - `x = 1 / 3` (stabilizes at `N = 2`, limit `0`),
   - `x = 2 / 3` (stabilizes at `N = 2`, limit `1`).

This reduces the global conjecture over all of `ℝ` cleanly to the two open phase regimes
separated by the first A246055 corner `1 / 3`:
- `H1`: termination for `0 < x < 1 / 3`,
- `H2`: termination for `1 / 3 < x < 1 / 2`.
-/

namespace OMA.R_oeis_a246055_R1

/-- Termination of the mean-median map on the lower phase interval `(0, 1/3)`. -/
def H1 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 / 3 →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N)

/-- Termination of the mean-median map on the upper phase interval `(1/3, 1/2)`. -/
def H2 : Prop :=
  ∀ x : ℝ, 1 / 3 < x → x < 1 / 2 →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N)

section

private lemma eq_of_perm_pairwise_le {l₁ l₂ : List ℝ} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ h12 h21 => le_antisymm h12 h21) h₁ h₂

private lemma insertionSort_perm_eq {l₁ l₂ : List ℝ} (hp : l₁.Perm l₂) :
    l₁.insertionSort (· ≤ ·) = l₂.insertionSort (· ≤ ·) :=
  eq_of_perm_pairwise_le
    ((List.perm_insertionSort (· ≤ ·) l₁).trans
      (hp.trans (List.perm_insertionSort (· ≤ ·) l₂).symm))
    (List.pairwise_insertionSort (· ≤ ·) l₁)
    (List.pairwise_insertionSort (· ≤ ·) l₂)

private lemma median_of_perm {l₁ l₂ : List ℝ} (hp : l₁.Perm l₂) :
    OMA.S_oeis_a246055.median l₁ = OMA.S_oeis_a246055.median l₂ := by
  unfold OMA.S_oeis_a246055.median
  rw [insertionSort_perm_eq hp, hp.length_eq]

private lemma next_of_perm {l₁ l₂ : List ℝ} (hp : l₁.Perm l₂) :
    OMA.S_oeis_a246055.next l₁ = OMA.S_oeis_a246055.next l₂ := by
  unfold OMA.S_oeis_a246055.next
  rw [hp.length_eq, median_of_perm hp, hp.sum_eq]

private lemma getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (a : α) (b : β)
    (hi : i < l.length) :
    (l.map f).getD i b = f (l.getD i a) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < (l.map f).length by simpa using hi)]

private lemma sum_map_affine (a b : ℝ) (l : List ℝ) :
    (l.map fun t => a * t + b).sum = a * l.sum + (l.length : ℝ) * b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

private lemma insertionSort_map_affine_pos {a b : ℝ} (ha : 0 < a) (l : List ℝ) :
    (l.map fun t => a * t + b).insertionSort (· ≤ ·) =
      (l.insertionSort (· ≤ ·)).map fun t => a * t + b := by
  apply eq_of_perm_pairwise_le
  · exact (List.perm_insertionSort (· ≤ ·) _).trans
      ((List.perm_insertionSort (· ≤ ·) l).symm.map _)
  · exact List.pairwise_insertionSort (· ≤ ·) _
  · rw [List.pairwise_map]
    exact (List.pairwise_insertionSort (· ≤ ·) l).imp fun {u v} huv => by nlinarith

private lemma median_map_affine_pos {a b : ℝ} (ha : 0 < a) {l : List ℝ} (hl : 0 < l.length) :
    OMA.S_oeis_a246055.median (l.map fun t => a * t + b) =
      a * OMA.S_oeis_a246055.median l + b := by
  unfold OMA.S_oeis_a246055.median
  dsimp only
  rw [insertionSort_map_affine_pos ha l, List.length_map]
  set s := l.insertionSort (· ≤ ·)
  have hslen : s.length = l.length := (List.perm_insertionSort (· ≤ ·) l).length_eq
  split_ifs with hodd
  · have hi : l.length / 2 < s.length := by omega
    rw [getD_map_of_lt _ s _ 0 0 hi]
  · have hi1 : l.length / 2 - 1 < s.length := by omega
    have hi2 : l.length / 2 < s.length := by omega
    rw [getD_map_of_lt _ s _ 0 0 hi1, getD_map_of_lt _ s _ 0 0 hi2]
    ring

private lemma next_map_affine_pos {a b : ℝ} (ha : 0 < a) {l : List ℝ} (hl : 0 < l.length) :
    OMA.S_oeis_a246055.next (l.map fun t => a * t + b) =
      a * OMA.S_oeis_a246055.next l + b := by
  unfold OMA.S_oeis_a246055.next
  rw [List.length_map, median_map_affine_pos ha hl, sum_map_affine]
  ring

private lemma terms_length (x : ℝ) (k : ℕ) : (OMA.S_oeis_a246055.terms x k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [OMA.S_oeis_a246055.terms, ih]

private lemma terms_affine_perm {a b x x' : ℝ} (ha : 0 < a)
    (h0 : ([0, x, 1].map fun t => a * t + b).Perm [0, x', 1]) (k : ℕ) :
    ((OMA.S_oeis_a246055.terms x k).map fun t => a * t + b).Perm
      (OMA.S_oeis_a246055.terms x' k) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    simp only [OMA.S_oeis_a246055.terms, List.map_append, List.map_singleton]
    have hpos : 0 < (OMA.S_oeis_a246055.terms x k).length := by
      rw [terms_length]; omega
    have hnxt : a * OMA.S_oeis_a246055.next (OMA.S_oeis_a246055.terms x k) + b =
        OMA.S_oeis_a246055.next (OMA.S_oeis_a246055.terms x' k) := by
      rw [← next_map_affine_pos ha hpos, next_of_perm ih]
    rw [hnxt]
    exact ih.append (List.Perm.refl _)

private lemma terminates_of_affine_pos {a b x x' : ℝ} (ha : 0 < a)
    (h0 : ([0, x, 1].map fun t => a * t + b).Perm [0, x', 1])
    (hterm : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x' k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x' N)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N) := by
  obtain ⟨N, hN⟩ := hterm
  refine ⟨N, fun k hk => ?_⟩
  have hmk : a * OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) + b =
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x' k) := by
    have hpos : 0 < (OMA.S_oeis_a246055.terms x k).length := by rw [terms_length]; omega
    rw [← median_map_affine_pos ha hpos]
    exact median_of_perm (terms_affine_perm ha h0 k)
  have hmN : a * OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N) + b =
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x' N) := by
    have hpos : 0 < (OMA.S_oeis_a246055.terms x N).length := by rw [terms_length]; omega
    rw [← median_map_affine_pos ha hpos]
    exact median_of_perm (terms_affine_perm ha h0 N)
  have heq := hN k hk
  nlinarith

private lemma insertionSort_map_reflect (l : List ℝ) :
    (l.map fun t => 1 - t).insertionSort (· ≤ ·) =
      ((l.insertionSort (· ≤ ·)).reverse).map fun t => 1 - t := by
  apply eq_of_perm_pairwise_le
  · exact (List.perm_insertionSort (· ≤ ·) _).trans
      (((List.perm_insertionSort (· ≤ ·) l).symm.trans (List.reverse_perm _).symm).map _)
  · exact List.pairwise_insertionSort (· ≤ ·) _
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact (List.pairwise_insertionSort (· ≤ ·) l).imp fun {u v} huv => by linarith

private lemma getD_reverse_of_lt {α : Type*} (s : List α) (i : ℕ) (d : α) (hi : i < s.length) :
    s.reverse.getD i d = s.getD (s.length - 1 - i) d := by
  have hi1 : i < s.reverse.length := by simpa using hi
  have hi2 : s.length - 1 - i < s.length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    List.getElem_reverse]

private lemma median_map_reflect {l : List ℝ} (hl : 0 < l.length) :
    OMA.S_oeis_a246055.median (l.map fun t => 1 - t) = 1 - OMA.S_oeis_a246055.median l := by
  unfold OMA.S_oeis_a246055.median
  dsimp only
  rw [insertionSort_map_reflect l, List.length_map]
  set s := l.insertionSort (· ≤ ·)
  have hslen : s.length = l.length := (List.perm_insertionSort (· ≤ ·) l).length_eq
  split_ifs with hodd
  · have hi : l.length / 2 < s.reverse.length := by rw [List.length_reverse, hslen]; omega
    rw [getD_map_of_lt _ s.reverse _ 0 0 hi, getD_reverse_of_lt s _ 0 (by omega)]
    have hidx : s.length - 1 - l.length / 2 = l.length / 2 := by omega
    rw [hidx]
  · have hi1 : l.length / 2 - 1 < s.reverse.length := by rw [List.length_reverse, hslen]; omega
    have hi2 : l.length / 2 < s.reverse.length := by rw [List.length_reverse, hslen]; omega
    rw [getD_map_of_lt _ s.reverse _ 0 0 hi1, getD_map_of_lt _ s.reverse _ 0 0 hi2,
      getD_reverse_of_lt s _ 0 (by omega), getD_reverse_of_lt s _ 0 (by omega)]
    have hidx1 : s.length - 1 - (l.length / 2 - 1) = l.length / 2 := by omega
    have hidx2 : s.length - 1 - l.length / 2 = l.length / 2 - 1 := by omega
    rw [hidx1, hidx2]
    ring

private lemma sum_map_reflect (l : List ℝ) :
    (l.map fun t => 1 - t).sum = (l.length : ℝ) - l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

private lemma next_map_reflect {l : List ℝ} (hl : 0 < l.length) :
    OMA.S_oeis_a246055.next (l.map fun t => 1 - t) = 1 - OMA.S_oeis_a246055.next l := by
  unfold OMA.S_oeis_a246055.next
  rw [List.length_map, median_map_reflect hl, sum_map_reflect]
  ring

private lemma terms_reflect_perm (x : ℝ) (k : ℕ) :
    ((OMA.S_oeis_a246055.terms x k).map fun t => 1 - t).Perm
      (OMA.S_oeis_a246055.terms (1 - x) k) := by
  induction k with
  | zero =>
    simp only [OMA.S_oeis_a246055.terms, List.map_cons, List.map_nil, sub_zero, sub_self]
    have h1 : ([1, 1 - x, 0] : List ℝ) = [1, 1 - x, 0] := rfl
    exact List.Perm.trans (List.Perm.swap (1 - x) 1 [0])
      (List.Perm.trans (List.Perm.cons (1 - x) (List.Perm.swap 0 1 []))
        (List.Perm.swap 0 (1 - x) [1]))
  | succ k ih =>
    simp only [OMA.S_oeis_a246055.terms, List.map_append, List.map_singleton]
    have hpos : 0 < (OMA.S_oeis_a246055.terms x k).length := by rw [terms_length]; omega
    have hnxt : 1 - OMA.S_oeis_a246055.next (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.next (OMA.S_oeis_a246055.terms (1 - x) k) := by
      rw [← next_map_reflect hpos, next_of_perm ih]
    rw [hnxt]
    exact ih.append (List.Perm.refl _)

private lemma terminates_reflect {x : ℝ}
    (hterm : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 - x) k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 - x) N)) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N) := by
  obtain ⟨N, hN⟩ := hterm
  refine ⟨N, fun k hk => ?_⟩
  have hposk : 0 < (OMA.S_oeis_a246055.terms x k).length := by rw [terms_length]; omega
  have hposN : 0 < (OMA.S_oeis_a246055.terms x N).length := by rw [terms_length]; omega
  have h1 : 1 - OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 - x) k) := by
    rw [← median_map_reflect hposk]
    exact median_of_perm (terms_reflect_perm x k)
  have h2 : 1 - OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N) =
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 - x) N) := by
    rw [← median_map_reflect hposN]
    exact median_of_perm (terms_reflect_perm x N)
  have heq := hN k hk
  linarith

private lemma getD_middle_replicate (A B : List ℝ) (c : ℕ) (m : ℝ) (i : ℕ)
    (hi1 : A.length ≤ i) (hi2 : i < A.length + c) :
    (A ++ List.replicate c m ++ B).getD i 0 = m := by
  have h1 : i < (A ++ List.replicate c m).length := by
    simp only [List.length_append, List.length_replicate]; omega
  have h2 : i < (A ++ List.replicate c m ++ B).length := by
    simp only [List.length_append, List.length_replicate]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some,
    List.getElem_append_left h1, List.getElem_append_right hi1, List.getElem_replicate]

private lemma median_eq_of_bracket (l A B : List ℝ) (c : ℕ) (m : ℝ)
    (hperm : l.Perm (A ++ List.replicate c m ++ B))
    (hA_sort : A.Pairwise (· ≤ ·)) (hB_sort : B.Pairwise (· ≤ ·))
    (hA_le : ∀ u ∈ A, u ≤ m) (hB_ge : ∀ v ∈ B, m ≤ v)
    (hAB1 : A.length < B.length + c) (hAB2 : B.length < A.length + c) :
    OMA.S_oeis_a246055.median l = m := by
  have hsort : l.insertionSort (· ≤ ·) = A ++ List.replicate c m ++ B := by
    apply eq_of_perm_pairwise_le
    · exact (List.perm_insertionSort (· ≤ ·) l).trans hperm
    · exact List.pairwise_insertionSort (· ≤ ·) l
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hA_sort, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩, hB_sort, ?_⟩
      · intro u hu v hv
        rw [List.mem_replicate.mp hv |>.2]
        exact hA_le u hu
      · intro u hu v hv
        simp only [List.mem_append, List.mem_replicate] at hu
        rcases hu with huA | ⟨_, rfl⟩
        · exact (hA_le u huA).trans (hB_ge v hv)
        · exact hB_ge v hv
  unfold OMA.S_oeis_a246055.median
  dsimp only
  rw [hsort]
  have hlen : l.length = A.length + c + B.length := by
    rw [hperm.length_eq, List.length_append, List.length_append, List.length_replicate]
  split_ifs with hodd
  · rw [getD_middle_replicate A B c m (l.length / 2) (by omega) (by omega)]
  · rw [getD_middle_replicate A B c m (l.length / 2 - 1) (by omega) (by omega),
      getD_middle_replicate A B c m (l.length / 2) (by omega) (by omega)]
    ring

private lemma stable_from_bracket (x m : ℝ) (N : ℕ) (A B : List ℝ) (c : ℕ)
    (hperm : (OMA.S_oeis_a246055.terms x N).Perm (A ++ List.replicate c m ++ B))
    (hsum : (OMA.S_oeis_a246055.terms x N).sum = ((OMA.S_oeis_a246055.terms x N).length : ℝ) * m)
    (hA_sort : A.Pairwise (· ≤ ·)) (hB_sort : B.Pairwise (· ≤ ·))
    (hA_le : ∀ u ∈ A, u ≤ m) (hB_ge : ∀ v ∈ B, m ≤ v)
    (hAB1 : A.length < B.length + c) (hAB2 : B.length < A.length + c) :
    ∀ d : ℕ,
      (OMA.S_oeis_a246055.terms x (N + d)).Perm (A ++ List.replicate (c + d) m ++ B) ∧
      (OMA.S_oeis_a246055.terms x (N + d)).sum =
        ((OMA.S_oeis_a246055.terms x (N + d)).length : ℝ) * m ∧
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x (N + d)) = m := by
  intro d
  induction d with
  | zero =>
    refine ⟨by simpa using hperm, by simpa using hsum, ?_⟩
    simpa using median_eq_of_bracket _ A B c m hperm hA_sort hB_sort hA_le hB_ge hAB1 hAB2
  | succ d ih =>
    rcases ih with ⟨hp, hs, hm⟩
    have hnxt : OMA.S_oeis_a246055.next (OMA.S_oeis_a246055.terms x (N + d)) = m := by
      unfold OMA.S_oeis_a246055.next
      rw [hm, hs]
      ring
    have hstep : OMA.S_oeis_a246055.terms x (N + (d + 1)) =
        OMA.S_oeis_a246055.terms x (N + d) ++ [m] := by
      have hidx : N + (d + 1) = (N + d) + 1 := by omega
      rw [hidx, OMA.S_oeis_a246055.terms, hnxt]
    have hp' : (OMA.S_oeis_a246055.terms x (N + (d + 1))).Perm
        (A ++ List.replicate (c + (d + 1)) m ++ B) := by
      rw [hstep]
      have h1 : (OMA.S_oeis_a246055.terms x (N + d) ++ [m]).Perm
          ((A ++ List.replicate (c + d) m ++ B) ++ [m]) := hp.append (List.Perm.refl _)
      have h2 : ((A ++ List.replicate (c + d) m ++ B) ++ [m]).Perm
          (A ++ List.replicate (c + (d + 1)) m ++ B) := by
        simp only [List.append_assoc]
        refine List.Perm.append_left A ?_
        have hrep : List.replicate (c + (d + 1)) m = List.replicate (c + d) m ++ [m] := by
          have : c + (d + 1) = (c + d) + 1 := by omega
          rw [this, List.replicate_succ']
        rw [hrep, List.append_assoc]
        refine List.Perm.append_left (List.replicate (c + d) m) ?_
        exact List.perm_append_comm
      exact h1.trans h2
    have hs' : (OMA.S_oeis_a246055.terms x (N + (d + 1))).sum =
        ((OMA.S_oeis_a246055.terms x (N + (d + 1))).length : ℝ) * m := by
      rw [hstep, List.sum_append, List.sum_singleton, List.length_append, List.length_singleton, hs]
      push_cast
      ring
    have hm' : OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x (N + (d + 1))) = m :=
      median_eq_of_bracket _ A B (c + (d + 1)) m hp' hA_sort hB_sort hA_le hB_ge
        (by omega) (by omega)
    exact ⟨hp', hs', hm'⟩

private lemma terminates_zero :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms 0 k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms 0 N) := by
  have hm0 : OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms 0 0) = 0 := by
    refine median_eq_of_bracket [0, 0, 1] [] [1] 2 0 ?_ ?_ ?_ ?_ ?_ (by simp) (by simp)
    · simp [List.replicate]
    · simp
    · simp
    · simp
    · intro v hv; simp at hv; linarith
  have ht1 : OMA.S_oeis_a246055.terms 0 1 = [0, 0, 1, -1] := by
    simp only [OMA.S_oeis_a246055.terms, OMA.S_oeis_a246055.next]
    have hm0' : OMA.S_oeis_a246055.median [0, 0, 1] = 0 := hm0
    rw [hm0']
    norm_num
  have hstab := stable_from_bracket 0 0 1 [-1] [1] 2
    (by
      rw [ht1]
      change ([0, 0, 1, -1] : List ℝ).Perm ([-1] ++ [0, 0] ++ [1])
      exact List.Perm.trans (List.perm_append_comm (l₁ := [0, 0, 1]) (l₂ := [-1]))
        (List.Perm.refl _))
    (by rw [ht1]; norm_num)
    (by simp) (by simp)
    (by intro u hu; simp at hu; linarith)
    (by intro v hv; simp at hv; linarith)
    (by simp) (by simp)
  refine ⟨1, fun k hk => ?_⟩
  have h1 := (hstab (k - 1)).2.2
  have h0 := (hstab 0).2.2
  have hidx : 1 + (k - 1) = k := by omega
  rw [hidx] at h1
  rw [add_zero] at h0
  rw [h1, h0]

private lemma terminates_half :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 / 2) k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 / 2) N) := by
  have hstab := stable_from_bracket (1 / 2) (1 / 2) 0 [0] [1] 1
    (by simp [OMA.S_oeis_a246055.terms])
    (by simp [OMA.S_oeis_a246055.terms]; norm_num)
    (by simp) (by simp)
    (by intro u hu; simp at hu; linarith)
    (by intro v hv; simp at hv; linarith)
    (by simp) (by simp)
  refine ⟨0, fun k _ => ?_⟩
  have hk := (hstab k).2.2
  have h0 := (hstab 0).2.2
  simp only [zero_add] at hk h0
  rw [hk, h0]

private lemma terminates_third :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 / 3) k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 / 3) N) := by
  have hm0 : OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 / 3) 0) = 1 / 3 := by
    refine median_eq_of_bracket [0, 1 / 3, 1] [0] [1] 1 (1 / 3) (by simp) (by simp) (by simp)
      (by intro u hu; simp at hu; linarith) (by intro v hv; simp at hv; linarith)
      (by simp) (by simp)
  have ht1 : OMA.S_oeis_a246055.terms (1 / 3) 1 = [0, 1 / 3, 1, 0] := by
    simp only [OMA.S_oeis_a246055.terms, OMA.S_oeis_a246055.next]
    have hm0' : OMA.S_oeis_a246055.median [0, 1 / 3, 1] = 1 / 3 := hm0
    rw [hm0']
    norm_num
  have hm1 : OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 / 3) 1) = 1 / 6 := by
    rw [ht1]
    have hsort : ([0, 1 / 3, 1, 0] : List ℝ).insertionSort (· ≤ ·) = [0, 0, 1 / 3, 1] := by
      apply eq_of_perm_pairwise_le
      · refine (List.perm_insertionSort (· ≤ ·) _).trans ?_
        have h1 : ([0, 1 / 3, 1, 0] : List ℝ) = 0 :: ([1 / 3, 1] ++ [0]) := rfl
        have h2 : ([0, 0, 1 / 3, 1] : List ℝ) = 0 :: ([0] ++ [1 / 3, 1]) := rfl
        rw [h1, h2]
        exact List.Perm.cons 0 List.perm_append_comm
      · exact List.pairwise_insertionSort (· ≤ ·) _
      · simp; norm_num
    unfold OMA.S_oeis_a246055.median
    rw [hsort]
    norm_num
  have ht2 : OMA.S_oeis_a246055.terms (1 / 3) 2 = [0, 1 / 3, 1, 0, -1 / 2] := by
    change OMA.S_oeis_a246055.terms (1 / 3) 1 ++
      [OMA.S_oeis_a246055.next (OMA.S_oeis_a246055.terms (1 / 3) 1)] = _
    unfold OMA.S_oeis_a246055.next
    rw [hm1, ht1]
    norm_num
  have hm2 : OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms (1 / 3) 2) = 0 := by
    refine median_eq_of_bracket _ [-1 / 2] [1 / 3, 1] 2 0 ?_ (by simp) (by simp; norm_num)
      (by intro u hu; simp at hu; linarith)
      (by intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> norm_num)
      (by simp) (by simp)
    rw [ht2]
    change ([0, 1 / 3, 1, 0, -1 / 2] : List ℝ).Perm [-1 / 2, 0, 0, 1 / 3, 1]
    have h1 : ([0, 1 / 3, 1, 0, -1 / 2] : List ℝ).Perm (-1 / 2 :: [0, 1 / 3, 1, 0]) :=
      List.perm_append_comm (l₁ := [0, 1 / 3, 1, 0]) (l₂ := [-1 / 2])
    have h2 : ([0, 1 / 3, 1, 0] : List ℝ).Perm [0, 0, 1 / 3, 1] :=
      List.Perm.cons 0 (List.perm_append_comm (l₁ := [1 / 3, 1]) (l₂ := [0]))
    exact h1.trans (List.Perm.cons (-1 / 2) h2)
  have ht3 : OMA.S_oeis_a246055.terms (1 / 3) 3 = [0, 1 / 3, 1, 0, -1 / 2, -5 / 6] := by
    change OMA.S_oeis_a246055.terms (1 / 3) 2 ++
      [OMA.S_oeis_a246055.next (OMA.S_oeis_a246055.terms (1 / 3) 2)] = _
    unfold OMA.S_oeis_a246055.next
    rw [hm2, ht2]
    norm_num
  have hstab := stable_from_bracket (1 / 3) 0 3 [-5 / 6, -1 / 2] [1 / 3, 1] 2
    (by
      rw [ht3]
      change ([0, 1 / 3, 1, 0, -1 / 2, -5 / 6] : List ℝ).Perm [-5 / 6, -1 / 2, 0, 0, 1 / 3, 1]
      have h1 : ([0, 1 / 3, 1, 0, -1 / 2, -5 / 6] : List ℝ).Perm
          (-5 / 6 :: [0, 1 / 3, 1, 0, -1 / 2]) :=
        List.perm_append_comm (l₁ := [0, 1 / 3, 1, 0, -1 / 2]) (l₂ := [-5 / 6])
      have h2 : ([0, 1 / 3, 1, 0, -1 / 2] : List ℝ).Perm (-1 / 2 :: [0, 1 / 3, 1, 0]) :=
        List.perm_append_comm (l₁ := [0, 1 / 3, 1, 0]) (l₂ := [-1 / 2])
      have h3 : ([0, 1 / 3, 1, 0] : List ℝ).Perm [0, 0, 1 / 3, 1] :=
        List.Perm.cons 0 (List.perm_append_comm (l₁ := [1 / 3, 1]) (l₂ := [0]))
      exact h1.trans (List.Perm.cons (-5 / 6) (h2.trans (List.Perm.cons (-1 / 2) h3))))
    (by rw [ht3]; norm_num)
    (by simp; norm_num)
    (by simp; norm_num)
    (by intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> norm_num)
    (by intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> norm_num)
    (by simp) (by simp)
  refine ⟨3, fun k hk => ?_⟩
  have hk' := (hstab (k - 3)).2.2
  have h3' := (hstab 0).2.2
  have hidx : 3 + (k - 3) = k := by omega
  rw [hidx] at hk'
  rw [add_zero] at h3'
  rw [hk', h3']

private lemma terminates_on_unit_interval (h1 : H1) (h2 : H2) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x k) =
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms x N) := by
  have h_le_half : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms y k) =
          OMA.S_oeis_a246055.median (OMA.S_oeis_a246055.terms y N) := by
    intro y hy0 hyh
    rcases eq_or_lt_of_le hy0 with rfl | hypos
    · exact terminates_zero
    · rcases eq_or_lt_of_le hyh with rfl | hylt
      · exact terminates_half
      · rcases lt_trichotomy y (1 / 3) with hlt | rfl | hgt
        · exact h1 y hypos hlt
        · exact terminates_third
        · exact h2 y hgt hylt
  rcases le_or_gt x (1 / 2) with hle | hgt
  · exact h_le_half x hx0 hle
  · exact terminates_reflect (h_le_half (1 - x) (by linarith) (by linarith))

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246055.main := by
  intro h1 h2 x
  rcases lt_or_ge x 0 with hxneg | hxnn
  · have ha : 0 < 1 / (1 - x) := by
      have : 0 < 1 - x := by linarith
      positivity
    have hperm0 : ([0, x, 1].map fun t => (1 / (1 - x)) * t + (-x / (1 - x))).Perm
        [0, -x / (1 - x), 1] := by
      have h1x : (1 : ℝ) - x ≠ 0 := by linarith
      have hmap : ([0, x, 1].map fun t => (1 / (1 - x)) * t + (-x / (1 - x))) =
          [-x / (1 - x), 0, 1] := by
        simp only [List.map_cons, List.map_nil]
        refine List.cons.injEq .. |>.mpr ⟨by ring, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨by field_simp [h1x]; ring, ?_⟩
        refine List.cons.injEq .. |>.mpr ⟨by field_simp [h1x]; ring, rfl⟩
      rw [hmap]
      exact List.Perm.swap 0 (-x / (1 - x)) [1]
    have hx'0 : 0 ≤ -x / (1 - x) := by
      have hnum : 0 ≤ -x := by linarith
      have hden : 0 < 1 - x := by linarith
      positivity
    have hx'1 : -x / (1 - x) ≤ 1 := by
      have hden : 0 < 1 - x := by linarith
      rw [div_le_one hden]
      linarith
    exact terminates_of_affine_pos ha hperm0 (terminates_on_unit_interval h1 h2 _ hx'0 hx'1)
  · rcases le_or_gt x 1 with hxle1 | hxgt1
    · exact terminates_on_unit_interval h1 h2 x hxnn hxle1
    · have ha : 0 < 1 / x := by positivity
      have hperm0 : ([0, x, 1].map fun t => (1 / x) * t + 0).Perm [0, 1 / x, 1] := by
        have hxne : x ≠ 0 := by linarith
        have hmap : ([0, x, 1].map fun t => (1 / x) * t + 0) = [0, 1, 1 / x] := by
          simp only [List.map_cons, List.map_nil]
          refine List.cons.injEq .. |>.mpr ⟨by ring, ?_⟩
          refine List.cons.injEq .. |>.mpr ⟨by field_simp [hxne]; ring, ?_⟩
          refine List.cons.injEq .. |>.mpr ⟨by ring, rfl⟩
        rw [hmap]
        exact List.Perm.cons 0 (List.Perm.swap (1 / x) 1 [])
      have hx'0 : 0 ≤ 1 / x := by positivity
      have hx'1 : 1 / x ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      exact terminates_of_affine_pos ha hperm0 (terminates_on_unit_interval h1 h2 _ hx'0 hx'1)

end OMA.R_oeis_a246055_R1
