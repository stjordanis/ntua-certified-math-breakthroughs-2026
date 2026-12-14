/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option linter.style.longLine false

/-!
# Linear-Multiplicity Rulers: Unconditional Diameter Lower Bound, Closed Forms, and Optimal Witnesses

Standalone Lean 4.33.1 formalization for `FormalConjectures/Arxiv/2605.14229/LinearMultiplicityRulers.lean`
(A. Gupta and K. O'Bryant, *Optimal Diameters of High Multiplicity g-Golomb Rulers*, arXiv:2605.14229,
Sections 5.1 & 7, Problem 7; OEIS A392517).

## Main Results

- **Tier 1 (`min_add_gapLowerBound_le_sup`, `gapLowerBound_le_sup_of_isLMRuler`):**
  Unconditional integer diameter lower bound: for EVERY LM ruler `A : Finset ℕ` of ANY
  cardinality `n`, `gapLowerBound A.card ≤ A.sup id` (and `A.min' hne + gapLowerBound A.card ≤ A.sup id`
  when `A.Nonempty`).
- **Tier 1 (`tight_lm_ruler_adjGaps_perm`):**
  Exact rigidity of tight LM rulers: any LM ruler `A` with `0 ∈ A` attaining `A.sup id = gapLowerBound A.card`
  has its adjacent-gap multiset equal (up to permutation) to the canonical gap prefix of `2, 3, 3, 4, 4, 4, ...`.
- **Tier 1 (`gapLowerBound_triangular`, `gapLowerBound_piecewise`):**
  Exact closed-form evaluation of `gapLowerBound` at triangular mark counts `1 + m(m+1)/2`
  (equaling `∑_{k=1}^m k(k+1) = m(m+1)(m+2)/3`) and at all intermediate mark counts
  `1 + m(m+1)/2 + r` (`r ≤ m + 1`).
- **Tier 2 (`lm_diameter_attains_gap_bound_le_sixteen`):**
  Kernel-verified (`rfl`/`decide`, zero `native_decide`) optimal LM rulers attaining `gapLowerBound n`
  for every `n ∈ {1, ..., 16}`, extending `FormalConjectures` beyond `n = 11`.
  Problem 7 (`lm_diameter_attains_gap_bound` for all `n ≥ 1`) remains open in general.
-/

namespace Wave13.LinearMultiplicityRulersBounds

/-! ## Verbatim Definitions from `FormalConjectures/Arxiv/2605.14229/LinearMultiplicityRulers.lean` -/

/-- The number of representations of $d$ as a positive difference of marks of $A$. -/
def differenceCount (A : Finset ℕ) (d : ℕ) : ℕ :=
  (A.filter fun x => x + d ∈ A).card

/-- Every positive difference $d$ occurs at most $d-1$ times. -/
def IsLMRuler (A : Finset ℕ) : Prop :=
  ∀ d ∈ Finset.Icc 1 (A.sup id), differenceCount A d ≤ d - 1

instance (A : Finset ℕ) : Decidable (IsLMRuler A) := by
  unfold IsLMRuler
  infer_instance

/-- Sum the first $n-1$ entries in the gap list $2,3,3,4,4,4,\ldots$. -/
def gapLowerBound (n : ℕ) : ℕ :=
  (((List.range n).flatMap fun i => List.replicate (i + 1) (i + 2)).take (n - 1)).sum

/-- A difference larger than the maximum mark has no representation. -/
theorem difference_count_eq_zero_of_max_lt (A : Finset ℕ) (d : ℕ)
    (h : A.sup id < d) : differenceCount A d = 0 := by
  rw [differenceCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hxd
  have hmax : x + d ≤ A.sup id := Finset.le_sup (f := id) hxd
  omega

/-- The finite check covers every positive difference, including those beyond the ruler. -/
theorem is_lm_ruler_iff (A : Finset ℕ) :
    IsLMRuler A ↔ ∀ d : ℕ, 0 < d → differenceCount A d ≤ d - 1 := by
  constructor
  · intro h d hd
    by_cases hmax : d ≤ A.sup id
    · exact h d (Finset.mem_Icc.mpr ⟨by omega, hmax⟩)
    · rw [difference_count_eq_zero_of_max_lt A d (by omega)]
      exact Nat.zero_le _
  · intro h d hd
    have hdpos : 0 < d := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    exact h d hdpos

/-- The zero difference counts every mark and is excluded from the LM restriction. -/
theorem difference_count_zero (A : Finset ℕ) : differenceCount A 0 = A.card := by
  simp [differenceCount]

/-! ## Canonical Gap List & Closed-Form Characterization -/

/-- The canonical block-replicated gap list for the first `m` blocks:
`2` (once), `3` (twice), ..., `m + 1` (`m` times). -/
def gapList (m : ℕ) : List ℕ :=
  (List.range m).flatMap fun i => List.replicate (i + 1) (i + 2)

theorem gapLowerBound_eq_take_sum (n : ℕ) :
    gapLowerBound n = ((gapList n).take (n - 1)).sum := rfl

theorem gapList_zero : gapList 0 = [] := rfl

theorem gapList_succ (m : ℕ) :
    gapList (m + 1) = gapList m ++ List.replicate (m + 1) (m + 2) := by
  simp [gapList, List.range_succ, List.flatMap_append]

private theorem sum_replicate_nat (k a : ℕ) : (List.replicate k a).sum = k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, ih]
    ring

theorem gapList_length_mul_two (m : ℕ) :
    2 * (gapList m).length = m * (m + 1) := by
  induction m with
  | zero => simp [gapList]
  | succ m ih =>
    rw [gapList_succ, List.length_append, List.length_replicate]
    linarith

theorem gapList_length (m : ℕ) :
    (gapList m).length = m * (m + 1) / 2 := by
  have h := gapList_length_mul_two m
  omega

private theorem sub_one_le_gapList_length (n : ℕ) : n - 1 ≤ (gapList n).length := by
  cases n with
  | zero => simp [gapList]
  | succ k =>
    have h := gapList_length_mul_two (k + 1)
    have hmul : 2 * k ≤ (k + 1) * (k + 1 + 1) := by nlinarith
    omega

theorem gapList_length_eq_sum_sub_one (m : ℕ) :
    (gapList (m - 1)).length = ∑ d ∈ Finset.range (m + 1), (d - 1) := by
  induction m with
  | zero => simp [gapList]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    cases m with
    | zero => simp [gapList]
    | succ k =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [gapList_succ, List.length_append, List.length_replicate, ih]

theorem gapList_sum_eq_finset_sum (m : ℕ) :
    (gapList m).sum = ∑ k ∈ Finset.range m, (k + 1) * (k + 2) := by
  induction m with
  | zero => simp [gapList]
  | succ m ih =>
    rw [gapList_succ, List.sum_append, sum_replicate_nat, ih, Finset.sum_range_succ]

theorem gapList_sum_mul_three (m : ℕ) :
    3 * (gapList m).sum = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => simp [gapList]
  | succ m ih =>
    rw [gapList_succ, List.sum_append, sum_replicate_nat]
    nlinarith

theorem gapList_sum (m : ℕ) :
    (gapList m).sum = m * (m + 1) * (m + 2) / 3 := by
  have h := gapList_sum_mul_three m
  omega

theorem gapList_prefix {a b : ℕ} (hab : a ≤ b) :
    gapList a <+: gapList b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact List.prefix_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact List.prefix_refl _
    · exact (ih (by omega)).trans (by rw [gapList_succ]; exact List.prefix_append _ _)

theorem gapList_mem_le {m x : ℕ} (hx : x ∈ gapList m) : x ≤ m + 1 := by
  unfold gapList at hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨i, hi, hxi⟩
  rw [List.mem_range] at hi
  rw [List.mem_replicate] at hxi
  omega

theorem gapList_getElem_le_of_lt_length {N m j : ℕ}
    (hjN : j < (gapList N).length) (hjm : j < (gapList (m - 1)).length) :
    (gapList N)[j] ≤ m := by
  have hm_pos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0
    simp [gapList] at hjm
  by_cases hle : m - 1 ≤ N
  · obtain ⟨t, ht⟩ := gapList_prefix hle
    have hget : (gapList N)[j] = (gapList (m - 1))[j] := by
      have h1 : (gapList N)[j] = (gapList (m - 1) ++ t)[j]'(ht ▸ hjN) := by
        congr 1
        exact ht.symm
      rw [h1, List.getElem_append_left hjm]
    rw [hget]
    have hmem : (gapList (m - 1))[j] ∈ gapList (m - 1) := List.getElem_mem hjm
    have hbound := gapList_mem_le hmem
    omega
  · have hmem : (gapList N)[j] ∈ gapList N := List.getElem_mem hjN
    have hbound := gapList_mem_le hmem
    omega

theorem gapList_take_eq_of_le {a b k : ℕ} (hab : a ≤ b) (hk : k ≤ (gapList a).length) :
    (gapList b).take k = (gapList a).take k := by
  obtain ⟨t, ht⟩ := gapList_prefix hab
  rw [← ht, List.take_append_of_le_length hk]

theorem gapLowerBound_eq_take_of_le {n m : ℕ} (hnm : n - 1 ≤ (gapList m).length) :
    gapLowerBound n = ((gapList m).take (n - 1)).sum := by
  rw [gapLowerBound_eq_take_sum]
  have hlen_n : n - 1 ≤ (gapList n).length := sub_one_le_gapList_length n
  by_cases h : n ≤ m
  · rw [gapList_take_eq_of_le h hlen_n]
  · rw [gapList_take_eq_of_le (show m ≤ n by omega) hnm]

/-- Exact closed form of `gapLowerBound` at every intermediate mark count
`n = 1 + m*(m+1)/2 + r` with `r ≤ m + 1`. -/
theorem gapLowerBound_piecewise (m r : ℕ) (hr : r ≤ m + 1) :
    gapLowerBound (1 + m * (m + 1) / 2 + r) = (gapList m).sum + r * (m + 2) := by
  have hlen_m : (gapList m).length = m * (m + 1) / 2 := gapList_length m
  have hlen_succ : (gapList (m + 1)).length = (gapList m).length + (m + 1) := by
    rw [gapList_succ, List.length_append, List.length_replicate]
  have hsub : 1 + m * (m + 1) / 2 + r - 1 = (gapList m).length + r := by omega
  have hle : 1 + m * (m + 1) / 2 + r - 1 ≤ (gapList (m + 1)).length := by omega
  rw [gapLowerBound_eq_take_of_le hle, hsub, gapList_succ, List.take_append,
      List.take_of_length_le (by omega : (gapList m).length ≤ (gapList m).length + r),
      Nat.add_sub_cancel_left, List.take_replicate, Nat.min_eq_left hr,
      List.sum_append, sum_replicate_nat]

/-- Exact closed form of `gapLowerBound` at triangular mark counts `n = 1 + m*(m+1)/2`:
`gapLowerBound (1 + m*(m+1)/2) = ∑_{k=0}^{m-1} (k+1)*(k+2)`. -/
theorem gapLowerBound_triangular (m : ℕ) :
    gapLowerBound (1 + m * (m + 1) / 2) = ∑ k ∈ Finset.range m, (k + 1) * (k + 2) := by
  have h := gapLowerBound_piecewise m 0 (Nat.zero_le _)
  simp only [Nat.add_zero, Nat.zero_mul] at h
  rw [h, gapList_sum_eq_finset_sum]

/-- Cubic polynomial form of `gapLowerBound` at triangular mark counts:
`3 * gapLowerBound (1 + m*(m+1)/2) = m * (m + 1) * (m + 2)`. -/
theorem gapLowerBound_triangular_mul_three (m : ℕ) :
    3 * gapLowerBound (1 + m * (m + 1) / 2) = m * (m + 1) * (m + 2) := by
  rw [gapLowerBound_triangular, ← gapList_sum_eq_finset_sum, gapList_sum_mul_three]

/-! ## Adjacent Gaps of Strictly Increasing Lists -/

/-- Adjacent pairs `(a_i, a_{i+1})` of a list. -/
def adjPairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: t => (a, b) :: adjPairs (b :: t)
  | _ => []

/-- Adjacent differences `a_{i+1} - a_i` of a list. -/
def adjGaps (l : List ℕ) : List ℕ :=
  (adjPairs l).map fun p => p.2 - p.1

theorem adjPairs_length (l : List ℕ) : (adjPairs l).length = l.length - 1 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t =>
    simp only [adjPairs, List.length_cons]
    have ih := adjPairs_length (b :: t)
    simp only [List.length_cons] at ih ⊢
    omega

theorem adjGaps_length (l : List ℕ) : (adjGaps l).length = l.length - 1 := by
  rw [adjGaps, List.length_map, adjPairs_length]

theorem adjPairs_map_fst_sublist (l : List ℕ) :
    ((adjPairs l).map Prod.fst).Sublist l := by
  match l with
  | [] => exact List.Sublist.slnil
  | [a] => exact List.nil_sublist [a]
  | a :: b :: t =>
    simp only [adjPairs, List.map_cons]
    exact List.Sublist.cons_cons a (adjPairs_map_fst_sublist (b :: t))

theorem mem_adjPairs_lt {l : List ℕ} (hl : l.Pairwise (· < ·)) {p : ℕ × ℕ}
    (hp : p ∈ adjPairs l) : p.1 < p.2 ∧ p.1 ∈ l ∧ p.2 ∈ l := by
  match l with
  | [] => simp [adjPairs] at hp
  | [_] => simp [adjPairs] at hp
  | a :: b :: t =>
    simp only [adjPairs, List.mem_cons] at hp
    rw [List.pairwise_cons] at hl
    rcases hp with rfl | htail
    · exact ⟨hl.1 b (by simp), by simp, by simp⟩
    · obtain ⟨hlt, h1, h2⟩ := mem_adjPairs_lt hl.2 htail
      exact ⟨hlt, List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

theorem head_add_adjGaps_sum {l : List ℕ} (hl : l.Pairwise (· < ·)) (hne : l ≠ []) :
    l.head hne + (adjGaps l).sum = l.getLast hne := by
  match l with
  | [] => contradiction
  | [a] => simp [adjGaps, adjPairs]
  | a :: b :: t =>
    simp only [adjGaps, adjPairs, List.map_cons, List.sum_cons, List.head_cons,
      List.getLast_cons (List.cons_ne_nil b t)]
    rw [List.pairwise_cons] at hl
    have hab : a < b := hl.1 b (by simp)
    have ih := head_add_adjGaps_sum hl.2 (List.cons_ne_nil b t)
    simp only [adjGaps, List.head_cons] at ih
    omega

/-- Every value `d` occurs at most `differenceCount A d` times among adjacent gaps of
a strictly increasing list of elements of `A` (and `0` never occurs). -/
theorem adjGaps_count_le_differenceCount {A : Finset ℕ} {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (hsub : ∀ x ∈ l, x ∈ A) (d : ℕ) :
    (adjGaps l).count d ≤ if d = 0 then 0 else differenceCount A d := by
  split_ifs with hd0
  · subst hd0
    have hzero : (adjGaps l).count 0 = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      rw [adjGaps, List.mem_map] at hmem
      rcases hmem with ⟨p, hp, hpeq⟩
      have hlt := (mem_adjPairs_lt hl hp).1
      omega
    omega
  · let matching := (adjPairs l).filter (fun p => decide (p.2 - p.1 = d))
    let lefts := matching.map Prod.fst
    have hcount_eq : (adjGaps l).count d = lefts.length := by
      rw [adjGaps, List.count_eq_length_filter, List.filter_map]
      simp only [lefts, matching, List.length_map]
      congr 1
    have hsub_l : lefts.Sublist l :=
      ((List.filter_sublist).map Prod.fst).trans (adjPairs_map_fst_sublist l)
    have hnodup_l : l.Nodup := hl.imp (fun h => ne_of_lt h)
    have hnodup_lefts : lefts.Nodup := hnodup_l.sublist hsub_l
    have htoFinset : lefts.toFinset ⊆ A.filter (fun x => x + d ∈ A) := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rw [List.mem_map] at hx
      rcases hx with ⟨p, hp, rfl⟩
      rw [List.mem_filter] at hp
      have hdiff : p.2 - p.1 = d := of_decide_eq_true hp.2
      obtain ⟨hlt, h1, h2⟩ := mem_adjPairs_lt hl hp.1
      rw [Finset.mem_filter]
      refine ⟨hsub p.1 h1, ?_⟩
      have hsum : p.1 + d = p.2 := by omega
      rw [hsum]
      exact hsub p.2 h2
    calc
      (adjGaps l).count d = lefts.length := hcount_eq
      _ = lefts.toFinset.card := (List.toFinset_card_of_nodup hnodup_lefts).symm
      _ ≤ (A.filter (fun x => x + d ∈ A)).card := Finset.card_le_card htoFinset
      _ = differenceCount A d := rfl

theorem adjGaps_count_le_sub_one {A : Finset ℕ} (hA : IsLMRuler A) {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (hsub : ∀ x ∈ l, x ∈ A) (d : ℕ) :
    (adjGaps l).count d ≤ d - 1 := by
  have h1 := adjGaps_count_le_differenceCount hl hsub d
  split_ifs at h1 with hd0
  · omega
  · have hpos : 0 < d := by omega
    have h2 := (is_lm_ruler_iff A).mp hA d hpos
    omega

/-! ## Capacity-Constrained Sum Lower Bound & Rigidity -/

private theorem length_filter_le_eq_sum_count (s : List ℕ) (m : ℕ) :
    (s.filter fun x => decide (x ≤ m)).length = ∑ d ∈ Finset.range (m + 1), s.count d := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.count_cons, Finset.sum_add_distrib]
    by_cases ha : a ≤ m
    · have hfilt : (if decide (a ≤ m) = true then a :: t.filter (fun x => decide (x ≤ m))
          else t.filter (fun x => decide (x ≤ m))).length =
          (t.filter (fun x => decide (x ≤ m))).length + 1 := by
        simp [ha]
      have hmem : a ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hdelta : (∑ d ∈ Finset.range (m + 1), if (a == d) = true then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          have hne : (a == b) = false := beq_false_of_ne (Ne.symm hba)
          simp [hne]
        · intro hnot
          exact absurd hmem hnot
      rw [hfilt, ih, hdelta]
    · have hfilt : (if decide (a ≤ m) = true then a :: t.filter (fun x => decide (x ≤ m))
          else t.filter (fun x => decide (x ≤ m))).length =
          (t.filter (fun x => decide (x ≤ m))).length := by
        simp [ha]
      have hzero : (∑ d ∈ Finset.range (m + 1), if (a == d) = true then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        rw [Finset.mem_range] at hd
        have hne : (a == d) = false := beq_false_of_ne (by omega)
        simp [hne]
      rw [hfilt, ih, hzero]
      simp

private theorem index_succ_le_length_filter_le {s : List ℕ} (hs : s.Pairwise (· ≤ ·))
    {j : ℕ} (hj : j < s.length) :
    j + 1 ≤ (s.filter fun x => decide (x ≤ s[j])).length := by
  have htake_sub : (s.take (j + 1)).Sublist s := List.take_sublist (j + 1) s
  have htake_le : ∀ x ∈ s.take (j + 1), decide (x ≤ s[j]) = true := by
    intro x hx
    rw [decide_eq_true_eq]
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have htake_len : (s.take (j + 1)).length = j + 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    have hi_len : i < s.length := by omega
    rw [List.getElem_take]
    have hij : i ≤ j := by omega
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hs i j hi_len hj hlt
  have hfilt_eq : (s.take (j + 1)).filter (fun x => decide (x ≤ s[j])) = s.take (j + 1) :=
    List.filter_eq_self.mpr htake_le
  have hsub_filt : (s.take (j + 1)).Sublist (s.filter fun x => decide (x ≤ s[j])) := by
    rw [← hfilt_eq]
    exact htake_sub.filter _
  have hlen := hsub_filt.length_le
  rw [List.length_take, Nat.min_eq_left (by omega : j + 1 ≤ s.length)] at hlen
  exact hlen

private theorem list_sum_le_of_getElem_le :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length →
      (∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] ≤ l₂[i]) →
      l₁.sum ≤ l₂.sum
  | [], [], _, _ => le_rfl
  | a :: t₁, b :: t₂, hlen, hle => by
    simp only [List.sum_cons]
    have h0 : a ≤ b := hle 0 (by simp) (by simp)
    have htail : t₁.sum ≤ t₂.sum :=
      list_sum_le_of_getElem_le (by simpa using hlen) (fun i h1 h2 =>
        hle (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2))
    omega

private theorem list_eq_of_getElem_le_and_sum_eq :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length →
      (∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] ≤ l₂[i]) →
      l₁.sum = l₂.sum →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | a :: t₁, b :: t₂, hlen, hle, hsum => by
    have h0 : a ≤ b := hle 0 (by simp) (by simp)
    have htail_le : t₁.sum ≤ t₂.sum :=
      list_sum_le_of_getElem_le (by simpa using hlen) (fun i h1 h2 =>
        hle (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2))
    simp only [List.sum_cons] at hsum
    have hab : a = b := by omega
    have ht_sum : t₁.sum = t₂.sum := by omega
    have ht_eq : t₁ = t₂ :=
      list_eq_of_getElem_le_and_sum_eq (by simpa using hlen) (fun i h1 h2 =>
        hle (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2)) ht_sum
    rw [hab, ht_eq]

private theorem pairwise_le_mergeSort (g : List ℕ) :
    (g.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by
      intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (by
      intro a b
      rcases le_total a b with h | h
      · simp [h]
      · simp [h])
    g
  exact h.imp fun hab => of_decide_eq_true hab

private theorem pairwise_lt_of_pairwise_le_and_nodup {l : List ℕ}
    (hle : l.Pairwise (· ≤ ·)) (hnodup : l.Nodup) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnodup
    refine ⟨?_, ih hle.2 hnodup.2⟩
    intro b hb
    have hab : a ≤ b := hle.1 b hb
    have hne : a ≠ b := fun h => hnodup.1 (h ▸ hb)
    exact lt_of_le_of_ne hab hne

/-- Pointwise dominance: if a sorted list `s` of length `n - 1` satisfies the capacity bound
`s.count d ≤ d - 1` for every `d`, then every entry of `(gapList n).take (n - 1)` is at most
the corresponding entry of `s`. -/
theorem canonical_take_getElem_le_sorted {n : ℕ} {s : List ℕ}
    (hs_sorted : s.Pairwise (· ≤ ·))
    (_hs_len : s.length = n - 1)
    (hs_cap : ∀ d : ℕ, s.count d ≤ d - 1) :
    ∀ (j : ℕ) (h1 : j < ((gapList n).take (n - 1)).length) (h2 : j < s.length),
      ((gapList n).take (n - 1))[j] ≤ s[j] := by
  intro j h1 h2
  have hjN : j < (gapList n).length := by
    rw [List.length_take] at h1
    omega
  rw [List.getElem_take]
  have hstep1 : j + 1 ≤ (s.filter fun x => decide (x ≤ s[j])).length :=
    index_succ_le_length_filter_le hs_sorted h2
  have hstep2 : (s.filter fun x => decide (x ≤ s[j])).length ≤ (gapList (s[j] - 1)).length := by
    rw [length_filter_le_eq_sum_count, gapList_length_eq_sum_sub_one]
    exact Finset.sum_le_sum fun d _ => hs_cap d
  have hjm : j < (gapList (s[j] - 1)).length := by omega
  exact gapList_getElem_le_of_lt_length hjN hjm

/-- Capacity-constrained sum lower bound: any list `g` of length `n - 1` with `g.count d ≤ d - 1`
for all `d` has sum at least `gapLowerBound n`. -/
theorem gapLowerBound_le_sum_of_count_le {n : ℕ} {g : List ℕ}
    (hg_len : g.length = n - 1) (hg_cap : ∀ d : ℕ, g.count d ≤ d - 1) :
    gapLowerBound n ≤ g.sum := by
  let s := g.mergeSort (fun a b => decide (a ≤ b))
  have hperm : s.Perm g := List.mergeSort_perm g (fun a b => decide (a ≤ b))
  have hs_sorted : s.Pairwise (· ≤ ·) := pairwise_le_mergeSort g
  have hs_len : s.length = n - 1 := by rw [hperm.length_eq, hg_len]
  have hs_cap : ∀ d : ℕ, s.count d ≤ d - 1 := fun d => by
    rw [hperm.count_eq]
    exact hg_cap d
  have hlen_canon : ((gapList n).take (n - 1)).length = n - 1 := by
    rw [List.length_take, Nat.min_eq_left (sub_one_le_gapList_length n)]
  rw [gapLowerBound_eq_take_sum, ← hperm.sum_eq]
  exact list_sum_le_of_getElem_le (by omega) (canonical_take_getElem_le_sorted hs_sorted hs_len hs_cap)

/-! ## Tier 1 Main Theorems: Unconditional LM Ruler Diameter Lower Bound & Rigidity -/

/-- **Tier 1 Main Theorem (Sharp Diameter Lower Bound):**
For every nonempty linear-multiplicity ruler `A : Finset ℕ`,
`A.min' hne + gapLowerBound A.card ≤ A.sup id`. -/
theorem min_add_gapLowerBound_le_sup (A : Finset ℕ) (hne : A.Nonempty) (hA : IsLMRuler A) :
    A.min' hne + gapLowerBound A.card ≤ A.sup id := by
  let l := A.sort (· ≤ ·)
  have hl_sorted : l.Pairwise (· ≤ ·) := A.pairwise_sort (· ≤ ·)
  have hl_nodup : l.Nodup := A.sort_nodup (· ≤ ·)
  have hl_lt : l.Pairwise (· < ·) := pairwise_lt_of_pairwise_le_and_nodup hl_sorted hl_nodup
  have hl_len : l.length = A.card := A.length_sort (· ≤ ·)
  have hl_ne : l ≠ [] := by
    intro hempty
    have hcard : A.card = 0 := by rw [← hl_len, hempty]; rfl
    exact hne.ne_empty (Finset.card_eq_zero.mp hcard)
  have hl_mem : ∀ x ∈ l, x ∈ A := fun x hx => (A.mem_sort (· ≤ ·)).mp hx
  have hsum_eq : l.head hl_ne + (adjGaps l).sum = l.getLast hl_ne :=
    head_add_adjGaps_sum hl_lt hl_ne
  have hhead_ge : A.min' hne ≤ l.head hl_ne :=
    Finset.min'_le A (l.head hl_ne) (hl_mem _ (List.head_mem hl_ne))
  have hlast_le : l.getLast hl_ne ≤ A.sup id :=
    Finset.le_sup (f := id) (hl_mem _ (List.getLast_mem hl_ne))
  have hgap_lb : gapLowerBound A.card ≤ (adjGaps l).sum :=
    gapLowerBound_le_sum_of_count_le
      (by rw [adjGaps_length, hl_len])
      (adjGaps_count_le_sub_one hA hl_lt hl_mem)
  omega

/-- **Tier 1 Main Theorem (Unconditional LM Ruler Lower Bound):**
For EVERY linear-multiplicity ruler `A : Finset ℕ` of ANY cardinality (without even assuming
`0 ∈ A` or `1 ≤ A.card`), `gapLowerBound A.card ≤ A.sup id`. -/
theorem gapLowerBound_le_sup_of_isLMRuler (A : Finset ℕ) (hA : IsLMRuler A) :
    gapLowerBound A.card ≤ A.sup id := by
  by_cases hne : A.Nonempty
  · have h := min_add_gapLowerBound_le_sup A hne hA
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [gapLowerBound]

/-- **Tier 1 Rigidity Theorem:**
If an LM ruler `A` with `0 ∈ A` attains the exact lower bound `A.sup id = gapLowerBound A.card`,
then the adjacent gaps of `A.sort (· ≤ ·)` are a permutation of the canonical gap prefix
`(gapList A.card).take (A.card - 1)`. -/
theorem tight_lm_ruler_adjGaps_perm (A : Finset ℕ) (h0 : 0 ∈ A) (hA : IsLMRuler A)
    (htight : A.sup id = gapLowerBound A.card) :
    (adjGaps (A.sort (· ≤ ·))).Perm ((gapList A.card).take (A.card - 1)) := by
  let l := A.sort (· ≤ ·)
  have hne : A.Nonempty := ⟨0, h0⟩
  have hl_sorted : l.Pairwise (· ≤ ·) := A.pairwise_sort (· ≤ ·)
  have hl_nodup : l.Nodup := A.sort_nodup (· ≤ ·)
  have hl_lt : l.Pairwise (· < ·) := pairwise_lt_of_pairwise_le_and_nodup hl_sorted hl_nodup
  have hl_len : l.length = A.card := A.length_sort (· ≤ ·)
  have hl_ne : l ≠ [] := by
    intro hempty
    have hcard : A.card = 0 := by rw [← hl_len, hempty]; rfl
    exact hne.ne_empty (Finset.card_eq_zero.mp hcard)
  have hl_mem : ∀ x ∈ l, x ∈ A := fun x hx => (A.mem_sort (· ≤ ·)).mp hx
  have hsum_eq : l.head hl_ne + (adjGaps l).sum = l.getLast hl_ne :=
    head_add_adjGaps_sum hl_lt hl_ne
  have hlast_le : l.getLast hl_ne ≤ A.sup id :=
    Finset.le_sup (f := id) (hl_mem _ (List.getLast_mem hl_ne))
  have hg_len : (adjGaps l).length = A.card - 1 := by rw [adjGaps_length, hl_len]
  have hg_cap : ∀ d : ℕ, (adjGaps l).count d ≤ d - 1 := adjGaps_count_le_sub_one hA hl_lt hl_mem
  have hgap_lb : gapLowerBound A.card ≤ (adjGaps l).sum :=
    gapLowerBound_le_sum_of_count_le hg_len hg_cap
  have hgap_sum_eq : (adjGaps l).sum = gapLowerBound A.card := by omega
  let s := (adjGaps l).mergeSort (fun a b => decide (a ≤ b))
  have hperm : s.Perm (adjGaps l) := List.mergeSort_perm (adjGaps l) (fun a b => decide (a ≤ b))
  have hs_sorted : s.Pairwise (· ≤ ·) := pairwise_le_mergeSort (adjGaps l)
  have hs_len : s.length = A.card - 1 := by rw [hperm.length_eq, hg_len]
  have hs_cap : ∀ d : ℕ, s.count d ≤ d - 1 := fun d => by
    rw [hperm.count_eq]
    exact hg_cap d
  have hlen_canon : ((gapList A.card).take (A.card - 1)).length = A.card - 1 := by
    rw [List.length_take, Nat.min_eq_left (sub_one_le_gapList_length A.card)]
  have hs_eq : (gapList A.card).take (A.card - 1) = s :=
    list_eq_of_getElem_le_and_sum_eq (by omega)
      (canonical_take_getElem_le_sorted hs_sorted hs_len hs_cap)
      (by rw [← gapLowerBound_eq_take_sum, hperm.sum_eq, hgap_sum_eq])
  rw [hs_eq]
  exact hperm.symm

/-! ## Kernel-Verified Fast Decision Bridge & Optimal Witnesses for `n = 1..16` -/

/-- Exact attainment predicate from `lm_diameter_attains_gap_bound`. -/
def AttainsGapBound (n : ℕ) (A : Finset ℕ) : Prop :=
  0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n

/-- Computable strict-increasing check on `List ℕ`. -/
def isStrictInc : List ℕ → Bool
  | a :: b :: t => decide (a < b) && isStrictInc (b :: t)
  | _ => true

/-- Computable LM difference-multiplicity check on a list of marks up to `maxD`. -/
def checkDiffsList (L : List ℕ) (maxD : ℕ) : Bool :=
  (List.range maxD).all fun i =>
    let d := i + 1
    decide ((L.filter fun x => L.contains (x + d)).length ≤ d - 1)

private theorem pairwise_lt_of_isStrictInc :
    ∀ {L : List ℕ}, isStrictInc L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictInc h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (ih.1 x hxt)

private theorem le_getLast_of_pairwise_lt :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → (hne : L ≠ []) → ∀ {x : ℕ},
      x ∈ L → x ≤ L.getLast hne
  | [], _, hne, _, _ => absurd rfl hne
  | [a], _, _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    simp
  | a :: b :: t, hl, _, x, hx => by
    rw [List.getLast_cons (List.cons_ne_nil b t)]
    rw [List.pairwise_cons] at hl
    rw [List.mem_cons] at hx
    rcases hx with rfl | htail
    · exact le_of_lt (lt_of_lt_of_le (hl.1 b (by simp))
        (le_getLast_of_pairwise_lt hl.2 (List.cons_ne_nil b t) (by simp)))
    · exact le_getLast_of_pairwise_lt hl.2 (List.cons_ne_nil b t) htail

/-- Verified bridge: checking a sorted `List ℕ` via pure kernel `rfl` certifies `AttainsGapBound`
for the corresponding `Finset ℕ` without `Finset` reduction overhead or `native_decide`. -/
theorem attainsGapBound_of_list (n : ℕ) (L : List ℕ)
    (hinc : isStrictInc L = true)
    (hhead : L.head? = some 0)
    (hlen : L.length = n)
    (hlast : L.getLast? = some (gapLowerBound n))
    (hlm : checkDiffsList L (gapLowerBound n) = true) :
    AttainsGapBound n L.toFinset := by
  have hlt : L.Pairwise (· < ·) := pairwise_lt_of_isStrictInc hinc
  have hnodup : L.Nodup := hlt.imp fun h => ne_of_lt h
  have hne : L ≠ [] := by
    intro h
    simp [h] at hhead
  have h0_mem : 0 ∈ L.toFinset := by
    rw [List.mem_toFinset]
    cases L with
    | nil => contradiction
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact List.mem_cons_self
  have hcard : L.toFinset.card = n := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hgetLast : L.getLast hne = gapLowerBound n := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    exact Option.some.inj hlast
  have hsup : L.toFinset.sup id = gapLowerBound n := by
    apply le_antisymm
    · apply Finset.sup_le
      intro x hx
      rw [List.mem_toFinset] at hx
      rw [← hgetLast]
      exact le_getLast_of_pairwise_lt hlt hne hx
    · rw [← hgetLast]
      exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.getLast_mem hne))
  have hlm_finset : IsLMRuler L.toFinset := by
    intro d hd
    rw [hsup, Finset.mem_Icc] at hd
    rw [checkDiffsList, List.all_eq_true] at hlm
    have hi_mem : d - 1 ∈ List.range (gapLowerBound n) := List.mem_range.mpr (by omega)
    have hchk := hlm (d - 1) hi_mem
    simp only [Nat.sub_add_cancel hd.1, decide_eq_true_eq] at hchk
    have hfilt_eq : (L.filter fun x => L.contains (x + d)).toFinset =
        L.toFinset.filter fun x => x + d ∈ L.toFinset := by
      ext x
      simp [List.mem_toFinset]
    have hnodup_f : (L.filter fun x => L.contains (x + d)).Nodup := hnodup.filter _
    rw [differenceCount, ← hfilt_eq, List.toFinset_card_of_nodup hnodup_f]
    exact hchk
  exact ⟨h0_mem, hcard, hlm_finset, hsup⟩

theorem attainsGapBound_1 : AttainsGapBound 1 ([0] : List ℕ).toFinset :=
  attainsGapBound_of_list 1 [0] rfl rfl rfl rfl rfl

theorem attainsGapBound_2 : AttainsGapBound 2 ([0, 2] : List ℕ).toFinset :=
  attainsGapBound_of_list 2 [0, 2] rfl rfl rfl rfl rfl

theorem attainsGapBound_3 : AttainsGapBound 3 ([0, 2, 5] : List ℕ).toFinset :=
  attainsGapBound_of_list 3 [0, 2, 5] rfl rfl rfl rfl rfl

theorem attainsGapBound_4 : AttainsGapBound 4 ([0, 2, 5, 8] : List ℕ).toFinset :=
  attainsGapBound_of_list 4 [0, 2, 5, 8] rfl rfl rfl rfl rfl

theorem attainsGapBound_5 : AttainsGapBound 5 ([0, 2, 5, 8, 12] : List ℕ).toFinset :=
  attainsGapBound_of_list 5 [0, 2, 5, 8, 12] rfl rfl rfl rfl rfl

theorem attainsGapBound_6 : AttainsGapBound 6 ([0, 2, 5, 8, 12, 16] : List ℕ).toFinset :=
  attainsGapBound_of_list 6 [0, 2, 5, 8, 12, 16] rfl rfl rfl rfl rfl

theorem attainsGapBound_7 : AttainsGapBound 7 ([0, 2, 5, 8, 12, 16, 20] : List ℕ).toFinset :=
  attainsGapBound_of_list 7 [0, 2, 5, 8, 12, 16, 20] rfl rfl rfl rfl rfl

theorem attainsGapBound_8 : AttainsGapBound 8 ([0, 2, 5, 8, 12, 16, 20, 25] : List ℕ).toFinset :=
  attainsGapBound_of_list 8 [0, 2, 5, 8, 12, 16, 20, 25] rfl rfl rfl rfl rfl

theorem attainsGapBound_9 : AttainsGapBound 9 ([0, 2, 5, 8, 12, 16, 20, 25, 30] : List ℕ).toFinset :=
  attainsGapBound_of_list 9 [0, 2, 5, 8, 12, 16, 20, 25, 30] rfl rfl rfl rfl rfl

theorem attainsGapBound_10 : AttainsGapBound 10 ([0, 2, 5, 8, 12, 16, 20, 25, 30, 35] : List ℕ).toFinset :=
  attainsGapBound_of_list 10 [0, 2, 5, 8, 12, 16, 20, 25, 30, 35] rfl rfl rfl rfl rfl

theorem attainsGapBound_11 : AttainsGapBound 11 ([0, 2, 6, 9, 12, 16, 20, 25, 30, 35, 40] : List ℕ).toFinset :=
  attainsGapBound_of_list 11 [0, 2, 6, 9, 12, 16, 20, 25, 30, 35, 40] rfl rfl rfl rfl rfl

theorem attainsGapBound_12 : AttainsGapBound 12 ([0, 2, 6, 9, 12, 16, 20, 25, 30, 35, 40, 46] : List ℕ).toFinset :=
  attainsGapBound_of_list 12 [0, 2, 6, 9, 12, 16, 20, 25, 30, 35, 40, 46] rfl rfl rfl rfl rfl

theorem attainsGapBound_13 : AttainsGapBound 13 ([0, 2, 6, 9, 12, 16, 20, 25, 30, 35, 40, 46, 52] : List ℕ).toFinset :=
  attainsGapBound_of_list 13 [0, 2, 6, 9, 12, 16, 20, 25, 30, 35, 40, 46, 52] rfl rfl rfl rfl rfl

theorem attainsGapBound_14 : AttainsGapBound 14 ([0, 2, 6, 9, 12, 16, 20, 25, 30, 35, 40, 46, 52, 58] : List ℕ).toFinset :=
  attainsGapBound_of_list 14 [0, 2, 6, 9, 12, 16, 20, 25, 30, 35, 40, 46, 52, 58] rfl rfl rfl rfl rfl

theorem attainsGapBound_15 : AttainsGapBound 15 ([0, 2, 6, 9, 13, 16, 20, 25, 30, 35, 40, 46, 52, 58, 64] : List ℕ).toFinset :=
  attainsGapBound_of_list 15 [0, 2, 6, 9, 13, 16, 20, 25, 30, 35, 40, 46, 52, 58, 64] rfl rfl rfl rfl rfl

theorem attainsGapBound_16 : AttainsGapBound 16 ([0, 6, 12, 18, 24, 30, 35, 40, 45, 49, 53, 56, 60, 63, 68, 70] : List ℕ).toFinset :=
  attainsGapBound_of_list 16 [0, 6, 12, 18, 24, 30, 35, 40, 45, 49, 53, 56, 60, 63, 68, 70] rfl rfl rfl rfl rfl

/-- **Tier 2 Bounded Attainment Certificate:**
For every `n` with `1 ≤ n ≤ 16`, there exists an LM ruler `A` with `0 ∈ A`, `A.card = n`,
and diameter `A.sup id = gapLowerBound n`. (The general conjecture `lm_diameter_attains_gap_bound`
for all `n ≥ 1` remains open.) -/
theorem lm_diameter_attains_gap_bound_le_sixteen :
    ∀ n : ℕ, 1 ≤ n → n ≤ 16 →
      ∃ A : Finset ℕ, 0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n := by
  intro n h1 h16
  interval_cases n
  · exact ⟨_, attainsGapBound_1⟩
  · exact ⟨_, attainsGapBound_2⟩
  · exact ⟨_, attainsGapBound_3⟩
  · exact ⟨_, attainsGapBound_4⟩
  · exact ⟨_, attainsGapBound_5⟩
  · exact ⟨_, attainsGapBound_6⟩
  · exact ⟨_, attainsGapBound_7⟩
  · exact ⟨_, attainsGapBound_8⟩
  · exact ⟨_, attainsGapBound_9⟩
  · exact ⟨_, attainsGapBound_10⟩
  · exact ⟨_, attainsGapBound_11⟩
  · exact ⟨_, attainsGapBound_12⟩
  · exact ⟨_, attainsGapBound_13⟩
  · exact ⟨_, attainsGapBound_14⟩
  · exact ⟨_, attainsGapBound_15⟩
  · exact ⟨_, attainsGapBound_16⟩

end Wave13.LinearMultiplicityRulersBounds

#print axioms Wave13.LinearMultiplicityRulersBounds.min_add_gapLowerBound_le_sup
#print axioms Wave13.LinearMultiplicityRulersBounds.gapLowerBound_le_sup_of_isLMRuler
#print axioms Wave13.LinearMultiplicityRulersBounds.tight_lm_ruler_adjGaps_perm
#print axioms Wave13.LinearMultiplicityRulersBounds.gapLowerBound_triangular
#print axioms Wave13.LinearMultiplicityRulersBounds.gapLowerBound_piecewise
#print axioms Wave13.LinearMultiplicityRulersBounds.lm_diameter_attains_gap_bound_le_sixteen
