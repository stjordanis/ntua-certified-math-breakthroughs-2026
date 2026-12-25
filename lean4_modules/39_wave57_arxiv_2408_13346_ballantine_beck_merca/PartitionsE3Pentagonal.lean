import PartitionsE3Core
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Euler's Pentagonal Number Theorem, `D(n)` Recurrence, and Divisor-Sum Identity

Proves:
1. **Franklin's Involution (`euler_pentagonal_sum`):**
   `∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card = pentCoeff n`
2. **Exact `D(n)` Pentagonal Recurrence (`D_pentagonal_recurrence`):**
   via Mathlib's `Nat.Partition.hasProd_genFun` and `Glaisher.lean`, giving the exact
   `O(sqrt n)` recurrence used to certify `D[0..1000]`.
3. **Euler's Odd-Divisor-Sum Identity (`euler_divisor_sum_D`):**
   `n * D n = ∑ s ∈ Finset.Icc 1 n, sigmaOdd s * D (n - s)`
   used by our 2-exponential bridge on `[1000, 2400]`.
-/

namespace Arxiv.«2408.13346»

open Finset Nat PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Section 1: Generalized Pentagonal Numbers & Franklin's Involution -/

/-- Lower generalized pentagonal number `g₁ k = k * (3 * k - 1) / 2`. -/
def gPent1 (k : ℕ) : ℕ := k * (3 * k - 1) / 2

/-- Upper generalized pentagonal number `g₂ k = k * (3 * k + 1) / 2`. -/
def gPent2 (k : ℕ) : ℕ := k * (3 * k + 1) / 2

lemma two_mul_gPent1 (k : ℕ) : 2 * gPent1 k = k * (3 * k - 1) := by
  unfold gPent1
  have heven : 2 ∣ k * (3 * k - 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) - 1), by ring⟩
    · refine ⟨(2 * m + 1) * (3 * m + 1), ?_⟩
      have hsub : 3 * (2 * m + 1) - 1 = 2 * (3 * m + 1) := by omega
      rw [hsub]; ring
  exact Nat.mul_div_cancel' heven

lemma two_mul_gPent2 (k : ℕ) : 2 * gPent2 k = k * (3 * k + 1) := by
  unfold gPent2
  have heven : 2 ∣ k * (3 * k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  exact Nat.mul_div_cancel' heven

lemma gPent1_lt_gPent2 {k : ℕ} (hk : 1 ≤ k) : gPent1 k < gPent2 k := by
  have h1 := two_mul_gPent1 k
  have h2 := two_mul_gPent2 k
  have hlt : k * (3 * k - 1) < k * (3 * k + 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

lemma gPent2_lt_gPent1_succ (k : ℕ) : gPent2 k < gPent1 (k + 1) := by
  have h2 := two_mul_gPent2 k
  have h1 := two_mul_gPent1 (k + 1)
  have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
  rw [hsub] at h1
  nlinarith

lemma gPent1_strictMono : StrictMono gPent1 := by
  intro a b hab
  induction hab with
  | refl =>
    by_cases ha : a = 0
    · subst ha; decide
    · exact lt_trans (gPent1_lt_gPent2 (by omega)) (gPent2_lt_gPent1_succ a)
  | @step c hac ih =>
    exact lt_trans ih (by
      by_cases hc : c = 0
      · subst hc; decide
      · exact lt_trans (gPent1_lt_gPent2 (by omega)) (gPent2_lt_gPent1_succ c))

lemma gPent2_strictMono : StrictMono gPent2 := by
  intro a b hab
  induction hab with
  | refl => exact lt_trans (gPent2_lt_gPent1_succ a) (gPent1_lt_gPent2 (by omega))
  | @step c hac ih => exact lt_trans ih (lt_trans (gPent2_lt_gPent1_succ c) (gPent1_lt_gPent2 (by omega)))

lemma gPent1_ne_gPent2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : gPent1 a ≠ gPent2 b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have := lt_trans (gPent1_lt_gPent2 ha) (gPent2_strictMono hlt); omega
  · exact (gPent1_lt_gPent2 ha).ne
  · have hle : b + 1 ≤ a := hgt
    have := lt_of_lt_of_le (gPent2_lt_gPent1_succ b) (gPent1_strictMono.monotone hle)
    omega

/-- Coefficient of `X^n` in `∏_{k≥1} (1 - X^k)`. -/
def pentCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1
  else
    ∑ k ∈ Finset.Icc 1 n,
      ((if gPent1 k = n then (-1 : ℤ) ^ k else 0) +
       (if gPent2 k = n then (-1 : ℤ) ^ k else 0))

/-- The finite set of distinct-part subsets of `{1..n}` with sum `n`. -/
def DistFinset (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 n).powerset).filter (fun A => A.sum id = n)

/-- Bijection between `Nat.Partition.distincts n` and `DistFinset n`. -/
lemma sum_distincts_eq_sum_DistFinset (n : ℕ) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card =
      ∑ A ∈ DistFinset n, (-1 : ℤ) ^ A.card := by
  refine Finset.sum_bij (fun p _ => p.parts.toFinset) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd := mem_distincts_iff.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      have hxp := Multiset.mem_toFinset.mp hx
      refine Finset.mem_Icc.mpr ⟨p.parts_pos hxp, ?_⟩
      have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hxp
      rw [p.parts_sum] at hle; exact hle
    · have hval : p.parts.toFinset.val = p.parts := by
        ext x
        by_cases hx : x ∈ p.parts
        · rw [Multiset.count_eq_one_of_mem hnd hx,
            Multiset.count_eq_one_of_mem p.parts.toFinset.nodup (Multiset.mem_toFinset.mpr hx)]
        · rw [Multiset.count_eq_zero.mpr hx,
            Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hx)]
      rw [show p.parts.toFinset.sum id = fsum p.parts.toFinset from rfl, fsum_eq_val_sum, hval, p.parts_sum]
  · intro p1 hp1 p2 hp2 heq
    have hnd1 := mem_distincts_iff.mp hp1
    have hnd2 := mem_distincts_iff.mp hp2
    ext : 1
    ext x
    by_cases hx : x ∈ p1.parts
    · have hx2 : x ∈ p2.parts := Multiset.mem_toFinset.mp (heq ▸ Multiset.mem_toFinset.mpr hx)
      rw [Multiset.count_eq_one_of_mem hnd1 hx, Multiset.count_eq_one_of_mem hnd2 hx2]
    · have hx2 : x ∉ p2.parts := fun h => hx (Multiset.mem_toFinset.mp (heq.symm ▸ Multiset.mem_toFinset.mpr h))
      rw [Multiset.count_eq_zero.mpr hx, Multiset.count_eq_zero.mpr hx2]
  · intro A hA
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hsum := (Finset.mem_filter.mp hA).2
    refine ⟨⟨A.val, by intro x hx; exact (Finset.mem_Icc.mp (hsub hx)).1,
      by rw [← fsum_eq_val_sum A]; exact hsum⟩,
      mem_distincts_iff.mpr A.nodup, ?_⟩
    ext x; simp
  · intro p hp
    have hnd := mem_distincts_iff.mp hp
    rw [Multiset.toFinset_card_of_nodup hnd]

/-- Length of the top consecutive run ending at `M = A.max'`. -/
def topRun (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then
    let M := A.max' h
    ((Finset.range (M + 2)).filter (fun j => ∀ i < j, M - i ∈ A)).max'
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun i hi => by
        have : i = 0 := by omega
        subst this; simpa using Finset.max'_mem A h⟩⟩
  else 0

lemma topRun_spec {A : Finset ℕ} (hne : A.Nonempty) (hpos : ∀ x ∈ A, 0 < x) :
    let M := A.max' hne
    let t := topRun A
    1 ≤ t ∧ t ≤ M ∧ t ≤ A.card ∧ (∀ i < t, M - i ∈ A) ∧ M - t ∉ A := by
  dsimp only
  set M := A.max' hne
  set S := (Finset.range (M + 2)).filter (fun j => ∀ i < j, M - i ∈ A)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun i hi => by
    have : i = 0 := by omega
    subst this; simpa using Finset.max'_mem A hne⟩
  have ht_eq : topRun A = S.max' ⟨1, h1S⟩ := by
    unfold topRun; rw [dif_pos hne]
  set t := topRun A
  have htS : t ∈ S := by rw [ht_eq]; exact Finset.max'_mem S ⟨1, h1S⟩
  have ht_ge1 : 1 ≤ t := by rw [ht_eq]; exact Finset.le_max' S 1 h1S
  have hall : ∀ i < t, M - i ∈ A := (Finset.mem_filter.mp htS).2
  have ht_leM : t ≤ M := by
    by_contra hgt
    push Not at hgt
    have h0in : M - M ∈ A := hall M hgt
    have := hpos 0 (by simpa using h0in); omega
  have hnot : M - t ∉ A := by
    intro hmem
    have ht_ltM : t < M := by
      have := hpos (M - t) hmem; omega
    have hsuccS : t + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun i hi => ?_⟩
      by_cases hit : i < t
      · exact hall i hit
      · have : i = t := by omega
        subst this; exact hmem
    have hle : t + 1 ≤ S.max' ⟨1, h1S⟩ := Finset.le_max' S (t + 1) hsuccS
    rw [← ht_eq] at hle
    omega
  have ht_le_card : t ≤ A.card := by
    have hinj : Finset.Icc (M + 1 - t) M ⊆ A := by
      intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
      have hi : M - x < t := by omega
      have heq : M - (M - x) = x := by omega
      rw [← heq]; exact hall (M - x) hi
    have hc := Finset.card_le_card hinj
    rw [Nat.card_Icc] at hc; omega
  exact ⟨ht_ge1, ht_leM, ht_le_card, hall, hnot⟩

/-- Characterize `topRun A = t` directly! -/
lemma topRun_eq_iff {A : Finset ℕ} (hne : A.Nonempty) (hpos : ∀ x ∈ A, 0 < x) (k : ℕ) :
    topRun A = k ↔ (1 ≤ k ∧ (∀ i < k, A.max' hne - i ∈ A) ∧ A.max' hne - k ∉ A) := by
  obtain ⟨ht1, htM, _, hall, hnot⟩ := topRun_spec hne hpos
  constructor
  · rintro rfl; exact ⟨ht1, hall, hnot⟩
  · rintro ⟨hk1, hkall, hknot⟩
    by_contra hne_k
    rcases lt_or_gt_of_ne hne_k with hlt | hgt
    · exact hnot (hkall (topRun A) hlt)
    · exact hknot (hall k hgt)

/-- Fixed points of Franklin's involution: `Fix1 k = {k, ..., 2k-1}` and `Fix2 k = {k+1, ..., 2k}`. -/
def isFix1 (A : Finset ℕ) : Prop :=
  ∃ h : A.Nonempty, A.card = topRun A ∧ A.min' h = topRun A

def isFix2 (A : Finset ℕ) : Prop :=
  ∃ h : A.Nonempty, A.card = topRun A ∧ A.min' h = topRun A + 1

instance (A : Finset ℕ) : Decidable (isFix1 A) := by
  unfold isFix1; by_cases h : A.Nonempty
  · exact decidable_of_iff (A.card = topRun A ∧ A.min' h = topRun A) ⟨fun p => ⟨h, p⟩, fun ⟨_, p⟩ => p⟩
  · exact isFalse (fun ⟨h', _⟩ => h h')

instance (A : Finset ℕ) : Decidable (isFix2 A) := by
  unfold isFix2; by_cases h : A.Nonempty
  · exact decidable_of_iff (A.card = topRun A ∧ A.min' h = topRun A + 1) ⟨fun p => ⟨h, p⟩, fun ⟨_, p⟩ => p⟩
  · exact isFalse (fun ⟨h', _⟩ => h h')

lemma fix1_eq_Ico {A : Finset ℕ} (hpos : ∀ x ∈ A, 0 < x) (hf : isFix1 A) :
    A = Finset.Ico (topRun A) (2 * topRun A) := by
  obtain ⟨hne, hcard, hmin⟩ := hf
  obtain ⟨ht1, htM, _, hall, _⟩ := topRun_spec hne hpos
  set M := A.max' hne
  set t := topRun A
  have hsub : Finset.Icc (M + 1 - t) M ⊆ A := by
    intro x hx; rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
    have : M - (M - x) = x := by omega
    rw [← this]; exact hall (M - x) (by omega)
  have hEq : A = Finset.Icc (M + 1 - t) M :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Icc]; omega)).symm
  have hmin_eq : M + 1 - t = t := by
    have h1 : M + 1 - t ∈ A := hEq ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle1 : A.min' hne ≤ M + 1 - t := Finset.min'_le A _ h1
    rw [hmin] at hle1
    have h2 : t ∈ Finset.Icc (M + 1 - t) M := by rw [← hEq, ← hmin]; exact Finset.min'_mem A hne
    have hle2 : M + 1 - t ≤ t := (Finset.mem_Icc.mp h2).1
    omega
  rw [hEq]; ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

lemma fix2_eq_Ico {A : Finset ℕ} (hpos : ∀ x ∈ A, 0 < x) (hf : isFix2 A) :
    A = Finset.Ico (topRun A + 1) (2 * topRun A + 1) := by
  obtain ⟨hne, hcard, hmin⟩ := hf
  obtain ⟨ht1, htM, _, hall, _⟩ := topRun_spec hne hpos
  set M := A.max' hne
  set t := topRun A
  have hsub : Finset.Icc (M + 1 - t) M ⊆ A := by
    intro x hx; rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
    have : M - (M - x) = x := by omega
    rw [← this]; exact hall (M - x) (by omega)
  have hEq : A = Finset.Icc (M + 1 - t) M :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Icc]; omega)).symm
  have hmin_eq : M + 1 - t = t + 1 := by
    have h1 : M + 1 - t ∈ A := hEq ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle1 : A.min' hne ≤ M + 1 - t := Finset.min'_le A _ h1
    rw [hmin] at hle1
    have h2 : t + 1 ∈ Finset.Icc (M + 1 - t) M := by rw [← hEq, ← hmin]; exact Finset.min'_mem A hne
    have hle2 : M + 1 - t ≤ t + 1 := (Finset.mem_Icc.mp h2).1
    omega
  rw [hEq]; ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

lemma sum_Ico_fix1 (k : ℕ) : (Finset.Ico k (2 * k)).sum id = gPent1 k := by
  have h2 : 2 * ∑ x ∈ Finset.Ico k (2 * k), x = k * (3 * k - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; decide
      · have hsplit : Finset.Ico (k + 1) (2 * (k + 1)) =
            insert (2 * k + 1) (insert (2 * k) ((Finset.Ico k (2 * k)).erase k)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_erase]; omega
        rw [hsplit]
        have hk_in : k ∈ Finset.Ico k (2 * k) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        have h2k_not : 2 * k ∉ (Finset.Ico k (2 * k)).erase k := by simp
        have h2k1_not : 2 * k + 1 ∉ insert (2 * k) ((Finset.Ico k (2 * k)).erase k) := by
          simp
        rw [Finset.sum_insert h2k1_not, Finset.sum_insert h2k_not]
        have herase := Finset.add_sum_erase (Finset.Ico k (2 * k)) (fun x => x) hk_in
        have hsub1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
        have hsub0 : 1 ≤ 3 * k := by omega
        rw [hsub1]
        zify [hsub0] at ih herase ⊢
        linarith
  have h1 := two_mul_gPent1 k
  change (∑ x ∈ Finset.Ico k (2 * k), x) = gPent1 k
  omega

lemma sum_Ico_fix2 (k : ℕ) : (Finset.Ico (k + 1) (2 * k + 1)).sum id = gPent2 k := by
  have h2 : 2 * ∑ x ∈ Finset.Ico (k + 1) (2 * k + 1), x = k * (3 * k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; decide
      · have hsplit : Finset.Ico (k + 1 + 1) (2 * (k + 1) + 1) =
            insert (2 * k + 2) (insert (2 * k + 1) ((Finset.Ico (k + 1) (2 * k + 1)).erase (k + 1))) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_erase]; omega
        rw [hsplit]
        have hk_in : k + 1 ∈ Finset.Ico (k + 1) (2 * k + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        have h2k1_not : 2 * k + 1 ∉ (Finset.Ico (k + 1) (2 * k + 1)).erase (k + 1) := by simp
        have h2k2_not : 2 * k + 2 ∉ insert (2 * k + 1) ((Finset.Ico (k + 1) (2 * k + 1)).erase (k + 1)) := by
          simp
        rw [Finset.sum_insert h2k2_not, Finset.sum_insert h2k1_not]
        have herase := Finset.add_sum_erase (Finset.Ico (k + 1) (2 * k + 1)) (fun x => x) hk_in
        linarith
  have h1 := two_mul_gPent2 k
  change (∑ x ∈ Finset.Ico (k + 1) (2 * k + 1), x) = gPent2 k
  omega

/-- Franklin's involution on non-fixed `A ∈ DistFinset n` (`n ≥ 1`). -/
def franklin (A : Finset ℕ) : Finset ℕ :=
  if h : A.Nonempty then
    if isFix1 A ∨ isFix2 A then A
    else
      let s := A.min' h
      let M := A.max' h
      let t := topRun A
      if s ≤ t then
        insert (M + 1) ((A.erase s).erase (M - s + 1))
      else
        insert t (insert (M - t) (A.erase M))
  else A

/-- All key properties of Franklin's involution on non-fixed `A ∈ DistFinset n` (`n ≥ 1`). -/
lemma franklin_props {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (hA : A ∈ DistFinset n)
    (hnotfix : ¬ isFix1 A ∧ ¬ isFix2 A) :
    franklin A ∈ DistFinset n ∧
    ¬ isFix1 (franklin A) ∧ ¬ isFix2 (franklin A) ∧
    franklin (franklin A) = A ∧
    (-1 : ℤ) ^ (franklin A).card = -((-1 : ℤ) ^ A.card) := by
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hsum := (Finset.mem_filter.mp hA).2
  have hpos : ∀ x ∈ A, 0 < x := fun x hx => (Finset.mem_Icc.mp (hsub hx)).1
  have hne : A.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hsum; simp at hsum; omega
  obtain ⟨ht1, htM, htcard, hall, hnot⟩ := topRun_spec hne hpos
  set s := A.min' hne
  set M := A.max' hne
  set t := topRun A
  have hs_mem : s ∈ A := Finset.min'_mem A hne
  have hM_mem : M ∈ A := Finset.max'_mem A hne
  have hs_pos : 1 ≤ s := hpos s hs_mem
  have htop_sub : Finset.Icc (M + 1 - t) M ⊆ A := by
    intro x hx; rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
    have : M - (M - x) = x := by omega
    rw [← this]; exact hall (M - x) (by omega)
  have hs_le_bot : s ≤ M + 1 - t := Finset.min'_le A _ (htop_sub (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hf_def : franklin A = if s ≤ t then insert (M + 1) ((A.erase s).erase (M - s + 1))
      else insert t (insert (M - t) (A.erase M)) := by
    simp [franklin, hne, hnotfix.1, hnotfix.2, s, M, t]
  by_cases hst : s ≤ t
  · -- Move 1: `s ≤ t`, not `Fix1`
    have hs_lt_bot : s < M - s + 1 := by
      by_contra hge
      push Not at hge
      -- `s ≤ M + 1 - t ≤ M + 1 - s`, so `s = M + 1 - s` and `s = t` and `A = Icc s M`!
      have hst_eq : s = t := by omega
      have hM_eq : M = 2 * t - 1 := by omega
      have hA_eq : A = Finset.Icc (M + 1 - t) M := by
        refine Finset.Subset.antisymm (fun x hx => Finset.mem_Icc.mpr ⟨?_, Finset.le_max' A x hx⟩) htop_sub
        have := Finset.min'_le A x hx; omega
      have hcard_eq : A.card = t := by rw [hA_eq, Nat.card_Icc]; omega
      exact hnotfix.1 ⟨hne, hcard_eq, hst_eq⟩
    set B := insert (M + 1) ((A.erase s).erase (M - s + 1))
    have hB_eq : franklin A = B := by rw [hf_def, if_pos hst]
    have hMs1_mem : M - s + 1 ∈ A := by
      have : M - (s - 1) = M - s + 1 := by omega
      rw [← this]; exact hall (s - 1) (by omega)
    have hMs1_in_er : M - s + 1 ∈ A.erase s :=
      Finset.mem_erase.mpr ⟨by omega, hMs1_mem⟩
    have hM1_not : M + 1 ∉ (A.erase s).erase (M - s + 1) := by
      intro hm
      have := Finset.le_max' A (M + 1) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      omega
    have hB_sum : B.sum id = n := by
      have hsum' : ∑ x ∈ A, x = n := hsum
      change ∑ x ∈ B, x = n
      dsimp only [B]
      rw [Finset.sum_insert hM1_not]
      have h1 := Finset.add_sum_erase (A.erase s) (fun x => x) hMs1_in_er
      have h2 := Finset.add_sum_erase A (fun x => x) hs_mem
      omega
    have hB_pos : ∀ x ∈ B, 0 < x := fun x hx => by
      simp only [B, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨_, _, hxA⟩
      · omega
      · exact hpos x hxA
    have hB_in : B ∈ DistFinset n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => Finset.mem_Icc.mpr ⟨hB_pos x hx, ?_⟩, hB_sum⟩
      have hle : x ≤ B.sum id := Finset.single_le_sum (f := id) (fun y _ => Nat.zero_le y) hx
      omega
    have hB_card : B.card + 1 = A.card := by
      rw [Finset.card_insert_of_notMem hM1_not, Finset.card_erase_of_mem hMs1_in_er,
        Finset.card_erase_of_mem hs_mem]
      have : 2 ≤ A.card := by
        have hpair : ({s, M - s + 1} : Finset ℕ) ⊆ A := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card hpair
        rw [Finset.card_pair (by omega)] at this; exact this
      omega
    have hB_ne : B.Nonempty := ⟨M + 1, Finset.mem_insert_self _ _⟩
    have hB_max : B.max' hB_ne = M + 1 := by
      refine le_antisymm (Finset.max'_le B hB_ne (M + 1) fun x hx => ?_)
        (Finset.le_max' B (M + 1) (Finset.mem_insert_self _ _))
      simp only [B, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨_, _, hxA⟩
      · exact le_rfl
      · have := Finset.le_max' A x hxA; omega
    have hB_top : topRun B = s := by
      rw [topRun_eq_iff hB_ne hB_pos, hB_max]
      refine ⟨hs_pos, fun i hi => ?_, ?_⟩
      · by_cases hi0 : i = 0
        · subst hi0; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, ?_⟩⟩
          have : M + 1 - i = M - (i - 1) := by omega
          rw [this]; exact hall (i - 1) (by omega)
      · have hsub_eq : M + 1 - s = M - s + 1 := by omega
        rw [hsub_eq]
        simp only [B, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨by omega, fun h => h.1 rfl⟩
    have hB_min_gt : s < B.min' hB_ne := by
      set x := B.min' hB_ne
      have hm : x ∈ B := Finset.min'_mem B hB_ne
      simp only [B, Finset.mem_insert, Finset.mem_erase] at hm
      rcases hm with h | ⟨_, hxs, hxA⟩
      · omega
      · have := Finset.min'_le A x hxA; omega
    have hB_notfix1 : ¬ isFix1 B := fun ⟨hne', _, hm⟩ => by
      have : B.min' hne' = B.min' hB_ne := rfl
      rw [this, hB_top] at hm; omega
    have hB_notfix2 : ¬ isFix2 B := fun ⟨hne', hcard', hmin'⟩ => by
      have hB_Ico := fix2_eq_Ico hB_pos ⟨hne', hcard', hmin'⟩
      rw [hB_top] at hB_Ico
      have hmax_Ico : M + 1 = 2 * s := by
        have h1 : M + 1 ∈ Finset.Ico (s + 1) (2 * s + 1) := hB_Ico ▸ (Finset.mem_insert_self _ _)
        have h2 : 2 * s ∈ B := hB_Ico ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hle1 := (Finset.mem_Ico.mp h1).2
        have hle2 : 2 * s ≤ M + 1 := by rw [← hB_max]; exact Finset.le_max' B _ h2
        omega
      omega
    have hinv : franklin B = A := by
      have hnot_le : ¬ B.min' hB_ne ≤ topRun B := by rw [hB_top]; omega
      rw [franklin, dif_pos hB_ne, if_neg (not_or.mpr ⟨hB_notfix1, hB_notfix2⟩),
        if_neg hnot_le, hB_top, hB_max]
      have hsub_eq : M + 1 - s = M - s + 1 := by omega
      rw [hsub_eq]
      ext x
      simp only [B, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨_, rfl | ⟨_, _, hxA⟩⟩)
        · exact hs_mem
        · exact hMs1_mem
        · exact absurd rfl ‹_›
        · exact hxA
      · intro hxA
        by_cases hxs : x = s
        · exact Or.inl hxs
        · by_cases hxM : x = M - s + 1
          · exact Or.inr (Or.inl hxM)
          · refine Or.inr (Or.inr ⟨?_, Or.inr ⟨hxM, hxs, hxA⟩⟩)
            have := Finset.le_max' A x hxA; omega
    have hsign : (-1 : ℤ) ^ B.card = -((-1 : ℤ) ^ A.card) := by
      rw [← hB_card, pow_succ]; ring
    rw [hB_eq]
    exact ⟨hB_in, hB_notfix1, hB_notfix2, hinv, hsign⟩
  · -- Move 2: `t < s`, not `Fix2`
    push Not at hst
    have ht_lt_Mt : t < M - t := by
      by_contra hge
      push Not at hge
      -- `t < s ≤ M + 1 - t ≤ t + 1`, so `s = t + 1`, `M = 2*t`, `A = Icc (t+1) (2*t)` -> `Fix2`!
      have hs_eq : s = t + 1 := by omega
      have hM_eq : M = 2 * t := by omega
      have hA_eq : A = Finset.Icc (M + 1 - t) M := by
        refine Finset.Subset.antisymm (fun x hx => Finset.mem_Icc.mpr ⟨?_, Finset.le_max' A x hx⟩) htop_sub
        have := Finset.min'_le A x hx; omega
      have hcard_eq : A.card = t := by rw [hA_eq, Nat.card_Icc]; omega
      exact hnotfix.2 ⟨hne, hcard_eq, hs_eq⟩
    set B := insert t (insert (M - t) (A.erase M))
    have hB_eq : franklin A = B := by rw [hf_def, if_neg (by omega)]
    have hMt_not : M - t ∉ A.erase M := fun hm => hnot (Finset.mem_of_mem_erase hm)
    have ht_not : t ∉ insert (M - t) (A.erase M) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      refine ⟨by omega, fun h => ?_⟩
      have := Finset.min'_le A t h.2; omega
    have hB_sum : B.sum id = n := by
      have hsum' : ∑ x ∈ A, x = n := hsum
      change ∑ x ∈ B, x = n
      dsimp only [B]
      rw [Finset.sum_insert ht_not, Finset.sum_insert hMt_not]
      have h1 := Finset.add_sum_erase A (fun x => x) hM_mem
      omega
    have hB_pos : ∀ x ∈ B, 0 < x := fun x hx => by
      simp only [B, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨_, hxA⟩
      · omega
      · omega
      · exact hpos x hxA
    have hB_in : B ∈ DistFinset n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => Finset.mem_Icc.mpr ⟨hB_pos x hx, ?_⟩, hB_sum⟩
      have hle : x ≤ B.sum id := Finset.single_le_sum (f := id) (fun y _ => Nat.zero_le y) hx
      omega
    have hB_card : B.card = A.card + 1 := by
      rw [Finset.card_insert_of_notMem ht_not, Finset.card_insert_of_notMem hMt_not,
        Finset.card_erase_of_mem hM_mem]
      have : 1 ≤ A.card := Finset.card_pos.mpr hne
      omega
    have hB_ne : B.Nonempty := ⟨t, Finset.mem_insert_self _ _⟩
    have hB_min : B.min' hB_ne = t := by
      refine le_antisymm (Finset.min'_le B t (Finset.mem_insert_self _ _))
        (Finset.le_min' B hB_ne t fun x hx => ?_)
      simp only [B, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨_, hxA⟩
      · exact le_rfl
      · omega
      · have := Finset.min'_le A x hxA; omega
    have hB_max : B.max' hB_ne = M - 1 := by
      have hM1_mem : M - 1 ∈ B := by
        by_cases ht1_eq : t = 1
        · dsimp only [B]; rw [← ht1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
          refine Finset.mem_erase.mpr ⟨by omega, hall 1 (by omega)⟩
      refine le_antisymm (Finset.max'_le B hB_ne (M - 1) fun x hx => ?_)
        (Finset.le_max' B (M - 1) hM1_mem)
      simp only [B, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨hxM, hxA⟩
      · omega
      · omega
      · have := Finset.le_max' A x hxA; omega
    have hB_top_ge : t ≤ topRun B := by
      -- Every `M - 1 - i` for `i < t` is in `B`!
      have hall_B : ∀ i < t, B.max' hB_ne - i ∈ B := by
        intro i hi
        rw [hB_max]
        by_cases hit : i + 1 = t
        · have : M - 1 - i = M - t := by omega
          rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
          refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
          have : M - 1 - i = M - (i + 1) := by omega
          rw [this]; exact hall (i + 1) (by omega)
      by_contra hlt
      push Not at hlt
      obtain ⟨_, _, _, _, hnotB⟩ := topRun_spec hB_ne hB_pos
      exact hnotB (hall_B (topRun B) hlt)
    have hB_notfix1 : ¬ isFix1 B := fun ⟨hne', hcard', hmin'⟩ => by
      have : B.min' hne' = t := hB_min
      rw [this] at hmin'
      omega
    have hB_notfix2 : ¬ isFix2 B := fun ⟨hne', _, hmin'⟩ => by
      have : B.min' hne' = t := hB_min
      rw [this] at hmin'
      omega
    have hinv : franklin B = A := by
      have hle : B.min' hB_ne ≤ topRun B := by rw [hB_min]; exact hB_top_ge
      rw [franklin, dif_pos hB_ne, if_neg (not_or.mpr ⟨hB_notfix1, hB_notfix2⟩),
        if_pos hle, hB_min, hB_max]
      have hM1 : M - 1 + 1 = M := by omega
      have hsub1 : M - 1 - t + 1 = M - t := by omega
      rw [hM1, hsub1]
      ext x
      simp only [B, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, _, rfl | rfl | ⟨_, hxA⟩⟩)
        · exact hM_mem
        · exact absurd rfl ‹_›
        · exact absurd rfl ‹_›
        · exact hxA
      · intro hxA
        by_cases hxM : x = M
        · exact Or.inl hxM
        · refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨hxM, hxA⟩)⟩
          · intro heq; rw [heq] at hxA; exact hnot hxA
          · intro heq; rw [heq] at hxA; have := Finset.min'_le A t hxA; omega
    have hsign : (-1 : ℤ) ^ B.card = -((-1 : ℤ) ^ A.card) := by
      rw [hB_card, pow_succ]; ring
    rw [hB_eq]
    exact ⟨hB_in, hB_notfix1, hB_notfix2, hinv, hsign⟩

/-- **Euler's Pentagonal Number Theorem (via Franklin's Involution):**
`∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card = pentCoeff n`. -/
theorem euler_pentagonal_sum (n : ℕ) :
    ∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card = pentCoeff n := by
  rw [sum_distincts_eq_sum_DistFinset]
  by_cases hn0 : n = 0
  · subst hn0
    have hEq : DistFinset 0 = {∅} := by
      ext A; simp only [DistFinset, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, _⟩
        have hIcc : Finset.Icc 1 0 = ∅ := rfl
        rw [hIcc, Finset.subset_empty] at hsub; exact hsub
      · rintro rfl; simp
    rw [hEq, Finset.sum_singleton]
    simp [pentCoeff]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let Fix := (DistFinset n).filter (fun A => isFix1 A ∨ isFix2 A)
    let Mov := (DistFinset n).filter (fun A => ¬ (isFix1 A ∨ isFix2 A))
    have hsplit : ∑ A ∈ DistFinset n, (-1 : ℤ) ^ A.card =
        (∑ A ∈ Fix, (-1 : ℤ) ^ A.card) + (∑ A ∈ Mov, (-1 : ℤ) ^ A.card) := by
      rw [← Finset.sum_filter_add_sum_filter_not (DistFinset n) (fun A => isFix1 A ∨ isFix2 A)]
    -- Sum over `Mov` cancels to `0` by Franklin's sign-reversing involution!
    have hMov_zero : ∑ A ∈ Mov, (-1 : ℤ) ^ A.card = 0 := by
      have h2 : ∑ A ∈ Mov, (-1 : ℤ) ^ A.card = ∑ A ∈ Mov, -((-1 : ℤ) ^ A.card) := by
        refine Finset.sum_bij (fun A _ => franklin A) ?_ ?_ ?_ ?_
        · intro A hA
          have hA' := Finset.mem_filter.mp hA
          have hnf : ¬ isFix1 A ∧ ¬ isFix2 A := not_or.mp hA'.2
          have hp := franklin_props hn hA'.1 hnf
          exact Finset.mem_filter.mpr ⟨hp.1, not_or.mpr ⟨hp.2.1, hp.2.2.1⟩⟩
        · intro A1 hA1 A2 hA2 heq
          have h1 := franklin_props hn (Finset.mem_filter.mp hA1).1 (not_or.mp (Finset.mem_filter.mp hA1).2)
          have h2 := franklin_props hn (Finset.mem_filter.mp hA2).1 (not_or.mp (Finset.mem_filter.mp hA2).2)
          rw [← h1.2.2.2.1, ← h2.2.2.2.1, heq]
        · intro B hB
          have hB' := Finset.mem_filter.mp hB
          have hp := franklin_props hn hB'.1 (not_or.mp hB'.2)
          exact ⟨franklin B, Finset.mem_filter.mpr ⟨hp.1, not_or.mpr ⟨hp.2.1, hp.2.2.1⟩⟩, hp.2.2.2.1⟩
        · intro A hA
          have hs := (franklin_props hn (Finset.mem_filter.mp hA).1 (not_or.mp (Finset.mem_filter.mp hA).2)).2.2.2.2
          linarith
      rw [Finset.sum_neg_distrib] at h2
      linarith
    -- Sum over `Fix` equals `pentCoeff n`!
    have hFix_eq : ∑ A ∈ Fix, (-1 : ℤ) ^ A.card = pentCoeff n := by
      unfold pentCoeff
      rw [if_neg hn0]
      let F1 := (DistFinset n).filter isFix1
      let F2 := (DistFinset n).filter isFix2
      have hF_u : Fix = F1 ∪ F2 := by ext A; simp [Fix, F1, F2, and_or_left]
      have hF_d : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]; intro A h1 h2
        obtain ⟨hne1, _, hm1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨hne2, _, hm2⟩ := (Finset.mem_filter.mp h2).2
        have : A.min' hne1 = A.min' hne2 := rfl
        omega
      rw [hF_u, Finset.sum_union hF_d, Finset.sum_add_distrib]
      congr 1
      · -- `F1` matches `gPent1 k = n`!
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun A _ => topRun A) ?_ ?_ ?_ ?_
        · intro A hA
          have hAD := (Finset.mem_filter.mp hA).1
          have hf1 := (Finset.mem_filter.mp hA).2
          have hpos : ∀ x ∈ A, 0 < x := fun x hx =>
            (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hAD).1 hx)).1
          have hIco := fix1_eq_Ico hpos hf1
          have hsum := (Finset.mem_filter.mp hAD).2
          rw [hIco, sum_Ico_fix1] at hsum
          obtain ⟨hne, _, _⟩ := hf1
          obtain ⟨ht1, _, _, _, _⟩ := topRun_spec hne hpos
          have ht_le : topRun A ≤ n := by
            have h2g := two_mul_gPent1 (topRun A)
            have h3 : 2 ≤ 3 * topRun A - 1 := by omega
            have := Nat.mul_le_mul_left (topRun A) h3
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, hsum⟩
        · intro A1 hA1 A2 hA2 heq
          have hpos1 : ∀ x ∈ A1, 0 < x := fun x hx =>
            (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA1).1).1 hx)).1
          have hpos2 : ∀ x ∈ A2, 0 < x := fun x hx =>
            (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA2).1).1 hx)).1
          rw [fix1_eq_Ico hpos1 (Finset.mem_filter.mp hA1).2,
              fix1_eq_Ico hpos2 (Finset.mem_filter.mp hA2).2, heq]
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hkIcc, hgk⟩
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
          let A := Finset.Ico k (2 * k)
          have hAne : A.Nonempty := ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
          have hApos : ∀ x ∈ A, 0 < x := fun x hx => by
            have := (Finset.mem_Ico.mp hx).1; omega
          have hAmax : A.max' hAne = 2 * k - 1 := by
            refine le_antisymm (Finset.max'_le A hAne _ fun x hx => by have := (Finset.mem_Ico.mp hx).2; omega)
              (Finset.le_max' A _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
          have hAmin : A.min' hAne = k := by
            refine le_antisymm (Finset.min'_le A _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
              (Finset.le_min' A hAne _ fun x hx => (Finset.mem_Ico.mp hx).1)
          have hAtop : topRun A = k := by
            rw [topRun_eq_iff hAne hApos, hAmax]
            refine ⟨hk1, fun i hi => Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
            simp [A]; omega
          have hAsum : A.sum id = n := by rw [sum_Ico_fix1, hgk]
          have hAD : A ∈ DistFinset n := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => Finset.mem_Icc.mpr ⟨hApos x hx, ?_⟩, hAsum⟩
            have hle : x ≤ A.sum id := Finset.single_le_sum (f := id) (fun y _ => Nat.zero_le y) hx
            omega
          refine ⟨A, Finset.mem_filter.mpr ⟨hAD, ⟨hAne, by simp [A, hAtop]; omega, by rw [hAmin, hAtop]⟩⟩, hAtop⟩
        · intro A hA
          obtain ⟨_, hcard, _⟩ := (Finset.mem_filter.mp hA).2
          rw [hcard]
      · -- `F2` matches `gPent2 k = n`!
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun A _ => topRun A) ?_ ?_ ?_ ?_
        · intro A hA
          have hAD := (Finset.mem_filter.mp hA).1
          have hf2 := (Finset.mem_filter.mp hA).2
          have hpos : ∀ x ∈ A, 0 < x := fun x hx =>
            (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hAD).1 hx)).1
          have hIco := fix2_eq_Ico hpos hf2
          have hsum := (Finset.mem_filter.mp hAD).2
          rw [hIco, sum_Ico_fix2] at hsum
          obtain ⟨hne, _, _⟩ := hf2
          obtain ⟨ht1, _, _, _, _⟩ := topRun_spec hne hpos
          have ht_le : topRun A ≤ n := by
            have := two_mul_gPent2 (topRun A); nlinarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, hsum⟩
        · intro A1 hA1 A2 hA2 heq
          have hpos1 : ∀ x ∈ A1, 0 < x := fun x hx =>
            (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA1).1).1 hx)).1
          have hpos2 : ∀ x ∈ A2, 0 < x := fun x hx =>
            (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA2).1).1 hx)).1
          rw [fix2_eq_Ico hpos1 (Finset.mem_filter.mp hA1).2,
              fix2_eq_Ico hpos2 (Finset.mem_filter.mp hA2).2, heq]
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hkIcc, hgk⟩
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
          let A := Finset.Ico (k + 1) (2 * k + 1)
          have hAne : A.Nonempty := ⟨k + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
          have hApos : ∀ x ∈ A, 0 < x := fun x hx => by
            have := (Finset.mem_Ico.mp hx).1; omega
          have hAmax : A.max' hAne = 2 * k := by
            refine le_antisymm (Finset.max'_le A hAne _ fun x hx => by have := (Finset.mem_Ico.mp hx).2; omega)
              (Finset.le_max' A _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
          have hAmin : A.min' hAne = k + 1 := by
            refine le_antisymm (Finset.min'_le A _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
              (Finset.le_min' A hAne _ fun x hx => (Finset.mem_Ico.mp hx).1)
          have hAtop : topRun A = k := by
            rw [topRun_eq_iff hAne hApos, hAmax]
            refine ⟨hk1, fun i hi => Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
            simp [A]; omega
          have hAsum : A.sum id = n := by rw [sum_Ico_fix2, hgk]
          have hAD : A ∈ DistFinset n := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => Finset.mem_Icc.mpr ⟨hApos x hx, ?_⟩, hAsum⟩
            have hle : x ≤ A.sum id := Finset.single_le_sum (f := id) (fun y _ => Nat.zero_le y) hx
            omega
          refine ⟨A, Finset.mem_filter.mpr ⟨hAD, ⟨hAne, by simp [A, hAtop]; omega, by rw [hAmin, hAtop]⟩⟩, hAtop⟩
        · intro A hA
          obtain ⟨_, hcard, _⟩ := (Finset.mem_filter.mp hA).2
          rw [hcard]
    rw [hsplit, hMov_zero, add_zero, hFix_eq]

/-! ### Section 2: Power-Series Identity & Exact `D(n)` Pentagonal Recurrence -/

/-- Coefficient of `X^n` in `∏_{k≥1} (1 - X^(2k))`. -/
def pent2Coeff (n : ℕ) : ℤ :=
  if n % 2 = 0 then pentCoeff (n / 2) else 0

/-- **Exact Pentagonal Recurrence for `D(n)`:**
`∑ k ∈ range (n + 1), (D k : ℤ) * pentCoeff (n - k) = pent2Coeff n`. -/
theorem D_pentagonal_convolution (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (D k : ℤ) * pentCoeff (n - k) = pent2Coeff n := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  -- 1. `HasProd (fun i => 1 + X^(i+1)) (PowerSeries.mk fun k => (D k : ℤ))`
  let f1 : ℕ → ℕ → ℤ := fun _ c => if c = 1 then 1 else 0
  have hgf1 : Nat.Partition.genFun f1 = PowerSeries.mk (fun k => (D k : ℤ)) := by
    ext m
    rw [Nat.Partition.coeff_genFun, PowerSeries.coeff_mk]
    have hsplit : ∑ p : m.Partition, p.parts.toFinsupp.prod f1 =
        ∑ p ∈ Nat.Partition.distincts m, p.parts.toFinsupp.prod f1 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hpnot => ?_
      rw [mem_distincts_iff, Multiset.nodup_iff_count_le_one] at hpnot
      push Not at hpnot
      obtain ⟨a, ha⟩ := hpnot
      refine Finset.prod_eq_zero (i := a) ?_ ?_
      · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]
        exact Multiset.count_pos.mp (by omega)
      · simp [f1, Multiset.toFinsupp_apply]; omega
    rw [hsplit]
    have h1 : ∀ p ∈ Nat.Partition.distincts m, p.parts.toFinsupp.prod f1 = 1 := fun p hp => by
      have hnd := mem_distincts_iff.mp hp
      rw [Finsupp.prod, Multiset.toFinsupp_support]
      exact Finset.prod_eq_one fun a ha => by
        simp [f1, Multiset.toFinsupp_apply, Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.mp ha)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const]
    simp [D]
  have hp1 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (i + 1)) (PowerSeries.mk fun k => (D k : ℤ)) := by
    have h := Nat.Partition.hasProd_genFun f1
    rw [hgf1] at h
    refine (show _ = (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (i + 1)) from funext fun i => ?_) ▸ h
    rw [tsum_eq_single 0]
    · simp [f1, PowerSeries.smul_eq_C_mul]
    · intro b hb; simp [f1, hb, PowerSeries.smul_eq_C_mul]
  -- 2. `HasProd (fun i => 1 - X^(i+1)) (PowerSeries.mk pentCoeff)`
  let f2 : ℕ → ℕ → ℤ := fun _ c => if c = 1 then -1 else 0
  have hgf2 : Nat.Partition.genFun f2 = PowerSeries.mk pentCoeff := by
    ext m
    rw [Nat.Partition.coeff_genFun, PowerSeries.coeff_mk, ← euler_pentagonal_sum]
    have hsplit : ∑ p : m.Partition, p.parts.toFinsupp.prod f2 =
        ∑ p ∈ Nat.Partition.distincts m, p.parts.toFinsupp.prod f2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hpnot => ?_
      rw [mem_distincts_iff, Multiset.nodup_iff_count_le_one] at hpnot
      push Not at hpnot
      obtain ⟨a, ha⟩ := hpnot
      refine Finset.prod_eq_zero (i := a) ?_ ?_
      · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]
        exact Multiset.count_pos.mp (by omega)
      · simp [f2, Multiset.toFinsupp_apply]; omega
    rw [hsplit]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hnd := mem_distincts_iff.mp hp
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    have hall : ∀ a ∈ p.parts.toFinset, f2 a (p.parts.toFinsupp a) = -1 := fun a ha => by
      simp [f2, Multiset.toFinsupp_apply, Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.mp ha)]
    rw [Finset.prod_congr rfl hall, Finset.prod_const, Multiset.toFinset_card_of_nodup hnd]
  have hp2 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (i + 1)) (PowerSeries.mk pentCoeff) := by
    have h := Nat.Partition.hasProd_genFun f2
    rw [hgf2] at h
    refine (show _ = (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (i + 1)) from funext fun i => ?_) ▸ h
    rw [tsum_eq_single 0]
    · simp [f2, PowerSeries.smul_eq_C_mul, sub_eq_add_neg]
    · intro b hb; simp [f2, hb, PowerSeries.smul_eq_C_mul]
  -- 3. Multiply `hp1` and `hp2`: `HasProd (fun i => 1 - X^(2*(i+1))) (D * pentCoeff)`!
  have hp12 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ ((i + 1) * 2))
      ((PowerSeries.mk fun k => (D k : ℤ)) * PowerSeries.mk pentCoeff) := by
    have hm := hp1.mul hp2
    have hfun : (fun i : ℕ => ((1 : ℤ⟦X⟧) + X ^ (i + 1)) * (1 - X ^ (i + 1))) =
        (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ ((i + 1) * 2)) := by
      funext i
      have hsq : (X : ℤ⟦X⟧) ^ ((i + 1) * 2) = (X ^ (i + 1)) ^ 2 := by rw [pow_mul]
      rw [hsq]; ring
    rwa [hfun] at hm
  -- 4. `HasProd (fun i => 1 - X^(2*(i+1))) (PowerSeries.mk pent2Coeff)` via even-part `genFun`!
  let f3 : ℕ → ℕ → ℤ := fun k c => if Even k ∧ c = 1 then -1 else 0
  have hgf3 : Nat.Partition.genFun f3 = PowerSeries.mk pent2Coeff := by
    ext m
    rw [Nat.Partition.coeff_genFun, PowerSeries.coeff_mk]
    unfold pent2Coeff
    have hsplit : ∑ p : m.Partition, p.parts.toFinsupp.prod f3 =
        ∑ p ∈ (Nat.Partition.distincts m).filter (fun p => ∀ x ∈ p.parts, Even x),
          (-1 : ℤ) ^ p.parts.card := by
      have h1 : ∑ p : m.Partition, p.parts.toFinsupp.prod f3 =
          ∑ p ∈ (Nat.Partition.distincts m).filter (fun p => ∀ x ∈ p.parts, Even x),
            p.parts.toFinsupp.prod f3 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hpnot => ?_
        rw [Finset.mem_filter, mem_distincts_iff] at hpnot
        push Not at hpnot
        by_cases hnd : p.parts.Nodup
        · obtain ⟨a, ha, hodd⟩ := hpnot hnd
          refine Finset.prod_eq_zero (i := a) ?_ ?_
          · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]; exact ha
          · simp [f3, hodd]
        · rw [Multiset.nodup_iff_count_le_one] at hnd
          push Not at hnd
          obtain ⟨a, ha⟩ := hnd
          refine Finset.prod_eq_zero (i := a) ?_ ?_
          · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]
            exact Multiset.count_pos.mp (by omega)
          · simp [f3, Multiset.toFinsupp_apply]; omega
      rw [h1]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hp).1
      have hev := (Finset.mem_filter.mp hp).2
      rw [Finsupp.prod, Multiset.toFinsupp_support]
      have hall : ∀ a ∈ p.parts.toFinset, f3 a (p.parts.toFinsupp a) = -1 := fun a ha => by
        have hap := Multiset.mem_toFinset.mp ha
        simp [f3, hev a hap, Multiset.toFinsupp_apply, Multiset.count_eq_one_of_mem hnd hap]
      rw [Finset.prod_congr rfl hall, Finset.prod_const, Multiset.toFinset_card_of_nodup hnd]
    rw [hsplit]
    split_ifs with hmod
    · rw [← euler_pentagonal_sum (m / 2)]
      refine Finset.sum_bij (fun p hp => ⟨p.parts.map (· / 2),
        by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
          have hxp := p.parts_pos hx
          rcases (Finset.mem_filter.mp hp).2 x hx with ⟨t, ht⟩
          omega,
        by
          have hev := (Finset.mem_filter.mp hp).2
          have h2 : 2 * (p.parts.map (· / 2)).sum = p.parts.sum := by
            rw [← Multiset.sum_map_mul_left]
            congr 1
            conv_rhs => rw [← Multiset.map_id' p.parts]
            refine Multiset.map_congr rfl fun x hx => ?_
            rcases hev x hx with ⟨t, ht⟩; omega
          rw [p.parts_sum] at h2; omega⟩) ?_ ?_ ?_ ?_
      · intro p hp
        have hnd := mem_distincts_iff.mp (Finset.mem_filter.mp hp).1
        have hev := (Finset.mem_filter.mp hp).2
        rw [mem_distincts_iff]
        refine Multiset.Nodup.map_on ?_ hnd
        intro x hx y hy hxy
        rcases hev x hx with ⟨mx, hmx⟩
        rcases hev y hy with ⟨my, hmy⟩
        omega
      · intro p1 hp1 p2 hp2 heq
        have hev1 := (Finset.mem_filter.mp hp1).2
        have hev2 := (Finset.mem_filter.mp hp2).2
        have hm : p1.parts.map (· / 2) = p2.parts.map (· / 2) := congr_arg Nat.Partition.parts heq
        have hm2 := congr_arg (Multiset.map (2 * ·)) hm
        have hback : ∀ (p : Nat.Partition m), (∀ x ∈ p.parts, Even x) →
            (p.parts.map (· / 2)).map (2 * ·) = p.parts := fun p hev => by
          rw [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id' p.parts]
          refine Multiset.map_congr rfl fun x hx => ?_
          rcases hev x hx with ⟨t, ht⟩; dsimp; omega
        ext : 1
        rw [hback p1 hev1, hback p2 hev2] at hm2
        exact hm2
      · intro q hq
        have hqnd := mem_distincts_iff.mp hq
        refine ⟨⟨q.parts.map (2 * ·),
          by intro x hx; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx; have := q.parts_pos hy; omega,
          by rw [Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum]; omega⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨mem_distincts_iff.mpr ?_, fun x hx => ?_⟩
          · exact hqnd.map (fun a b h => by omega)
          · obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact ⟨y, by omega⟩
        · ext : 1; dsimp; rw [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id' q.parts]
          exact Multiset.map_congr rfl fun y _ => by dsimp; omega
      · intro p _; simp
    · refine Finset.sum_eq_zero fun p hp => ?_
      exfalso
      have hev := (Finset.mem_filter.mp hp).2
      have hsum_ev : Even p.parts.sum := by
        have : ∀ s : Multiset ℕ, (∀ x ∈ s, Even x) → Even s.sum := fun s => by
          induction s using Multiset.induction_on with
          | empty => intro _; exact ⟨0, rfl⟩
          | cons a t ih =>
            intro h; rw [Multiset.sum_cons]
            exact (h a (Multiset.mem_cons_self _ _)).add (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
        exact this p.parts hev
      rw [p.parts_sum] at hsum_ev
      rcases hsum_ev with ⟨t, ht⟩
      omega
  have hp3_raw : HasProd (fun i : ℕ => if Even (i + 1) then (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1)
      (PowerSeries.mk pent2Coeff) := by
    have h := Nat.Partition.hasProd_genFun f3
    rw [hgf3] at h
    refine (show _ = (fun i : ℕ => if Even (i + 1) then (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1) from funext fun i => ?_) ▸ h
    by_cases he : Even (i + 1)
    · rw [if_pos he, tsum_eq_single 0]
      · simp [f3, he, PowerSeries.smul_eq_C_mul, sub_eq_add_neg]
      · intro b hb; simp [f3, hb, PowerSeries.smul_eq_C_mul]
    · rw [if_neg he]
      simp [f3, he, PowerSeries.smul_eq_C_mul]
  have hp3 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ ((i + 1) * 2)) (PowerSeries.mk pent2Coeff) := by
    have hiff := Function.Injective.hasProd_iff
      (g := fun i : ℕ => 2 * i + 1)
      (f := fun i : ℕ => if Even (i + 1) then (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1)
      (a := PowerSeries.mk pent2Coeff)
      (fun a b h => by dsimp only at h; omega)
      (fun k hk => by
        by_cases he : Even (k + 1)
        · rcases he with ⟨m, hm⟩
          have hm1 : 1 ≤ m := by omega
          exact absurd ⟨m - 1, by dsimp only; omega⟩ hk
        · rw [if_neg he])
    have hcomp := hiff.mpr hp3_raw
    have hfun : ((fun i : ℕ => if Even (i + 1) then (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1) ∘
        fun i : ℕ => 2 * i + 1) = (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ ((i + 1) * 2)) := by
      funext i
      dsimp only [Function.comp_def]
      have he : Even (2 * i + 1 + 1) := ⟨i + 1, by omega⟩
      rw [if_pos he]
      congr 2; omega
    rwa [hfun] at hcomp
  have hprod : (PowerSeries.mk fun k => (D k : ℤ)) * PowerSeries.mk pentCoeff =
      PowerSeries.mk pent2Coeff := hp12.unique hp3
  have hcoeff := congr_arg (PowerSeries.coeff n) hprod
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (PowerSeries.coeff a (PowerSeries.mk fun k => (D k : ℤ))) *
      (PowerSeries.coeff b (PowerSeries.mk pentCoeff)))] at hcoeff
  simpa only [PowerSeries.coeff_mk] using hcoeff

/-! ### Section 3: Euler's Odd-Divisor-Sum Identity for `D(n) = O(n)` -/

/-- Sum of odd divisors of `s`. -/
def sigmaOdd (s : ℕ) : ℕ :=
  (s.divisors.filter Odd).sum id

/-- **Euler's Odd-Divisor-Sum Identity:**
`n * D n = ∑ s ∈ Finset.Icc 1 n, sigmaOdd s * D (n - s)` for all `n`. -/
theorem euler_divisor_sum_D (n : ℕ) :
    n * D n = ∑ s ∈ Finset.Icc 1 n, sigmaOdd s * D (n - s) := by
  rw [← O_eq_D]
  have hlhs : n * O n = ∑ p ∈ Nat.Partition.odds n, p.parts.sum := by
    rw [Finset.sum_congr rfl (fun p _ => p.parts_sum), Finset.sum_const, smul_eq_mul, mul_comm, O]
  rw [hlhs]
  -- Expand `p.parts.sum = ∑ k ∈ Icc 1 n with Odd k, k * p.parts.count k`
  have hpart_sum : ∀ p ∈ Nat.Partition.odds n,
      p.parts.sum = ∑ k ∈ (Finset.Icc 1 n).filter Odd, k * p.parts.count k := by
    intro p hp
    have hsub : p.parts.toFinset ⊆ (Finset.Icc 1 n).filter Odd := by
      intro k hk
      have hkp := Multiset.mem_toFinset.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.parts_pos hkp, ?_⟩,
        mem_odds_iff.mp hp k hkp⟩
      have := Multiset.le_sum_of_mem hkp; rw [p.parts_sum] at this; exact this
    rw [← Finset.sum_subset hsub (fun k _ hkn => by
      have : k ∉ p.parts := fun h => hkn (Multiset.mem_toFinset.mpr h)
      simp [Multiset.count_eq_zero.mpr this])]
    have hms_sum : ∀ s : Multiset ℕ, s.sum = ∑ k ∈ s.toFinset, k * s.count k := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.sum_cons, ih]
        by_cases hat : a ∈ t
        · have htf : (a ::ₘ t).toFinset = t.toFinset := by
            ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
            exact ⟨fun h => h.elim (fun h1 => h1 ▸ hat) id, Or.inr⟩
          rw [htf, ← Finset.add_sum_erase t.toFinset (fun k => k * (a ::ₘ t).count k) (Multiset.mem_toFinset.mpr hat),
              ← Finset.add_sum_erase t.toFinset (fun k => k * t.count k) (Multiset.mem_toFinset.mpr hat)]
          have hrest : ∑ x ∈ t.toFinset.erase a, x * (a ::ₘ t).count x =
              ∑ x ∈ t.toFinset.erase a, x * t.count x := by
            refine Finset.sum_congr rfl fun x hx => by
              rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
          rw [hrest, Multiset.count_cons_self]; ring
        · have htf : (a ::ₘ t).toFinset = insert a t.toFinset := Multiset.toFinset_cons a t
          have hna : a ∉ t.toFinset := fun h => hat (Multiset.mem_toFinset.mp h)
          rw [htf, Finset.sum_insert hna, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hat]
          have hrest : ∑ x ∈ t.toFinset, x * (a ::ₘ t).count x = ∑ x ∈ t.toFinset, x * t.count x :=
            Finset.sum_congr rfl fun x hx => by
              have hne : x ≠ a := fun h => hna (h ▸ hx)
              rw [Multiset.count_cons_of_ne hne]
          rw [hrest]; ring
    exact hms_sum p.parts
  rw [Finset.sum_congr rfl hpart_sum, Finset.sum_comm]
  -- For each odd `k ∈ Icc 1 n`, `∑ p ∈ odds n, k * p.parts.count k = ∑ m ∈ Icc 1 (n / k), k * O (n - m * k)`
  have hinner : ∀ k ∈ (Finset.Icc 1 n).filter Odd,
      ∑ p ∈ Nat.Partition.odds n, k * p.parts.count k =
        ∑ m ∈ Finset.Icc 1 (n / k), k * O (n - m * k) := by
    intro k hk
    have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hk_odd : Odd k := (Finset.mem_filter.mp hk).2
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    -- `p.parts.count k = ∑ m ∈ Icc 1 (n / k), if m ≤ p.parts.count k then 1 else 0`
    have hcnt : ∀ p ∈ Nat.Partition.odds n,
        p.parts.count k = ∑ m ∈ Finset.Icc 1 (n / k), if m ≤ p.parts.count k then 1 else 0 := by
      intro p _
      have hle_div : p.parts.count k ≤ n / k := by
        have h1 : p.parts.count k * k ≤ p.parts.sum := by
          have hrep : Multiset.replicate (p.parts.count k) k ≤ p.parts :=
            Multiset.le_count_iff_replicate_le.mp le_rfl
          obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hrep
          have hs := congr_arg Multiset.sum hr
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs; omega
        rw [p.parts_sum] at h1
        exact (Nat.le_div_iff_mul_le hk_pos).mpr h1
      rw [← Finset.card_filter]
      have hEq : (Finset.Icc 1 (n / k)).filter (fun m => m ≤ p.parts.count k) =
          Finset.Icc 1 (p.parts.count k) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hEq]; simp
    rw [Finset.sum_congr rfl hcnt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.card_filter]
    have hm_le : m * k ≤ n := (Nat.le_div_iff_mul_le hk_pos).mp (Finset.mem_Icc.mp hm).2
    unfold O
    refine Finset.card_bij (fun p hp => ⟨p.parts - Multiset.replicate m k,
      by intro x hx; exact p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx),
      by
        have hle : Multiset.replicate m k ≤ p.parts :=
          Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp).2
        have hs := congr_arg Multiset.sum (Multiset.sub_add_cancel hle)
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hs; omega⟩) ?_ ?_ ?_
    · intro p hp
      rw [mem_odds_iff]
      intro x hx
      exact mem_odds_iff.mp (Finset.mem_filter.mp hp).1 x
        (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    · intro p1 hp1 p2 hp2 heq
      have hle1 : Multiset.replicate m k ≤ p1.parts :=
        Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp1).2
      have hle2 : Multiset.replicate m k ≤ p2.parts :=
        Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp2).2
      have hparts : p1.parts - Multiset.replicate m k = p2.parts - Multiset.replicate m k :=
        congr_arg Nat.Partition.parts heq
      ext : 1
      rw [← Multiset.sub_add_cancel hle1, ← Multiset.sub_add_cancel hle2, hparts]
    · intro q hq
      refine ⟨⟨q.parts + Multiset.replicate m k,
        by
          intro x hx
          rcases Multiset.mem_add.mp hx with h1 | h2
          · exact q.parts_pos h1
          · rw [Multiset.mem_replicate] at h2; omega,
        by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum]; omega⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨mem_odds_iff.mpr fun x hx => ?_, ?_⟩
        · rcases Multiset.mem_add.mp hx with h1 | h2
          · exact mem_odds_iff.mp hq x h1
          · rw [Multiset.mem_replicate] at h2; rw [h2.2]; exact hk_odd
        · rw [Multiset.count_add, Multiset.count_replicate_self]; omega
      · ext : 1; simp
  rw [Finset.sum_congr rfl hinner]
  -- Reindex double sum over `(k, m)` by `s = m * k ∈ Icc 1 n`!
  simp_rw [O_eq_D]
  have hrhs : ∑ s ∈ Finset.Icc 1 n, sigmaOdd s * D (n - s) =
      ∑ s ∈ Finset.Icc 1 n, ∑ k ∈ s.divisors.filter Odd, k * D (n - s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold sigmaOdd; rw [Finset.sum_mul]; rfl
  rw [hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun ⟨k, m⟩ _ => ⟨m * k, k⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, m⟩ hkm
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hkm ⊢
    rcases hkm with ⟨⟨⟨hk1, _⟩, hkodd⟩, ⟨hm1, hmk⟩⟩
    have hmul : m * k ≤ n := (Nat.le_div_iff_mul_le hk1).mp hmk
    have hpos : 1 ≤ m * k := Nat.mul_pos hm1 hk1
    exact ⟨⟨hpos, hmul⟩, ⟨⟨⟨m, by ring⟩, by omega⟩, hkodd⟩⟩
  · rintro ⟨k1, m1⟩ h1 ⟨k2, m2⟩ h2 heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hmul, rfl⟩
    have hk1 : 1 ≤ k1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).1).1).1
    have hm : m1 = m2 := Nat.eq_of_mul_eq_mul_right hk1 hmul
    subst hm; rfl
  · rintro ⟨s, k⟩ hsk
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hsk
    rcases hsk with ⟨⟨hs1, hsn⟩, ⟨⟨hdvd, _⟩, hkodd⟩⟩
    obtain ⟨m, hm⟩ := hdvd
    have hk1 : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, zero_mul] at hm; omega
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hm; omega
    refine ⟨⟨k, m⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      have hkn : k ≤ n := by nlinarith
      have hmk : m ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm, ← hm]; exact hsn)
      exact ⟨⟨⟨hk1, hkn⟩, hkodd⟩, ⟨hm1, hmk⟩⟩
    · exact Sigma.ext (by dsimp only; rw [mul_comm, ← hm]) (heq_of_eq rfl)
  · rintro ⟨k, m⟩ _; rfl

end Arxiv.«2408.13346»
